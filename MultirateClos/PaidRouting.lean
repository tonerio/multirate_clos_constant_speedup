/-
Copyright 2026 tonerio.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import MultirateClos.Discount
public import MultirateClos.Harmonic

/-! The charge for each label is its nominal price times the count in the external
cell, divided by the path multiplicity, plus one allowance. At the top the allowance
is `7/6`. Later the three exceptional ranks cost `q*a + x + y - 3*b` on top of the
ceiling error `b`. Each port pays at most one unit after multiplying prices by `q`. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k N d inner : ℕ} {n m : Fin k → ℕ} {r : Fin d → Choices m} {P X Y : ℕ → ℚ} {q A : ℚ}
  {x : Fin d → Fin N} {v : Fin d → ℚ} {w : Fin d → ℕ}

def allowance (q : ℚ) (P X Y : ℕ → ℚ) : ℕ → ℚ
  | 0 => 7 / 6
  | i + 1 => q * P i + X i + Y i - 2 * P (i + 1)

theorem allowance_sum (hp : PricePlan q P X Y A) (s : Finset ℕ) :
    s.sum (allowance q P X Y) ≤ 7 / 6 + A := by
  let z := s.sup id
  have sub : s ⊆ range (z + 1) := fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply (sum_le_sum_of_subset_of_nonneg sub ?_).trans
  · rw [sum_range_succ', add_comm]
    simp only [allowance]
    exact add_le_add_right (hp.budget z) _
  · rintro (_ | i) _ _
    · norm_num [allowance]
    · obtain ⟨l, m, u⟩ := (hp.row i).levels
      rw [allowance]
      linarith [hp.pos (i + 1)]

theorem step_charge (s : Finset (Fin d)) {b c : ℚ} {J : ℕ} (le : b ≤ c)
    (cnt : #(s.filter fun e => b < v e) ≤ J) :
    (∑ e ∈ s, if b < v e then c - b else 0) ≤ (J : ℚ) * (c - b) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt) (sub_nonneg.mpr le)

/-- Finite layer summation: the four rank constraints bound all mass above `b`. -/
theorem rank_excess {s : Finset (Fin d)} {a b u z : ℚ} (row : PriceRow q a b u z)
    (cap : ∀ θ j, Tier q a b u z θ j → #(s.filter fun e => θ < v e) ≤ j) :
    s.sum v ≤ (#s : ℚ) * b + (q * a + u + z - 3 * b) := by
  obtain ⟨bz, zu, ua⟩ := row.levels
  have top := cap (q * a) 0 (Or.inl ⟨rfl, rfl⟩)
  have one := step_charge s ua (cap u 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have two := step_charge s zu (cap z 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have three := step_charge s bz (cap b 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have point (e) (he : e ∈ s) : v e ≤ b + (if b < v e then z - b else 0) +
      (if z < v e then u - z else 0) + (if u < v e then q * a - u else 0) := by
    have hi : v e ≤ q * a := le_of_not_gt fun gt =>
      not_lt_of_ge top (card_pos.mpr ⟨e, mem_filter.mpr ⟨he, gt⟩⟩)
    split_ifs <;> linarith
  have h := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at one two three
  linarith only [h, one, two, three]

theorem class_load (hp : PricePlan q P X Y A) (start : P 0 = 1 / 3) (bill : Billing q P X Y x v w)
    (hv : ∀ e, 0 < v e ∧ v e ≤ 1) (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1)
    (h : Ranked n x w v r) (l : Fin k) (a : ℕ) (p : List ℕ) (i : ℕ) :
    let t := (link n x r l a p).filter fun e => w e = i
    t.sum v ≤ ((#t - 1 : ℕ) : ℚ) * P i + allowance q P X Y i := by
  intro t
  have cnt : (#t : ℚ) ≤ ((#t - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast (show #t ≤ #t - 1 + 1 by omega)
  have cost := mul_le_mul_of_nonneg_right cnt (hp.pos i).le
  cases i with
  | zero =>
    have one := h.2 l a p 0 (1 / 2) 1 (by norm_num) (port_rank (fun e => (hv e).1)
      valid w 0 (by norm_num) (by norm_num))
    have two := h.2 l a p 0 (1 / 3) 2 (by norm_num) (port_rank (fun e => (hv e).1)
      valid w 0 (by norm_num) (by norm_num))
    have clip := clip_excess t (fun e => (hv e).2) one two
    have base := sum_le_card_nsmul t (clipped v) (1 / 3) (fun _ _ => min_le_right _ _)
    rw [nsmul_eq_mul] at base
    rw [start, allowance]
    linarith only [cnt, base, clip]
  | succ i =>
    have ex := rank_excess (s := t) (v := v) (hp.row i) (by
      intro θ j tier
      apply h.2 l a p _ θ j _ (bill.cap i θ j tier)
      obtain ⟨lo, mid, hi⟩ := (hp.row i).levels
      have pos := hp.pos (i + 1)
      rcases tier with e | e | e | e <;> linarith [e.1])
    rw [allowance]
    linarith only [cost, ex]

theorem label_bound (hp : PricePlan q P X Y A) (start : P 0 = 1 / 3) (bill : Billing q P X Y x v w)
    (hm : ∀ l, 1 ≤ m l) (hv : ∀ e, 0 < v e ∧ v e ≤ 1)
    (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1)
    (h : Ranked n x w v r) (l : Fin k) (a : ℕ) (p : List ℕ) (i : ℕ) :
    ((link n x r l a p).filter fun e => w e = i).sum v ≤
      (cell x w (prefixProduct n (l.val + 1)) a i).sum (fun e => P (w e)) /
        (prefixProduct m (l.val + 1) : ℚ) + allowance q P X Y i := by
  let S := cell x w (prefixProduct n (l.val + 1)) a i
  let T := (link n x r l a p).filter fun e => w e = i
  let M := prefixProduct m (l.val + 1)
  have pos : (0 : ℚ) < M := by exact_mod_cast prefixProduct_pos hm (l.val + 1)
  have count : ((#T - 1 : ℕ) : ℚ) * (M : ℚ) ≤ (#S : ℚ) := by
    exact_mod_cast (h.1.shift hm l a p i 1 (by decide)).trans (Nat.sub_le _ _)
  apply (class_load hp start bill hv valid h l a p i).trans
  apply add_le_add_left
  rw [le_div_iff₀ pos, mul_right_comm]
  apply (mul_le_mul_of_nonneg_right count (hp.pos i).le).trans
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun e he => le_of_eq (congrArg P (mem_filter.mp he).2.symm)

theorem paid_load (hp : PricePlan q P X Y A) (start : P 0 = 1 / 3) (bill : Billing q P X Y x v w)
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) (hv : ∀ e, 0 < v e ∧ v e ≤ 1)
    (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1) (h : Ranked n x w v r)
    (l : Fin k) (a : ℕ) (p : List ℕ) :
    (link n x r l a p).sum v ≤ 1 / q + (7 / 6 + A) := by
  let U := prefixProduct n (l.val + 1)
  let M := prefixProduct m (l.val + 1)
  let W := univ.image w
  have hW (e : Fin d) : w e ∈ W := mem_image_of_mem w (mem_univ e)
  have hm' (j) := (hn j).trans (hm j)
  have sum := sum_le_sum (s := W) (fun i _ => label_bound hp start bill hm' hv valid h l a p i)
  unfold cell at sum
  rw [sum_add_distrib, ← sum_div, sum_fiberwise_of_maps_to (fun e _ => hW e) v,
    sum_fiberwise_of_maps_to (fun e _ => hW e) (fun e => P (w e))] at sum
  have mass : (portBlock x U a).sum (fun e => q * P (w e)) ≤ (U : ℚ) :=
    block_mass x _ bill.total U a (prefixProduct_pos hn _)
  rw [← mul_sum, mul_comm] at mass
  have bigger : (U : ℚ) ≤ M := by exact_mod_cast prefix_mono hm (l.val + 1)
  have pos : (0 : ℚ) < M := by exact_mod_cast prefixProduct_pos hm' (l.val + 1)
  have bound : (portBlock x U a).sum (fun e => P (w e)) / (M : ℚ) ≤ 1 / q := by
    rw [div_le_div_iff₀ pos hp.ratio.1, one_mul]
    exact mass.trans bigger
  exact sum.trans (add_le_add bound (allowance_sum hp W))

/-- Independently bill the input and output ports, then refine the two trees jointly. -/
theorem paid_profile (table : Priced q (1 / 3) A) (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) :
    ProfileNonblocking n m inner 1 (1 / q + (7 / 6 + A)) := by
  obtain ⟨P, X, Y, hp, start⟩ := table
  intro d x y v hv valid
  obtain ⟨w, bw⟩ := bill_port hp (fun e => (hv e).1) valid.1
  obtain ⟨z, bz⟩ := bill_port hp (fun e => (hv e).1) valid.2
  obtain ⟨r, h⟩ := refine_layers (layer_nested n x w v) (layer_nested n y z v)
    (fun l => (hn l).trans (hm l)) k le_rfl
  have hx := h.ranked (fun _ => subset_union_left) hn hm (fun e => (hv e).1)
  have hy := h.ranked (fun _ => subset_union_right) hn hm (fun e => (hv e).1)
  exact ⟨r, fun l a p => ⟨paid_load hp start bw hn hm hv valid.1 hx l a p,
    paid_load hp start bz hn hm hv valid.2 hy l a p⟩⟩

/-- The unrounded five-row certificate, before replacing the budget by `123/200`. -/
theorem profile_table_bound (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) :
    ProfileNonblocking n m inner 1 (10916257337 / 3369504600) :=
  (paid_profile price_certificate hn hm).weaken le_rfl (by norm_num)

/-- Uniformly in the number of layers, their radices, and the central crossbar. -/
theorem profile_81_div_25 (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) :
    ProfileNonblocking n m inner 1 (81 / 25) :=
  (profile_table_bound hn hm).weaken le_rfl (by norm_num)

end MultirateClos
