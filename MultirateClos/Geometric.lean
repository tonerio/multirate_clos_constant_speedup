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

public import MultirateClos.Cells
public import MultirateClos.Speedup
public import Mathlib.Tactic.FieldSimp

/-! Geometric rounding for arbitrary positive heights and rational ratios. Applied to
the clipped rates, the same lemma lets the largest bucket carry additional rank constraints. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k d N : ℕ} {n m : Fin k → ℕ} {B q α : ℚ}

def scale (B q : ℚ) (i : ℕ) : ℚ := B * q ^ i

theorem scale_sum (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) (s : Finset ℕ) :
    s.sum (scale B q) ≤ B / (1 - q) := by
  let z := s.sup id + 1
  have ss : s ⊆ range z := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply (sum_le_sum_of_subset_of_nonneg ss
    (fun i _ _ => show 0 ≤ scale B q i by unfold scale; positivity)).trans
  unfold scale
  rw [← mul_sum, le_div_iff₀ (sub_pos.mpr hq'), mul_assoc, geom_sum_mul_neg]
  exact mul_le_of_le_one_right hB.le (sub_le_self _ (pow_nonneg hq.le _))

theorem scale_bucket (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) {v : ℚ} (hv : 0 < v) (hb : v ≤ B) :
    ∃ i, v ≤ scale B q i ∧ scale B q i * q < v := by
  obtain ⟨i, l, u⟩ := exists_nat_pow_near_of_lt_one (div_pos hv hB)
    ((div_le_one hB).mpr hb) hq hq'
  rw [pow_succ] at l
  refine ⟨i, ?_, ?_⟩
  · rw [scale, mul_comm]
    exact (div_le_iff₀ hB).mp u
  · rw [scale, mul_assoc, mul_comm B]
    exact (lt_div_iff₀ hB).mp l

def Rounded (v : Fin d → ℚ) (w : Fin d → ℕ) (B q : ℚ) : Prop :=
  ∀ e, v e ≤ scale B q (w e) ∧ scale B q (w e) * q < v e

theorem one_label {v : Fin d → ℚ} {w : Fin d → ℕ} (hB : 0 < B) (hq : 0 < q)
    (hw : Rounded v w B q) (s t : Finset (Fin d)) (i M : ℕ) (hM : 0 < M)
    (cnt : (#(t.filter fun e => w e = i) - 1) * M ≤ #(s.filter fun e => w e = i)) :
    (t.filter fun e => w e = i).sum v ≤
      (s.filter fun e => w e = i).sum v / ((M : ℚ) * q) + scale B q i := by
  let S := s.filter fun e => w e = i
  let T := t.filter fun e => w e = i
  have l : T.sum v ≤ (#T : ℚ) * scale B q i := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul T _ _
      (fun e he => (hw e).1.trans_eq (congrArg (scale B q) (mem_filter.mp he).2))
  have h : (#S : ℚ) * (scale B q i * q) ≤ S.sum v := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => by rw [← (mem_filter.mp he).2]; exact (hw e).2.le
  have a : (#T : ℚ) ≤ ((#T - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast (show #T ≤ #T - 1 + 1 by omega)
  have b : ((#T - 1 : ℕ) : ℚ) * (M : ℚ) ≤ (#S : ℚ) := by exact_mod_cast cnt
  have hn : 0 ≤ scale B q i := by unfold scale; positivity
  apply (l.trans (mul_le_mul_of_nonneg_right a hn)).trans
  rw [add_mul, one_mul]
  apply add_le_add_left
  apply (le_div_iff₀ (by positivity : (0 : ℚ) < M * q)).mpr
  rw [mul_mul_mul_comm]
  exact (mul_le_mul_of_nonneg_right b (mul_nonneg hn hq.le)).trans h

theorem geometric_load {v : Fin d → ℚ} {w : Fin d → ℕ} (hB : 0 < B) (hq : 0 < q)
    (hq' : q < 1) (hw : Rounded v w B q) (s t : Finset (Fin d)) (M : ℕ) (hM : 0 < M)
    (cnt : ∀ i, (#(t.filter fun e => w e = i) - 1) * M ≤ #(s.filter fun e => w e = i)) :
    t.sum v ≤ s.sum v / ((M : ℚ) * q) + B / (1 - q) := by
  let W := univ.image w
  have hW (e : Fin d) : w e ∈ W := mem_image_of_mem w (mem_univ e)
  have h := sum_le_sum (s := W) (fun i _ => one_label hB hq hw s t i M hM (cnt i))
  rw [sum_add_distrib, ← sum_div, sum_fiberwise_of_maps_to (fun e _ => hW e) v,
    sum_fiberwise_of_maps_to (fun e _ => hW e) v] at h
  exact h.trans (add_le_add_right (scale_sum hB hq hq' W) _)

theorem quota_load {x : Fin d → Fin N} {v : Fin d → ℚ} {w : Fin d → ℕ} {r : Fin d → Choices m}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hα : 0 < α) (exp : PrefixExpansion n m α)
    (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) (hw : Rounded v w B q)
    (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1) (h : LinkQuota n x w r)
    (l : Fin k) (a : ℕ) (p : List ℕ) : (link n x r l a p).sum v ≤ 1 / (α * q) + B / (1 - q) := by
  let U := prefixProduct n (l.val + 1)
  let M := prefixProduct m (l.val + 1)
  have hM : 0 < M := prefixProduct_pos hm _
  apply (geometric_load hB hq hq' hw (portBlock x U a) _ M hM
    (fun i => (h.shift hm l a p i 1 (by decide)).trans (Nat.sub_le _ _))).trans
  apply add_le_add_left
  have mass : (portBlock x U a).sum v ≤ (U : ℚ) := block_mass x v valid U a (prefixProduct_pos hn _)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc, mul_comm _ α]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left mass hα.le).trans (exp l)) hq.le

/-- Cumulative expansion is the parameter used by the proof, not a fixed radix. -/
theorem profile_geometric {inner : ℕ} (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l)
    (hα : 0 < α) (exp : PrefixExpansion n m α) (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) :
    ProfileNonblocking n m inner B (1 / (α * q) + B / (1 - q)) := by
  intro d x y v hv valid
  choose w hw using fun e => scale_bucket hB hq hq' (hv e).1 (hv e).2
  obtain ⟨r, hx, hy⟩ := route_cells n hm x y w w
  exact ⟨r, fun l a p => ⟨quota_load hn hm hα exp hB hq hq' hw valid.1 hx l a p,
    quota_load hn hm hα exp hB hq hq' hw valid.2 hy l a p⟩⟩

end MultirateClos
