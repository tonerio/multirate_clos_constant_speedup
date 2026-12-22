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

public import MultirateClos.Ranks
public import MultirateClos.Local

/-! A local weighted estimate complementary to the cumulative space theorem. Integrate
per-parent integer rank bounds over the finitely many rate thresholds to get a
one-step inequality with the sharp rounding term `(m-1) B`. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {E : Type} {v : E → ℚ} {B : ℚ} {M : ℕ}

theorem ceiling_real {s t : ℕ} (hm : 0 < M) (h : ∀ a, s ≤ M * a → t ≤ a) :
    (M : ℚ) * t ≤ s + ((M : ℚ) - 1) := by
  have step : M * t + 1 ≤ s + M := by
    cases t with
    | zero => simp; omega
    | succ t =>
      have lt : M * t < s := lt_of_not_ge (fun q => Nat.not_succ_le_self _ (h t q))
      rw [Nat.mul_succ]; omega
  have cast : (M : ℚ) * t + 1 ≤ s + (M : ℚ) := by exact_mod_cast step
  linarith

theorem truncated_step (v : E → ℚ) (s : Finset E) {b B : ℚ} (le : b ≤ B)
    (gap : ∀ e ∈ s, v e < B → v e ≤ b) :
    (∑ e ∈ s, min (v e) B) = (∑ e ∈ s, min (v e) b) +
      (#(s.filter fun e => b < v e) : ℚ) * (B - b) := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  by_cases h : b < v e
  · have high : B ≤ v e := le_of_not_gt fun l => (not_le_of_gt h) (gap e he l)
    rw [ite_eq_left h, min_eq_right high, min_eq_right h.le]
    linarith
  · rw [ite_eq_right h, add_zero, min_eq_left (le_of_not_gt h), min_eq_left ((le_of_not_gt h).trans le)]

/-- Finite layer-cake argument. The immediate parent matters, not the maximum count
among possibly unrelated paths. -/
theorem integrate_counts [Fintype E] [DecidableEq E] (s t : Finset E) (hm : 0 < M)
    (hv : ∀ e, 0 < v e) (hB : 0 ≤ B)
    (counts : ∀ b : ℚ, 0 ≤ b → ∀ a : ℕ, #(s.filter fun e => b < v e) ≤ M * a →
      #(t.filter fun e => b < v e) ≤ a) :
    (M : ℚ) * (∑ e ∈ t, min (v e) B) ≤ (∑ e ∈ s, min (v e) B) + ((M : ℚ) - 1) * B := by
  generalize eq : (univ.filter fun e => v e < B) = u
  induction u using Finset.strongInductionOn generalizing B with
  | _ u ih =>
    have below : ∃ b, 0 ≤ b ∧ b ≤ B ∧ (∀ e, v e < B → v e ≤ b) ∧
        (M : ℚ) * (∑ e ∈ t, min (v e) b) ≤ (∑ e ∈ s, min (v e) b) + ((M : ℚ) - 1) * b := by
      by_cases ne : u.Nonempty
      · obtain ⟨e, he, hi⟩ := exists_max_image u v ne
        have lt : v e < B := (mem_filter.mp (eq.symm ▸ he : e ∈ univ.filter fun f => v f < B)).2
        have sub : (univ.filter fun f => v f < v e) ⊂ u := by
          constructor
          · rw [← eq]
            exact fun f hf => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.trans lt⟩
          · exact fun h => (lt_irrefl _) (mem_filter.mp (h he)).2
        refine ⟨v e, (hv e).le, lt.le, ?_, ih _ sub (hv e).le rfl⟩
        intro f hf
        exact hi f (by rw [← eq]; exact mem_filter.mpr ⟨mem_univ _, hf⟩)
      · refine ⟨0, le_rfl, hB, ?_, ?_⟩
        · intro e he
          exact (ne ⟨e, by rw [← eq]; exact mem_filter.mpr ⟨mem_univ _, he⟩⟩).elim
        · simp [fun e => min_eq_right (hv e).le]
    obtain ⟨b, pos, le, gap, prev⟩ := below
    rw [truncated_step v t le (fun e _ => gap e), truncated_step v s le (fun e _ => gap e)]
    have charge := mul_le_mul_of_nonneg_right (ceiling_real hm (counts b pos)) (sub_nonneg.mpr le)
    linarith only [prev, charge]

variable {k N d inner : ℕ} {n m : Fin k → ℕ} {r : Fin d → Choices m}
  {x : Fin d → Fin N} {rate : Fin d → ℚ}

theorem Advances.weighted {H : Fin k → Finset (Finset (Fin d))} (h : Advances H r k)
    (sub : ∀ l, layer n x (fun _ => 0) rate l ⊆ H l) (hm : ∀ l, 1 ≤ m l)
    (hv : ∀ e, 0 < rate e ∧ rate e ≤ B) (hB : 0 < B)
    (l : Fin k) (a : ℕ) (p : List ℕ) (j : Fin (m l)) :
    (m l : ℚ) * (link n x r l a (p ++ [j.val])).sum rate ≤
      (pool n x r univ l a p).sum rate + ((m l : ℚ) - 1) * B := by
  let s := pool n x r univ l a p
  let t := link n x r l a (p ++ [j.val])
  have counts (b : ℚ) (hb : 0 ≤ b) (z : ℕ)
      (hz : #(s.filter fun e => b < rate e) ≤ m l * z) : #(t.filter fun e => b < rate e) ≤ z := by
    let c := above x (fun _ => 0) rate (prefixProduct n (l.val + 1)) a 0 b
    have mem : c ∈ H l := by
      classical
      apply sub
      unfold layer
      exact mem_filter.mpr ⟨mem_univ _, l.val + 1, a, 0, b, Nat.lt_succ_self _, hb, Or.inl rfl, rfl⟩
    have hp : #(c.filter fun e => path (r e) l.val = p) ≤ m l * z := by
      simpa only [s, pool, c, above, cell, portBlock, filter_filter, true_and, and_assoc,
        and_left_comm, and_comm] using hz
    simpa only [t, link, c, above, cell, portBlock, filter_filter, true_and, and_assoc,
      and_left_comm, and_comm] using h l l.isLt c mem p z hp j
  simpa only [fun e => min_eq_left (hv e).2] using
    integrate_counts s t (hm l) (fun e => (hv e).1) hB.le counts

theorem Advances.envelope {H : Fin k → Finset (Finset (Fin d))} (h : Advances H r k)
    (sub : ∀ l, layer n x (fun _ => 0) rate l ⊆ H l) (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l)
    (hv : ∀ e, 0 < rate e ∧ rate e ≤ B) (hB : 0 < B)
    (valid : ∀ j, (univ.filter fun e => x e = j).sum rate ≤ 1)
    (L : ℕ → ℚ) (pos : ∀ t, 0 ≤ L t) (start : 1 ≤ L 0)
    (step : ∀ l : Fin k, (n l : ℚ) * L l.val + (m l - (1 : ℚ)) * B ≤ (m l : ℚ) * L (l.val + 1))
    (t : ℕ) (ht : t ≤ k) : ∀ a p, (bundle n x r univ t a p).sum rate ≤ L t := by
  induction t with
  | zero => exact fun a p => (external_bundle (fun e => (hv e).1) valid n r univ a p).trans start
  | succ t ih =>
    intro a p
    let l : Fin k := ⟨t, ht⟩
    by_cases pathOk : ∃ (q : List ℕ) (j : Fin (m l)), p = q ++ [j.val]
    · obtain ⟨q, j, rfl⟩ := pathOk
      have incoming := pool_mass l (hn l) (fun e => (hv e).1) (pos t) (ih (by omega)) a q
      have amount := (h.weighted sub hm hv hB l a q j).trans
        ((add_le_add_left incoming _).trans (step l))
      exact le_of_mul_le_mul_left amount (Nat.cast_pos.mpr (hm l))
    · have impossible (e : Fin d) : path (r e) (t + 1) ≠ p :=
        fun eq => pathOk ⟨_, _, eq.symm.trans (path_succ (r e) l)⟩
      simpa [bundle, impossible] using pos (t + 1)

/-- Any supersolution of the load recurrence is a simultaneous link envelope. -/
theorem profile_envelope (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hB : 0 < B)
    (L : ℕ → ℚ) (pos : ∀ t, 0 ≤ L t) (start : 1 ≤ L 0)
    (step : ∀ l : Fin k, (n l : ℚ) * L l.val + (m l - (1 : ℚ)) * B ≤ (m l : ℚ) * L (l.val + 1))
    {S : ℚ} (bound : ∀ l : Fin k, L (l.val + 1) ≤ S) : ProfileNonblocking n m inner B S := by
  intro d x y v hv valid
  obtain ⟨r, h⟩ := refine_layers (layer_nested n x (fun _ => 0) v) (layer_nested n y (fun _ => 0) v)
    hm k le_rfl
  have hx := h.envelope (fun _ => subset_union_left) hn hm hv hB valid.1 L pos start step
  have hy := h.envelope (fun _ => subset_union_right) hn hm hv hB valid.2 L pos start step
  exact ⟨r, fun l a p => ⟨(hx _ l.isLt a p).trans (bound l), (hy _ l.isLt a p).trans (bound l)⟩⟩

/-- Unit speed via local expansion. At `B=1/2` this asks for `m ≥ 2n-1`. -/
theorem local_unit (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (hB : 0 < B)
    (space : ∀ l, (n l : ℚ) + (m l - (1 : ℚ)) * B ≤ m l) : ProfileNonblocking n m inner B 1 :=
  profile_envelope hn hm hB (fun _ => 1) (fun _ => zero_le_one) le_rfl
    (fun l => by simpa using space l) (fun _ => le_rfl)

end MultirateClos
