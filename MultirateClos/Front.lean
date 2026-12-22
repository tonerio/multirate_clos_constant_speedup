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

public import MultirateClos.Unit

/-! Unit capacity using expansion at the outside only. A degree-three class and a
geometric tail each get their own first choices. Later choices are shared, so one
can also accommodate contractions provided the cumulative ratio stays large enough. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k d inner : ℕ} {n m A B : Fin k → ℕ} {v : Fin d → ℚ}

theorem restrict_sum (s : Finset (Fin d)) (P : Fin d → Prop) [DecidablePred P] (v : Fin d → ℚ) :
    (univ.filter fun j : Fin #s => P (s.equivFin.symm j).val).sum
      (fun j => v (s.equivFin.symm j).val) = (s.filter P).sum v := by
  rw [sum_filter, sum_filter, sum_subtype s (p := fun e => e ∈ s) (fun _ => Iff.rfl)]
  exact Fintype.sum_equiv s.equivFin.symm _ _ (fun _ => rfl)

/-- Apply a profile guarantee to a subfamily without inserting zero-rate demands. -/
theorem ProfileNonblocking.restrict {T : ℚ} (h : ProfileNonblocking n m inner T 1)
    (hm : ∀ l, 1 ≤ m l) {x y : Fin d → Fin (inner * ∏ l, n l)}
    (hv : ∀ e, 0 < v e) (valid : PortAdmissible x y v) (s : Finset (Fin d))
    (hs : ∀ e ∈ s, v e ≤ T) : ∃ r : Fin d → Choices m, Fits n x v r s ∧ Fits n y v r s := by
  let f (j : Fin #s) := (s.equivFin.symm j).val
  have port (z : Fin d → Fin (inner * ∏ l, n l))
      (load : ∀ a, (univ.filter fun e => z e = a).sum v ≤ 1) (a) :
      (univ.filter fun j => z (f j) = a).sum (fun j => v (f j)) ≤ 1 := by
    rw [restrict_sum s (fun e => z e = a) v]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ s))
      (fun e _ _ => (hv e).le)).trans (load a)
  obtain ⟨c, ok⟩ := h #s (fun j => x (f j)) (fun j => y (f j)) (fun j => v (f j))
    (fun j => ⟨hv _, hs _ (s.equivFin.symm j).property⟩) ⟨port x valid.1, port y valid.2⟩
  let r (e : Fin d) : Choices m := if he : e ∈ s then c (s.equivFin ⟨e, he⟩) else fun l => ⟨0, hm l⟩
  have eq (j : Fin #s) : r (f j) = c j := by
    simp [r, f, (s.equivFin.symm j).property]
  have side (z : Fin d → Fin (inner * ∏ l, n l)) (l : Fin k) (a : ℕ) (p : List ℕ) :
      (bundle n z r s (l.val + 1) a p).sum v =
        (link n (fun j => z (f j)) c l a p).sum (fun j => v (f j)) := by
    rw [bundle, ← restrict_sum]
    unfold link
    simp only [← show ∀ j, f j = (s.equivFin.symm j).val from fun _ => rfl, eq]
  exact ⟨r, fun l a p => (side x l a p).trans_le (ok l a p).1,
    fun l a p => (side y l a p).trans_le (ok l a p).2⟩

theorem unit_palettes (hn : ∀ l, 1 ≤ n l) (ha : ∀ l, 1 ≤ A l) (hb : ∀ l, 1 ≤ B l)
    (pal : Palettes A B m) (big : ∀ l : Fin k,
      prefixProduct n (l.val + 1) * 3 ≤ prefixProduct A (l.val + 1)) (tail : PrefixExpansion n B 4) :
    ProfileNonblocking n m inner 1 1 := by
  intro d x y v hv valid
  let H := univ.filter fun e => 1 / 4 < v e
  have peak (e) (he : e ∈ univ ∩ H) : 1 / 4 < v e ∧ v e ≤ 1 :=
    ⟨(mem_filter.mp (mem_inter.mp he).2).2, (hv e).2⟩
  have low (e) (he : e ∈ univ \ H) : v e ≤ 1 / 4 :=
    le_of_not_gt (fun g => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ e, g⟩))
  have pos (e) := (hv e).1
  obtain ⟨r, hx, hy⟩ := degree_routes (D := 3) (J := 1) hn ha (fun l => by simpa using big l)
    pos valid (by norm_num) (by norm_num) (by norm_num) (by norm_num) peak
  obtain ⟨z, mx, my⟩ := (unit_four hn hb tail le_rfl).restrict hb pos valid _ low
  have fx := merge_fits pal pos hx mx
  have fy := merge_fits pal pos hy my
  exact ⟨mergeChoices pal H r z, fun l a p => ⟨fx l a p, fy l a p⟩⟩

/-- A local constraint at the outermost choice extends to all prefixes by multiplication. -/
theorem first_factor {u z : ℕ} (head : ∀ i : Fin k, i.val = 0 → u * n i ≤ z * m i)
    (rest : ∀ i, i.val ≠ 0 → n i ≤ m i) (l : Fin k) :
    u * prefixProduct n (l.val + 1) ≤ z * prefixProduct m (l.val + 1) := by
  let o : Fin k := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt⟩
  let I := univ.filter fun i : Fin k => i.val < l.val + 1
  have mem : o ∈ I := mem_filter.mpr ⟨mem_univ _, Nat.zero_lt_succ _⟩
  have le : (∏ i ∈ I.erase o, n i) ≤ ∏ i ∈ I.erase o, m i := by
    apply prod_le_prod
    intro i hi
    exact rest i (fun he => (mem_erase.mp hi).1 (Fin.ext he))
  unfold prefixProduct
  rw [← mul_prod_erase I n mem, ← mul_prod_erase I m mem, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (head o rfl) le

/-- Sevenfold space at just the outermost split, with no expansion required afterwards. -/
theorem front_seven (hn : ∀ l, 1 ≤ n l) (head : ∀ l : Fin k, l.val = 0 → 7 * n l ≤ m l)
    (rest : ∀ l, l.val ≠ 0 → n l ≤ m l) : ProfileNonblocking n m inner 1 1 := by
  let W (c : ℕ) (l : Fin k) := if l.val = 0 then c * n l else n l
  have wide (c : ℕ) (l : Fin k) : c * prefixProduct n (l.val + 1) ≤ prefixProduct (W c) (l.val + 1) := by
    simpa using first_factor (n := n) (m := W c) (u := c) (z := 1) (fun i h => by simp [W, h])
      (fun i h => by simp [W, h]) l
  apply unit_palettes (A := W 3) (B := W 4) hn
  · intro l; have := hn l; unfold W; split <;> omega
  · intro l; have := hn l; unfold W; split <;> omega
  · intro l
    by_cases h : l.val = 0
    · simp only [W, h, ↓reduceIte]; have := head l h; omega
    · simp [W, h, rest l h]
  · intro l; rw [mul_comm]; exact wide 3 l
  · intro l; exact_mod_cast wide 4 l

/-- Cumulative expansion eight is sufficient even with arbitrary local contractions. -/
theorem cumulative_eight (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (exp : PrefixExpansion n m 8) :
    ProfileNonblocking n m inner 1 1 := by
  let A (l : Fin k) := if l.val = 0 then m l / 2 else m l
  let B (l : Fin k) := if l.val = 0 then m l - m l / 2 else m l
  have cut (l : Fin k) : 8 * prefixProduct n (l.val + 1) ≤ prefixProduct m (l.val + 1) := by
    exact_mod_cast exp l
  have full (l : Fin k) (h : l.val = 0) : 8 ≤ m l := by
    have t := cut l
    rw [prefixProduct_succ, prefixProduct_succ, h, prefixProduct_zero, prefixProduct_zero,
      one_mul, one_mul] at t
    have := hn l
    omega
  apply unit_palettes (A := A) (B := B) hn
  · intro l; unfold A; split <;> rename_i h
    · have := full l h; omega
    · exact hm l
  · intro l; have := hm l; unfold B; split <;> omega
  · intro l; unfold A B; split_ifs <;> omega
  · intro l
    have share := first_factor (n := m) (m := A) (u := 3) (z := 8)
      (fun i h => by simp only [A, h, ↓reduceIte]; have := full i h; omega)
      (fun i h => by simp [A, h]) l
    have := cut l
    omega
  · intro l
    have share := first_factor (n := m) (m := B) (u := 1) (z := 2)
      (fun i h => by simp only [B, h, ↓reduceIte]; omega) (fun i h => by simp [B, h]) l
    have := cut l
    exact_mod_cast (show 4 * prefixProduct n (l.val + 1) ≤ prefixProduct B (l.val + 1) by omega)

end MultirateClos
