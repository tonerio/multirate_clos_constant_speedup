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

public import MultirateClos.Strict
public import MultirateClos.Harmonic

/-! Combine two routings using disjoint palettes at the *outermost* split only. Deeper
choices can reuse the same numbers because the path already separates the two classes. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k d N : ℕ} {n m A B : Fin k → ℕ} {x y : Fin d → Fin N}
  {v : Fin d → ℚ} {s H : Finset (Fin d)}

theorem path_color {c f : Choices m} {t : ℕ} (eq : path c t = path f t)
    (i : Fin k) (hi : i.val < t) : c i = f i := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t < k
    · rw [path_succ c ⟨t, h⟩, path_succ f ⟨t, h⟩, ← List.concat_eq_append,
        ← List.concat_eq_append, List.concat_inj] at eq
      by_cases lt : i.val < t
      · exact ih eq.1 lt
      · have ei : i = ⟨t, h⟩ := Fin.ext (show i.val = t by omega)
        subst i
        exact Fin.ext eq.2
    · simp only [path_step, h, ↓reduceDIte] at eq
      exact ih eq (i.isLt.trans_le (by omega))

/-- No disjointness is required after the first split. -/
def Palettes (A B m : Fin k → ℕ) : Prop :=
  ∀ l, A l ≤ m l ∧ (if l.val = 0 then A l else 0) + B l ≤ m l

def mergeChoices (h : Palettes A B m) (H : Finset (Fin d)) (r : Fin d → Choices A)
    (z : Fin d → Choices B) (e : Fin d) (l : Fin k) : Fin (m l) :=
  if e ∈ H then Fin.castLE (h l).1 (r e l)
  else ⟨(if l.val = 0 then A l else 0) + (z e l).val,
    (Nat.add_lt_add_left (z e l).isLt _).trans_le (h l).2⟩

theorem merge_fits (h : Palettes A B m) (hv : ∀ e, 0 < v e) {r : Fin d → Choices A}
    {z : Fin d → Choices B} (left : Fits n x v r (s ∩ H)) (right : Fits n x v z (s \ H)) :
    Fits n x v (mergeChoices h H r z) s := by
  intro l a p
  let c := mergeChoices h H r z
  let T := bundle n x c s (l.val + 1) a p
  change T.sum v ≤ 1
  by_cases ne : T.Nonempty
  · obtain ⟨e, he⟩ := ne
    have eq (g) (hg : g ∈ T) (i : Fin k) (hi : i.val < l.val + 1) : c g i = c e i :=
      path_color ((mem_filter.mp hg).2.2.trans (mem_filter.mp he).2.2.symm) i hi
    let o : Fin k := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt⟩
    have first (f) : (c f o).val < A o ↔ f ∈ H := by
      by_cases hf : f ∈ H
      · simp [c, mergeChoices, hf]
      · simp [c, mergeChoices, hf, o]
    have side (g) (hg : g ∈ T) : g ∈ H ↔ e ∈ H := by
      rw [← first, ← first, eq g hg o (Nat.zero_lt_succ _)]
    by_cases big : e ∈ H
    · apply le_trans _ (left l a (path (r e) (l.val + 1)))
      apply sum_le_sum_of_subset_of_nonneg _ (fun g _ _ => (hv g).le)
      intro g hg
      obtain ⟨gs, ga, _⟩ := mem_filter.mp hg
      have gh := (side g hg).mpr big
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨gs, gh⟩, ga, path_same _ ?_⟩
      intro i hi
      simpa [c, mergeChoices, gh, big] using eq g hg i hi
    · apply le_trans _ (right l a (path (z e) (l.val + 1)))
      apply sum_le_sum_of_subset_of_nonneg _ (fun g _ _ => (hv g).le)
      intro g hg
      obtain ⟨gs, ga, _⟩ := mem_filter.mp hg
      have gh := mt (side g hg).mp big
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨gs, gh⟩, ga, path_same _ ?_⟩
      intro i hi
      simpa [c, mergeChoices, gh, big, Fin.ext_iff] using eq g hg i hi
  · simp [not_nonempty_iff_eq_empty.mp ne]

def marker (s : Finset (Fin d)) (e : Fin d) : ℕ := if e ∈ s then 0 else 1

theorem degree_fits {D J : ℕ} {θ b : ℚ} {r : Fin d → Choices m}
    (hn : ∀ l, 1 ≤ n l) (space : ∀ l : Fin k,
      prefixProduct n (l.val + 1) * D ≤ prefixProduct m (l.val + 1) * J)
    (hv : ∀ e, 0 < v e) (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1)
    (ht : 0 ≤ θ) (hd : 1 ≤ ((D : ℚ) + 1) * θ) (hb : 0 ≤ b) (hj : (J : ℚ) * b ≤ 1)
    (rates : ∀ e ∈ s, θ < v e ∧ v e ≤ b) (h : LinkQuota n x (marker s) r) : Fits n x v r s := by
  intro l a p
  let U := prefixProduct n (l.val + 1)
  have bound : #(cell x (marker s) U a 0) ≤ U * D := by
    apply count_quotient (fun e => (x e).val) (a := a) (prefixProduct_pos hn _)
    · exact fun e he => (mem_filter.mp (mem_filter.mp he).1).2
    · intro q
      apply le_trans _ (port_rank hv valid (marker s) 0 ht hd q)
      apply card_le_card
      intro e he
      simp only [above, cell, portBlock, mem_filter, mem_univ, true_and, Nat.div_one] at he ⊢
      have es : e ∈ s := by simpa [marker] using he.1.2
      exact ⟨⟨he.2, he.1.2⟩, (rates e es).1⟩
  have cnt := h l a p 0 J (bound.trans (space l))
  have eq : (link n x r l a p).filter (fun e => marker s e = 0) = bundle n x r s (l.val + 1) a p := by
    ext e
    simp [link, bundle, marker, and_comm]
  rw [eq] at cnt
  have load := sum_le_card_nsmul (bundle n x r s (l.val + 1) a p) v b
    (fun e he => (rates e (mem_filter.mp he).1).2)
  rw [nsmul_eq_mul] at load
  exact load.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt) hb).trans hj)

/-- Install a whole rate tier on a palette using only its integer degree and peak rate. -/
theorem degree_routes {D J : ℕ} {θ b : ℚ} (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l)
    (space : ∀ l : Fin k, prefixProduct n (l.val + 1) * D ≤ prefixProduct m (l.val + 1) * J)
    (hv : ∀ e, 0 < v e) (valid : PortAdmissible x y v)
    (ht : 0 ≤ θ) (hd : 1 ≤ ((D : ℚ) + 1) * θ) (hb : 0 ≤ b) (hj : (J : ℚ) * b ≤ 1)
    (rates : ∀ e ∈ s, θ < v e ∧ v e ≤ b) :
    ∃ r : Fin d → Choices m, Fits n x v r s ∧ Fits n y v r s := by
  obtain ⟨r, hx, hy⟩ := route_cells n hm x y (marker s) (marker s)
  exact ⟨r, degree_fits hn space hv valid.1 ht hd hb hj rates hx,
    degree_fits hn space hv valid.2 ht hd hb hj rates hy⟩

end MultirateClos
