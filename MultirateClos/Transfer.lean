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

public import MultirateClos.FourPorts

/-! Transfer to arbitrary Archimedean ordered fields, in particular real rates. For a
finite demand family one rational approximation from below preserves *all* decisions
of the form `sum ≤ S` on subsets. There is no need to pass to a limit of routings. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {E : Type} {θ S B : ℚ} {k d N inner : ℕ} {n m : Fin k → ℕ}

theorem cast_total (s : Finset E) (w : E → ℚ) :
    (↑(s.sum w) : K) = s.sum (fun e => (w e : K)) := map_sum (Rat.castHom K) w s

section Approximation
variable [Archimedean K] [DecidableEq E] {v : E → K}

/-- Approximate one strict inequality while respecting the strict rate floor. -/
theorem preserve_sum (hv : ∀ e, (θ : K) < v e) (s : Finset E) {a : K} (ha : a < s.sum v) :
    ∃ w : E → ℚ, (∀ e, θ < w e ∧ (w e : K) < v e) ∧ a < (↑(s.sum w) : K) := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    choose w hw hi using fun e => exists_rat_btwn (hv e)
    exact ⟨w, fun e => ⟨Rat.cast_lt.mp (hw e), hi e⟩, by simpa using ha⟩
  | @insert e s he ih =>
    rw [sum_insert he] at ha
    obtain ⟨q, low, high⟩ := exists_rat_btwn (max_lt (hv e)
      (show a - s.sum v < v e by linarith))
    obtain ⟨gt, over⟩ := max_lt_iff.mp low
    obtain ⟨w, hw, sum⟩ := ih (a := a - (q : K)) (by linarith)
    let z := Function.update w e q
    have agree (f) (hf : f ∈ s) : z f = w f :=
      Function.update_of_ne (show f ≠ e by rintro rfl; contradiction) _ _
    refine ⟨z, ?_, ?_⟩
    · intro f
      by_cases h : f = e
      · subst f
        simpa [z] using And.intro (Rat.cast_lt.mp gt) high
      · rw [show z f = w f from Function.update_of_ne h _ _]
        exact hw f
    · rw [sum_insert he, sum_congr rfl agree, Function.update_self, Rat.cast_add]
      linarith

/-- Take successive pointwise maxima, so previous strict inequalities are never lost. -/
theorem preserve_subsets (hv : ∀ e, (θ : K) < v e) (S : ℚ) (F : Finset (Finset E)) :
    ∃ w : E → ℚ, (∀ e, θ < w e ∧ (w e : K) < v e) ∧
      ∀ s ∈ F, s.sum w ≤ S → s.sum v ≤ (S : K) := by
  induction F using Finset.induction_on with
  | empty =>
    choose w hw hi using fun e => exists_rat_btwn (hv e)
    exact ⟨w, fun e => ⟨Rat.cast_lt.mp (hw e), hi e⟩, by simp⟩
  | @insert t F _ ih =>
    obtain ⟨w, hw, prev⟩ := ih
    by_cases small : t.sum v ≤ (S : K)
    · refine ⟨w, hw, ?_⟩
      intro s hs h
      rcases mem_insert.mp hs with rfl | hs
      · exact small
      · exact prev s hs h
    obtain ⟨u, hu, over⟩ := preserve_sum hv t (lt_of_not_ge small)
    let z (e) := max (w e) (u e)
    refine ⟨z, fun e => ⟨(hw e).1.trans_le (le_max_left _ _), ?_⟩, ?_⟩
    · rw [show z e = _ from rfl, Rat.cast_max]
      exact max_lt (hw e).2 (hu e).2
    · intro s hs h
      rcases mem_insert.mp hs with rfl | hs
      · exact (not_le_of_gt (Rat.cast_lt.mp over)
          ((sum_le_sum (fun _ _ => le_max_right _ _)).trans h)).elim
      · exact prev s hs ((sum_le_sum (fun _ _ => le_max_left _ _)).trans h)

end Approximation

def FieldAdmissible (x y : Fin d → Fin N) (v : Fin d → K) : Prop :=
  (∀ i, (univ.filter fun e => x e = i).sum v ≤ 1) ∧
  (∀ i, (univ.filter fun e => y e = i).sum v ≤ 1)

/-- Profile predicate with arbitrary field-valued demands. -/
def FieldProfile (K : Type) [Field K] [LinearOrder K] {k : ℕ} (n m : Fin k → ℕ)
    (inner : ℕ) (B S : K) : Prop :=
  ∀ (d : ℕ) (x y : Fin d → Fin (inner * ∏ i, n i)) (v : Fin d → K),
    (∀ e, 0 < v e ∧ v e ≤ B) → FieldAdmissible x y v →
    ∃ r : Fin d → Choices m, ∀ (l : Fin k) (a : ℕ) (p : List ℕ),
      (link n x r l a p).sum v ≤ S ∧ (link n y r l a p).sum v ≤ S

/-- The original fixed symmetric network, now with field-valued rates and cutoff. -/
def FieldFixed (K : Type) [Field K] [LinearOrder K] (k n : ℕ) (θ S : K) : Prop :=
  ∀ (d : ℕ) (x y : Fin d → Fin (n ^ (k + 1))) (v : Fin d → K),
    (∀ e, θ < v e ∧ v e ≤ 1) → FieldAdmissible x y v →
    ∃ r : Fin d → Fin k → Fin n, ∀ (l : Fin k) (j : Fin n) (sw : List (Fin n) × ℕ),
      (univ.filter fun e => stageCrossbar (x e).val (r e) l = sw ∧ r e l = j).sum v ≤ S ∧
      (univ.filter fun e => stageCrossbar (y e).val (r e) l = sw ∧ r e l = j).sum v ≤ S

variable {x y : Fin d → Fin N}

theorem cast_admissible {w : Fin d → ℚ} (h : PortAdmissible x y w) :
    FieldAdmissible x y (fun e => (w e : K)) := by
  have cast (s : Finset (Fin d)) (hs : s.sum w ≤ 1) : s.sum (fun e => (w e : K)) ≤ 1 := by
    rw [← cast_total]
    exact_mod_cast hs
  exact ⟨fun i => cast _ (h.1 i), fun i => cast _ (h.2 i)⟩

theorem rational_shadow [Archimedean K] {v : Fin d → K} (hv : ∀ e, (θ : K) < v e)
    (valid : FieldAdmissible x y v) (S : ℚ) :
    ∃ w : Fin d → ℚ, (∀ e, θ < w e ∧ (w e : K) < v e) ∧ PortAdmissible x y w ∧
      ∀ s : Finset (Fin d), s.sum w ≤ S → s.sum v ≤ (S : K) := by
  obtain ⟨w, hw, sums⟩ := preserve_subsets hv S univ
  have port (s : Finset (Fin d)) (h : s.sum v ≤ 1) : s.sum w ≤ 1 := by
    have le : (↑(s.sum w) : K) ≤ 1 := by
      rw [cast_total]
      exact (sum_le_sum (fun e _ => (hw e).2.le)).trans h
    exact_mod_cast le
  exact ⟨w, hw, ⟨fun i => port _ (valid.1 i), fun i => port _ (valid.2 i)⟩,
    fun s => sums s (mem_univ _)⟩

theorem transfer_profile (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] :
    ProfileNonblocking n m inner B S ↔ FieldProfile K n m inner B S := by
  constructor
  · intro h d x y v hv valid
    obtain ⟨w, hw, ports, sums⟩ := rational_shadow (θ := 0)
      (fun e => by simpa using (hv e).1) valid S
    obtain ⟨r, ok⟩ := h d x y w (fun e => ⟨(hw e).1,
      Rat.cast_le.mp ((hw e).2.le.trans (hv e).2)⟩) ports
    exact ⟨r, fun l a p => ⟨sums _ (ok l a p).1, sums _ (ok l a p).2⟩⟩
  · intro h d x y w hw valid
    obtain ⟨r, ok⟩ := h d x y (fun e => (w e : K))
      (fun e => ⟨Rat.cast_pos.mpr (hw e).1, Rat.cast_le.mpr (hw e).2⟩) (cast_admissible valid)
    refine ⟨r, fun l a p => ?_⟩
    simpa only [← cast_total, Rat.cast_le] using ok l a p

theorem transfer_fixed (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    {k n : ℕ} : FixedAbove k n θ S ↔ FieldFixed K k n θ S := by
  constructor
  · intro h d x y v hv valid
    obtain ⟨w, hw, ports, sums⟩ := rational_shadow (fun e => (hv e).1) valid S
    obtain ⟨r, ok⟩ := h d x y w (fun e => ⟨(hw e).1,
      by exact_mod_cast ((hw e).2.le.trans (hv e).2)⟩) ports
    exact ⟨r, fun l j sw => ⟨sums _ (ok l j sw).1, sums _ (ok l j sw).2⟩⟩
  · intro h d x y w hw valid
    obtain ⟨r, ok⟩ := h d x y (fun e => (w e : K))
      (fun e => ⟨Rat.cast_lt.mpr (hw e).1, by exact_mod_cast (hw e).2⟩) (cast_admissible valid)
    refine ⟨r, fun l j sw => ?_⟩
    simpa only [← cast_total, Rat.cast_le] using ok l j sw

end MultirateClos
