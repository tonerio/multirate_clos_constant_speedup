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

public import MultirateClos.Speedup

/-! The four-port exception. Partition the traffic by the pair of outer switches.
All cells of load greater than `S ≥ 1` lie on one diagonal, since every row and column
has load at most two. Select a portion of each cell of that diagonal for color zero.
The argument works both at `S=4/3` for general rates and `S=1` for half-integral rates. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {E : Type} [DecidableEq E] {v : E → ℚ} {S : ℚ}

/-- Either empty the cell or take enough that the remainder of its entire row (and
column) has load at most `S`. -/
theorem take_portion (hs : 1 ≤ S) (peak : ∀ e, v e ≤ 1)
    (small : ∀ t : Finset E, t.sum v < 2 - S → 2 * t.sum v ≤ S) (s : Finset E) :
    ∃ u ⊆ s, u.sum v ≤ S ∧ (u = s ∨ 2 - S ≤ u.sum v) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Subset.refl _, by simp; linarith, Or.inl rfl⟩
  | @insert e s he ih =>
    obtain ⟨u, sub, cap, cover⟩ := ih
    by_cases done : 2 - S ≤ u.sum v
    · exact ⟨u, sub.trans (subset_insert _ _), cap, Or.inr done⟩
    have eq := cover.resolve_right done
    subst u
    by_cases big : 2 - S ≤ v e
    · exact ⟨{e}, singleton_subset_iff.mpr (mem_insert_self _ _), by simpa using (peak e).trans hs,
        Or.inr (by simpa using big)⟩
    have new := small {e} (by simpa using lt_of_not_ge big)
    rw [sum_singleton] at new
    refine ⟨_, Subset.refl _, ?_, Or.inl rfl⟩
    rw [sum_insert he]
    linarith [small s (lt_of_not_ge done)]

def SplitLoad (v : E → ℚ) (S : ℚ) (red line : Finset E) : Prop :=
  (line ∩ red).sum v ≤ S ∧ (line \ red).sum v ≤ S

theorem portion_line {r t u z : Finset E} (line : r.sum v ≤ 2) (inside : u ⊆ t) (sub : t ⊆ r)
    (out : Disjoint r z) (cap : u.sum v ≤ S) (cover : u = t ∨ 2 - S ≤ u.sum v)
    (other : (r \ t).sum v ≤ S) : SplitLoad v S (u ∪ z) r := by
  have eq : r ∩ (u ∪ z) = u := by
    rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp out, union_empty]
    exact inter_eq_right.mpr (inside.trans sub)
  have sum := sum_inter_add_sum_sdiff r (u ∪ z) v
  rw [eq] at sum
  refine ⟨by rwa [eq], ?_⟩
  rcases cover with rfl | h
  · linarith [sum_sdiff (f := v) sub]
  · linarith

theorem square_split [Fintype E] (hs : 1 ≤ S) (peak : ∀ e, v e ≤ 1)
    (small : ∀ t : Finset E, t.sum v < 2 - S → 2 * t.sum v ≤ S)
    (A B C D : Finset E) (ab : B = univ \ A) (cd : D = univ \ C)
    (a : A.sum v ≤ 2) (b : B.sum v ≤ 2) (c : C.sum v ≤ 2) (d : D.sum v ≤ 2) :
    ∃ red, SplitLoad v S red A ∧ SplitLoad v S red B ∧ SplitLoad v S red C ∧ SplitLoad v S red D := by
  have useDiag (U V : Finset E) (uv : V = univ \ U) (u : U.sum v ≤ 2) (w : V.sum v ≤ 2)
      (av : (A ∩ V).sum v ≤ S) (bu : (B ∩ U).sum v ≤ S) :
      ∃ red, SplitLoad v S red A ∧ SplitLoad v S red B ∧ SplitLoad v S red U ∧ SplitLoad v S red V := by
    obtain ⟨z, sz, cz, hz⟩ := take_portion hs peak small (A ∩ U)
    obtain ⟨y, sy, cy, hy⟩ := take_portion hs peak small (B ∩ V)
    have outA : Disjoint A y := disjoint_left.mpr fun _ ha hy => by
      have hb := (mem_inter.mp (sy hy)).1
      rw [ab] at hb
      exact (mem_sdiff.mp hb).2 ha
    have outU : Disjoint U y := disjoint_left.mpr fun _ hu hy => by
      have hv := (mem_inter.mp (sy hy)).2
      rw [uv] at hv
      exact (mem_sdiff.mp hv).2 hu
    have outB : Disjoint B z := disjoint_left.mpr fun _ hb hz => by
      rw [ab] at hb
      exact (mem_sdiff.mp hb).2 (mem_inter.mp (sz hz)).1
    have outV : Disjoint V z := disjoint_left.mpr fun _ hv hz => by
      rw [uv] at hv
      exact (mem_sdiff.mp hv).2 (mem_inter.mp (sz hz)).2
    refine ⟨z ∪ y, portion_line a sz inter_subset_left outA cz hz ?_, ?_,
      portion_line u sz inter_subset_right outU cz hz ?_, ?_⟩
    · rwa [show A \ (A ∩ U) = A ∩ V by ext; simp [uv]]
    · rw [union_comm]
      apply portion_line b sy inter_subset_left outB cy hy
      rwa [show B \ (B ∩ V) = B ∩ U by ext; simp [uv]]
    · rwa [show U \ (A ∩ U) = B ∩ U by ext; simp [ab]; tauto]
    · rw [union_comm]
      apply portion_line w sy inter_subset_right outV cy hy
      rwa [show V \ (B ∩ V) = A ∩ V by ext; simp [ab]; tauto]
  by_cases direct : (A ∩ D).sum v ≤ S ∧ (B ∩ C).sum v ≤ S
  · exact useDiag C D cd c d direct.1 direct.2
  have ac := sum_inter_add_sum_sdiff A C v
  have ca := sum_inter_add_sum_sdiff C A v
  have bd := sum_inter_add_sum_sdiff B D v
  have db := sum_inter_add_sum_sdiff D B v
  rw [show A \ C = A ∩ D by ext; simp [cd]] at ac
  rw [inter_comm, show C \ A = B ∩ C by ext; simp [ab, and_comm]] at ca
  rw [show B \ D = B ∩ C by ext; simp [cd]] at bd
  rw [inter_comm, show D \ B = A ∩ D by ext; simp [ab, and_comm]] at db
  have other : (A ∩ C).sum v ≤ S ∧ (B ∩ D).sum v ≤ S := by
    push Not at direct
    by_cases h : (A ∩ D).sum v ≤ S
    · have := direct h
      constructor <;> linarith
    · constructor <;> linarith
  obtain ⟨red, ha, hb, hd, hc⟩ := useDiag D C (by ext; simp [cd]) d c other.1 other.2
  exact ⟨red, ha, hb, hc, hd⟩

end MultirateClos
