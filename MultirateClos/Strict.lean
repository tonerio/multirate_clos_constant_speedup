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

public import MultirateClos.Local

/-! A strict extension theorem. Once any subset is installed at unit capacity, small
enough remaining requests can be added *without changing* any installed route. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k N d : ℕ} {n m : Fin k → ℕ} {r : Fin d → Choices m}
  {x y : Fin d → Fin N} {v : Fin d → ℚ} {s : Finset (Fin d)} {e : Fin d}

/-- A path has one more request's worth of residual capacity on one side. -/
def Room (n : Fin k → ℕ) (x : Fin d → Fin N) (v : Fin d → ℚ) (r : Fin d → Choices m)
    (s : Finset (Fin d)) (e : Fin d) (c : Choices m) (T : ℕ) : Prop :=
  ∀ l : Fin k, l.val < T →
    (bundle n x r s (l.val + 1) ((x e).val / prefixProduct n (l.val + 1))
      (path c (l.val + 1))).sum v + v e ≤ 1

theorem joint_free {b D n : ℕ} {z : ℚ} (hz : 0 ≤ 1 - z) (hn : 1 ≤ n)
    (size : (n : ℚ) ≤ D * (1 - z)) (wide : 2 * D ≤ b + 1) (X Y : Fin b → ℚ)
    (px : ∀ j, 0 ≤ X j) (py : ∀ j, 0 ≤ Y j) (sx : ∑ j, X j ≤ n) (sy : ∑ j, Y j ≤ n) :
    ∃ j, X j + z ≤ 1 ∧ Y j + z ≤ 1 := by
  let bad (f : Fin b → ℚ) := univ.filter fun j => 1 - z < f j
  have bound (f : Fin b → ℚ) (p : ∀ j, 0 ≤ f j) (s : ∑ j, f j ≤ n) : #(bad f) < D := by
    by_contra! no
    have pos : 0 < D := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at size
      exact (not_le_of_gt (Nat.cast_pos.mpr hn)) size
    have lt : (#(bad f) : ℚ) * (1 - z) < (bad f).sum f := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_lt_sum_of_nonempty (card_pos.mp (pos.trans_le no)) (fun _ h => (mem_filter.mp h).2)
    have le := (sum_le_sum_of_subset_of_nonneg (subset_univ (bad f)) (fun j _ _ => p j)).trans s
    exact (not_lt_of_ge (le.trans (size.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr no) hz)))) lt
  by_contra! h
  have sub : univ ⊆ bad X ∪ bad Y := by
    intro j _
    by_cases l : X j + z ≤ 1
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by linarith [h j l]⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by linarith⟩)
  have size' := (card_le_card sub).trans (card_union_le _ _)
  rw [card_fin] at size'
  have bx := bound X px sx
  have by' := bound Y py sy
  omega

theorem find_room (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l)
    (hv : ∀ g, 0 < v g ∧ v g ≤ 1) (valid : PortAdmissible x y v)
    (fx : Fits n x v r s) (fy : Fits n y v r s)
    (wide : ∀ l, ∃ D : ℕ, (n l : ℚ) ≤ D * (1 - v e) ∧ 2 * D ≤ m l + 1)
    (T : ℕ) (ht : T ≤ k) : ∃ c : Choices m, Room n x v r s e c T ∧ Room n y v r s e c T := by
  induction T with
  | zero => exact ⟨fun l => ⟨0, hm l⟩, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    let l : Fin k := ⟨t, ht⟩
    obtain ⟨c, cx, cy⟩ := ih (by omega)
    let load (z : Fin d → Fin N) (j : Fin (m l)) :=
      (bundle n z r s (t + 1) ((z e).val / prefixProduct n (t + 1)) (path c t ++ [j.val])).sum v
    have pos (z : Fin d → Fin N) (j) : 0 ≤ load z j := sum_nonneg fun g _ => (hv g).1.le
    obtain ⟨D, size, space⟩ := wide l
    obtain ⟨j, jx, jy⟩ := joint_free (sub_nonneg.mpr (hv e).2) (hn l) size space (load x) (load y)
      (pos x) (pos y) (fx.outgoing hn (fun g => (hv g).1) valid.1 l _ _)
      (fy.outgoing hn (fun g => (hv g).1) valid.2 l _ _)
    let c' : Choices m := Function.update c l j
    have early (u) (hu : u ≤ t) : path c' u = path c u := by
      apply path_same
      intro i hi
      exact Function.update_of_ne (show i ≠ l from fun h => by subst i; exact not_lt_of_ge hu hi) _ _
    have step (z : Fin d → Fin N) (cz : Room n z v r s e c t) (jz : load z j + v e ≤ 1) :
        Room n z v r s e c' (t + 1) := by
      intro i hi
      by_cases he : i.val < t
      · rw [early _ he]
        exact cz i he
      · have eq : i = l := Fin.ext (show i.val = t by omega)
        subst i
        rw [path_succ, early _ le_rfl, show c' l = j from Function.update_self _ _ _]
        exact jz
    exact ⟨c', step x cx jx, step y cy jy⟩

theorem Room.install {c : Choices m} (h : Room n x v r s e c k) (he : e ∉ s)
    (old : Fits n x v r s) : Fits n x v (Function.update r e c) (insert e s) := by
  intro l a p
  have eq : bundle n x (Function.update r e c) s (l.val + 1) a p = bundle n x r s (l.val + 1) a p := by
    apply filter_congr
    intro g hg
    rw [Function.update_of_ne (show g ≠ e by rintro rfl; contradiction)]
  unfold bundle at eq ⊢
  rw [filter_insert, eq, Function.update_self]
  split
  · rename_i hit
    obtain ⟨rfl, rfl⟩ := hit
    rw [sum_insert (by simp [he]), add_comm]
    exact h l l.isLt
  · exact old l a p

/-- Install an arbitrary set of remaining requests while keeping the given routes on `s`. -/
theorem fill_routes (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l)
    (hv : ∀ g, 0 < v g ∧ v g ≤ 1) (valid : PortAdmissible x y v)
    (fx : Fits n x v r s) (fy : Fits n y v r s)
    (wide : ∀ e ∉ s, ∀ l, ∃ D : ℕ, (n l : ℚ) ≤ D * (1 - v e) ∧ 2 * D ≤ m l + 1)
    (u : Finset (Fin d)) : ∃ r' : Fin d → Choices m, (∀ e ∈ s, r' e = r e) ∧
      Fits n x v r' (s ∪ u) ∧ Fits n y v r' (s ∪ u) := by
  induction u using Finset.induction_on with
  | empty => exact ⟨r, fun _ _ => rfl, by simpa using fx, by simpa using fy⟩
  | @insert e u _ ih =>
    obtain ⟨r', kept, hx, hy⟩ := ih
    rw [union_insert]
    by_cases he : e ∈ s ∪ u
    · rw [insert_eq_of_mem he]
      exact ⟨r', kept, hx, hy⟩
    · have out : e ∉ s := fun h => he (mem_union_left _ h)
      obtain ⟨c, cx, cy⟩ := find_room hn hm hv valid hx hy (wide e out) k le_rfl
      exact ⟨Function.update r' e c, fun g hg =>
        (Function.update_of_ne (show g ≠ e by rintro rfl; contradiction) _ _).trans (kept g hg),
        cx.install he hx, cy.install he hy⟩

end MultirateClos
