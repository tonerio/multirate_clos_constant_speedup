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

public import MultirateClos.Square
public import MultirateClos.RadixLower
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

/-! The three-stage binary network has exact capacity `4/3`. With a lower rate cutoff
`θ ∈ [1/3,1/2)`, the exact capacity drops to `2(1-θ)`. -/

@[expose] public section
namespace MultirateClos
open Finset

/-- A fixed symmetric network with a strict lower rate cutoff. -/
def FixedAbove (k n : ℕ) (θ S : ℚ) : Prop :=
  ∀ (d : ℕ) (x y : Fin d → Fin (n ^ (k + 1))) (v : Fin d → ℚ),
    (∀ e, θ < v e ∧ v e ≤ 1) → PortAdmissible x y v →
    ∃ r : Fin d → Fin k → Fin n, WithinLinkCapacity x y v r S

variable {d : ℕ} {v : Fin d → ℚ} {θ S : ℚ}

def line4 (x : Fin d → Fin 4) (i : ℕ) := univ.filter fun e => (x e).val / 2 = i

theorem line4_compl (x : Fin d → Fin 4) : line4 x 1 = univ \ line4 x 0 := by
  ext e
  simp only [line4, mem_sdiff, mem_filter, mem_univ, true_and]
  omega

theorem line4_bound (x : Fin d → Fin 4) (red : Finset (Fin d)) (hs : 1 ≤ S)
    (h0 : SplitLoad v S red (line4 x 0)) (h1 : SplitLoad v S red (line4 x 1))
    (l : Fin 1) (j : Fin 2) (sw : List (Fin 2) × ℕ) :
    let r : Fin d → Fin 1 → Fin 2 := fun e _ => if e ∈ red then 0 else 1
    (univ.filter fun e => stageCrossbar (x e).val (r e) l = sw ∧ r e l = j).sum v ≤ S := by
  have all (a : ℕ) : SplitLoad v S red (line4 x a) := by
    by_cases ha : a = 0
    · exact ha ▸ h0
    by_cases hb : a = 1
    · exact hb ▸ h1
    have empty : line4 x a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      have eq := (mem_filter.mp he).2
      omega
    simp [SplitLoad, empty, zero_le_one.trans hs]
  intro r
  fin_cases l
  rcases sw with ⟨p, a⟩
  cases p with
  | cons => simp [stageCrossbar, subnetworkPath, zero_le_one.trans hs]
  | nil =>
    obtain ⟨hr, hb⟩ := all a
    rw [show line4 x a ∩ red = univ.filter (fun e => (x e).val / 2 = a ∧ e ∈ red)
      by ext; simp [line4]] at hr
    rw [show line4 x a \ red = univ.filter (fun e => (x e).val / 2 = a ∧ e ∉ red)
      by ext; simp [line4]] at hb
    fin_cases j
    · simpa [r, stageCrossbar, subnetworkPath] using hr
    · simpa [r, stageCrossbar, subnetworkPath] using hb

theorem square_routing {x y : Fin d → Fin 4} (hs : 1 ≤ S) (peak : ∀ e, v e ≤ 1)
    (small : ∀ t : Finset (Fin d), t.sum v < 2 - S → 2 * t.sum v ≤ S) (valid : PortAdmissible x y v) :
    ∃ r : Fin d → Fin 1 → Fin 2, WithinLinkCapacity x y v r S := by
  have bounds (z : Fin d → Fin 4) (h : ∀ j, (univ.filter fun e => z e = j).sum v ≤ 1) (i : ℕ) :
      (line4 z i).sum v ≤ 2 := by simpa [line4] using block_mass z v h 2 i (by decide)
  obtain ⟨red, x0, x1, y0, y1⟩ := square_split hs peak small _ _ _ _ (line4_compl x) (line4_compl y)
    (bounds x valid.1 0) (bounds x valid.1 1) (bounds y valid.2 0) (bounds y valid.2 1)
  exact ⟨_, fun l j sw => ⟨line4_bound x red hs x0 x1 l j sw, line4_bound y red hs y0 y1 l j sw⟩⟩

theorem four_upper (hs : 4 / 3 ≤ S) : FixedAbove 1 2 θ S := by
  intro d x y v hv valid
  exact square_routing (by linarith) (fun e => (hv e).2) (fun _ _ => by linarith) valid

def halfRound (θ : ℚ) (v : Fin d → ℚ) (e : Fin d) : ℚ := if 1 - θ < v e then 1 else 1 / 2

theorem round_port {s : Finset (Fin d)} (ht : 1 / 3 ≤ θ) (hv : ∀ e, θ < v e ∧ v e ≤ 1)
    (h : s.sum v ≤ 1) : s.sum (halfRound θ v) ≤ 1 := by
  by_cases big : ∃ e ∈ s, 1 - θ < v e
  · obtain ⟨e, he, gt⟩ := big
    have eq : s = {e} := by
      ext f
      rw [mem_singleton]
      refine ⟨fun hf => ?_, fun h => h ▸ he⟩
      by_contra ne
      have sum := (sum_le_sum_of_subset_of_nonneg (insert_subset hf (singleton_subset_iff.mpr he))
        (fun g _ _ => show 0 ≤ v g by linarith [(hv g).1])).trans h
      rw [sum_pair ne] at sum
      linarith [(hv f).1]
    simp [eq, halfRound, gt]
  · have size : #s ≤ 2 := by
      by_contra! no
      have lower : (#s : ℚ) * θ < s.sum v := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_lt_sum_of_nonempty (card_pos.mp (by omega)) (fun e _ => (hv e).1)
      have cast : (3 : ℚ) ≤ #s := by exact_mod_cast no
      nlinarith
    have upper := sum_le_card_nsmul s (halfRound θ v) (1 / 2) (fun e he => by
      simp [halfRound, show ¬1 - θ < v e from fun g => big ⟨e, he, g⟩])
    rw [nsmul_eq_mul] at upper
    have cast : (#s : ℚ) ≤ 2 := by exact_mod_cast size
    linarith

theorem four_upper_floor (ht : 1 / 3 ≤ θ) (hs : 1 ≤ S) (small : 2 * (1 - θ) ≤ S) : FixedAbove 1 2 θ S := by
  intro d x y v hv valid
  have peak (e) : halfRound θ v e ≤ 1 := by unfold halfRound; split <;> norm_num
  have gap (s : Finset (Fin d)) (h : s.sum (halfRound θ v) < 2 - 1) :
      2 * s.sum (halfRound θ v) ≤ 1 := by
    have size : #s ≤ 1 := by
      have le : (#s : ℚ) * (1 / 2) ≤ s.sum (halfRound θ v) := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_le_sum
        intro e _
        unfold halfRound
        split <;> norm_num
      have cast : (#s : ℚ) < 2 := by linarith
      exact Nat.le_of_lt_succ (by exact_mod_cast cast)
    by_cases ne : s.Nonempty
    · obtain ⟨e, he⟩ := ne
      have eq : s = {e} := eq_of_subset_of_card_le (singleton_subset_iff.mpr he) (by simpa using size) |>.symm
      rw [eq, sum_singleton, halfRound] at h ⊢
      split at h <;> split <;> linarith
    · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨r, hr⟩ := square_routing (x := x) (y := y) le_rfl peak gap
    ⟨fun j => round_port ht hv (valid.1 j), fun j => round_port ht hv (valid.2 j)⟩
  have bound (s : Finset (Fin d)) (h : s.sum (halfRound θ v) ≤ 1) : s.sum v ≤ S := by
    have step (e) : v e ≤ S * halfRound θ v e := by
      unfold halfRound
      split <;> linarith [(hv e).2]
    have u := sum_le_sum (s := s) (fun e _ => step e)
    rw [← mul_sum] at u
    exact u.trans (mul_le_of_le_one_right (zero_le_one.trans hs) h)
  exact ⟨r, fun l j sw => ⟨bound _ (hr l j sw).1, bound _ (hr l j sw).2⟩⟩

end MultirateClos
