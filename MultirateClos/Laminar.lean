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

public import MultirateClos.Pairing
public import Mathlib.Data.Fintype.Pi

/-! A potential argument lifts simultaneous bisection to any positive number of colors.
This works for two laminar families, not arbitrary intervals in two linear orders. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {E : Type} {m : ℕ}

def countIn (s : Finset E) (c : E → Fin m) (i : Fin m) : ℕ := #(s.filter fun x => c x = i)

theorem count_total (s : Finset E) (c : E → Fin m) : ∑ i, countIn s c i = #s := by
  simpa [countIn] using sum_fiberwise s c (fun _ => (1 : ℕ))

theorem square_decrease {a b x y : ℕ} (sum : a + b = x + y)
    (l : x ≤ y + 1) (r : y ≤ x + 1) (gap : b + 1 < a) : x ^ 2 + y ^ 2 < a ^ 2 + b ^ 2 := by
  have h : (a : ℤ) + b = x + y := by exact_mod_cast sum
  have hx : (x : ℤ) < a := by omega
  have hy : (y : ℤ) < a := by omega
  have dec : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 < (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    nlinarith only [congrArg (fun z : ℤ => z ^ 2) h,
      congrArg (fun z : ℤ => z * a) h, mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]
  exact_mod_cast dec

theorem square_minimum {a b x y : ℕ} (sum : a + b = x + y) (l : x ≤ y + 1)
    (r : y ≤ x + 1) : x ^ 2 + y ^ 2 ≤ a ^ 2 + b ^ 2 := by
  by_cases h : b + 1 < a
  · exact (square_decrease sum l r h).le
  by_cases k : a + 1 < b
  · rw [add_comm (a ^ 2)]
    exact (square_decrease ((add_comm b a).trans sum) l r k).le
  have eq : x = a ∧ y = b ∨ x = b ∧ y = a := by omega
  rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [add_comm]

def energy (c : E → Fin m) (s : Finset E) : ℕ := ∑ i, countIn s c i ^ 2

theorem sum_two {i j : Fin m} (h : i ≠ j) (f : Fin m → ℕ) :
    ∑ a, f a = (∑ a ∈ (univ.erase i).erase j, f a) + (f i + f j) := by
  rw [add_comm (f i), ← add_assoc, sum_erase_add _ _ (mem_erase.mpr ⟨h.symm, mem_univ _⟩),
    sum_erase_add _ _ (mem_univ _)]

theorem energy_change {c d : E → Fin m} {i j : Fin m} (ne : i ≠ j) (s : Finset E)
    (same : ∀ a, a ≠ i → a ≠ j → countIn s d a = countIn s c a)
    (l : countIn s d i ≤ countIn s d j + 1) (r : countIn s d j ≤ countIn s d i + 1) :
    energy d s ≤ energy c s ∧ (countIn s c j + 1 < countIn s c i → energy d s < energy c s) := by
  have keep (f : ℕ → ℕ) : (∑ a ∈ (univ.erase i).erase j, f (countIn s d a)) =
      ∑ a ∈ (univ.erase i).erase j, f (countIn s c a) := by
    apply sum_congr rfl
    intro a ha
    obtain ⟨nj, ha⟩ := mem_erase.mp ha
    rw [same a (mem_erase.mp ha).1 nj]
  have total := (count_total s c).trans (count_total s d).symm
  rw [sum_two ne, sum_two ne (countIn s d), keep (fun z => z)] at total
  have sum := Nat.add_left_cancel total
  unfold energy
  rw [sum_two ne, sum_two ne (fun a => countIn s c a ^ 2), keep (fun z => z ^ 2)]
  exact ⟨Nat.add_le_add_left (square_minimum sum l r) _, fun h =>
    Nat.add_lt_add_left (square_decrease sum l r h) _⟩

/-- Two laminar families admit a common equitable coloring with any number of colors. -/
theorem fair_coloring [Fintype E] [DecidableEq E] {F G : Finset (Finset E)} (hF : Nested F) (hG : Nested G)
    (hm : 0 < m) : ∃ c : E → Fin m, ∀ s ∈ F ∪ G, Fair s c := by
  let H := F ∪ G
  obtain ⟨c, _, minimal⟩ := exists_min_image (univ : Finset (E → Fin m))
    (fun c => H.sum (energy c)) ⟨fun _ => ⟨0, hm⟩, mem_univ _⟩
  refine ⟨c, ?_⟩
  intro t ht i j
  change countIn t c i ≤ countIn t c j + 1
  by_contra! bad
  have ne : i ≠ j := by rintro rfl; omega
  let u := univ.filter fun e => c e = i ∨ c e = j
  obtain ⟨b, hb⟩ := bisect hF hG u
  let d (e : E) := if e ∈ u then if b e = 0 then i else j else c e
  have change' (s : Finset E) (hs : s ∈ H) : energy d s ≤ energy c s ∧
      (countIn s c j + 1 < countIn s c i → energy d s < energy c s) := by
    have same (a : Fin m) (ni : a ≠ i) (nj : a ≠ j) : countIn s d a = countIn s c a := by
      apply congrArg Finset.card
      apply filter_congr
      intro e _
      by_cases hu : e ∈ u
      · have na : c e ≠ a := by
          rcases (mem_filter.mp hu).2 with h | h
          · exact h ▸ ni.symm
          · exact h ▸ nj.symm
        simp [d, hu, na, ni.symm, nj.symm, ite_eq_iff]
      · simp [d, hu]
    have counts : (s.filter fun e => d e = i) = ((s ∩ u).filter fun e => b e = 0) ∧
        (s.filter fun e => d e = j) = ((s ∩ u).filter fun e => b e = 1) := by
      constructor <;> ext e <;> by_cases he : e ∈ u
      · simp [d, he, ne.symm, ite_eq_iff]
      · have hi : c e ≠ i := fun h => he (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
        simp [d, he, hi]
      · have bo : b e ≠ 0 ↔ b e = 1 := by omega
        simp [d, he, ne, ite_eq_iff, bo]
      · have hj : c e ≠ j := fun h => he (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
        simp [d, he, hj]
    apply energy_change ne s same <;> unfold countIn <;> rw [counts.1, counts.2]
    · exact hb s hs 0 1
    · exact hb s hs 1 0
  exact (not_lt_of_ge (minimal d (mem_univ _))) (sum_lt_sum (fun s hs => (change' s hs).1)
    ⟨t, ht, (change' t ht).2 bad⟩)

/-- Exact ceiling division in subtraction-free form: `t ≤ ⌈s/m⌉` iff `t ≤ a`
whenever `s ≤ m*a`. This version composes through arbitrary products. -/
theorem Fair.ceiling {s : Finset E} {c : E → Fin m} (h : Fair s c) (i : Fin m)
    (a : ℕ) (ha : #s ≤ m * a) : countIn s c i ≤ a := by
  by_contra! bad
  have l (j : Fin m) : a ≤ countIn s c j := by
    have hj : countIn s c i ≤ countIn s c j + 1 := h i j
    omega
  have hs := sum_lt_sum (s := univ) (f := fun _ => a) (g := countIn s c)
    (fun j _ => l j) ⟨i, mem_univ _, bad⟩
  rw [count_total, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  exact (not_lt_of_ge ha) hs

end MultirateClos
