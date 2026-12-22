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

public import MultirateClos.Model
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Tauto

/-! Simultaneous regular bipartite decomposition of two independent partitions on the same
finite set via repeated application of Hall's marriage theorem. -/

@[expose] public section

namespace MultirateClos

open Finset

variable {E I : Type} [DecidableEq I]

def Reg (s : Finset E) (L : E → I) (n : ℕ) : Prop :=
  ∀ i, #(s.filter fun e => L e = i) = n

theorem Reg.count {s : Finset E} {L : E → I} {n : ℕ} (h : Reg s L n) (U : Finset I) :
    #(s.filter fun e => L e ∈ U) = #U * n := by
  have eq := sum_fiberwise_eq_sum_filter s U L (fun _ => (1 : ℕ))
  simpa only [sum_const, smul_eq_mul, mul_one, h _] using eq.symm

variable [Fintype I] [DecidableEq E]

theorem transversal {s : Finset E} {L R : E → I} {n : ℕ}
    (hL : Reg s L (n + 1)) (hR : Reg s R (n + 1)) :
    ∃ t ⊆ s, Reg t L 1 ∧ Reg t R 1 := by
  let adj := fun i => (s.filter fun e => L e = i).image R
  have hall (U : Finset I) : #U ≤ #(U.biUnion adj) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
    rw [← hL.count, ← hR.count]
    apply card_le_card
    intro e he
    obtain ⟨hs, hu⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hs, mem_biUnion.mpr ⟨L e, hu, mem_image_of_mem R
      (mem_filter.mpr ⟨hs, rfl⟩)⟩⟩
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
  have hx (i : I) : ∃ e ∈ s, L e = i ∧ R e = f i := by
    obtain ⟨e, he, hr⟩ := mem_image.mp (h i)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, hr⟩
  choose g hg hgr using hx
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩).2
  refine ⟨univ.image g, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact hg i
  · intro i
    apply card_eq_one.mpr
    refine ⟨g i, ?_⟩
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      rw [(hgr j).1] at hj
      rw [hj]
    · rintro rfl
      exact ⟨⟨i, rfl⟩, (hgr i).1⟩
  · intro i
    obtain ⟨j, rfl⟩ := hsur i
    apply card_eq_one.mpr
    refine ⟨g j, ?_⟩
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      rw [(hgr a).2] at ha
      rw [hf ha]
    · rintro rfl
      exact ⟨⟨j, rfl⟩, (hgr j).2⟩

omit [Fintype I] in
theorem reg_delete {s t : Finset E} {L : E → I} {n : ℕ} (ht : t ⊆ s)
    (h : Reg s L (n + 1)) (h' : Reg t L 1) : Reg (s \ t) L n := by
  intro i
  have hp := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => L e = i) ht)
  rw [h _, h' _] at hp
  rw [show (s \ t).filter (fun e => L e = i) =
    s.filter (fun e => L e = i) \ t.filter (fun e => L e = i) from by
      ext; simp only [mem_filter, mem_sdiff]; tauto]
  omega

def Proper (s : Finset E) (L : E → I) (c : E → ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, L a = L b → c a = c b → a = b

omit [Fintype I] in
theorem extend {s t : Finset E} {L : E → I} {c : E → ℕ} {n : ℕ}
    (h : Reg t L 1) (hb : ∀ a ∈ s \ t, c a < n) (hp : Proper (s \ t) L c) :
    Proper s L (fun a => if a ∈ t then n else c a) := by
  intro a ha b hbs he hc
  dsimp only at hc
  split_ifs at hc with hat hbt hbt
  · apply card_le_one.mp (le_of_eq (h (L b)))
    · exact mem_filter.mpr ⟨hat, he⟩
    · exact mem_filter.mpr ⟨hbt, rfl⟩
  · exact ((hb b (mem_sdiff.mpr ⟨hbs, hbt⟩)).ne hc.symm).elim
  · exact ((hb a (mem_sdiff.mpr ⟨ha, hat⟩)).ne hc).elim
  · exact hp a (mem_sdiff.mpr ⟨ha, hat⟩) b (mem_sdiff.mpr ⟨hbs, hbt⟩) he hc

theorem coloring {s : Finset E} {L R : E → I} {n : ℕ} (hL : Reg s L n) (hR : Reg s R n) :
    ∃ c : E → ℕ, (∀ a ∈ s, c a < n) ∧ Proper s L c ∧ Proper s R c := by
  induction n generalizing s with
  | zero =>
    have emp : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      exact not_lt_of_ge (le_of_eq (hL (L a)))
        (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩)
    exact ⟨fun _ => 0, by simp [emp, Proper]⟩
  | succ n ih =>
    obtain ⟨t, ht, tl, tr⟩ := transversal hL hR
    obtain ⟨c, hc, cl, cr⟩ := ih (reg_delete ht hL tl) (reg_delete ht hR tr)
    refine ⟨fun a => if a ∈ t then n else c a, ?_, extend tl hc cl, extend tr hc cr⟩
    intro a ha
    dsimp only
    split_ifs with h
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hc a (mem_sdiff.mpr ⟨ha, h⟩))

end MultirateClos
