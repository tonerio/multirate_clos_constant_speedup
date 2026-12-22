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

public import MultirateClos.Balance
public import Mathlib.Data.Fin.VecNotation

/-! A weak `+1` bound is not the same as a ceiling. The binary case admits the
former for arbitrary pairs of orders, but not the latter. From three colors on,
even the weak statement cannot be asserted uniformly. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {d m : ℕ}

/-- Division-free `#hits ≤ #s/m + 1`. -/
def WeakOne (f : Fin d → ℕ) (c : Fin d → Fin m) : Prop :=
  ∀ s : Finset (Fin d), Segment f s → ∀ j, #(s.filter fun a => c a = j) * m ≤ #s + m

theorem binary_weak (f g : Fin d → ℕ) : ∃ c : Fin d → Fin 2, WeakOne f c ∧ WeakOne g c := by
  obtain ⟨c, l, r⟩ := split_both (n := 2) (by decide) f g
  have transfer (u : Fin d → ℕ) (h : Balanced u c) : WeakOne u c := by
    intro s hs j
    have h1 := h s hs j
    have h2 := card_filter_le s (fun e => c e = j)
    omega
  exact ⟨c, transfer f l, transfer g r⟩

theorem adjacent_segment {f : Fin d → ℕ} (hf : Function.Injective f) {a b : Fin d}
    (near : f a + 1 = f b ∨ f b + 1 = f a) : Segment f {a, b} := by
  intro x hx y hy e l r
  simp only [mem_insert, mem_singleton] at hx hy ⊢
  have : f e = f a ∨ f e = f b := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  exact this.imp (fun h => hf h) (fun h => hf h)

/-- If the two paths of consecutive pairs cover a clique larger than the palette,
some two-element segment is monochromatic in every coloring. -/
theorem monochrome_pair (lt : m < d) {f g : Fin d → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (cover : ∀ a b, a ≠ b → (f a + 1 = f b ∨ f b + 1 = f a) ∨ (g a + 1 = g b ∨ g b + 1 = g a))
    (c : Fin d → Fin m) :
    ∃ s : Finset (Fin d), ∃ j, (Segment f s ∨ Segment g s) ∧ #s = 2 ∧
      #(s.filter fun e => c e = j) = 2 := by
  have no : ¬Function.Injective c := by
    intro h
    have bound := Fintype.card_le_of_injective c h
    simp only [Fintype.card_fin] at bound
    omega
  unfold Function.Injective at no
  push Not at no
  obtain ⟨a, b, eq, ne⟩ := no
  refine ⟨{a, b}, c b, (cover a b ne).imp (adjacent_segment hf) (adjacent_segment hg),
    by simp [ne], ?_⟩
  simp [filter_insert, filter_singleton, eq, ne]

/-- The orders `012` and `021` forbid a simultaneous exact ceiling with two colors. -/
theorem binary_ceiling_fails (c : Fin 3 → Fin 2) :
    ∃ s : Finset (Fin 3), ∃ j, (Segment ![0, 1, 2] s ∨ Segment ![0, 2, 1] s) ∧
      (#(s.filter fun e => c e = j) - 1) * 2 > #s - 1 := by
  obtain ⟨s, j, seg, size, hits⟩ := monochrome_pair (by decide : 2 < 3)
    (f := ![0, 1, 2]) (g := ![0, 2, 1]) (by unfold Function.Injective; decide +kernel)
    (by unfold Function.Injective; decide +kernel) (by decide +kernel) c
  exact ⟨s, j, seg, by omega⟩

/-- The orders `0123` and `2031` forbid even the weak `+1` with three colors. -/
theorem ternary_weak_fails (c : Fin 4 → Fin 3) :
    ¬ (WeakOne ![0, 1, 2, 3] c ∧ WeakOne ![1, 3, 0, 2] c) := by
  rintro ⟨l, r⟩
  obtain ⟨s, j, seg, size, hits⟩ := monochrome_pair (by decide : 3 < 4)
    (f := ![0, 1, 2, 3]) (g := ![1, 3, 0, 2]) (by unfold Function.Injective; decide +kernel)
    (by unfold Function.Injective; decide +kernel) (by decide +kernel) c
  have bad := seg.elim (fun h => l s h j) (fun h => r s h j)
  rw [size, hits] at bad
  exact (by decide : ¬ (2 * 3 ≤ 2 + 3)) bad

/-- A repeated color at key distance at most `h` occurs twice in some segment
of cardinality at most `h+1`. -/
theorem short_segment {f : Fin d → ℕ} (hf : Function.Injective f) {h : ℕ}
    {a b : Fin d} (ne : a ≠ b) {c : Fin d → Fin m} (same : c a = c b)
    (close : f a ≤ f b + h ∧ f b ≤ f a + h) :
    ∃ s, Segment f s ∧ #s ≤ h + 1 ∧ 2 ≤ #(s.filter fun e => c e = c b) := by
  let lo := min (f a) (f b)
  let s := univ.filter fun i => lo ≤ f i ∧ f i ≤ lo + h
  have mem (i) : i ∈ s ↔ lo ≤ f i ∧ f i ≤ lo + h := by simp [s]
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i hi j hj e l r
    exact (mem e).mpr ⟨((mem i).mp hi).1.trans l, r.trans ((mem j).mp hj).2⟩
  · apply le_trans _ (card_range (h + 1)).le
    refine card_le_card_of_injOn (fun i => f i - lo) ?_ ?_
    · intro i hi
      have := (mem i).mp hi
      exact mem_range.mpr (show f i - lo < h + 1 by omega)
    · intro i hi j hj eq
      have := (mem i).mp hi
      have := (mem j).mp hj
      dsimp only at eq
      exact hf (by omega)
  · exact one_lt_card.mpr ⟨a, mem_filter.mpr ⟨(mem a).mpr (by unfold lo; omega), same⟩,
      b, mem_filter.mpr ⟨(mem b).mpr (by unfold lo; omega), rfl⟩, ne⟩

/-- Cut the same circle of `m+1` elements at opposite points. A repeated color is
within half a turn in at least one of the two resulting linear orders. -/
theorem two_cut_barrier (m : ℕ) :
    ∃ f g : Fin (m + 1) → ℕ, Function.Injective f ∧ Function.Injective g ∧
      ∀ c : Fin (m + 1) → Fin m, ∃ s, ∃ j, (Segment f s ∨ Segment g s) ∧
        #s ≤ (m + 1) / 2 + 1 ∧ 2 ≤ #(s.filter fun e => c e = j) := by
  let g (i : Fin (m + 1)) := if i.val < (m + 1) / 2 then i.val + (m + 1) else i.val
  have inj : Function.Injective g := by
    intro i j eq
    unfold g at eq
    split_ifs at eq <;> omega
  refine ⟨Fin.val, g, Fin.val_injective, inj, ?_⟩
  intro c
  have no : ¬Function.Injective c := by
    intro h
    have bound := Fintype.card_le_of_injective c h
    simp at bound
  unfold Function.Injective at no
  push Not at no
  obtain ⟨a, b, eq, ne⟩ := no
  let h := (m + 1) / 2
  by_cases close : a.val ≤ b.val + h ∧ b.val ≤ a.val + h
  · obtain ⟨s, seg, size, hits⟩ := short_segment Fin.val_injective ne eq close
    exact ⟨s, c b, Or.inl seg, size, hits⟩
  · have near : g a ≤ g b + h ∧ g b ≤ g a + h := by
      unfold g h at *
      split_ifs <;> omega
    obtain ⟨s, seg, size, hits⟩ := short_segment inj ne eq near
    exact ⟨s, c b, Or.inr seg, size, hits⟩

/-- Exact range of palette sizes allowing weak `+1` in every pair of orders. -/
theorem weak_one_iff (m : ℕ) (hm : 1 ≤ m) :
    (∀ d : ℕ, ∀ f g : Fin d → ℕ, ∃ c : Fin d → Fin m, WeakOne f c ∧ WeakOne g c) ↔ m ≤ 2 := by
  constructor
  · intro h
    by_contra! gt
    by_cases eq : m = 3
    · subst m
      obtain ⟨c, hc⟩ := h 4 ![0, 1, 2, 3] ![1, 3, 0, 2]
      exact ternary_weak_fails c hc
    obtain ⟨f, g, _, _, bad⟩ := two_cut_barrier m
    obtain ⟨c, l, r⟩ := h _ f g
    obtain ⟨s, j, seg, size, hits⟩ := bad c
    have count := (Nat.mul_le_mul_right m hits).trans (seg.elim (fun u => l s u j) (fun u => r s u j))
    omega
  · intro le d f g
    have cases : m = 1 ∨ m = 2 := by omega
    rcases cases with rfl | rfl
    · have ok (u : Fin d → ℕ) : WeakOne u (fun _ => (0 : Fin 1)) := by
        intro s _ j
        rw [mul_one]
        exact (card_filter_le _ _).trans (Nat.le_succ _)
      exact ⟨_, ok f, ok g⟩
    · exact binary_weak f g

end MultirateClos
