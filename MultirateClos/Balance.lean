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

public import MultirateClos.Blocks
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Order-convex segments meet at most two boundary blocks only incompletely; tracking the
shifted excess `(#t - 2) * n ≤ #s - 2` prevents additive discrepancy growth across recursion
stages. -/

@[expose] public section

namespace MultirateClos

open Finset

def Segment {E K : Type} [Preorder K] (f : E → K) (s : Finset E) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ e, f a ≤ f e → f e ≤ f b → e ∈ s

theorem trim_card {E : Type} [DecidableEq E] {s : Finset E} {a b : E}
    (ha : a ∈ s) (hb : b ∈ s) (hne : b ≠ a) : #((s.erase a).erase b) = #s - 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hb⟩), card_erase_of_mem ha]; omega

theorem inside {E K : Type} [Fintype E] [DecidableEq E] [Preorder K] {m n : ℕ}
    (f : E → K) (B : E → Fin m) (hB : Reg univ B n)
    (hs : ∀ x y, B x < B y → f x ≤ f y) (c : E → ℕ) (h : Proper univ B c)
    (s : Finset E) (seg : Segment f s) (j : ℕ) :
    (#(s.filter fun a => c a = j) - 2) * n ≤ #s - 2 := by
  let t := s.filter fun a => c a = j
  change (#t - 2) * n ≤ _
  by_cases ht : #t ≤ 2
  · simp [Nat.sub_eq_zero_of_le ht]
  have ne : t.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, lo⟩ := exists_min_image t B ne
  obtain ⟨b, hb, hi⟩ := exists_max_image t B ne
  have inj : Set.InjOn B t := by
    intro i h1 l h2 eq
    exact h i (mem_univ _) l (mem_univ _) eq
      ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have hne : b ≠ a := by
    intro he
    apply ht
    have : #t ≤ 1 := by
      apply card_le_one.mpr
      intro i h1 l h2
      apply inj h1 h2
      exact le_antisymm ((hi i h1).trans (he ▸ lo l h2 : B b ≤ B l))
        ((hi l h2).trans (he ▸ lo i h1 : B b ≤ B i))
    omega
  let u := (t.erase a).erase b
  have sub : u ⊆ t := (erase_subset _ _).trans (erase_subset _ _)
  have cnt : #(u.image B) = #t - 2 :=
    (card_image_of_injOn (inj.mono (show (u : Set E) ⊆ t from sub))).trans (trim_card ha hb hne)
  have sa := (mem_filter.mp ha).1
  have sb := (mem_filter.mp hb).1
  rw [← cnt, ← hB.count, ← trim_card sa sb hne]
  apply card_le_card
  intro e he
  obtain ⟨x, hx, eq⟩ := mem_image.mp (mem_filter.mp he).2
  have l : B a < B e := by
    rw [← eq]
    exact lt_of_le_of_ne (lo x (sub hx)) (fun q => (mem_erase.mp (mem_erase.mp hx).2).1
      (inj (sub hx) ha q.symm))
  have r : B e < B b := by
    rw [← eq]
    exact lt_of_le_of_ne (hi x (sub hx)) (fun q => (mem_erase.mp hx).1 (inj (sub hx) hb q))
  exact mem_erase.mpr ⟨fun h' => r.ne (congrArg B h'), mem_erase.mpr
    ⟨fun h' => l.ne (congrArg B h'.symm), seg a sa b sb e (hs _ _ l) (hs _ _ r)⟩⟩

variable {m n : ℕ}

theorem sortBlock {K : Type} [LinearOrder K] (f : Fin m × Fin n → K) :
    ∃ B : Fin m × Fin n → Fin m, Reg univ B n ∧ ∀ x y, B x < B y → f x ≤ f y := by
  let g := f ∘ (finProdFinEquiv (m := m) (n := n)).symm
  let p := Tuple.sort g
  let e : Equiv.Perm (Fin m × Fin n) :=
    (finProdFinEquiv.trans p).trans finProdFinEquiv.symm
  refine ⟨fun x => (e.symm x).1, ?_, ?_⟩
  · intro i
    have eq : (univ.filter fun x => (e.symm x).1 = i) =
        univ.image (fun j : Fin n => e (i, j)) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hi
        exact ⟨(e.symm x).2, by rw [← hi, Prod.mk.eta, e.apply_symm_apply]⟩
      · rintro ⟨j, rfl⟩
        rw [e.symm_apply_apply]
    rw [eq, card_image_of_injective _ (fun i j h => (Prod.mk.inj (e.injective h)).2)]
    simp
  · intro x y h
    have hlt : finProdFinEquiv (e.symm x) ≤ finProdFinEquiv (e.symm y) := by
      change (e.symm x).2.val + n * (e.symm x).1.val ≤ (e.symm y).2.val + n * (e.symm y).1.val
      have he := Nat.mul_le_mul_left n (show (e.symm x).1.val + 1 ≤ (e.symm y).1.val from h)
      rw [Nat.mul_succ] at he
      omega
    have z : f (e (e.symm x)) ≤ f (e (e.symm y)) := Tuple.monotone_sort g hlt
    simpa only [e.apply_symm_apply] using z

def Balanced (f : Fin m → ℕ) (c : Fin m → Fin n) : Prop :=
  ∀ s : Finset (Fin m), Segment f s → ∀ j, (#(s.filter fun a => c a = j) - 2) * n ≤ #s - 2

def pad (f : Fin m → ℕ) (x : Fin m × Fin n) : WithTop ℕ :=
  if x.2.val = 0 then ↑(f x.1) else ⊤

theorem restrict_color (hn : 0 < n) (f : Fin m → ℕ) (B : Fin m × Fin n → Fin m)
    (hB : Reg univ B n) (hs : ∀ x y, B x < B y → pad f x ≤ pad f y)
    (c : Fin m × Fin n → ℕ) (hc : ∀ a ∈ univ, c a < n) (h : Proper univ B c) :
    Balanced f (fun i => ⟨c (i, ⟨0, hn⟩), hc _ (mem_univ _)⟩) := by
  let emb (i : Fin m) : Fin m × Fin n := (i, ⟨0, hn⟩)
  have inj : Function.Injective emb := fun _ _ hh => (Prod.mk.inj hh).1
  have pe (i : Fin m) : pad f (emb i) = (↑(f i) : WithTop ℕ) := by simp [pad, emb]
  intro s seg j
  have extseg : Segment (pad f) (s.image emb) := by
    intro x hx y hy e l r
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    rw [pe] at l r
    by_cases hz : e.2.val = 0
    · have ee : emb e.1 = e := Prod.ext rfl (Fin.ext hz.symm)
      rw [← ee, pe] at l r
      exact mem_image.mpr ⟨_, seg _ ha _ hb e.1 (WithTop.coe_le_coe.mp l)
        (WithTop.coe_le_coe.mp r), ee⟩
    · simp [pad, hz] at r
  have u := inside (pad f) B hB hs c h (s.image emb) extseg j.val
  rw [filter_image, card_image_of_injective _ inj, card_image_of_injective _ inj] at u
  simpa only [Fin.ext_iff, emb] using u

theorem split_both (hn : 0 < n) (f g : Fin m → ℕ) :
    ∃ c : Fin m → Fin n, Balanced f c ∧ Balanced g c := by
  obtain ⟨L, hl, ls⟩ := sortBlock (pad (n := n) f)
  obtain ⟨R, hr, rs⟩ := sortBlock (pad (n := n) g)
  obtain ⟨c, hc, cl, cr⟩ := coloring hl hr
  exact ⟨_, restrict_color hn f L hl ls c hc cl, restrict_color hn g R hr rs c hc cr⟩

end MultirateClos
