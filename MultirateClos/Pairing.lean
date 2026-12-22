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

/-! Two simultaneous laminar bisections. In one family, repeatedly take a pair from
an inclusion-minimal cell still containing at least two items. A cell cut by a pair
has at most one item left at the time of the cut. Hall coloring makes *both* pairings
bichromatic; dummy copies remove the parity restriction. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {E D : Type} [DecidableEq E] [DecidableEq D]

/-- A finite family in which any two intersecting cells are comparable by inclusion. -/
def Nested (F : Finset (Finset E)) : Prop :=
  ∀ s ∈ F, ∀ t ∈ F, ∀ a ∈ s, a ∈ t → s ⊆ t ∨ t ⊆ s

/-- All color counts in a cell differ by at most one. -/
def Fair {C : Type} [DecidableEq C] (s : Finset E) (c : E → C) : Prop :=
  ∀ i j, #(s.filter fun a => c a = i) ≤ #(s.filter fun a => c a = j) + 1

theorem Nested.restrict {F : Finset (Finset E)} (h : Nested F) (u : Finset E)
    {f : E → D} (hf : Function.Injective f) :
    Nested (F.image fun t => (t ∩ u).image f) := by
  intro s hs t ht a ha hb
  obtain ⟨s, hs', rfl⟩ := mem_image.mp hs
  obtain ⟨t, ht', rfl⟩ := mem_image.mp ht
  obtain ⟨b, hbs, rfl⟩ := mem_image.mp ha
  obtain ⟨d, hdt, he⟩ := mem_image.mp hb
  obtain rfl := hf he
  rcases h s hs' t ht' _ (mem_inter.mp hbs).1 (mem_inter.mp hdt).1 with l | r
  · exact Or.inl (image_mono f (inter_subset_inter l (Subset.refl _)))
  · exact Or.inr (image_mono f (inter_subset_inter r (Subset.refl _)))

theorem Nested.pair {F : Finset (Finset E)} (h : Nested F) {s : Finset E} (hs : 1 < #s) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∀ t ∈ F, 1 < #(s ∩ t) → (a ∈ t ↔ b ∈ t) := by
  let G := F.filter fun t => 1 < #(s ∩ t)
  by_cases hn : G.Nonempty
  · obtain ⟨v, hv, small⟩ := exists_min_image G card hn
    obtain ⟨hvF, two⟩ := mem_filter.mp hv
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp two
    obtain ⟨as, av⟩ := mem_inter.mp ha
    obtain ⟨bs, bv⟩ := mem_inter.mp hb
    refine ⟨a, as, b, bs, ne, ?_⟩
    intro t ht ht'
    have inside (e : E) (ev : e ∈ v) (et : e ∈ t) : v ⊆ t := by
      rcases h v hvF t ht e ev et with l | r
      · exact l
      · exact (eq_of_subset_of_card_le r (small t (mem_filter.mpr ⟨ht, ht'⟩))).ge
    exact ⟨fun ha' => inside a av ha' bv, fun hb' => inside b bv hb' av⟩
  · obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp hs
    exact ⟨a, ha, b, hb, ne, fun t ht ht' => (hn ⟨t, mem_filter.mpr ⟨ht, ht'⟩⟩).elim⟩

theorem fair_add_pair {c : E → Fin 2} {s : Finset E} (h : Fair s c)
    {a b : E} (ha : a ∉ s) (hb : b ∉ s) (hne : c a ≠ c b) :
    Fair (insert a (insert b s)) c := by
  have step (i : Fin 2) : #((insert a (insert b s)).filter fun x => c x = i) =
      #(s.filter fun x => c x = i) + 1 := by
    by_cases hi : c a = i
    · simp [filter_insert, hi, show c b ≠ i from hi ▸ hne.symm, ha]
    · have bi : c b = i := by omega
      simp [filter_insert, hi, bi, hb]
  intro i j
  rw [step, step]
  exact Nat.add_le_add_right (h i j) 1

/-- A regular partition into pairs encoding all the bisection constraints of one tree. -/
theorem Nested.pairing {F : Finset (Finset E)} (h : Nested F) {n : ℕ}
    {s : Finset E} (hs : #s = (n + 1) * 2) :
    ∃ B : E → Fin (n + 1), Reg s B 2 ∧ ∀ c : E → Fin 2, Proper s B (fun a => (c a).val) →
      ∀ t ∈ F, Fair (s ∩ t) c := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i
      fin_cases i
      simpa using hs
    · intro c hc t _ i j
      have small : #((s ∩ t).filter fun a => c a = i) ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨ha, ai⟩ := mem_filter.mp ha
        obtain ⟨hb, bi⟩ := mem_filter.mp hb
        exact hc a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 rfl
          (congrArg Fin.val (ai.trans bi.symm))
      exact small.trans (Nat.le_add_left _ _)
  | succ n ih =>
    obtain ⟨a, ha, b, hb, ne, pair⟩ := h.pair (s := s) (by omega)
    let u := (s.erase a).erase b
    have hb' : b ∈ s.erase a := mem_erase.mpr ⟨ne.symm, hb⟩
    have decomp : insert a (insert b u) = s := by rw [show insert b u = s.erase a from
      insert_erase hb', insert_erase ha]
    have ua : a ∉ u := by simp [u]
    have ub : b ∉ u := by simp [u]
    have usize : #u = (n + 1) * 2 := by
      unfold u
      rw [card_erase_of_mem hb', card_erase_of_mem ha]
      omega
    obtain ⟨B, reg, good⟩ := ih usize
    let L (e : E) : Fin (n + 2) := if e = a ∨ e = b then 0 else (B e).succ
    have Lu (e : E) (he : e ∈ u) : L e = (B e).succ := by
      simp [L, show e ≠ a by rintro rfl; contradiction, show e ≠ b by rintro rfl; contradiction]
    have La : L a = 0 := by simp [L]
    have Lb : L b = 0 := by simp [L]
    refine ⟨L, ?_, ?_⟩
    · intro i
      rw [← decomp, filter_insert, filter_insert, La, Lb]
      induction i using Fin.cases with
      | zero =>
        have emp : (u.filter fun e => L e = 0) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro e he
          obtain ⟨he, eq⟩ := mem_filter.mp he
          simp [Lu e he] at eq
        simp [emp, ne]
      | succ i =>
        have eq : (u.filter fun e => L e = i.succ) = u.filter fun e => B e = i := by
          apply filter_congr
          intro e he
          simp [Lu e he]
        simp [eq, reg i, (Fin.succ_ne_zero i).symm]
    · intro c hc t ht
      by_cases small : #(s ∩ t) ≤ 1
      · exact fun _ _ => (card_filter_le _ _).trans (small.trans (Nat.le_add_left _ _))
      have sub : u ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
      have prev := good c (by
        intro x hx y hy eq ceq
        exact hc x (sub hx) y (sub hy) (by rw [Lu x hx, Lu y hy, eq]) ceq) t ht
      have same := pair t ht (by omega)
      rw [← decomp]
      by_cases at' : a ∈ t
      · rw [insert_inter_of_mem at', insert_inter_of_mem (same.mp at')]
        exact fair_add_pair prev (fun q => ua (mem_inter.mp q).1) (fun q => ub (mem_inter.mp q).1)
          (fun eq => ne (hc a ha b hb (La.trans Lb.symm) (congrArg Fin.val eq)))
      · rw [insert_inter_of_notMem at', insert_inter_of_notMem (mt same.mpr at')]
        exact prev

/-- Bisect an arbitrary subset `u` fairly on both laminar families. -/
theorem bisect [Fintype E] {F G : Finset (Finset E)} (hF : Nested F) (hG : Nested G)
    (u : Finset E) : ∃ c : E → Fin 2, ∀ t ∈ F ∪ G, Fair (t ∩ u) c := by
  let f (a : E) : E × Fin 2 := (a, 0)
  have hf : Function.Injective f := fun _ _ h => (Prod.mk.inj h).1
  by_cases he : Fintype.card E = 0
  · have hu : u = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (card_le_univ u |>.trans he.le))
    exact ⟨fun _ => 0, fun t _ i j => by simp [hu]⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero he
  have size : #(univ : Finset (E × Fin 2)) = (n + 1) * 2 := by simp [hn]
  obtain ⟨L, hl, gl⟩ := (hF.restrict u hf).pairing size
  obtain ⟨R, hr, gr⟩ := (hG.restrict u hf).pairing size
  obtain ⟨d, hd, dl, dr⟩ := coloring hl hr
  let c (a : E × Fin 2) : Fin 2 := ⟨d a, hd a (mem_univ a)⟩
  refine ⟨c ∘ f, ?_⟩
  intro t ht i j
  have fair : Fair (univ ∩ (t ∩ u).image f) c := by
    rcases mem_union.mp ht with l | r
    · exact gl c dl _ (mem_image_of_mem (fun t => (t ∩ u).image f) l)
    · exact gr c dr _ (mem_image_of_mem (fun t => (t ∩ u).image f) r)
  have b := fair i j
  rw [univ_inter, filter_image, filter_image, card_image_of_injective _ hf,
    card_image_of_injective _ hf] at b
  exact b

end MultirateClos
