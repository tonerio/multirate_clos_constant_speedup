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

public import MultirateClos.Cells

/-! Joint count and rank control. At a split we still need the future quotient cells,
but no longer need past ones. Thus each *current* cell may be refined by **all** rate
thresholds without crossing any remaining constraint. The local ranks propagate by
degree; the coarse cell counts propagate by cumulative ceiling division. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k N d : ℕ} {n m : Fin k → ℕ} {x : Fin d → Fin N} {w : Fin d → ℕ}
  {v : Fin d → ℚ} {r : Fin d → Choices m}

def above (x : Fin d → Fin N) (w : Fin d → ℕ) (v : Fin d → ℚ) (u a i : ℕ) (θ : ℚ) :=
  (cell x w u a i).filter fun e => θ < v e

noncomputable def layer (n : Fin k → ℕ) (x : Fin d → Fin N) (w : Fin d → ℕ)
    (v : Fin d → ℚ) (l : Fin k) : Finset (Finset (Fin d)) := by
  classical
  exact univ.filter fun s => ∃ t a i θ, l.val < t ∧ 0 ≤ θ ∧ (t = l.val + 1 ∨ θ = 0) ∧
    s = above x w v (prefixProduct n t) a i θ

theorem above_subset {u z a b i j : ℕ} {θ φ : ℚ} {e : Fin d} (h : u ∣ z) (ht : φ ≤ θ)
    (he : e ∈ above x w v u a i θ) (hf : e ∈ above x w v z b j φ) :
    above x w v u a i θ ⊆ above x w v z b j φ := by
  intro f hg
  exact mem_filter.mpr ⟨cell_subset h (mem_filter.mp he).1 (mem_filter.mp hf).1
    (mem_filter.mp hg).1, ht.trans_lt (mem_filter.mp hg).2⟩

theorem layer_nested (n : Fin k → ℕ) (x : Fin d → Fin N) (w : Fin d → ℕ)
    (v : Fin d → ℚ) (l : Fin k) : Nested (layer n x w v l) := by
  classical
  intro s hs t ht e he hf
  unfold layer at hs ht
  obtain ⟨_, u, a, i, θ, hu, hθ, cu, rfl⟩ := mem_filter.mp hs
  obtain ⟨_, z, b, j, φ, hz, hφ, cz, rfl⟩ := mem_filter.mp ht
  rcases lt_trichotomy u z with h | h | h
  · have zero : φ = 0 := cz.resolve_left (by omega)
    exact Or.inl (above_subset (prefixProduct_dvd n h.le) (zero ▸ hθ) he hf)
  · subst z
    rcases le_total φ θ with le | le
    · exact Or.inl (above_subset dvd_rfl le he hf)
    · exact Or.inr (above_subset dvd_rfl le hf he)
  · have zero : θ = 0 := cu.resolve_left (by omega)
    exact Or.inr (above_subset (prefixProduct_dvd n h.le) (zero ▸ hφ) hf he)

/-- Aggregate per-port counts over one radix, with any additional filters already in `s`. -/
theorem count_quotient {E : Type} {s : Finset E} (f : E → ℕ) {u a D : ℕ} (hu : 0 < u)
    (same : ∀ e ∈ s, f e / u = a) (cap : ∀ b, #(s.filter fun e => f e = b) ≤ D) :
    #s ≤ u * D := by
  let I := s.image f
  have hI (e : E) (he : e ∈ s) : f e ∈ I := mem_image_of_mem _ he
  have size : #I ≤ u := by
    rw [← card_range u]
    refine card_le_card_of_injOn (fun i => i % u) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hu)) ?_
    intro i hi j hj eq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hj
    dsimp only at eq
    have h1 := Nat.mod_add_div (f e) u
    have h2 := Nat.mod_add_div (f g) u
    rw [same e he, eq] at h1
    rw [same g hg] at h2
    exact h1.symm.trans h2
  have h := sum_le_card_nsmul I (fun b => (s.filter fun e => f e = b).sum fun _ => (1 : ℕ)) D
    (fun b _ => by simpa using cap b)
  rw [sum_fiberwise_of_maps_to hI, sum_const, smul_eq_mul, mul_one, smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right D size)

/-- A per-port rank bound on the input data for one label. -/
def PortRank (x : Fin d → Fin N) (w : Fin d → ℕ) (v : Fin d → ℚ) (i : ℕ) (θ : ℚ) (D : ℕ) : Prop :=
  ∀ b : ℕ, #(above x w v 1 b i θ) ≤ D

/-- Both the geometric label counts and all within-label local ranks are controlled. -/
def Ranked (n : Fin k → ℕ) (x : Fin d → Fin N) (w : Fin d → ℕ) (v : Fin d → ℚ)
    (r : Fin d → Choices m) : Prop := LinkQuota n x w r ∧
  ∀ (l : Fin k) (a : ℕ) (p : List ℕ) (i : ℕ) (θ : ℚ) (D : ℕ), 0 ≤ θ → PortRank x w v i θ D →
    #(((link n x r l a p).filter fun e => w e = i).filter fun e => θ < v e) ≤ D

theorem Advances.rank {H : Fin k → Finset (Finset (Fin d))} (h : Advances H r k)
    (sub : ∀ l, layer n x w v l ⊆ H l) (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    {i D : ℕ} {θ : ℚ} (ht : 0 ≤ θ) (cap : PortRank x w v i θ D) {t : ℕ} (hk : t ≤ k) :
    ∀ a p, #((above x w v (prefixProduct n t) a i θ).filter fun e => path (r e) t = p) ≤ D := by
  induction t with
  | zero =>
    intro a p
    rw [prefixProduct_zero]
    exact (card_filter_le _ _).trans (cap a)
  | succ t ih =>
    intro a p
    let l : Fin k := ⟨t, hk⟩
    have mem : above x w v (prefixProduct n (t + 1)) a i θ ∈ layer n x w v l := by
      classical
      unfold layer
      exact mem_filter.mpr ⟨mem_univ _, t + 1, a, i, θ, Nat.lt_succ_self _, ht, Or.inl rfl, rfl⟩
    refine h.all l hk _ (sub l mem) D (fun q => ?_) p
    apply le_trans _ (Nat.mul_le_mul_right D (hm l))
    apply count_quotient (fun e => (x e).val / prefixProduct n t) (a := a) (hn l)
    · intro e he
      have eq := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1).2
      rw [prefixProduct_succ n l, ← Nat.div_div_eq_div_mul] at eq
      exact eq
    · intro b
      apply le_trans _ (ih (by omega) b q)
      apply card_le_card
      intro e he
      simp only [above, cell, portBlock, mem_filter, mem_univ, true_and] at he ⊢
      exact ⟨⟨⟨he.2, he.1.1.1.2⟩, he.1.1.2⟩, he.1.2⟩

theorem Advances.ranked {H : Fin k → Finset (Finset (Fin d))} (h : Advances H r k)
    (sub : ∀ l, layer n x w v l ⊆ H l) (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (hv : ∀ e, 0 < v e) : Ranked n x w v r := by
  constructor
  · intro l a p i b hb
    have mem (u : Fin k) (hu : u.val < l.val + 1) :
        cell x w (prefixProduct n (l.val + 1)) a i ∈ H u := by
      classical
      apply sub
      unfold layer
      refine mem_filter.mpr ⟨mem_univ _, l.val + 1, a, i, 0, hu, le_rfl, Or.inr rfl, ?_⟩
      simp [above, hv]
    have q := h.budget l.isLt l.isLt mem b hb p
    simpa only [link, cell, portBlock, filter_filter, and_assoc, and_left_comm, and_comm] using q
  · intro l a p i θ D ht cap
    have q := h.rank sub hn hm ht cap l.isLt a p
    simpa only [link, above, cell, portBlock, filter_filter, and_assoc, and_left_comm, and_comm] using q

theorem route_ranked (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (x y : Fin d → Fin N) (w : Fin d → ℕ) (hv : ∀ e, 0 < v e) :
    ∃ r : Fin d → Choices m, Ranked n x w v r ∧ Ranked n y w v r := by
  obtain ⟨r, h⟩ := refine_layers (layer_nested n x w v) (layer_nested n y w v)
    (fun l => (hn l).trans (hm l)) k le_rfl
  exact ⟨r, h.ranked (fun _ => subset_union_left) hn hm hv,
    h.ranked (fun _ => subset_union_right) hn hm hv⟩

end MultirateClos
