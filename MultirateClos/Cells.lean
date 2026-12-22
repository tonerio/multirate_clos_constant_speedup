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

public import MultirateClos.Refinement
public import Mathlib.Data.Fintype.Powerset

/-! Port quotients form a laminar family because the successive strides divide each
other. Refine its cells by independent request labels on the two sides. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k N d : ℕ} {n m : Fin k → ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]

def portBlock (x : Fin d → Fin N) (u a : ℕ) : Finset (Fin d) :=
  univ.filter fun e => (x e).val / u = a

def cell (x : Fin d → Fin N) (w : Fin d → I) (u a : ℕ) (i : I) : Finset (Fin d) :=
  (portBlock x u a).filter fun e => w e = i

noncomputable def cells (n : Fin k → ℕ) (x : Fin d → Fin N) (w : Fin d → I) :
    Finset (Finset (Fin d)) := by
  classical
  exact univ.filter fun s => ∃ t a i, s = cell x w (prefixProduct n t) a i

theorem cell_subset {x : Fin d → Fin N} {w : Fin d → I} {u v a b : ℕ} {i j : I}
    (h : u ∣ v) {e : Fin d} (he : e ∈ cell x w u a i) (hf : e ∈ cell x w v b j) :
    cell x w u a i ⊆ cell x w v b j := by
  obtain ⟨z, rfl⟩ := h
  intro f hg
  simp only [cell, portBlock, mem_filter, mem_univ, true_and, ← Nat.div_div_eq_div_mul] at he hf hg ⊢
  exact ⟨by rw [hg.1, ← he.1, hf.1], hg.2.trans (he.2.symm.trans hf.2)⟩

theorem cells_nested (n : Fin k → ℕ) (x : Fin d → Fin N) (w : Fin d → I) :
    Nested (cells n x w) := by
  classical
  intro s hs t ht e he hf
  unfold cells at hs ht
  obtain ⟨_, u, a, i, rfl⟩ := mem_filter.mp hs
  obtain ⟨_, v, b, j, rfl⟩ := mem_filter.mp ht
  rcases le_total u v with l | r
  · exact Or.inl (cell_subset (prefixProduct_dvd n l) he hf)
  · exact Or.inr (cell_subset (prefixProduct_dvd n r) hf he)

/-- Per-label integer ceilings for every link on one side. -/
def LinkQuota (n : Fin k → ℕ) (x : Fin d → Fin N) (w : Fin d → I)
    (r : Fin d → Choices m) : Prop :=
  ∀ (l : Fin k) (a : ℕ) (p : List ℕ) (i : I) (b : ℕ),
    #(cell x w (prefixProduct n (l.val + 1)) a i) ≤ prefixProduct m (l.val + 1) * b →
    #((link n x r l a p).filter fun e => w e = i) ≤ b

theorem Quota.links {H : Finset (Finset (Fin d))} {r : Fin d → Choices m} (h : Quota H r k)
    {x : Fin d → Fin N} {w : Fin d → I} (sub : cells n x w ⊆ H) : LinkQuota n x w r := by
  intro l a p i b hb
  have mem : cell x w (prefixProduct n (l.val + 1)) a i ∈ cells n x w := by
    classical
    unfold cells
    exact mem_filter.mpr ⟨mem_univ _, l.val + 1, a, i, rfl⟩
  have bound := h _ l.isLt _ (sub mem) p b hb
  simpa only [link, cell, portBlock, filter_filter, and_assoc, and_left_comm, and_comm] using bound

/-- Simultaneous exact ceilings, allowing even *different* labels at the two endpoints. -/
theorem route_cells (n : Fin k → ℕ) (hm : ∀ l, 1 ≤ m l) (x y : Fin d → Fin N)
    (w : Fin d → I) (v : Fin d → J) :
    ∃ r : Fin d → Choices m, LinkQuota n x w r ∧ LinkQuota n y v r := by
  obtain ⟨r, h⟩ := refine_trees (cells_nested n x w) (cells_nested n y v) hm k le_rfl
  exact ⟨r, h.links subset_union_left, h.links subset_union_right⟩

/-- No depth-dependent loss: the shift may be `2` as for arbitrary segments, or just `1`. -/
theorem LinkQuota.shift {x : Fin d → Fin N} {w : Fin d → I} {r : Fin d → Choices m}
    (h : LinkQuota n x w r) (hm : ∀ l, 1 ≤ m l) (l : Fin k) (a : ℕ) (p : List ℕ) (i : I)
    (z : ℕ) (hz : 0 < z) :
    (#((link n x r l a p).filter fun e => w e = i) - z) * prefixProduct m (l.val + 1) ≤
      #(cell x w (prefixProduct n (l.val + 1)) a i) - z :=
  shifted_ceiling (h l a p i) (prefixProduct_pos hm _) z hz

end MultirateClos
