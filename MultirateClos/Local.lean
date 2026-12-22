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

/-! Switching locally at unit capacity. `bundle` allows an arbitrary set of already
installed requests. `pool` collects the incoming traffic to a single crossbar. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k N d : ℕ} {n m : Fin k → ℕ} {r : Fin d → Choices m}
  {x : Fin d → Fin N} {v : Fin d → ℚ} {s : Finset (Fin d)}

def bundle (n : Fin k → ℕ) (x : Fin d → Fin N) (r : Fin d → Choices m)
    (s : Finset (Fin d)) (t a : ℕ) (p : List ℕ) : Finset (Fin d) :=
  s.filter fun e => (x e).val / prefixProduct n t = a ∧ path (r e) t = p

def pool (n : Fin k → ℕ) (x : Fin d → Fin N) (r : Fin d → Choices m)
    (s : Finset (Fin d)) (l : Fin k) (a : ℕ) (p : List ℕ) : Finset (Fin d) :=
  s.filter fun e => (x e).val / prefixProduct n (l.val + 1) = a ∧ path (r e) l.val = p

def Fits (n : Fin k → ℕ) (x : Fin d → Fin N) (v : Fin d → ℚ) (r : Fin d → Choices m)
    (s : Finset (Fin d)) : Prop :=
  ∀ (l : Fin k) (a : ℕ) (p : List ℕ), (bundle n x r s (l.val + 1) a p).sum v ≤ 1

theorem external_bundle (hv : ∀ e, 0 < v e)
    (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1)
    (n : Fin k → ℕ) (r : Fin d → Choices m) (s : Finset (Fin d)) (a : ℕ) (p : List ℕ) :
    (bundle n x r s 0 a p).sum v ≤ 1 := by
  have val (e) (he : e ∈ bundle n x r s 0 a p) : (x e).val = a := by
    simpa only [prefixProduct_zero, Nat.div_one] using (mem_filter.mp he).2.1
  by_cases ht : (bundle n x r s 0 a p).Nonempty
  · obtain ⟨e, he⟩ := ht
    apply le_trans _ (valid (x e))
    apply sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => (hv f).le)
    exact fun f hf => mem_filter.mpr ⟨mem_univ _, Fin.ext ((val f hf).trans (val e he).symm)⟩
  · simp [not_nonempty_iff_eq_empty.mp ht]

/-- A crossbar receives at most `C` units from each of its input ports. -/
theorem pool_mass (l : Fin k) (hn : 1 ≤ n l) (hv : ∀ e, 0 < v e) {C : ℚ} (hc : 0 ≤ C)
    (prev : ∀ b p, (bundle n x r s l.val b p).sum v ≤ C) (a : ℕ) (p : List ℕ) :
    (pool n x r s l a p).sum v ≤ (n l : ℚ) * C := by
  let T := pool n x r s l a p
  let f (e : Fin d) := (x e).val / prefixProduct n l.val
  let I := T.image f
  have key (e : Fin d) (he : e ∈ T) : f e / n l = a := by
    unfold f
    rw [Nat.div_div_eq_div_mul, ← prefixProduct_succ]
    exact (mem_filter.mp he).2.1
  have size : #I ≤ n l := by
    apply le_trans _ (card_range (n l)).le
    refine card_le_card_of_injOn (fun i => i % n l)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hn)) ?_
    intro i hi j hj eq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hj
    dsimp only at eq
    have h1 := Nat.mod_add_div (f e) (n l)
    have h2 := Nat.mod_add_div (f g) (n l)
    rw [key e he, eq] at h1
    rw [key g hg] at h2
    exact h1.symm.trans h2
  have port (b : ℕ) : (T.filter fun e => f e = b).sum v ≤ C := by
    apply le_trans _ (prev b p)
    apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => (hv e).le)
    intro e he
    obtain ⟨he, eq⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, eq, (mem_filter.mp he).2.2⟩
  have h := sum_le_card_nsmul I (fun b => (T.filter fun e => f e = b).sum v) C (fun b _ => port b)
  rw [sum_fiberwise_of_maps_to (fun e he => show f e ∈ I from mem_image_of_mem f he),
    nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) hc)

theorem Fits.pool_bound (fit : Fits n x v r s) (hn : ∀ l, 1 ≤ n l) (hv : ∀ e, 0 < v e)
    (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1)
    (l : Fin k) (a : ℕ) (p : List ℕ) : (pool n x r s l a p).sum v ≤ (n l : ℚ) := by
  rw [← mul_one (n l : ℚ)]
  apply pool_mass l (hn l) hv zero_le_one
  rcases l with ⟨_ | t, ht⟩
  · exact external_bundle hv valid n r s
  · exact fit ⟨t, by omega⟩

theorem split_pool (n : Fin k → ℕ) (x : Fin d → Fin N) (r : Fin d → Choices m)
    (s : Finset (Fin d)) (l : Fin k) (a : ℕ) (p : List ℕ) (j : Fin (m l)) :
    bundle n x r s (l.val + 1) a (p ++ [j.val]) =
      (pool n x r s l a p).filter fun e => r e l = j := by
  ext e
  simp only [bundle, pool, mem_filter, path_succ, ← List.concat_eq_append, List.concat_inj,
    Fin.ext_iff, and_assoc]

/-- Total load across the outgoing links of this switch. -/
theorem Fits.outgoing (fit : Fits n x v r s) (hn : ∀ l, 1 ≤ n l) (hv : ∀ e, 0 < v e)
    (valid : ∀ j, (univ.filter fun e => x e = j).sum v ≤ 1) (l : Fin k) (a : ℕ) (p : List ℕ) :
    ∑ j : Fin (m l), (bundle n x r s (l.val + 1) a (p ++ [j.val])).sum v ≤ (n l : ℚ) := by
  simp_rw [split_pool n x r s l a p]
  rw [sum_fiberwise]
  exact fit.pool_bound hn hv valid l a p

end MultirateClos
