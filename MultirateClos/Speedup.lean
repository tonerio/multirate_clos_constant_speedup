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

public import MultirateClos.Prefix
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.GeomSum

/-! Geometric rate bucketing with ratio `5 / 12` yields uniform link load at most
`12 / 5 + 2 * (12 / 7) = 204 / 35` across arbitrarily many stages and all radices `n ≥ 2`. -/

@[expose] public section

namespace MultirateClos

open Finset

variable {N m n k : ℕ}

theorem block_mass (x : Fin m → Fin N) (r : Fin m → ℚ)
    (valid : ∀ j, (univ.filter fun b => x b = j).sum r ≤ 1)
    (u a : ℕ) (hu : 0 < u) : (univ.filter fun b => (x b).val / u = a).sum r ≤ (u : ℚ) := by
  let s := univ.filter fun j : Fin N => j.val / u = a
  have size : #s ≤ u := by
    rw [← card_range u]
    refine card_le_card_of_injOn (fun i => i.val % u)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hu)) ?_
    intro i hi j hj e
    dsimp only at e
    have h1 := Nat.mod_add_div i.val u
    have h2 := Nat.mod_add_div j.val u
    rw [(mem_filter.mp hi).2] at h1
    rw [(mem_filter.mp hj).2] at h2
    exact Fin.ext (h1.symm.trans (by rw [e, h2]))
  have h := sum_le_card_nsmul s (fun j => (univ.filter fun b => x b = j).sum r) 1
    (fun j _ => valid j)
  rw [sum_fiberwise_eq_sum_filter, nsmul_eq_mul, mul_one] at h
  apply le_trans _ (show (#s : ℚ) ≤ (u : ℚ) by exact_mod_cast size)
  simpa only [s, mem_filter, mem_univ, true_and] using h

def weight (i : ℕ) : ℚ := (5 / 12 : ℚ) ^ i

theorem geometric (s : Finset ℕ) : s.sum weight ≤ 12 / 7 := by
  let z := s.sup id + 1
  have ss : s ⊆ range z := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply (sum_le_sum_of_subset_of_nonneg ss
    (fun i _ _ => show 0 ≤ weight i by unfold weight; positivity)).trans
  unfold weight
  linarith [geom_sum_mul_neg (5 / 12 : ℚ) z, show (0 : ℚ) ≤ (5 / 12) ^ z by positivity]

theorem bucket (x : ℚ) (h : 0 < x ∧ x ≤ 1) :
    ∃ i, x ≤ weight i ∧ weight i ≤ 12 / 5 * x := by
  obtain ⟨i, hl, hr⟩ := exists_nat_pow_near_of_lt_one h.1 h.2
    (show (0 : ℚ) < 5 / 12 by norm_num) (by norm_num)
  rw [pow_succ] at hl
  exact ⟨i, hr, by unfold weight; linarith⟩

theorem per_bucket (r : Fin m → ℚ) (w : Fin m → ℕ)
    (hw : ∀ a, r a ≤ weight (w a) ∧ weight (w a) ≤ 12 / 5 * r a)
    (s t : Finset (Fin m)) (i u : ℕ) (hu : 0 < u)
    (cnt : (#(t.filter fun b => w b = i) - 2) * u ≤ #(s.filter fun b => w b = i)) :
    (t.filter fun b => w b = i).sum r ≤
      (12 / 5) * (s.filter fun b => w b = i).sum r / (u : ℚ) + 2 * weight i := by
  let S := s.filter fun b => w b = i
  let T := t.filter fun b => w b = i
  have l : T.sum r ≤ (#T : ℚ) * weight i := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul T _ _
      (fun b hb => (hw b).1.trans_eq (congrArg weight (mem_filter.mp hb).2))
  have h : (#S : ℚ) * weight i ≤ 12 / 5 * S.sum r := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun b hb => (congrArg weight (mem_filter.mp hb).2.symm).trans_le (hw b).2
  have a : (#T : ℚ) ≤ ((#T - 2 : ℕ) : ℚ) + 2 := by exact_mod_cast (show #T ≤ #T - 2 + 2 by omega)
  have b : ((#T - 2 : ℕ) : ℚ) * (u : ℚ) ≤ (#S : ℚ) := by exact_mod_cast cnt
  have hn : 0 ≤ weight i := by unfold weight; positivity
  apply (l.trans (mul_le_mul_of_nonneg_right a hn)).trans
  rw [add_mul]
  apply add_le_add_left
  apply (le_div_iff₀ (by positivity : (0 : ℚ) < u)).mpr
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right b hn).trans h

theorem aggregate (r : Fin m → ℚ) (w : Fin m → ℕ)
    (hw : ∀ a, r a ≤ weight (w a) ∧ weight (w a) ≤ 12 / 5 * r a)
    (s t : Finset (Fin m)) (u : ℕ) (hu : 0 < u) (mass : s.sum r ≤ (u : ℚ))
    (cnt : ∀ i, (#(t.filter fun b => w b = i) - 2) * u ≤ #(s.filter fun b => w b = i)) :
    t.sum r ≤ 204 / 35 := by
  let W := univ.image w
  have hW (b : Fin m) : w b ∈ W := mem_image_of_mem w (mem_univ b)
  have sum := sum_le_sum (s := W) (fun i _ => per_bucket r w hw s t i u hu (cnt i))
  rw [sum_add_distrib, ← sum_div, ← mul_sum, ← mul_sum,
    sum_fiberwise_of_maps_to (fun b _ => hW b) r,
    sum_fiberwise_of_maps_to (fun b _ => hW b) r] at sum
  have hl : (12 / 5) * s.sum r / (u : ℚ) ≤ 12 / 5 :=
    (div_le_iff₀ (by positivity : (0 : ℚ) < u)).mpr
      (mul_le_mul_of_nonneg_left mass (by norm_num))
  linarith [geometric W]

theorem side {x : Fin m → Fin N} (r : Fin m → ℚ) (w : Fin m → ℕ)
    (hw : ∀ a, r a ≤ weight (w a) ∧ weight (w a) ≤ 12 / 5 * r a)
    (valid : ∀ j, (univ.filter fun b => x b = j).sum r ≤ 1)
    {rte : Fin m → Fin k → Fin n} (hn : 0 < n) (h : Bound x w rte k)
    (l : Fin k) (mid : Fin n) (sw : List (Fin n) × ℕ) :
    (univ.filter fun b => stageCrossbar (x b).val (rte b) l = sw ∧ rte b l = mid).sum r ≤
      204 / 35 := by
  rcases sw with ⟨p, a⟩
  apply aggregate r w hw _ _ _ (pow_pos hn (l.val + 1))
    (block_mass x r valid _ a (pow_pos hn _))
  intro i
  have hb := h (l.val + 1) l.isLt (n ^ (l.val + 1)) a i (p ++ [mid])
  simp only [group, filter_filter, subnetworkPath_succ _ _ l.isLt, ← List.concat_eq_append,
    List.concat_inj, stageCrossbar, Prod.mk.injEq, and_assoc, and_left_comm, and_comm] at hb ⊢
  exact hb

theorem explicit_speedup : RearrangeablyNonblocking (204 / 35) := by
  intro k n _ hn m x y r hr valid
  choose w hw using fun a => bucket (r a) (hr a)
  have hn' : 0 < n := by omega
  obtain ⟨rte, hx, hy⟩ := balanced_prefixes hn' x y w k le_rfl
  exact ⟨rte, fun l j sw =>
    ⟨side r w hw valid.1 hn' hx l j sw, side r w hw valid.2 hn' hy l j sw⟩⟩

end MultirateClos
