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

public import MultirateClos.Expansion

/-! The converse space estimate. Even arbitrarily small positive rates can saturate
all external ports. A fixed positive per-stage ratio below one is not a uniform
lower bound on the cumulative ratio. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k d inner : ℕ} {n m : Fin k → ℕ} {B S : ℚ}

theorem path_count (r : Fin d → Choices m) (t : ℕ) (ht : t ≤ k) :
    #(univ.image fun e => path (r e) t) ≤ prefixProduct m t := by
  induction t with
  | zero =>
    rw [prefixProduct_zero]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := mem_image.mp ha
    obtain ⟨_, _, rfl⟩ := mem_image.mp hb
    rfl
  | succ t ih =>
    let l : Fin k := ⟨t, ht⟩
    let f (s : List ℕ × Fin (m l)) := s.1 ++ [s.2.val]
    have sub : (univ.image fun e => path (r e) (t + 1)) ⊆
        ((univ.image fun e => path (r e) t) ×ˢ univ).image f := by
      intro p hp
      obtain ⟨e, _, rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨(path (r e) t, r e l),
        mem_product.mpr ⟨mem_image_of_mem _ (mem_univ e), mem_univ _⟩, (path_succ _ l).symm⟩
    apply ((card_le_card sub).trans card_image_le).trans
    rw [card_product, card_fin, prefixProduct_succ m l]
    exact Nat.mul_le_mul_right _ (ih (by omega))

/-- Saturate the first `U` ports with `D` parallel demands of rate `1/D` each. -/
theorem saturated_ports {U N D : ℕ} (size : U ≤ N) (hd : (0 : ℚ) < D) :
    ∃ x : Fin (U * D) → Fin N, (∀ e, (x e).val < U) ∧
      PortAdmissible x x (fun _ => 1 / (D : ℚ)) := by
  let g : Fin (U * D) ≃ Fin U × Fin D := finProdFinEquiv.symm
  let x (e : Fin (U * D)) := Fin.castLE size (g e).1
  have valid (j : Fin N) : (univ.filter fun e => x e = j).sum (fun _ => 1 / (D : ℚ)) ≤ 1 := by
    have size' : #(univ.filter fun e => x e = j) ≤ D := by
      apply le_trans _ (card_fin D).le
      apply card_le_card_of_injOn (fun e => (g e).2) (fun _ _ => mem_univ _)
      intro a ha b hb eq
      apply g.injective
      exact Prod.ext (Fin.castLE_inj.mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)) eq
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_one hd]
    exact_mod_cast size'
  exact ⟨x, fun e => (g e).1.isLt, valid, valid⟩

/-- A cut bound at *every* level, for every strictly positive maximum rate. -/
theorem profile_cut (hi : 1 ≤ inner) (hn : ∀ l, 1 ≤ n l) (hB : 0 < B)
    (h : ProfileNonblocking n m inner B S) (l : Fin k) :
    (prefixProduct n (l.val + 1) : ℚ) ≤ prefixProduct m (l.val + 1) * S := by
  let U := prefixProduct n (l.val + 1)
  have total : prefixProduct n k = ∏ i, n i := by simp [prefixProduct]
  have size : U ≤ inner * ∏ i, n i := by
    rw [← total]
    exact (Nat.le_of_dvd (prefixProduct_pos hn k) (prefixProduct_dvd n l.isLt)).trans
      (Nat.le_mul_of_pos_left _ hi)
  obtain ⟨D, hd⟩ := exists_nat_gt (1 / B)
  have hd' : (0 : ℚ) < D := lt_trans (by positivity) hd
  obtain ⟨x, small, valid⟩ := saturated_ports size hd'
  let v (_ : Fin (U * D)) := 1 / (D : ℚ)
  obtain ⟨r, ok⟩ := h _ x x v (fun _ => ⟨by unfold v; positivity, (one_div_le hd' hB).mpr hd.le⟩) valid
  let f (e : Fin (U * D)) := path (r e) (l.val + 1)
  let W := univ.image f
  have line (p : List ℕ) : (univ.filter fun e => f e = p).sum v ≤ S := by
    have eq : link n x r l 0 p = (univ.filter fun e => f e = p) := by
      ext e
      have he : (x e).val / prefixProduct n (l.val + 1) = 0 := Nat.div_eq_of_lt (small e)
      simp only [link, f, mem_filter, he, true_and]
    rw [← eq]
    exact (ok l 0 p).1
  have pos : 0 ≤ S := (sum_nonneg (fun _ _ => show 0 ≤ 1 / (D : ℚ) by positivity)).trans (line [])
  have bound := sum_le_card_nsmul W (fun p => (univ.filter fun e => f e = p).sum v)
    S (fun p _ => line p)
  rw [sum_fiberwise_of_maps_to (fun e _ => show f e ∈ W from mem_image_of_mem _ (mem_univ e)) v,
    nsmul_eq_mul] at bound
  have mass : univ.sum v = (U : ℚ) := by
    unfold v
    rw [sum_const, card_fin, nsmul_eq_mul, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hd'.ne', mul_one]
  rw [mass] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (path_count r _ l.isLt)) pos)

/-- For any fixed ratio below one even constant radices can defeat any proposed
speedup. The final prefix alone already witnesses the obstruction. -/
theorem contraction_obstruction {α : ℚ} (ha : α < 1) (hB : 0 < B) (S : ℚ) :
    ∃ k n m : ℕ, 1 ≤ k ∧ 2 ≤ n ∧ 1 ≤ m ∧ α * (n : ℚ) ≤ m ∧
      ¬ProfileNonblocking (fun _ : Fin k => n) (fun _ => m) 1 B S := by
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / (1 - α))
  have ht' := (div_lt_iff₀ (sub_pos.mpr ha)).mp ht
  have hpos : 0 < (t : ℚ) := lt_trans (div_pos zero_lt_one (sub_pos.mpr ha)) ht
  have pos : 0 < t := by exact_mod_cast hpos
  have ratio : 1 < ((t + 1 : ℕ) : ℚ) / t := (one_lt_div hpos).mpr (by norm_num)
  obtain ⟨k, big⟩ := pow_unbounded_of_one_lt (max 1 S) ratio
  have hk : 1 ≤ k := by
    by_contra! no
    rw [show k = 0 by omega, pow_zero] at big
    exact (not_lt_of_ge (le_max_left _ _)) big
  refine ⟨k, t + 1, t, hk, by omega, pos, ?_, ?_⟩
  · push_cast
    nlinarith
  · intro route
    let l : Fin k := ⟨k - 1, by omega⟩
    have bound := profile_cut (by decide : 1 ≤ 1) (fun _ => by omega) hB route l
    have eq : l.val + 1 = k := by dsimp [l]; omega
    rw [eq, prefixProduct_const _ _ _ le_rfl, prefixProduct_const _ _ _ le_rfl,
      Nat.cast_pow, Nat.cast_pow, mul_comm] at bound
    rw [div_pow] at big
    exact (not_lt_of_ge (((div_le_iff₀ (pow_pos hpos k)).mpr bound).trans (le_max_right _ _))) big

end MultirateClos
