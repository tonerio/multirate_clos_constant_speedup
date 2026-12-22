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

public import MultirateClos.Cuts

/-! Exact family-level criteria. A collection of profiles has a finite uniform speedup
iff its prefix expansion is bounded away from zero. The corresponding cut constant is
also the uniform small-rate limit. -/

@[expose] public section
namespace MultirateClos

variable {F : (k : ℕ) → (Fin k → ℕ) → (Fin k → ℕ) → ℕ → Prop}

/-- A uniformity statement includes the inner size as well as all the stage data. -/
theorem bounded_iff (valid : ∀ k n m i, F k n m i → 1 ≤ i ∧ (∀ l, 1 ≤ n l) ∧ (∀ l, 1 ≤ m l))
    {B : ℚ} (hB : 0 < B) :
    (∃ S : ℚ, 1 ≤ S ∧ ∀ k n m i, F k n m i → ProfileNonblocking n m i B S) ↔
    (∃ α : ℚ, 0 < α ∧ ∀ k n m i, F k n m i → PrefixExpansion n m α) := by
  constructor
  · rintro ⟨S, hS, h⟩
    have hs : 0 < S := zero_lt_one.trans_le hS
    refine ⟨1 / S, by positivity, ?_⟩
    intro k n m i f l
    obtain ⟨hi, hn, _⟩ := valid k n m i f
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hs]
    exact profile_cut hi hn hB (h k n m i f) l
  · rintro ⟨a, ha, h⟩
    let S := 1 / (a * (1 / 2)) + B / (1 - 1 / 2)
    refine ⟨max 1 S, le_max_left _ _, ?_⟩
    intro k n m i f
    obtain ⟨_, hn, hm⟩ := valid k n m i f
    exact (profile_geometric hn hm ha (h k n m i f) hB (q := 1 / 2) (by norm_num)
      (by norm_num)).weaken le_rfl (le_max_right _ _)

/-- At every prescribed positive limiting capacity, the cut inequalities are necessary
and sufficient for a uniform small-rate theorem. -/
theorem fluid_iff (valid : ∀ k n m i, F k n m i → 1 ≤ i ∧ (∀ l, 1 ≤ n l) ∧ (∀ l, 1 ≤ m l))
    {C : ℚ} (hc : 0 < C) :
    (∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ k n m i, F k n m i → ProfileNonblocking n m i δ (C + ε)) ↔
    (∀ k n m i, F k n m i → PrefixExpansion n m (1 / C)) := by
  constructor
  · intro h k n m i f l
    obtain ⟨hi, hn, hm⟩ := valid k n m i f
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc]
    let U : ℚ := prefixProduct n (l.val + 1)
    let M : ℚ := prefixProduct m (l.val + 1)
    change U ≤ M * C
    by_contra! bad
    have pos : 0 < M := Nat.cast_pos.mpr (prefixProduct_pos hm (l.val + 1))
    let ε := (U - M * C) / (2 * M)
    have he : 0 < ε := div_pos (sub_pos.mpr bad) (by positivity)
    obtain ⟨δ, hd, _, route⟩ := h ε he
    have cut : U ≤ M * (C + ε) := profile_cut hi hn hd (route k n m i f) l
    have eq : M * ε = (U - M * C) / 2 := by unfold ε; field_simp
    linarith
  · intro h ε he
    let u := ε / 3
    have hu : 0 < u := by unfold u; positivity
    have ha : 0 < 1 / C := by positivity
    let δ := min 1 (min u (1 / C * u ^ 2))
    have hd : 0 < δ := lt_min zero_lt_one (lt_min hu (by positivity))
    have bound : δ ≤ min u (1 / C * u ^ 2) := min_le_right _ _
    refine ⟨δ, hd, min_le_left _ _, ?_⟩
    intro k n m i f
    obtain ⟨_, hn, hm⟩ := valid k n m i f
    apply (optimized_profile hn hm ha (h k n m i f) hd hu (bound.trans (min_le_right _ _))).weaken le_rfl
    rw [one_div_one_div]
    have le : δ ≤ ε / 3 := bound.trans (min_le_left _ _)
    unfold u
    linarith

end MultirateClos
