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

public import MultirateClos.Geometric

/-! Converting space to speed and vice versa. All parameters and estimates are rational.
Only the product of the choices already made matters at a link; local expansion by a
fixed factor greater than one is sufficient, but not necessary. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k inner : ℕ} {n m : Fin k → ℕ} {α B S q : ℚ}

theorem ProfileNonblocking.weaken (h : ProfileNonblocking n m inner B S) {B' S' : ℚ}
    (hr : B' ≤ B) (hs : S ≤ S') : ProfileNonblocking n m inner B' S' := by
  intro d x y v hv valid
  obtain ⟨r, ok⟩ := h d x y v (fun e => ⟨(hv e).1, (hv e).2.trans hr⟩) valid
  exact ⟨r, fun l a p => ⟨(ok l a p).1.trans hs, (ok l a p).2.trans hs⟩⟩

theorem prefix_mono (h : ∀ l, n l ≤ m l) (t : ℕ) : prefixProduct n t ≤ prefixProduct m t :=
  prod_le_prod fun i _ => h i

/-- Each stage may pay for the whole desired expansion, with preceding stages
merely non-contracting. -/
theorem stage_expansion (hα : 1 ≤ α) (h : ∀ l, α * (n l : ℚ) ≤ m l) : PrefixExpansion n m α := by
  have le (l : Fin k) : n l ≤ m l := by
    have step := (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℚ) (n l))).trans (h l)
    rw [one_mul] at step
    exact_mod_cast step
  intro l
  have prev : (prefixProduct n l.val : ℚ) ≤ prefixProduct m l.val := by
    exact_mod_cast prefix_mono le l.val
  rw [prefixProduct_succ, prefixProduct_succ, Nat.cast_mul, Nat.cast_mul, mul_left_comm]
  exact mul_le_mul prev (h l) (by have : 0 < α := lt_of_lt_of_le zero_lt_one hα; positivity)
    (by positivity)

theorem noncontracting (h : ∀ l, n l ≤ m l) : PrefixExpansion n m 1 := by
  intro l
  rw [one_mul]
  exact_mod_cast prefix_mono h _

/-- The original two-boundary-block estimate follows from the one-ceiling result. -/
theorem two_boundary_profile (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l)
    (hα : 0 < α) (exp : PrefixExpansion n m α) (hB : 0 < B) (hq : 0 < q) (hq' : q < 1) :
    ProfileNonblocking n m inner B (1 / α / q + 2 * B / (1 - q)) := by
  apply (profile_geometric hn hm hα exp hB hq hq').weaken le_rfl
  rw [div_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hq'.le))

/-- Explicit positive rational parameter `u`. Taking `u` down to the square root of
`B / α` gives the geometric envelope, without introducing irrational link capacities. -/
theorem optimized_profile (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l)
    (hα : 0 < α) (exp : PrefixExpansion n m α) (hB : 0 < B) {u : ℚ} (hu : 0 < u)
    (hub : B ≤ α * u ^ 2) : ProfileNonblocking n m inner B (1 / α + B + 2 * u) := by
  let t := 1 / (1 + α * u)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  apply (profile_geometric hn hm hα exp hB ht ht').weaken le_rfl
  have eq : 1 / (α * t) + B / (1 - t) = 1 / α + B + u + B / (α * u) := by
    unfold t
    have den : 1 - 1 / (1 + α * u) = α * u / (1 + α * u) := by field_simp; ring
    rw [den]
    field_simp
    ring
  rw [eq]
  have div : B / (α * u) ≤ u := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

/-- Unit capacity from *cumulative* expansion and an explicit rational inequality. -/
theorem unit_of_budget (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l)
    (hα : 0 < α) (exp : PrefixExpansion n m α) (hB : 0 < B) (hq : 0 < q) (hq' : q < 1)
    (h : 1 / (α * q) + B / (1 - q) ≤ 1) : ProfileNonblocking n m inner B 1 :=
  (profile_geometric hn hm hα exp hB hq hq').weaken le_rfl h

/-- Fourfold cumulative space suffices all the way to maximum rate one quarter. -/
theorem unit_four (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, 1 ≤ m l) (exp : PrefixExpansion n m 4)
    (hb : B ≤ 1 / 4) : ProfileNonblocking n m inner B 1 := by
  exact (profile_geometric hn hm (by norm_num) exp (B := 1 / 4) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)).weaken hb (by norm_num)

/-- The same integer expansion works for every depth, set of radices and inner size.
The stronger hypothesis-free-in-depth result here allows every maximum rate below one. -/
theorem unit_integer_expansion (hB : 0 < B) (hb : B < 1) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (n m : Fin k → ℕ) (inner : ℕ),
      (∀ l, 1 ≤ n l) → (∀ l, 1 ≤ m l) → PrefixExpansion n m C → ProfileNonblocking n m inner B 1 := by
  let u := (1 - B) / 3
  have hu : 0 < u := by unfold u; linarith
  have small : u ≤ 1 := by unfold u; linarith
  obtain ⟨C, hc⟩ := exists_nat_gt (1 / u ^ 2)
  have hc' : 0 < (C : ℚ) := lt_trans (by positivity) hc
  have pos : 0 < C := by exact_mod_cast hc'
  have big := (div_lt_iff₀ (by positivity : 0 < u ^ 2)).mp hc
  refine ⟨C, pos, ?_⟩
  intro k n m inner hn hm exp
  apply (optimized_profile hn hm hc' exp hB hu (hb.trans big).le).weaken le_rfl
  have inv : 1 / (C : ℚ) ≤ u ^ 2 := (div_le_iff₀ hc').mpr (by rw [mul_comm]; exact big.le)
  have eq : B + 3 * u = 1 := by unfold u; ring
  nlinarith [mul_le_mul_of_nonneg_left small hu.le]

/-- Uniform fluid limit: first choose the rate cap, then allow arbitrary depth and geometry. -/
theorem fluid_budget {ε : ℚ} (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (k : ℕ) (n m : Fin k → ℕ) (inner : ℕ) (B : ℚ),
      (∀ l, 1 ≤ n l) → (∀ l, 1 ≤ m l) → PrefixExpansion n m 1 → 0 < B → B ≤ δ →
      ProfileNonblocking n m inner B (1 + ε) := by
  let u := min 1 (ε / 3)
  have hu : 0 < u := lt_min zero_lt_one (by positivity)
  have small : u ≤ 1 := min_le_left _ _
  have sq : u ^ 2 ≤ u := by nlinarith [mul_le_mul_of_nonneg_left small hu.le]
  refine ⟨u ^ 2, by positivity, sq.trans small, ?_⟩
  intro k n m inner B hn hm exp hB hb
  apply (optimized_profile hn hm zero_lt_one exp hB hu (by simpa using hb)).weaken le_rfl
  have bound : u ≤ ε / 3 := min_le_right _ _
  linarith

end MultirateClos
