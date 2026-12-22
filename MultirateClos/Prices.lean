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

/-! A finite rational price certificate followed by a geometric tail. At a transition
`a → b`, at most three requests per external port may move down one class. Their
ordered heights are at most `q*a`, `x`, `y`. The packing tests use the number of
requests *strictly above each threshold*, not the total size of the port. -/

@[expose] public section
namespace MultirateClos
open Finset

/-- Threshold and integer rank for a promotion from price `a` to `b`. -/
def Tier (q a b x y θ : ℚ) (j : ℕ) : Prop :=
  (θ = q * a ∧ j = 0) ∨ (θ = x ∧ j = 1) ∨ (θ = y ∧ j = 2) ∨ (θ = b ∧ j = 3)

/-- When a rank is tight, its `j` discounts pay the worst possible overcharge of
all `c` requests above that threshold. -/
structure PriceRow (q a b x y : ℚ) : Prop where
  levels : b ≤ y ∧ y ≤ x ∧ x ≤ q * a
  pack : ∀ θ j, Tier q a b x y θ j → ∀ c : ℕ, (c : ℚ) * θ < 1 →
    (c : ℚ) * (q * a - θ) ≤ (j : ℚ) * (q * (a - b))

/-- `P` lists nominal prices. `X,Y` are the middle rank thresholds at each step.
The budget is a finite-prefix bound and requires no convergence assumptions. -/
structure PricePlan (q : ℚ) (P X Y : ℕ → ℚ) (A : ℚ) : Prop where
  ratio : 0 < q ∧ q < 1
  pos : ∀ i, 0 < P i
  row : ∀ i, PriceRow q (P i) (P (i + 1)) (X i) (Y i)
  budget : ∀ n, (∑ i ∈ range n, (q * P i + X i + Y i - 2 * P (i + 1))) ≤ A

variable {P X Y : ℕ → ℚ} {q A a b x y θ : ℚ}

theorem PricePlan.decay (h : PricePlan q P X Y A) (i : ℕ) : P (i + 1) ≤ q * P i := by
  obtain ⟨l, m, u⟩ := (h.row i).levels
  exact l.trans (m.trans u)

theorem PricePlan.interval (h : PricePlan q P X Y A) {v : ℚ} (hv : 0 < v) :
    ∃ i, P (i + 1) < v ∧ (i = 0 ∨ v ≤ P i) := by
  have bound (i : ℕ) : P (i + 1) ≤ q ^ i * P 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (h.decay _).trans (mul_le_mul_of_nonneg_left ih h.ratio.1.le)
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (div_pos hv (h.pos 1)) h.ratio.2
  have ex : ∃ i, P (i + 1) < v := ⟨i, (bound i).trans_lt ((lt_div_iff₀ (h.pos 1)).mp hi)⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  by_cases hz : Nat.find ex = 0
  · exact Or.inl hz
  have gt := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)] at gt
  exact Or.inr (le_of_not_gt gt)

theorem rank_payment {D j : ℕ} (hθ : 0 < θ) (top : θ ≤ q * a) (occ : 1 ≤ ((D : ℚ) + 1) * θ)
    (pay : (D : ℚ) * (q * a - θ) ≤ (j : ℚ) * (q * (a - b))) {c : ℕ} (hc : (c : ℚ) * θ < 1) :
    (c : ℚ) * (q * a - θ) ≤ (j : ℚ) * (q * (a - b)) := by
  have le : c ≤ D := by
    by_contra! bad
    have cast : (D : ℚ) + 1 ≤ c := by exact_mod_cast bad
    exact (not_lt_of_ge (occ.trans (mul_le_mul_of_nonneg_right cast hθ.le))) hc
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (sub_nonneg.mpr top)).trans pay

/-- Existence form for building a table backwards. -/
def Priced (q a A : ℚ) : Prop := ∃ P X Y, PricePlan q P X Y A ∧ P 0 = a

theorem price_tail (ha : 0 < a) (hq : 0 < q) (hq' : q < 1) : Priced q a (q * (a / (1 - q))) := by
  let P := scale a q
  have step (i : ℕ) : P (i + 1) = q * P i := by unfold P scale; rw [pow_succ]; ring
  have pos (i) : 0 < P i := by unfold P scale; positivity
  refine ⟨P, fun i => q * P i, fun i => q * P i, ⟨⟨hq, hq'⟩, pos, ?_, ?_⟩, by simp [P, scale]⟩
  · intro i
    rw [step]
    refine ⟨⟨le_rfl, le_rfl, le_rfl⟩, ?_⟩
    intro θ j h c _
    have eq : θ = q * P i := by rcases h with h | h | h | h <;> exact h.1
    rw [eq, sub_self, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hq.le
      (sub_nonneg.mpr (mul_le_of_le_one_left (pos i).le hq'.le)))
  · intro n
    have eq (i) : q * P i + q * P i + q * P i - 2 * P (i + 1) = q * P i := by rw [step]; ring
    simp_rw [eq]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (scale_sum ha hq hq' _) hq.le

theorem price_step {D E : ℕ} (h : Priced q b A) (ha : 0 < a)
    (levels : b ≤ y ∧ y ≤ x ∧ x ≤ q * a)
    (occ : 1 ≤ ((D : ℚ) + 1) * x ∧ 1 ≤ ((E : ℚ) + 1) * b)
    (pay : (D : ℚ) * (q * a - x) ≤ q * (a - b) ∧
      (E : ℚ) * (q * a - y) ≤ 2 * (q * (a - b)) ∧ (E : ℚ) * (q * a - b) ≤ 3 * (q * (a - b))) :
    Priced q a (q * a + x + y - 2 * b + A) := by
  obtain ⟨P, X, Y, hp, rfl⟩ := h
  let cons (z : ℚ) (Z : ℕ → ℚ) (i : ℕ) : ℚ := Nat.casesOn i z Z
  have eq (z : ℚ) (Z : ℕ → ℚ) (i : ℕ) : cons z Z (i + 1) = Z i := rfl
  have zero (z : ℚ) (Z : ℕ → ℚ) : cons z Z 0 = z := rfl
  obtain ⟨by', yx, xa⟩ := levels
  have ly := (hp.pos 0).trans_le by'
  have ya := yx.trans xa
  have ba := by'.trans ya
  refine ⟨cons a P, cons x X, cons y Y, ⟨hp.ratio, ?_, ?_, ?_⟩, rfl⟩
  · rintro (_ | i)
    · exact ha
    · exact hp.pos i
  · rintro (_ | i)
    · change PriceRow q a (P 0) x y
      refine ⟨⟨by', yx, xa⟩, ?_⟩
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) c hc
      · simp
      · apply rank_payment (ly.trans_le yx) xa occ.1 _ hc
        simpa using pay.1
      · have size := occ.2.trans (mul_le_mul_of_nonneg_left by' (by positivity))
        apply rank_payment ly ya size _ hc
        simpa using pay.2.1
      · apply rank_payment (hp.pos 0) ba occ.2 _ hc
        simpa using pay.2.2
    · exact hp.row i
  · have cost : 0 ≤ q * a + x + y - 2 * P 0 := by linarith [hp.pos 0]
    rintro (_ | n)
    · have hA := hp.budget 0
      simp only [range_zero, sum_empty] at hA ⊢
      exact add_nonneg cost hA
    · rw [sum_range_succ', add_comm]
      simp only [eq, zero]
      exact add_le_add_right (hp.budget n) _

/-- The five price transitions and the closed geometric remainder. The unrounded
budget for all non-head classes together is slightly less than `123/200`. -/
theorem price_certificate : Priced (24 / 35) (1 / 3) (1035653881 / 1684752300) := by
  have h₅ := price_tail (a := 1 / 36) (q := 24 / 35) (by norm_num) (by norm_num) (by norm_num)
  have h₄ := price_step (D := 35) (E := 35) (a := 1 / 24) (x := 104 / 3675) (y := 103 / 3675)
    h₅ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := price_step (D := 23) (E := 23) (a := 48 / 755) (x := 26099 / 607775) (y := 25702 / 607775)
    h₄ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := price_step (D := 15) (E := 15) (a := 1 / 10) (x := 1768 / 26425) (y := 1724 / 26425)
    h₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := price_step (D := 9) (E := 9) (a := 1 / 6) (x := 172 / 1575) (y := 164 / 1575)
    h₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨P, X, Y, hp, start⟩ := price_step (D := 4) (E := 5) (a := 1 / 3) (x := 1 / 5)
    (y := 32 / 175) h₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, X, Y, ⟨hp.ratio, hp.pos, hp.row, fun n => (hp.budget n).trans (by norm_num)⟩, start⟩

end MultirateClos
