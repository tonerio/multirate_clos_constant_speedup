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

public import MultirateClos.Symmetric

/-! A longer rational charge certificate for rearrangeable routing. The extension
lemma adapts MultirateClos.price_step to give the second discount its own population
bound. All nominal prices and totals are checked in the kernel. -/

@[expose] public section
namespace MultirateClos.Upper
open Finset

variable {q a b x y A : ℚ}

private theorem extend {D E F : ℕ} (h : Priced q b A) (ha : 0 < a)
    (levels : b ≤ y ∧ y ≤ x ∧ x ≤ q * a)
    (occ : 1 ≤ ((D : ℚ) + 1) * x ∧ 1 ≤ ((E : ℚ) + 1) * y ∧ 1 ≤ ((F : ℚ) + 1) * b)
    (pay : (D : ℚ) * (q * a - x) ≤ q * (a - b) ∧
      (E : ℚ) * (q * a - y) ≤ 2 * (q * (a - b)) ∧ (F : ℚ) * (q * a - b) ≤ 3 * (q * (a - b))) :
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
      · apply rank_payment ly ya occ.2.1 _ hc
        simpa using pay.2.1
      · apply rank_payment (hp.pos 0) ba occ.2.2 _ hc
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

/-- The population limits at the three nontrivial thresholds. -/
abbrev Limits := ℕ × ℕ × ℕ

def nextPrice (q a : ℚ) (f : ℕ) : ℚ :=
  max (1 / (f + 1 : ℚ)) (q * a * (f - 3 : ℚ) / (f - 3 * q))

def first (q a b : ℚ) (d : ℕ) : ℚ := q * (a - (a - b) / d)
def second (q a b : ℚ) (e : ℕ) : ℚ := q * (a - 2 * (a - b) / e)

def checkRows (q a : ℚ) : List Limits → Bool
  | [] => decide (0 < a)
  | (d, e, f) :: rest =>
    let b := nextPrice q a f
    let x := first q a b d
    let y := second q a b e
    decide (0 < a ∧ (b ≤ y ∧ y ≤ x ∧ x ≤ q * a) ∧
      (1 ≤ ((d : ℚ) + 1) * x ∧ 1 ≤ ((e : ℚ) + 1) * y ∧ 1 ≤ ((f : ℚ) + 1) * b) ∧
      ((d : ℚ) * (q * a - x) ≤ q * (a - b) ∧
      (e : ℚ) * (q * a - y) ≤ 2 * (q * (a - b)) ∧
      (f : ℚ) * (q * a - b) ≤ 3 * (q * (a - b)))) && checkRows q b rest

def budget (q a : ℚ) : List Limits → ℚ
  | [] => q * (a / (1 - q))
  | (d, e, f) :: rest =>
    let b := nextPrice q a f
    q * a + first q a b d + second q a b e - 2 * b + budget q b rest

theorem checkRows_sound (hq : 0 < q) (hq' : q < 1) (l : List Limits)
    (h : checkRows q a l = true) : Priced q a (budget q a l) := by
  induction l generalizing a with
  | nil =>
    simp only [checkRows, decide_eq_true_eq] at h
    exact price_tail h hq hq'
  | cons s rest ih =>
    obtain ⟨d, e, f⟩ := s
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, levels, occ, pay⟩, tail⟩ := h
    exact extend (D := d) (E := e) (F := f) (ih tail) ha levels occ pay

/-- Population limits for the 34-row rational price certificate. -/
def rows : List Limits :=
  [(4, 5, 5),
   (9, 9, 9),
   (14, 15, 15),
   (23, 23, 23),
   (35, 35, 35),
   (52, 53, 53),
   (78, 78, 78),
   (115, 115, 116),
   (169, 170, 170),
   (248, 249, 249),
   (363, 364, 364),
   (532, 532, 532),
   (777, 777, 777),
   (1134, 1134, 1135),
   (1655, 1656, 1656),
   (2415, 2416, 2416),
   (3524, 3524, 3525),
   (5141, 5141, 5141),
   (7498, 7498, 7499),
   (10936, 10936, 10937),
   (15950, 15950, 15951),
   (23262, 23262, 23263),
   (33925, 33925, 33926),
   (49476, 49476, 49476),
   (72153, 72154, 72154),
   (105225, 105226, 105226),
   (153455, 153455, 153455),
   (223790, 223790, 223790),
   (326362, 326362, 326362),
   (475945, 475946, 475946),
   (694089, 694089, 694089),
   (1012214, 1012214, 1012215),
   (1476147, 1476147, 1476147),
   (2152716, 2152716, 2152716)]

theorem table : Priced (24 / 35) (1 / 3) (budget (24 / 35) (1 / 3) rows) := by
  apply checkRows_sound (by norm_num) (by norm_num)
  decide +kernel

/-- Includes the geometric continuation for arbitrarily small positive rates. -/
def capacity : ℚ := 1 / (24 / 35) + (7 / 6 + budget (24 / 35) (1 / 3) rows)

theorem profile {k inner : ℕ} {n m : Fin k → ℕ}
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) :
    ProfileNonblocking n m inner 1 capacity :=
  paid_profile table hn hm

theorem symmetric : RearrangeablyNonblocking capacity := by
  apply symmetric_of_profile
  intro k n _ hn
  exact profile (fun _ => le_trans (by decide : 1 ≤ 2) hn) (fun _ => le_rfl)

theorem capacity_lt : capacity < 32388369685 / 10000000000 := by decide +kernel

theorem symmetric_short : RearrangeablyNonblocking (32388369685 / 10000000000) :=
  symmetric.mono capacity_lt.le

/-! A separate obstruction for *arbitrary* PricePlan tables starting at 1/3.
The computer-assisted interval bound is much tighter, but this short analytic
certificate already excludes speedup three for this form of charging. -/

private theorem row_bound (row : PriceRow q a b x y) (hq : 0 < q) (hq' : q < 1)
    (ha : 0 < a) (small : a ≤ 1 / 3) (hb : 0 < b) :
    (287 / 50 * q - 3) * (a - b) ≤ q * (q * a + x + y - 2 * b) := by
  obtain ⟨by', yx, xa⟩ := row.levels
  have qa := mul_lt_of_lt_one_left ha hq'
  have ab : 0 ≤ a - b := by linarith
  have six (h : 6 * b < 1) : q * a ≤ (2 - q) * b := by
    have p := row.pack b 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) 6 (by norm_num; exact h)
    norm_num at p
    linarith
  rcases le_total q (2 / 3) with lo | hi
  · have size : q * a ≤ (2 - q) * b := by
      by_cases h : 6 * b < 1
      · exact six h
      · linarith [mul_le_mul_of_nonneg_left small hq.le,
          mul_le_mul_of_nonneg_right lo hb.le]
    have poly : 2 * (1 - q) * (287 / 50 * q - 3) ≤ (2 - q) * q ^ 2 := by
      nlinarith [sq_nonneg (q - 2 / 3), mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg q)]
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (1 - q) by linarith)
    have slack : 0 ≤ q * (x + y - 2 * b) :=
      mul_nonneg hq.le (by linarith)
    linarith only [mul_le_mul_of_nonneg_right poly ab,
      mul_le_mul_of_nonneg_left size (sq_nonneg q),
      mul_nonneg (sub_nonneg.mpr hq'.le) slack]
  · have half : a ≤ 2 * b := by
      by_cases h : 6 * b < 1
      · linarith [six h, mul_le_mul_of_nonneg_right hi ha.le,
          mul_le_mul_of_nonneg_right hi hb.le]
      · linarith
    have p := row.pack x 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) 3 (by norm_num; linarith)
    have r := row.pack y 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) 3 (by norm_num; linarith)
    norm_num at p r
    have slope : (5 * q - 2) * (a - b) ≤ q * a + x + y - 2 * b := by
      linarith only [p, r, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr half)]
    have poly : 287 / 50 * q - 3 ≤ q * (5 * q - 2) := by
      nlinarith [sq_nonneg (q - 387 / 500)]
    linarith only [mul_le_mul_of_nonneg_right poly ab, mul_le_mul_of_nonneg_left slope hq.le]

/-- A limitation of the baseline accounting rule, independent of its number of rows. -/
theorem pricePlan_barrier (h : Priced q (1 / 3) A) :
    77 / 25 ≤ 1 / q + (7 / 6 + A) := by
  obtain ⟨P, X, Y, hp, start⟩ := h
  obtain ⟨hq, hq'⟩ := hp.ratio
  have small (i : ℕ) : P i ≤ 1 / 3 := by
    induction i with
    | zero => exact start.le
    | succ i ih =>
      exact (hp.decay i).trans ((mul_le_of_le_one_left (hp.pos i).le hq'.le).trans ih)
  let C := 287 / 50 * q - 3
  have accum (n : ℕ) : C * (P 0 - P n) ≤
      q * ∑ i ∈ range n, (q * P i + X i + Y i - 2 * P (i + 1)) := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ, mul_add]
      have step := row_bound (hp.row i) hq hq' (hp.pos i) (small i) (hp.pos (i+1))
      change C * _ ≤ _ at step
      linarith only [step, ih]
  have bound : C * P 0 ≤ q * A := by
    by_contra! bad
    have pos : 0 < C * P 0 - q * A := by linarith
    obtain ⟨i, hlow, _⟩ := hp.interval (show 0 < (C * P 0 - q * A) / 3 by positivity)
    have c : C ≤ 3 := by unfold C; linarith
    linarith only [accum (i+1), hlow, mul_le_mul_of_nonneg_right c (hp.pos (i+1)).le,
      mul_le_mul_of_nonneg_left (hp.budget (i+1)) hq.le]
  rw [start] at bound
  unfold C at bound
  apply le_of_mul_le_mul_right _ hq
  rw [add_mul, div_mul_cancel₀ _ hq.ne']
  linarith only [bound]

end MultirateClos.Upper
