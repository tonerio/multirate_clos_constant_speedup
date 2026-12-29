/-
Copyright 2026 tonerio.
Licensed under the Apache License, Version 2.0 (see LICENSE).
SPDX-License-Identifier: Apache-2.0
-/
module

public import MultirateClos.Symmetric

/-!
# Integer link tests for price discounts of unbounded rank

Prices start at one third. A row may specify a separate threshold at every
rank. The link test retains the strict weighted integer budget, the local
population cut and the harmonic cap on every rank. Its lower bound is a
statement about the test alone.
-/

@[expose] public section
namespace Frontier.NewTiers
open Finset MultirateClos

abbrev Prices := ℕ → ℚ
abbrev Heights := ℕ → ℕ → ℚ

/-- H i j is the raw cap on rank j+1 of label i. The payment test is
imposed for every population that can lie strictly above it. -/
structure Plan (q : ℚ) (P : Prices) (H : Heights) : Prop where
  ratio : 0 < q ∧ q < 1
  start : P 0 = 1/3
  pos : ∀ i, 0 < P i
  head : ∀ j, H 0 j = 1
  levels : ∀ i j, P (i+1) ≤ H (i+1) j ∧ H (i+1) j ≤ q * P i
  pack : ∀ i j (c : ℕ), (c : ℚ) * H (i+1) j < 1 →
    (c : ℚ) * (q * P i - H (i+1) j) ≤ (j : ℚ) * (q * (P i - P (i+1)))

def height (H : Heights) (i j : ℕ) : ℚ := min (H i j) (1 / ((j : ℚ)+1))
def load (H : Heights) (i k : ℕ) := ∑ j ∈ range (k+1), height H i j
def fee (P : Prices) (i k : ℕ) := (k : ℚ) * P i
def gain (P : Prices) (H : Heights) (i k : ℕ) := load H i k - fee P i k

def Fits (P : Prices) (i k : ℕ) : Prop := ((k : ℚ)+1) * P (i+1) < 1

def Joint (q : ℚ) (P : Prices) (H : Heights) (S : ℚ) : Prop :=
  ∀ (I : Finset ℕ) (k : ℕ → ℕ), (∀ i ∈ I, Fits P i (k i)) →
    (∑ i ∈ I, fee P i (k i)) < 1/q → (∑ i ∈ I, load H i (k i)) ≤ S

def Completed (q : ℚ) (P : Prices) (H : Heights) (S : ℚ) : Prop :=
  ∀ (I : Finset ℕ) (k : ℕ → ℕ), (∀ i ∈ I, Fits P i (k i)) →
    (∑ i ∈ I, fee P i (k i)) < 1/q → 1/q + (∑ i ∈ I, gain P H i (k i)) ≤ S

variable {q S : ℚ} {P : Prices} {H : Heights}

theorem Plan.down (p : Plan q P H) (i : ℕ) : P (i+1) ≤ q * P i :=
  (p.levels i 0).1.trans (p.levels i 0).2

theorem Plan.dec (p : Plan q P H) (i : ℕ) : P (i+1) < P i :=
  (p.down i).trans_lt (mul_lt_of_lt_one_left (p.pos i) p.ratio.2)

theorem Plan.small (p : Plan q P H) (i : ℕ) : P i ≤ 1/3 := by
  induction i with
  | zero => exact p.start.le
  | succ i ih => exact (p.dec i).le.trans ih

theorem Plan.vanish (p : Plan q P H) (N : ℕ) {ε : ℚ} (e : 0 < ε) :
    ∃ i, N ≤ i ∧ P i < ε := by
  have bd (j : ℕ) : P (N+j) ≤ q^j * P N := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (p.down _).trans (mul_le_mul_of_nonneg_left ih p.ratio.1.le)
  obtain ⟨j, h⟩ := exists_pow_lt_of_lt_one (div_pos e (p.pos N)) p.ratio.2
  exact ⟨N+j, by omega, (bd j).trans_lt ((lt_div_iff₀ (p.pos N)).mp h)⟩

theorem Plan.base (p : Plan q P H) (i j : ℕ) : P i ≤ H i j := by
  cases i with
  | zero => rw [p.head, p.start]; norm_num
  | succ i => exact (p.levels _ _).1

private theorem fill (p : Plan q P H) (N : ℕ) {r ε : ℚ} (pos : 0 < r)
    (half : r ≤ 1/2) (err : 0 < ε) :
    ∃ i k, N ≤ i ∧ Fits P i k ∧ fee P i k < r ∧ r - ε ≤ fee P i k ∧ fee P i k ≤ load H i k := by
  obtain ⟨i, big, small⟩ := p.vanish N err
  obtain ⟨d, hd⟩ := exists_nat_gt (r / P i)
  have ex : ∃ k : ℕ, r ≤ (k : ℚ) * P i := ⟨d, ((div_lt_iff₀ (p.pos i)).mp hd).le⟩
  let k := Nat.find ex - 1
  have hk : k + 1 = Nat.find ex := by
    have nz : Nat.find ex ≠ 0 := by
      intro z
      have h := Nat.find_spec ex
      rw [z, Nat.cast_zero, zero_mul] at h
      exact pos.not_ge h
    unfold k
    omega
  have lo : (k : ℚ) * P i < r := lt_of_not_ge (Nat.find_min ex (m := k) (by omega))
  have hi : r ≤ ((k : ℚ)+1) * P i := by
    rw [← Nat.cast_add_one, hk]
    exact Nat.find_spec ex
  have more : ((k : ℚ)+1) * P i < 1 := by linarith [p.small i]
  refine ⟨i, k, big, ?_, lo, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (p.dec i).le (by positivity : 0 ≤ (k : ℚ)+1)).trans_lt more
  · unfold fee; linarith
  · have caps (j : ℕ) (hj : j ∈ range (k+1)) : P i ≤ height H i j := by
      refine le_min (p.base i j) ((le_div_iff₀ (by positivity)).mpr ?_)
      have le : (j : ℚ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
      nlinarith [p.pos i]
    have h := sum_le_sum caps
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one] at h
    exact lo.le.trans (hi.trans h)

/-- Any residual budget can be approached with finitely many fresh labels,
even with the population and harmonic restrictions. -/
theorem joint_iff_completed (p : Plan q P H) : Joint q P H S ↔ Completed q P H S := by
  constructor
  · intro h
    have extend (d : ℕ) (I : Finset ℕ) (k : ℕ → ℕ) (fit : ∀ i ∈ I, Fits P i (k i))
        (room : (∑ i ∈ I, fee P i (k i)) < 1/q)
        (bound : 1/q - (∑ i ∈ I, fee P i (k i)) ≤ (d : ℚ)/4) :
        1/q + (∑ i ∈ I, gain P H i (k i)) ≤ S := by
      induction d generalizing I k with
      | zero => rw [Nat.cast_zero, zero_div] at bound; linarith
      | succ d ih =>
        let r := 1/q - ∑ i ∈ I, fee P i (k i)
        have pos : 0 < r := sub_pos.mpr room
        push_cast at bound
        by_cases half : r ≤ 1/2
        · by_contra! bad
          unfold gain at bad
          rw [sum_sub_distrib] at bad
          have e : 0 < (r + (∑ i ∈ I, load H i (k i)) - S)/2 := by unfold r; linarith
          obtain ⟨i, t, big, ft, cost, val, over⟩ := fill p (I.sup id + 1) pos half e
          have out : i ∉ I := fun hi => Nat.not_lt_of_ge (le_sup (f := id) hi) big
          let k' := Function.update k i t
          have same (j) (hj : j ∈ I) : k' j = k j :=
            Function.update_of_ne (show j ≠ i from fun eq => out (eq ▸ hj)) _ _
          have ok : ∀ j ∈ insert i I, Fits P j (k' j) := by
            intro j hj
            rcases mem_insert.mp hj with rfl | m
            · simpa [k'] using ft
            · rw [same j m]; exact fit j m
          have bz := h (insert i I) k' ok
          rw [sum_insert out, sum_insert out, show k' i = t by simp [k'],
            sum_congr (s₂ := I) (f := fun j => fee P j (k' j)) (g := fun j => fee P j (k j)) rfl (fun j hj => by rw [same j hj]),
            sum_congr (s₂ := I) (f := fun j => load H j (k' j)) (g := fun j => load H j (k j)) rfl (fun j hj => by rw [same j hj])] at bz
          unfold r at cost val
          linarith [bz (by linarith)]
        · have cut : (1/2 : ℚ) < r := lt_of_not_ge half
          obtain ⟨u, z, huge, fits, up, low, paid⟩ :=
            fill p (I.sup id + 1) (by norm_num : (0:ℚ) < 1/2) le_rfl (by norm_num : (0:ℚ) < 1/4)
          have good : 0 ≤ gain P H u z := sub_nonneg.mpr paid
          have out : u ∉ I := fun hu => Nat.not_lt_of_ge (le_sup (f := id) hu) huge
          let k' := Function.update k u z
          have same (j) (hj : j ∈ I) : k' j = k j :=
            Function.update_of_ne (show j ≠ u from fun eq => out (eq ▸ hj)) _ _
          have ok : ∀ j ∈ insert u I, Fits P j (k' j) := by
            intro j hj
            rcases mem_insert.mp hj with rfl | m
            · simpa [k'] using fits
            · rw [same j m]; exact fit j m
          have bz := ih (insert u I) k' ok
          simp only [sum_insert out, show k' u = z by simp [k']] at bz
          rw [sum_congr (s₂ := I) (f := fun j => fee P j (k' j)) (g := fun j => fee P j (k j)) rfl (fun j hj => by rw [same j hj]),
            sum_congr (s₂ := I) (f := fun j => gain P H j (k' j)) (g := fun j => gain P H j (k j)) rfl (fun j hj => by rw [same j hj])] at bz
          unfold r at cut
          linarith [bz (by linarith) (by linarith)]
    intro I k fit room
    obtain ⟨d, hd⟩ := exists_nat_gt (4 * (1/q - ∑ i ∈ I, fee P i (k i)))
    exact extend d I k fit room (by linarith)
  · intro h I k fit room
    have v := h I k fit room
    unfold gain at v
    rw [sum_sub_distrib] at v
    linarith

/-- One population test and harmonic clipping at the same rank. -/
private theorem test (p : Plan q P H) (i j c : ℕ) (hj : j < c) :
    min 1 ((c : ℚ) * (q * P i) - j * (q * (P i - P (i+1)))) ≤
    (c : ℚ) * height H (i+1) j := by
  have cp : 0 ≤ (c : ℚ) := by positivity
  rw [height, mul_min_of_nonneg _ _ cp]
  apply le_min
  · rcases lt_or_ge ((c : ℚ)*H (i+1) j) 1 with lo | hi
    · apply (min_le_right _ _).trans
      linarith only [p.pack i j c lo]
    · exact (min_le_left _ _).trans hi
  · apply (min_le_left _ _).trans
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, mul_one]
    exact_mod_cast hj

private theorem linear (p : Plan q P H) (i j c : ℕ) (hj : j < c)
    (ca : (c : ℚ) * P i ≤ 1) :
    (c : ℚ) * (q * P i) - j * (q * (P i - P (i+1))) ≤
    (c : ℚ) * height H (i+1) j := by
  have lo := mul_nonneg (Nat.cast_nonneg (α := ℚ) j)
    (mul_nonneg p.ratio.1.le (sub_nonneg.mpr (p.dec i).le))
  have u := mul_le_mul_of_nonneg_left ca p.ratio.1.le
  exact (min_eq_right (by linarith [p.ratio.2] :
    (c : ℚ) * (q * P i) - j * (q * (P i - P (i+1))) ≤ 1)).symm.trans_le (test p i j c hj)

private theorem initial (p : Plan q P H) (j : ℕ) :
    q ≤ ((3+j : ℕ) : ℚ) * height H 1 j := by
  have v := test p 0 j (3+j) (by omega)
  apply le_trans _ v
  rw [p.start]
  push_cast
  exact le_min p.ratio.2.le (by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) j) (mul_nonneg p.ratio.1.le (p.pos 1).le)])

private def slope (q : ℚ) : ℕ → ℚ
  | 0 => q
  | 1 => 2*q-1
  | 2 => 3*q-2
  | _ => 14/5*q-3

private def potential (q : ℚ) : ℕ → ℚ
  | 0 => q
  | 1 => 5/3*q
  | 2 => 2*q
  | _ => 14/5*q

private def bonus (q : ℚ) (l i : ℕ) : ℚ := if l = 3 ∧ i = 0 then q/60 else 0

set_option maxHeartbeats 600000 in
private theorem amortize (p : Plan q P H) (i l : ℕ) (hl : l ≤ 3)
    (tiny : l = 3 → i ≠ 0 → P i ≤ 1/5) :
    potential q l * (P i - P (i+1)) + slope q l * P (i+1) + bonus q l i ≤
      gain P H (i+1) l := by
  have sm : (↑(3 : ℕ) : ℚ) * P i ≤ 1 := by push_cast; linarith [p.small i]
  have a := linear p i 0 3 (by decide) sm
  have b := linear p i 1 3 (by decide) sm
  have c := linear p i 2 3 (by decide) sm
  norm_num at a b c
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl|rfl
  · norm_num [gain, load, fee, sum_range_succ, bonus, potential, slope]; linarith
  · norm_num [gain, load, fee, sum_range_succ, bonus, potential, slope]; linarith
  · norm_num [gain, load, fee, sum_range_succ, bonus, potential, slope]; linarith
  · by_cases first : i = 0
    · subst i
      have u := initial p 0
      have v := initial p 1
      have w := initial p 2
      have x := initial p 3
      norm_num at u v w x
      norm_num [gain, load, fee, sum_range_succ, bonus, potential, slope, p.start]
      linarith only [u, v, w, x]
    · have sml : (↑(5 : ℕ) : ℚ) * P i ≤ 1 := by push_cast; linarith [tiny rfl first]
      have u := linear p i 0 5 (by decide) sml
      have v := linear p i 1 5 (by decide) sml
      have w := linear p i 2 5 (by decide) sml
      have x := linear p i 3 5 (by decide) sml
      norm_num at u v w x
      norm_num [gain, load, fee, sum_range_succ, bonus, first, potential, slope]
      linarith only [u, v, w, x, mul_nonneg p.ratio.1.le (p.pos (i+1)).le]

private theorem probes (p : Plan q P H) (h : Completed q P H S) (n l : ℕ) (hn : 0 < n)
    (hl : l ≤ 3) (tiny : l = 3 → (∑ i ∈ range n, P (i+1)) ≤ 1/5)
    (space : 1/3 + (l : ℚ)*(∑ i ∈ range n, P (i+1)) < 1/q) :
    1/q + 7/6 + potential q l * (1/3 - P n) + slope q l * (∑ i ∈ range n, P (i+1)) +
      bonus q l 0 ≤ S := by
  have sz (i : ℕ) (hi : i < n) : P (i+1) ≤ ∑ i ∈ range n, P (i+1) :=
    single_le_sum (f := fun i => P (i+1)) (fun j _ => (p.pos (j+1)).le) (mem_range.mpr hi)
  let k : ℕ → ℕ := fun i => if i = 0 then 1 else l
  have fit (i : ℕ) (hi : i ∈ range (n+1)) : Fits P i (k i) := by
    cases i with
    | zero => norm_num [Fits, k]; linarith [p.small 1]
    | succ i =>
      simp only [k, Nat.succ_ne_zero, ↓reduceIte, Fits]
      by_cases three : l = 3
      · have bd := (sz i (by have := mem_range.mp hi; omega)).trans (tiny three)
        rw [three]
        push_cast
        linarith [p.dec (i+1)]
      · have le : (l : ℚ) ≤ 2 := by exact_mod_cast (show l ≤ 2 by omega)
        nlinarith [p.pos (i+2), p.dec (i+1), p.small (i+1)]
  have cost : (∑ i ∈ range (n+1), fee P i (k i)) < 1/q := by
    rw [sum_range_succ', add_comm]
    simpa only [fee, k, Nat.cast_one, one_mul, p.start, Nat.succ_ne_zero,
      ↓reduceIte, ← mul_sum] using space
  have pay := h _ _ fit cost
  have total := sum_le_sum (s := range n) fun i hi => amortize p i l hl
    (fun eq ne => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
      exact (sz j (by have := mem_range.mp hi; omega)).trans (tiny eq))
  have one : (∑ i ∈ range n, bonus q l i) = bonus q l 0 :=
    sum_eq_single_of_mem 0 (mem_range.mpr hn) (fun i _ ne => by simp [bonus, ne])
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub' P, one, p.start] at total
  rw [sum_range_succ'] at pay
  have head : gain P H 0 1 = 7/6 := by
    norm_num [gain, load, height, fee, sum_range_succ, p.start, p.head]
  simp only [k, Nat.succ_ne_zero, ↓reduceIte, head] at pay
  linarith

/-- The four scalar tests after telescoping. Their threshold can be
computed exactly even though individual link vectors need not attain it. -/
def Tests (q R W : ℚ) : Prop :=
  (1/q + 7/6 + q/3 + q*R ≤ W) ∧
  (1/3 + R < 1/q → 1/q + 7/6 + 5/9*q + (2*q-1)*R ≤ W) ∧
  (1/3 + 2*R < 1/q → 1/q + 7/6 + 2/3*q + (3*q-2)*R ≤ W) ∧
  (R < 1/5 → 1/q + 7/6 + 19/20*q + (14/5*q-3)*R ≤ W)

private theorem get_tests (p : Plan q P H) (h : Completed q P H S) (n : ℕ) (hn : 0 < n) :
    Tests q (∑ i ∈ range n, P (i+1)) (S + 3*P n) := by
  have B : 1 < 1/q := (lt_div_iff₀ p.ratio.1).mpr (by linarith [p.ratio.2])
  have last := mul_lt_of_lt_one_left (p.pos n) p.ratio.2
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · have z := probes p h n 0 hn (by decide) (by simp) (by push_cast; linarith)
    norm_num [potential, slope, bonus] at z
    rw [← one_div] at z
    linarith [p.pos n]
  · have z := probes p h n 1 hn (by decide) (by simp) (by push_cast; linarith)
    norm_num [potential, slope, bonus] at z
    rw [← one_div] at z
    linarith [p.pos n]
  · have z := probes p h n 2 hn (by decide) (by simp) (by push_cast; linarith)
    norm_num [potential, slope, bonus] at z
    rw [← one_div] at z
    linarith [p.pos n]
  · have z := probes p h n 3 hn (by decide) (fun _ => a.le) (by push_cast; linarith)
    norm_num [potential, slope, bonus] at z
    rw [← one_div] at z
    linarith [p.pos n]

private theorem scalar_bound {R W : ℚ} (pos : 0 < q) (lt : q < 1) (hr : 0 ≤ R)
    (tested : Tests q R W) :
    151/50 ≤ W ∨ 1/q + 23/30 + 19/15*q ≤ W := by
  by_cases high : 151/50 ≤ W
  · exact Or.inl high
  right
  obtain ⟨z, one, two, three⟩ := tested
  have eq := div_mul_cancel₀ (1 : ℚ) pos.ne'
  have B : 1 < 1/q := (lt_div_iff₀ pos).mpr (by linarith)
  by_cases low : q ≤ 1/2
  · have b : 2 ≤ 1/q := (le_div_iff₀ pos).mpr (by linarith)
    linarith [mul_nonneg pos.le hr]
  by_cases huge : 1/q ≤ 1/3 + R
  · linarith [mul_le_mul_of_nonneg_right huge pos.le]
  by_cases big : 1/q ≤ 1/3 + 2*R
  · have le := one (lt_of_not_ge huge)
    have gain1 := mul_le_mul_of_nonneg_right big (show 0 ≤ 2*q-1 by linarith)
    have b : 2-q ≤ 1/q := by
      apply (le_div_iff₀ pos).mpr
      nlinarith [sq_nonneg (1-q)]
    linarith
  have le := two (lt_of_not_ge big)
  by_cases neg : 3*q ≤ 2
  · linarith [mul_le_mul_of_nonneg_right (le_of_not_ge big) (show 0 ≤ 2-3*q by linarith)]
  by_cases small : R < 1/5
  · have b : 151/50 < 1/q + 17/30 + 151/100*q := by
      rw [← sub_lt_iff_lt_add, ← sub_lt_iff_lt_add, lt_div_iff₀ pos]
      nlinarith [sq_nonneg (q - 49/60)]
    linarith [three small, mul_le_mul_of_nonneg_right small.le (show 0 ≤ 3-14/5*q by linarith)]
  · linarith [mul_le_mul_of_nonneg_right (le_of_not_gt small) (show 0 ≤ 3*q-2 by linarith)]

/-- Exact infimum 23/30 + 2√(19/15) for the scalar relaxation only. -/
theorem tests_iff (W : ℚ) :
    (∃ q R : ℚ, 0 < q ∧ q < 1 ∧ 0 ≤ R ∧ Tests q R W) ↔
      23/30 < W ∧ 76/15 ≤ (W - 23/30)^2 := by
  constructor
  · rintro ⟨q,R,pos,lt,hr,h⟩
    rcases scalar_bound pos lt hr h with high | low
    · constructor
      · linarith
      · nlinarith [sq_nonneg (W-151/50)]
    · have eq := div_mul_cancel₀ (1 : ℚ) pos.ne'
      have B : 0 < 1/q := by positivity
      constructor
      · linarith
      · have c : (1/q + 19/15*q)^2 ≤ (W-23/30)^2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith [sq_nonneg (1/q - 19/15*q)]
  · rintro ⟨lo, big⟩
    let V := min W (151/50)
    have le : V ≤ W := min_le_left _ _
    have top : V ≤ 151/50 := min_le_right _ _
    have cut : 3 < V := by
      apply lt_min _ (by norm_num)
      by_contra! bad
      nlinarith [mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr lo.le)]
    have ok : 76/15 ≤ (V - 23/30)^2 := by unfold V; rw [min_def]; split <;> linarith
    let x := 15/38 * (V-23/30)
    have pos : 0 < x := by unfold x; linarith
    have upper : x < 1 := by unfold x; linarith
    have lower : 4/5 < x := by unfold x; linarith
    have bd : 1/x + 23/30 + 19/15*x ≤ V := by
      rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, div_le_iff₀ pos]
      unfold x
      nlinarith
    refine ⟨x, 1/5, pos, upper, by norm_num, ?_, fun _ => ?_, fun _ => ?_, fun h => ?_⟩ <;> linarith

/-- A rational obstruction for arbitrarily many discount ranks with a
single joint integer budget. This does not lower-bound network capacity. -/
theorem joint_barrier (p : Plan q P H) (h : Joint q P H S) : 1207/400 ≤ S := by
  by_contra! bad
  obtain ⟨n, big, small⟩ := p.vanish 1 (show 0 < (1207/400 - S)/3 by linarith)
  have t := get_tests p ((joint_iff_completed p).mp h) n big
  obtain ⟨lo, bigsq⟩ := (tests_iff _).mp
    ⟨_, _, p.ratio.1, p.ratio.2, sum_nonneg fun i _ => (p.pos (i+1)).le, t⟩
  nlinarith [mul_nonneg (show 0 ≤ 1207/400 - (S + 3*P n) by linarith)
    (sub_nonneg.mpr lo.le)]

section Routing

/- The maximal-set exchange and port decomposition below generalize the
proofs in MultirateClos.Discount, with all natural ranks available. -/
variable {E : Type} [DecidableEq E] {a b : ℚ}

private def eligible (T : ℕ → ℚ) (v : E → ℚ) (t : Finset E) : Prop :=
  ∀ j, #(t.filter fun e => T j < v e) ≤ j

/-- A binding tier certifies the bill for the expensive part of the class. -/
private theorem tight_charge {s t : Finset E} {v : E → ℚ} (sub : t ⊆ s)
    (hv : ∀ e ∈ s, 0 < v e) (mass : s.sum v ≤ 1) {θ : ℚ} {j : ℕ}
    (pack : ∀ c : ℕ, (c : ℚ)*θ < 1 → (c : ℚ)*(q*a-θ) ≤ (j : ℚ)*(q*(a-b)))
    (tight : #(t.filter fun e => θ < v e) = j) :
    (s.filter fun e => θ < v e).sum (fun e => q * (if e ∈ t then b else a)) ≤
      (s.filter fun e => θ < v e).sum v := by
  let u := s.filter fun e => θ < v e
  by_cases ne : u.Nonempty
  · have size : (#u : ℚ) * θ < u.sum v := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_lt_sum_of_nonempty ne fun e he => (mem_filter.mp he).2
    have small : u.sum v ≤ 1 := (sum_le_sum_of_subset_of_nonneg (filter_subset _ s)
      (fun e he _ => (hv e he).le)).trans mass
    have pay := pack #u (size.trans_le small)
    have select : (u.filter fun e => e ∈ t) = t.filter fun e => θ < v e := by
      ext e
      simp only [u, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
    have eq (e : E) : q * (if e ∈ t then b else a) = q * a - if e ∈ t then q * (a - b) else 0 := by
      split <;> ring
    change u.sum _ ≤ u.sum _
    simp_rw [eq]
    rw [sum_sub_distrib, ← sum_filter, select, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, tight]
    linarith only [pay, size]
  · change u.sum _ ≤ u.sum _
    simp [not_nonempty_iff_eq_empty.mp ne]

private theorem select_discounts {s : Finset E} {v : E → ℚ} {T : ℕ → ℚ}
    (pack : ∀ j c : ℕ, (c : ℚ)*T j < 1 → (c : ℚ)*(q*a-T j) ≤ (j : ℚ)*(q*(a-b)))
    (hb : 0 < b) (hq : q < 1) (low : ∀ e ∈ s, b < v e) (mass : s.sum v ≤ 1) :
    ∃ t ⊆ s, eligible T v t ∧
      s.sum (fun e => q * (if e ∈ t then b else a)) ≤ s.sum v := by
  classical
  let F := s.powerset.filter (eligible T v)
  have empty : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ => by simp⟩
  obtain ⟨t, ht, best⟩ := exists_max_image F card ⟨∅, empty⟩
  obtain ⟨sub, ok⟩ := mem_filter.mp ht
  have sub' := mem_powerset.mp sub
  refine ⟨t, sub', ok, ?_⟩
  have cheap (e) (he : e ∈ s) (et : e ∈ t) : q * (if e ∈ t then b else a) ≤ v e := by
    rw [ite_eq_left et]
    exact (mul_le_of_le_one_left hb.le hq.le).trans (low e he).le
  by_cases all : s ⊆ t
  · exact sum_le_sum fun e he => cheap e he (all he)
  have diff : (s \ t).Nonempty := sdiff_nonempty.mpr all
  obtain ⟨e, he, least⟩ := exists_min_image (s \ t) v diff
  obtain ⟨es, et⟩ := mem_sdiff.mp he
  have no : ¬eligible T v (insert e t) := by
    intro good
    have le := best (insert e t) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset es sub'), good⟩)
    rw [card_insert_of_notMem et] at le
    omega
  unfold eligible at no
  push Not at no
  obtain ⟨j, over⟩ := no
  have cap := ok j
  rw [filter_insert] at over
  split at over
  · rename_i high
    rw [card_insert_of_notMem (fun h => et (mem_filter.mp h).1)] at over
    have tight : #(t.filter fun e => T j < v e) = j := by omega
    have bind := tight_charge sub' (fun f hf => hb.trans (low f hf)) mass (pack j) tight
    rw [← sum_filter_add_sum_filter_not s (fun f => T j < v f),
      ← sum_filter_add_sum_filter_not s (fun f => T j < v f) v]
    apply add_le_add bind
    apply sum_le_sum
    intro f hf
    obtain ⟨fs, le⟩ := mem_filter.mp hf
    exact cheap f fs (by
      by_contra ft
      exact le (high.trans_le (least f (mem_sdiff.mpr ⟨fs, ft⟩))))
  · omega

variable {N d : ℕ} {port : Fin d → Fin N} {rate : Fin d → ℚ}

private theorem interval (p : Plan q P H) {v : ℚ} (hv : 0 < v) :
    ∃ i, P (i+1) < v ∧ (i = 0 ∨ v ≤ P i) := by
  obtain ⟨i, _, small⟩ := p.vanish 0 hv
  have ex : ∃ i, P (i+1) < v := ⟨i, (p.dec i).trans small⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  by_cases hz : Nat.find ex = 0
  · exact Or.inl hz
  have gt := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)] at gt
  exact Or.inr (le_of_not_gt gt)

private structure Bill (q : ℚ) (P : Prices) (H : Heights) (port : Fin d → Fin N)
    (rate : Fin d → ℚ) (w : Fin d → ℕ) : Prop where
  total : ∀ j, (univ.filter fun e => port e = j).sum (fun e => q * P (w e)) ≤ 1
  floorRate : ∀ e, P (w e+1) < rate e
  cap : ∀ i j, PortRank port w rate (i+1) (H (i+1) j) j

private theorem assign (hp : Plan q P H) (hv : ∀ e, 0 < rate e)
    (valid : ∀ j, (univ.filter fun e => port e = j).sum rate ≤ 1) :
    ∃ w, Bill q P H port rate w := by
  choose base low high using fun e => interval hp (hv e)
  let S (a : Fin N) (i : ℕ) := (univ.filter fun e => port e = a).filter fun e => base e = i
  have group_low (a i) (e) (he : e ∈ S a i) : P (i + 1) < rate e := by
    rw [← (mem_filter.mp he).2]
    exact low e
  have mass (a i) : (S a i).sum rate ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => (hv e).le)).trans (valid a)
  choose t sub cap cost using fun a i => select_discounts (hp.pack i) (hp.pos (i + 1)) hp.ratio.2
    (group_low a i) (mass a i)
  let w (e) := if e ∈ t (port e) (base e) then base e + 1 else base e
  refine ⟨w, ?_, ?_, ?_⟩
  · intro a
    let I := univ.image base
    have hi (e : Fin d) : base e ∈ I := mem_image_of_mem _ (mem_univ e)
    apply le_trans _ (valid a)
    rw [← sum_fiberwise_of_maps_to (fun e _ => hi e), ← sum_fiberwise_of_maps_to (fun e _ => hi e) rate]
    apply sum_le_sum
    intro i _
    apply le_trans _ (cost a i)
    apply sum_le_sum
    intro e he
    obtain ⟨he, be⟩ := mem_filter.mp he
    have port_eq := (mem_filter.mp he).2
    unfold w
    rw [port_eq, be]
    split <;> exact le_rfl
  · intro e
    unfold w
    split
    · exact (hp.dec _).trans (low e)
    · exact low e
  · intro i j a
    have bot := (hp.levels i j).1
    by_cases ha : a < N
    · apply le_trans _ (cap ⟨a, ha⟩ i j)
      apply card_le_card
      intro e he
      simp only [above, cell, portBlock, mem_filter, mem_univ, true_and, Nat.div_one] at he
      obtain ⟨⟨pa, we⟩, gt⟩ := he
      apply mem_filter.mpr
      refine ⟨?_, gt⟩
      unfold w at we
      split at we
      · rename_i ticket
        rw [show (⟨a, ha⟩ : Fin N) = port e from Fin.ext pa.symm, ← Nat.succ.inj we]
        exact ticket
      · have h := high e
        rw [we] at h
        exact (not_le.mpr (bot.trans_lt gt) (h.resolve_left (Nat.succ_ne_zero i))).elim
    · have emp : above port w rate 1 a (i + 1) (H (i+1) j) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        have eq : (port e).val = a := by
          simpa only [Nat.div_one] using (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2
        exact ha (eq ▸ (port e).isLt)
      simp [emp]

private theorem by_rank (s : Finset (Fin d)) (i : ℕ)
    (caps : ∀ j, #(s.filter fun e => height H i j < rate e) ≤ j) :
    s.sum rate ≤ ∑ j ∈ range #s, height H i j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s = ∅
    · simp [empty]
    obtain ⟨e, he, least⟩ := exists_min_image s rate (nonempty_iff_ne_empty.mpr empty)
    have val : rate e ≤ height H i (#s-1) := by
      by_contra! gt
      have bound := caps (#s-1)
      rw [filter_true_of_mem (fun f hf => gt.trans_le (least f hf))] at bound
      have pos := card_pos.mpr ⟨e, he⟩
      omega
    have smaller := ih (s.erase e) (erase_ssubset he)
      (fun j => (card_le_card (filter_subset_filter _ (erase_subset e s))).trans (caps j))
    rw [card_erase_of_mem he] at smaller
    have all := add_le_add smaller val
    rw [sum_erase_add _ _ he, ← sum_range_succ, Nat.sub_add_cancel (card_pos.mpr ⟨e, he⟩)] at all
    exact all

private theorem link_bound {k : ℕ} {n m : Fin k → ℕ} {r : Fin d → Choices m}
    {w : Fin d → ℕ} (hp : Plan q P H) (h : Joint q P H S)
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l)
    (hv : ∀ e, 0 < rate e ∧ rate e ≤ 1)
    (valid : ∀ j, (univ.filter fun e => port e = j).sum rate ≤ 1)
    (bill : Bill q P H port rate w) (ok : Ranked n port w rate r)
    (l : Fin k) (a : ℕ) (p : List ℕ) :
    (link n port r l a p).sum rate ≤ S := by
  let U := prefixProduct n (l.val+1)
  let M := prefixProduct m (l.val+1)
  let T (i : ℕ) := (link n port r l a p).filter fun e => w e = i
  let b (i : ℕ) := #(T i) - 1
  let I := univ.image w
  have mem (e : Fin d) : w e ∈ I := mem_image_of_mem w (mem_univ e)
  have harm (i j : ℕ) : #((T i).filter fun e => 1 / ((j : ℚ)+1) < rate e) ≤ j :=
    ok.2 l a p i _ j (by positivity)
      (port_rank (fun e => (hv e).1) valid w i (by positivity) (by field_simp; exact le_rfl))
  have fit (i : ℕ) (_ : i ∈ I) : Fits P i (b i) := by
    unfold Fits
    by_cases empty : #(T i) = 0
    · simp only [b, empty, Nat.zero_sub, Nat.cast_zero, zero_add, one_mul]
      linarith [hp.small (i+1)]
    by_contra! large
    have lo : 1 / ((b i : ℚ)+1) ≤ P (i+1) := (div_le_iff₀ (by positivity)).mpr
      (by linarith)
    have bad := harm i (b i)
    rw [filter_true_of_mem (fun e he => lo.trans_lt
      (by rw [← (mem_filter.mp he).2]; exact bill.floorRate e))] at bad
    unfold b at bad
    omega
  have mp (j) := (hn j).trans (hm j)
  have mpos : (0 : ℚ) < M := by exact_mod_cast prefixProduct_pos mp (l.val+1)
  have space : ∑ i ∈ I, fee P i (b i) < 1/q := by
    have count (i : ℕ) : (M : ℚ) * fee P i (b i) ≤
        (cell port w U a i).sum (fun e => P (w e)) := by
      have z : (b i : ℚ) * (M : ℚ) ≤ #(cell port w U a i) := by
        exact_mod_cast (ok.1.shift mp l a p i 1 (by decide)).trans (Nat.sub_le _ _)
      rw [fee, ← mul_assoc, mul_comm (M : ℚ)]
      apply (mul_le_mul_of_nonneg_right z (hp.pos i).le).trans
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun e he => by rw [(mem_filter.mp he).2]
    apply lt_of_mul_lt_mul_left _ mpos.le
    rw [mul_one_div]
    have mass : (portBlock port U a).sum (fun e => q * P (w e)) ≤ (U : ℚ) :=
      block_mass port _ bill.total U a (prefixProduct_pos hn _)
    have big : (U : ℚ) ≤ M := by exact_mod_cast prefix_mono hm (l.val+1)
    rw [← mul_sum, mul_comm] at mass
    have pay := (le_div_iff₀ hp.ratio.1).mpr (mass.trans big)
    rw [← sum_fiberwise_of_maps_to (fun e _ => mem e) (fun e => P (w e))] at pay
    by_cases ne : (portBlock port U a).Nonempty
    · obtain ⟨e, he⟩ := ne
      have present : 0 < #(cell port w U a (w e)) := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
      have z : (b (w e) : ℚ) * (M : ℚ) < #(cell port w U a (w e)) := by
        exact_mod_cast (ok.1.shift mp l a p (w e) 1 (by decide)).trans_lt
          (Nat.sub_lt present (by decide))
      rw [mul_sum]
      refine lt_of_lt_of_le (sum_lt_sum (fun i _ => count i) ⟨w e, mem e, ?_⟩) pay
      rw [fee, ← mul_assoc, mul_comm (M : ℚ)]
      apply (mul_lt_mul_of_pos_right z (hp.pos (w e))).trans_le
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun f hf => by rw [(mem_filter.mp hf).2]
    · have all := sum_le_sum (s := I) fun i _ => count i
      rw [← mul_sum] at all
      simp only [cell, not_nonempty_iff_eq_empty.mp ne, filter_empty, sum_empty, sum_const_zero] at all
      exact all.trans_lt (div_pos mpos hp.ratio.1)
  apply le_trans _ (h I b fit space)
  rw [← sum_fiberwise_of_maps_to (fun e _ => mem e) rate]
  apply sum_le_sum
  intro i _
  have caps (j : ℕ) : #((T i).filter fun e => height H i j < rate e) ≤ j := by
    unfold height
    rcases le_total (1 / ((j : ℚ)+1)) (H i j) with low | high
    · rw [min_eq_right low]; exact harm i j
    rw [min_eq_left high]
    cases i with
    | zero =>
      rw [hp.head, filter_false_of_mem (fun e _ => not_lt_of_ge (hv e).2)]
      simp
    | succ i => exact ok.2 l a p _ _ j ((hp.pos _).le.trans (hp.base _ _)) (bill.cap i j)
  have val := by_rank (T i) i caps
  by_cases empty : #(T i) = 0
  · rw [empty, range_zero, sum_empty] at val
    apply val.trans
    simp only [load, b, empty, Nat.zero_sub, zero_add, sum_range_one, height, Nat.cast_zero]
    exact le_min ((hp.pos i).le.trans (hp.base i 0)) (by norm_num)
  · unfold load b
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr empty)]
    exact val

/-- The two assignments can be different. The refinement gives a single
unsplit path for each request, at all depths and positive radices. -/
theorem joint_profile {k inner : ℕ} {n m : Fin k → ℕ}
    (hp : Plan q P H) (h : Joint q P H S)
    (hn : ∀ l, 1 ≤ n l) (hm : ∀ l, n l ≤ m l) :
    ProfileNonblocking n m inner 1 S := by
  intro d x y v hv valid
  obtain ⟨w, bw⟩ := assign hp (fun e => (hv e).1) valid.1
  obtain ⟨z, bz⟩ := assign hp (fun e => (hv e).1) valid.2
  obtain ⟨r, good⟩ := refine_layers (layer_nested n x w v) (layer_nested n y z v)
    (fun l => (hn l).trans (hm l)) k le_rfl
  have hx := good.ranked (fun _ => subset_union_left) hn hm (fun e => (hv e).1)
  have hy := good.ranked (fun _ => subset_union_right) hn hm (fun e => (hv e).1)
  exact ⟨r, fun l a p => ⟨link_bound hp h hn hm hv valid.1 bw hx l a p,
    link_bound hp h hn hm hv valid.2 bz hy l a p⟩⟩

theorem joint_symmetric (p : Plan q P H) (h : Joint q P H S) :
    RearrangeablyNonblocking S ∧ 1207/400 ≤ S := by
  refine ⟨symmetric_of_profile ?_, joint_barrier p h⟩
  intro k n _ hn
  exact joint_profile p h (fun _ => by omega) (fun _ => le_rfl)

end Routing

section Inclusion

/-- Pad the original three exceptions with the new price. -/
def pad (q : ℚ) (P X Y : Prices) : Heights
  | 0, _ => 1
  | i+1, 0 => q * P i
  | i+1, 1 => X i
  | i+1, 2 => Y i
  | i+1, _+3 => P (i+1)

variable {X Y : Prices} {A : ℚ}

theorem pad_plan (h : PricePlan q P X Y A) (start : P 0 = 1/3) :
    Plan q P (pad q P X Y) := by
  refine ⟨h.ratio, start, h.pos, fun _ => rfl, ?_, ?_⟩
  · rintro i (_|_|_|j)
    all_goals
      obtain ⟨lo, mid, top⟩ := (h.row i).levels
      simp only [pad]; constructor <;> linarith
  · rintro i (_|_|_|j) c hc
    · exact (h.row i).pack _ _ (Or.inl ⟨rfl, rfl⟩) c hc
    · exact (h.row i).pack _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) c hc
    · exact (h.row i).pack _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) c hc
    · have low := (h.row i).pack _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) c hc
      apply low.trans
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j+3 by omega))
      exact mul_nonneg h.ratio.1.le (sub_nonneg.mpr ((h.decay i).trans
        (mul_le_of_le_one_left (h.pos i).le h.ratio.2.le)))

private theorem pad_gain (h : PricePlan q P X Y A) (start : P 0 = 1/3)
    (i k : ℕ) : gain P (pad q P X Y) i k ≤ allowance q P X Y i := by
  have step (j : ℕ) : gain P (pad q P X Y) i (j+1) =
      gain P (pad q P X Y) i j + height (pad q P X Y) i (j+1) - P i := by
    unfold gain load fee
    rw [sum_range_succ, Nat.cast_add_one]; ring
  cases i with
  | zero =>
    induction k with
    | zero => norm_num [gain, load, height, fee, pad, allowance]
    | succ j ih =>
      rw [step]
      cases j with
      | zero => norm_num [gain, load, height, fee, pad, allowance, start]
      | succ j =>
        have bound : height (pad q P X Y) 0 (j+1+1) ≤ P 0 := by
          rw [start]
          apply (min_le_right _ _).trans
          rw [div_le_iff₀ (by positivity)]
          push_cast
          linarith [Nat.cast_nonneg (α := ℚ) j]
        linarith
  | succ i =>
    obtain ⟨lo, mid, top⟩ := (h.row i).levels
    induction k with
    | zero =>
      simp only [gain, load, zero_add, sum_range_one, height, fee, allowance, pad, Nat.cast_zero,
        zero_mul, sub_zero]
      exact (min_le_left _ _).trans (by linarith)
    | succ j ih =>
      rw [step]
      rcases j with _|_|j
      · have v : height (pad q P X Y) (i+1) 1 ≤ X i := min_le_left _ _
        have u : gain P (pad q P X Y) (i+1) 0 ≤ q*P i := by
          simp only [gain, load, zero_add, sum_range_one, fee, Nat.cast_zero, zero_mul, sub_zero]
          exact min_le_left _ _
        rw [allowance]
        linarith
      · have u : gain P (pad q P X Y) (i+1) 1 ≤ q*P i + X i - P (i+1) := by
          simp only [gain, load, sum_range_succ, sum_range_zero, zero_add, height, pad,
            fee, Nat.cast_one, one_mul]
          exact sub_le_sub (add_le_add (min_le_left _ _) (min_le_left _ _)) le_rfl
        have v : height (pad q P X Y) (i+1) 2 ≤ Y i := min_le_left _ _
        rw [allowance]
        linarith
      · have v : height (pad q P X Y) (i+1) (j+3) ≤ P (i+1) := min_le_left _ _
        linarith

/-- Every baseline certificate, including the 34-row certificate, gives
an instance of the integer method at the original price bound. -/
theorem of_priced (h : Priced q (1/3) A) :
    ∃ P H, Plan q P H ∧ Joint q P H (1/q + (7/6+A)) := by
  obtain ⟨P, X, Y, hp, start⟩ := h
  have plan := pad_plan hp start
  refine ⟨_, _, plan, (joint_iff_completed plan).mpr ?_⟩
  intro I k _ _
  exact add_le_add le_rfl ((sum_le_sum fun i _ => pad_gain hp start i (k i)).trans
    (allowance_sum hp I))

end Inclusion

section Truncation

/-- Only prices 0 through n and raw caps at those labels enter. The last
population test uses the largest possible successor price. -/
structure Prefix (q : ℚ) (P : Prices) (H : Heights) (n : ℕ) (W : ℚ) : Prop where
  ratio : 0 < q ∧ q < 1
  start : P 0 = 1/3
  pos : ∀ i ≤ n, 0 < P i
  head : ∀ j, H 0 j = 1
  levels : ∀ i < n, ∀ j, P (i+1) ≤ H (i+1) j ∧ H (i+1) j ≤ q * P i
  pack : ∀ i < n, ∀ j (c : ℕ), (c : ℚ) * H (i+1) j < 1 →
    (c : ℚ) * (q * P i - H (i+1) j) ≤ (j : ℚ) * (q * (P i - P (i+1)))
  bound : ∀ (I : Finset ℕ) (k : ℕ → ℕ), (∀ i ∈ I, i ≤ n) →
    (∀ i ∈ I, ((k i : ℚ)+1) * (if i = n then q * P n else P (i+1)) < 1) →
    (∑ i ∈ I, fee P i (k i)) < 1/q → 1/q + (∑ i ∈ I, gain P H i (k i)) ≤ W

theorem restrict (p : Plan q P H) (h : Joint q P H S) (n : ℕ) : Prefix q P H n S := by
  refine ⟨p.ratio, p.start, fun i _ => p.pos i, p.head,
    fun i _ => p.levels i, fun i _ => p.pack i, ?_⟩
  intro I k _ fit space
  refine (joint_iff_completed p).mp h I k ?_ space
  intro i hi
  have z := fit i hi
  split at z
  · subst i
    exact (mul_le_mul_of_nonneg_left (p.down n) (by positivity : 0 ≤ (k n : ℚ)+1)).trans_lt z
  · exact z

def tailPrice (q : ℚ) (P : Prices) (n i : ℕ) :=
  if i ≤ n then P i else scale (P n) q (i-n)

def tailHeight (q : ℚ) (P : Prices) (H : Heights) (n i j : ℕ) :=
  if i ≤ n then H i j else tailPrice q P n i

variable {n : ℕ}

private theorem tail_step (q : ℚ) (P : Prices) (n i : ℕ) (hi : n ≤ i) :
    tailPrice q P n (i+1) = q * tailPrice q P n i := by
  rcases hi.eq_or_lt with rfl|hi
  · simp [tailPrice, scale, mul_comm]
  · have ne : ¬i+1 ≤ n := by omega
    simp only [tailPrice, ite_eq_right ne, ite_eq_right hi.not_ge, scale,
       show i+1-n = i-n+1 by omega, pow_succ]
    ring

theorem Prefix.extend (h : Prefix q P H n S) :
    Plan q (tailPrice q P n) (tailHeight q P H n) := by
  have pos (i) : 0 < tailPrice q P n i := by
    unfold tailPrice
    split
    · exact h.pos _ (by assumption)
    · exact mul_pos (h.pos n le_rfl) (pow_pos h.ratio.1 _)
  refine ⟨h.ratio, by simp [tailPrice, h.start], pos, by simp [tailHeight, h.head], ?_, ?_⟩
  · intro i j
    by_cases small : i < n
    · simpa only [tailPrice, tailHeight, ite_eq_left small.le, ite_eq_left (show i+1 ≤ n from small)]
        using h.levels i small j
    · simp only [tailHeight, ite_eq_right (show ¬i+1 ≤ n by omega), tail_step q P n i (by omega),
        le_refl, and_self]
  · intro i j c hc
    by_cases small : i < n
    · simp only [tailPrice, tailHeight, ite_eq_left small.le, ite_eq_left (show i+1 ≤ n from small)] at hc ⊢
      exact h.pack i small j c hc
    · simp only [tailHeight, ite_eq_right (show ¬i+1 ≤ n by omega), tail_step q P n i (by omega),
        sub_self, mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg h.ratio.1.le
        (sub_nonneg.mpr (mul_le_of_le_one_left (pos i).le h.ratio.2.le)))

private theorem tail_budget (h : Prefix q P H n S) (I : Finset ℕ) (k : ℕ → ℕ)
    (out : ∀ i ∈ I, n < i) :
    (∑ i ∈ I, gain (tailPrice q P n) (tailHeight q P H n) i (k i)) ≤ q * (P n/(1-q)) := by
  let f (i : ℕ) := i - (n+1)
  have inj : Set.InjOn f I := by
    intro i hi j hj eq
    have a := out i hi
    have b := out j hj
    unfold f at eq
    omega
  have le := mul_le_mul_of_nonneg_left
    (scale_sum (h.pos n le_rfl) h.ratio.1 h.ratio.2 (I.image f)) h.ratio.1.le
  rw [sum_image inj, mul_sum] at le
  apply le_trans _ le
  apply sum_le_sum
  intro i hi
  have big := out i hi
  have step : tailPrice q P n i = q * scale (P n) q (f i) := by
    rw [tailPrice, ite_eq_right big.not_ge, scale, show i-n = f i+1 by unfold f; omega, scale, pow_succ]
    ring
  have bound (j : ℕ) (_ : j ∈ range (k i+1)) :
      height (tailHeight q P H n) i j ≤ tailPrice q P n i := by
    rw [height, tailHeight, ite_eq_right big.not_ge]
    exact min_le_left _ _
  have val := sum_le_sum bound
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one] at val
  unfold gain load fee
  linarith only [val, step]

/-- A geometric continuation produces a full integer certificate. -/
theorem Prefix.complete (h : Prefix q P H n S) :
    Joint q (tailPrice q P n) (tailHeight q P H n) (S + q * (P n/(1-q))) := by
  apply (joint_iff_completed h.extend).mpr
  intro I k fit room
  let L := I.filter (fun i => i ≤ n)
  have low (i) (hi : i ∈ L) := (mem_filter.mp hi).2
  have budget : ∑ i ∈ L, fee P i (k i) < 1/q := by
    apply lt_of_le_of_lt _ room
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => i ≤ n) I)
      (fun i _ _ => mul_nonneg (Nat.cast_nonneg (α := ℚ) (k i)) (h.extend.pos i).le))
    apply sum_le_sum
    intro i hi
    simp [fee, tailPrice, low i hi]
  have good (i) (hi : i ∈ L) :
      ((k i : ℚ)+1) * (if i = n then q * P n else P (i+1)) < 1 := by
    have a := fit i (mem_filter.mp hi).1
    unfold Fits at a
    split
    · subst i
      rw [tail_step q P n n le_rfl] at a
      simpa [tailPrice] using a
    · have le : i+1 ≤ n := by have := low i hi; omega
      simpa [tailPrice, le] using a
  have early := h.bound L k low good budget
  have late := tail_budget h (I.filter (fun i => ¬i ≤ n)) k
    (fun i hi => lt_of_not_ge (mem_filter.mp hi).2)
  rw [← sum_filter_add_sum_filter_not I (fun i => i ≤ n), ← add_assoc]
  apply add_le_add _ late
  apply le_trans _ early
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i hi
  simp only [gain, load, fee, height, tailHeight, tailPrice, ite_eq_left (low i hi), le_refl]

/-- Exact description of all strict upper bounds on the infimum.
For rational data, only finitely many rank and population tests are
needed at each fixed prefix because all listed prices are positive. -/
theorem strict_iff (T : ℚ) :
    (∃ q P H S, Plan q P H ∧ Joint q P H S ∧ S < T) ↔
    (∃ q P H n W, Prefix q P H n W ∧ W + q * (P n/(1-q)) < T) := by
  constructor
  · rintro ⟨q, P, H, S, p, h, better⟩
    obtain ⟨n, _, tiny⟩ := p.vanish 0 (mul_pos (sub_pos.mpr better) (sub_pos.mpr p.ratio.2))
    refine ⟨_, _, _, n, _, restrict p h n, ?_⟩
    have bd := (div_lt_iff₀ (sub_pos.mpr p.ratio.2)).mpr tiny
    have le := mul_le_of_le_one_left (div_pos (p.pos n) (sub_pos.mpr p.ratio.2)).le p.ratio.2.le
    linarith
  · rintro ⟨q, P, H, n, W, h, better⟩
    exact ⟨_, _, _, _, h.extend, h.complete, better⟩

end Truncation

end Frontier.NewTiers
