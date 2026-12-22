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

public import MultirateClos.RateFloor

/-! A uniform obstruction for every outer radix, with just `2n+1` demands. The first
switch sends `n` units to output switches 0 and 1. The second switch sends `n-1` units
and two halves. Below `3/2` the halves must share the only remaining color. The first
switch uses this color too, creating a conflict at one of those two output switches. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {n N : ℕ} {S : ℚ}

/-- Units first, then the two halves. -/
def testRate (e : Fin (2 * n + 1)) : ℚ := if e.val + 1 < 2 * n then 1 else 1 / 2

def testSource (h : 2 * n < N) (e : Fin (2 * n + 1)) : Fin N :=
  ⟨min e.val (2 * n - 1), by omega⟩

def testSink (_hn : 2 ≤ n) (h : 2 * n < N) (e : Fin (2 * n + 1)) : Fin N :=
  ⟨if e.val = 2 * n then 0 else if e.val + 1 = 2 * n then n + 1
    else if e.val < n then e.val + 1 else e.val + 2, by split_ifs <;> omega⟩

theorem test_bounds (e : Fin (2 * n + 1)) : 1 / 2 ≤ testRate e ∧ testRate e ≤ 1 := by
  unfold testRate
  split <;> norm_num

theorem test_valid (hn : 2 ≤ n) (h : 2 * n < N) :
    PortAdmissible (testSource h) (testSink hn h) testRate := by
  have single (s : Finset (Fin (2 * n + 1))) (hs : #s ≤ 1) : s.sum testRate ≤ 1 := by
    have b := sum_le_card_nsmul s testRate 1 (fun e _ => (test_bounds e).2)
    rw [nsmul_eq_mul, mul_one] at b
    exact b.trans (by exact_mod_cast hs)
  constructor
  · intro j
    let s := univ.filter fun e => testSource h e = j
    by_cases hs : #s ≤ 1
    · exact single _ hs
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (not_le.mp hs)
    have key (e) (he : e ∈ s) : min e.val (2 * n - 1) = j.val :=
      congrArg Fin.val (mem_filter.mp he).2
    have big : j.val = 2 * n - 1 := by have := key a ha; have := key b hb; omega
    have halves (e) (he : e ∈ s) : 2 * n ≤ e.val + 1 := by have := key e he; omega
    have size : #s ≤ 2 := by
      apply le_trans _ (card_range 2).le
      refine card_le_card_of_injOn (fun e => 2 * n - e.val) ?_ ?_
      · intro e he
        apply mem_range.mpr
        change 2 * n - e.val < 2
        have := halves e he
        omega
      · intro e _ f _ eq
        dsimp only at eq
        omega
    have bound := sum_le_card_nsmul s testRate (1 / 2) (fun e he => by
      rw [testRate, ite_eq_right (not_lt_of_ge (halves e he))])
    rw [nsmul_eq_mul] at bound
    have le : (#s : ℚ) ≤ 2 := by exact_mod_cast size
    exact bound.trans (by linarith)
  · intro j
    apply single
    apply card_le_one.mpr
    intro a ha b hb
    have eq := congrArg Fin.val ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    simp only [testSink] at eq
    split_ifs at eq <;> omega

/-- Any coloring of these requests produces a same-color pair including a unit. -/
theorem test_conflict (hn : 2 ≤ n) (h : 2 * n < N) (c : Fin (2 * n + 1) → Fin n) :
    ∃ i j, i ≠ j ∧ testRate i = 1 ∧ c i = c j ∧
      ((testSource h i).val / n = (testSource h j).val / n ∨
        (testSink hn h i).val / n = (testSink hn h j).val / n) := by
  by_contra! safe
  let b (i : Fin n) : Fin (2 * n + 1) := ⟨i.val, by omega⟩
  let a (i : Fin n) : Fin (2 * n + 1) := ⟨n + i.val, by omega⟩
  let u : Fin (2 * n + 1) := ⟨2 * n - 1, by omega⟩
  let z : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
  have full (e : Fin (2 * n + 1)) (he : e.val + 1 < 2 * n) : testRate e = 1 := by
    simp [testRate, he]
  have row0 (i) : (testSource h (b i)).val / n = 0 := Nat.div_eq_of_lt (by
    simp only [b, testSource]; omega)
  have row1 (e : Fin (2 * n + 1)) (he : n ≤ e.val) : (testSource h e).val / n = 1 := by
    apply Nat.div_eq_of_lt_le <;> simp only [testSource, one_mul] <;> omega
  have hit (i j) (hi : i.val + 1 < 2 * n) (same : c i = c j)
      (row : (testSource h i).val / n = (testSource h j).val / n) : i = j := by
    by_contra ne
    exact (safe i j ne (full i hi) same).1 row
  have first : Function.Injective (c ∘ b) := by
    intro i j eq
    have e := hit (b i) (b j) (by dsimp [b]; omega) eq ((row0 i).trans (row0 j).symm)
    have eqv := congrArg Fin.val e
    exact Fin.ext eqv
  have second : Function.Injective (c ∘ a) := by
    intro i j eq
    have row (l) := row1 (a l) (by dsimp [a]; omega)
    rcases lt_trichotomy i.val j.val with lt | e | gt
    · have same := hit (a i) (a j) (by dsimp [a]; omega) eq ((row i).trans (row j).symm)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val same : n + i.val = n + j.val))
    · exact Fin.ext e
    · have same := hit (a j) (a i) (by dsimp [a]; omega) eq.symm ((row j).trans (row i).symm)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val same.symm : n + i.val = n + j.val))
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨second, rfl⟩).2 (c z)
  change c (a i) = c z at hi
  have eq : a i = u := by
    by_contra diff
    have vi : n + i.val ≠ 2 * n - 1 := fun h => diff (Fin.ext h)
    have same := hit (a i) z (show n + i.val + 1 < 2 * n by omega) hi
      ((row1 (a i) (by dsimp [a]; omega)).trans (row1 z (by dsimp [z]; omega)).symm)
    have same' : n + i.val = 2 * n := congrArg Fin.val same
    omega
  rw [eq] at hi
  obtain ⟨j, hj⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨first, rfl⟩).2 (c z)
  change c (b j) = c z at hj
  have left : (testSink hn h (b j)).val = j.val + 1 := by
    simp only [testSink, b]; split_ifs <;> omega
  have last0 : (testSink hn h z).val / n = 0 := by simp [testSink, z]
  have last1 : (testSink hn h u).val / n = 1 := by
    have value : (testSink hn h u).val = n + 1 := by simp only [u, testSink]; split_ifs <;> omega
    rw [value]
    apply Nat.div_eq_of_lt_le <;> omega
  have one := full (b j) (by dsimp [b]; omega)
  by_cases small : j.val + 1 < n
  · have ne : b j ≠ z := fun h => (show j.val ≠ 2 * n by omega) (congrArg Fin.val h)
    apply (safe (b j) z ne one hj).2
    rw [left, last0, Nat.div_eq_of_lt small]
  · have ne : b j ≠ u := fun h => (show j.val ≠ 2 * n - 1 by omega) (congrArg Fin.val h)
    apply (safe (b j) u ne one (hj.trans hi.symm)).2
    rw [left, last1]
    apply Nat.div_eq_of_lt_le <;> omega

/-- A shared link of two distinct requests must pay for at least their sum. -/
theorem first_link_pair {k n m : ℕ} (hk : 0 < k) {src dst : Fin m → Fin (n ^ (k + 1))}
    {rate : Fin m → ℚ} {route : Fin m → Fin k → Fin n} (pos : ∀ r, 0 ≤ rate r)
    (ok : WithinLinkCapacity src dst rate route S) {a b : Fin m} (ne : a ≠ b)
    (color : route a ⟨0, hk⟩ = route b ⟨0, hk⟩)
    (meet : (src a).val / n = (src b).val / n ∨ (dst a).val / n = (dst b).val / n) :
    rate a + rate b ≤ S := by
  rw [← sum_pair ne]
  rcases meet with h | h
  · apply le_trans _ (ok ⟨0, hk⟩ (route a ⟨0, hk⟩) ([], (src a).val / n)).1
    apply sum_le_sum_of_subset_of_nonneg _ fun e _ _ => pos e
    intro e he
    rcases mem_insert.mp he with rfl | he
    · simp [stageCrossbar, subnetworkPath]
    · rw [mem_singleton.mp he]
      simp [stageCrossbar, subnetworkPath, color, h]
  · apply le_trans _ (ok ⟨0, hk⟩ (route a ⟨0, hk⟩) ([], (dst a).val / n)).2
    apply sum_le_sum_of_subset_of_nonneg _ fun e _ _ => pos e
    intro e he
    rcases mem_insert.mp he with rfl | he
    · simp [stageCrossbar, subnetworkPath]
    · rw [mem_singleton.mp he]
      simp [stageCrossbar, subnetworkPath, color, h]

/-- The lower bound holds for each fixed symmetric network with at least `2n+1` ports. -/
theorem radix_obstruction {k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (size : 2 * n < n ^ (k + 1))
    {θ : ℚ} (ht : θ < 1 / 2)
    (h : ∀ (m : ℕ) (src dst : Fin m → Fin (n ^ (k + 1))) (rate : Fin m → ℚ),
      (∀ r, θ < rate r ∧ rate r ≤ 1) → PortAdmissible src dst rate →
      ∃ route : Fin m → Fin k → Fin n, WithinLinkCapacity src dst rate route S) : 3 / 2 ≤ S := by
  obtain ⟨r, ok⟩ := h _ (testSource size) (testSink hn size) testRate
    (fun e => ⟨ht.trans_le (test_bounds e).1, (test_bounds e).2⟩) (test_valid hn size)
  obtain ⟨i, j, ne, one, same, meet⟩ := test_conflict hn size (fun e => r e ⟨0, hk⟩)
  have pair := first_link_pair hk (fun e => (by norm_num : (0 : ℚ) ≤ 1 / 2).trans
    (test_bounds e).1) ok ne same meet
  linarith [one, (test_bounds j).1]

/-- An unexpanded first stage forces the same lower bound, no matter how much
space is provided deeper in the network. -/
theorem profile_outer_lower {k inner : ℕ} {n m : Fin k → ℕ} (l : Fin k) (hl : l.val = 0)
    (hn : 2 ≤ n l) (hm : m l ≤ n l) (size : 2 * n l < inner * ∏ i, n i)
    (h : ProfileNonblocking n m inner 1 S) : 3 / 2 ≤ S := by
  obtain ⟨r, ok⟩ := h _ (testSource size) (testSink hn size) testRate
    (fun e => ⟨(by norm_num : (0 : ℚ) < 1 / 2).trans_le (test_bounds e).1, (test_bounds e).2⟩)
    (test_valid hn size)
  obtain ⟨i, j, ne, one, same, meet⟩ := test_conflict hn size (fun e => Fin.castLE hm (r e l))
  have color := Fin.castLE_inj.mp same
  have stride : prefixProduct n (l.val + 1) = n l := by
    rw [prefixProduct_succ, hl, prefixProduct_zero, one_mul]
  have early (e) : path (r e) (l.val + 1) = [(r e l).val] := by
    rw [path_succ, hl]; rfl
  have side (x : Fin (2 * n l + 1) → Fin (inner * ∏ i, n i))
      (bound : ∀ a p, (link n x r l a p).sum testRate ≤ S)
      (eq : (x i).val / n l = (x j).val / n l) : testRate i + testRate j ≤ S := by
    rw [← sum_pair ne]
    apply le_trans _ (bound ((x j).val / n l) [(r j l).val])
    apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => (by norm_num : (0 : ℚ) ≤ 1 / 2).trans (test_bounds e).1)
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> simp [link, stride, early, eq, color]
  have pair := meet.elim (side _ (fun a p => (ok l a p).1)) (side _ (fun a p => (ok l a p).2))
  linarith [one, (test_bounds j).1]

theorem three_halves_le {θ : ℚ} (hθ : θ < 1 / 2) (h : NonblockingAbove θ S) : 3 / 2 ≤ S :=
  radix_obstruction (k := 2) (n := 2) (by decide) (by decide) (by decide) hθ
    (h 2 2 (by decide) (by decide))

theorem nonblocking_above_iff {θ : ℚ} (lo : 1 / 3 ≤ θ) (hi : θ < 1 / 2) :
    NonblockingAbove θ S ↔ 3 / 2 ≤ S := by
  refine ⟨three_halves_le hi, fun h => (nonblocking_above 2).mono ?_ ?_⟩
  · norm_num; linarith
  · norm_num [harmonicSum, sum_range_succ]; linarith

/-- Any obstruction above three halves must use a rate at most one third. -/
theorem small_request_of_blocked {k m : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    {src dst : Fin m → Fin (n ^ (k + 1))} {rate : Fin m → ℚ} (hS : 3 / 2 ≤ S)
    (unit : ∀ r, rate r ≤ 1) (valid : PortAdmissible src dst rate)
    (blocked : ∀ route : Fin m → Fin k → Fin n, ¬WithinLinkCapacity src dst rate route S) :
    ∃ r, rate r ≤ 1 / 3 := by
  by_contra! large
  obtain ⟨route, ok⟩ := (nonblocking_above_iff le_rfl (by norm_num)).mpr hS k n hk hn m src dst rate
    (fun r => ⟨large r, unit r⟩) valid
  exact blocked route ok

end MultirateClos
