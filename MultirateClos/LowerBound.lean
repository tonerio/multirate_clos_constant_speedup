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

public import MultirateClos.Speedup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

/-! Finite 5-connection obstruction at radix `n = 2`, depth `k = 2` (`N = 8` ports), showing that
every universal constant speedup satisfies `3 / 2 ≤ S`. -/

@[expose] public section

namespace MultirateClos

open Finset

def source5 : Fin 5 → Fin 8 := ![0, 0, 1, 2, 3]
def sink5 : Fin 5 → Fin 8 := ![0, 2, 4, 1, 3]
def rate5 : Fin 5 → ℚ := ![1 / 2, 1 / 2, 1, 1, 1]

theorem ports5 : PortAdmissible source5 sink5 rate5 := by
  unfold PortAdmissible
  simp only [sum_filter, Fin.sum_univ_succ]
  decide +kernel

def firstLoad (x : Fin 5 → Fin 8) (c : Fin 5 → Fin 2) (j : Fin 2) (i : ℕ) : ℚ :=
  (univ.filter fun r => (x r).val / 2 = i ∧ c r = j).sum rate5

set_option maxHeartbeats 800000 in
theorem conflict5 (c : Fin 5 → Fin 2) : ∃ j : Fin 2,
    3 / 2 ≤ firstLoad source5 c j 0 ∨ 3 / 2 ≤ firstLoad source5 c j 1 ∨
    3 / 2 ≤ firstLoad sink5 c j 0 ∨ 3 / 2 ≤ firstLoad sink5 c j 1 := by
  have h : ∀ a b d e f : Fin 2, ∃ j : Fin 2,
      3 / 2 ≤ firstLoad source5 ![a, b, d, e, f] j 0 ∨
      3 / 2 ≤ firstLoad source5 ![a, b, d, e, f] j 1 ∨
      3 / 2 ≤ firstLoad sink5 ![a, b, d, e, f] j 0 ∨
      3 / 2 ≤ firstLoad sink5 ![a, b, d, e, f] j 1 := by
    simp only [firstLoad, sum_filter, Fin.sum_univ_succ]
    decide +kernel
  have hc : ![c 0, c 1, c 2, c 3, c 4] = c := by funext i; fin_cases i <;> rfl
  simpa only [hc] using h (c 0) (c 1) (c 2) (c 3) (c 4)

theorem lower_bound_three_halves (S : ℚ) (h : RearrangeablyNonblocking S) :
    (3 / 2 : ℚ) ≤ S := by
  obtain ⟨rte, ok⟩ := h 2 2 (by decide) (by decide) 5 source5 sink5 rate5
    (by intro i; fin_cases i <;> norm_num [rate5]) ports5
  obtain ⟨j, hj⟩ := conflict5 (fun r => rte r 0)
  have lt (i : ℕ) : firstLoad source5 (fun r => rte r 0) j i ≤ S ∧
      firstLoad sink5 (fun r => rte r 0) j i ≤ S := by
    simpa [firstLoad, stageCrossbar, subnetworkPath] using ok 0 j ([], i)
  rcases hj with h0 | h1 | h2 | h3
  · exact h0.trans (lt 0).1
  · exact h1.trans (lt 1).1
  · exact h2.trans (lt 0).2
  · exact h3.trans (lt 1).2

end MultirateClos
