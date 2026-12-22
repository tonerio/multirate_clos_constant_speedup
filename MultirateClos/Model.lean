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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace MultirateClos

open scoped BigOperators

/-- Subnetwork path reached after the first `t` middle-subnetwork choices `c 0, ..., c (t - 1)`
in a `(2k + 1)`-stage symmetric recursive Clos network of radix `n`. -/
def subnetworkPath {k n : ℕ} (c : Fin k → Fin n) : ℕ → List (Fin n)
  | 0 => []
  | t + 1 => if h : t < k then subnetworkPath c t ++ [c ⟨t, h⟩] else subnetworkPath c t

/-- Stage-`l` crossbar coordinate `(subnetworkPath c l, p / n ^ (l + 1))` traversed by port `p`
under middle-subnetwork assignment `c`. -/
def stageCrossbar {k n : ℕ} (p : ℕ) (c : Fin k → Fin n) (l : Fin k) : List (Fin n) × ℕ :=
  (subnetworkPath c l.val, p / n ^ (l.val + 1))

/-- A finite family of `m` multirate connection demands `(src r, dst r, rate r)` on `N` ports is
port-admissible when every input port and every output port carries total rate at most `1`. -/
def PortAdmissible {N m : ℕ} (src dst : Fin m → Fin N) (rate : Fin m → ℚ) : Prop :=
  (∀ i : Fin N, (Finset.univ.filter fun r => src r = i).sum rate ≤ 1) ∧
  (∀ o : Fin N, (Finset.univ.filter fun r => dst r = o).sum rate ≤ 1)

/-- Unsplittable routing `route` satisfies internal link capacity `S` when, at every recursion
depth `l < k`, every link between a stage-`l` input crossbar (or output crossbar) and a middle
subnetwork `mid` carries total rate at most `S`. -/
def WithinLinkCapacity {k n m : ℕ} (src dst : Fin m → Fin (n ^ (k + 1))) (rate : Fin m → ℚ)
    (route : Fin m → Fin k → Fin n) (S : ℚ) : Prop :=
  ∀ (l : Fin k) (mid : Fin n) (sw : List (Fin n) × ℕ),
    (Finset.univ.filter fun r =>
        stageCrossbar (src r).val (route r) l = sw ∧ route r l = mid).sum rate ≤ S ∧
    (Finset.univ.filter fun r =>
        stageCrossbar (dst r).val (route r) l = sw ∧ route r l = mid).sum rate ≤ S

/-- Uniform rearrangeably nonblocking predicate at speedup `S` across all recursion depths `k ≥ 1`
and all switch radices `n ≥ 2` on `N = n ^ (k + 1)` ports with connection rates in `(0, 1]`. -/
def RearrangeablyNonblocking (S : ℚ) : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 2 ≤ n →
    ∀ (m : ℕ) (src dst : Fin m → Fin (n ^ (k + 1))) (rate : Fin m → ℚ),
      (∀ r, 0 < rate r ∧ rate r ≤ 1) → PortAdmissible src dst rate →
      ∃ route : Fin m → Fin k → Fin n, WithinLinkCapacity src dst rate route S

end MultirateClos
