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

public import MultirateClos.Model

/-! Heterogeneous outer-to-inner profiles. There are `k` pairs of outer stages and
one central crossbar. The two sides of each pair have the same radix. -/

@[expose] public section
namespace MultirateClos
open Finset

/-- Product of the first `t` entries of a profile, starting at the outside. -/
def prefixProduct {k : ℕ} (v : Fin k → ℕ) (t : ℕ) : ℕ :=
  ∏ l : Fin k with l.val < t, v l

/-- The full sequence of choices for one unsplittable connection. -/
abbrev Choices {k : ℕ} (m : Fin k → ℕ) := (l : Fin k) → Fin (m l)

/-- Prefix of middle-subnetwork choices, recorded as natural numbers. -/
def path {k : ℕ} {m : Fin k → ℕ} (c : Choices m) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] fun t p =>
    if h : t < k then p ++ [(c ⟨t, h⟩).val] else p

/-- A link is indexed by the port quotient `a` and the path `p` *including* the
chosen middle subnetwork at `l`. The same choices are used on the two sides. -/
def link {k N d : ℕ} (n : Fin k → ℕ) {m : Fin k → ℕ} (x : Fin d → Fin N)
    (route : Fin d → Choices m) (l : Fin k) (a : ℕ) (p : List ℕ) : Finset (Fin d) :=
  univ.filter fun e => (x e).val / prefixProduct n (l.val + 1) = a ∧ path (route e) (l.val + 1) = p

/-- Every input-side and output-side internal link respects the same capacity. -/
def WithinProfileCapacity {k N d : ℕ} (n : Fin k → ℕ) {m : Fin k → ℕ}
    (src dst : Fin d → Fin N) (rate : Fin d → ℚ) (route : Fin d → Choices m) (S : ℚ) : Prop :=
  ∀ (l : Fin k) (a : ℕ) (p : List ℕ),
    (link n src route l a p).sum rate ≤ S ∧ (link n dst route l a p).sum rate ≤ S

/-- Rearrangeability for fixed outer radices `n`, middle counts `m`, innermost
crossbar size `inner`, maximum rate `B` and internal capacity `S`. -/
def ProfileNonblocking {k : ℕ} (n m : Fin k → ℕ) (inner : ℕ) (B S : ℚ) : Prop :=
  ∀ (d : ℕ) (src dst : Fin d → Fin (inner * ∏ l, n l)) (rate : Fin d → ℚ),
    (∀ e, 0 < rate e ∧ rate e ≤ B) → PortAdmissible src dst rate →
    ∃ route : Fin d → Choices m, WithinProfileCapacity n src dst rate route S

/-- The cumulative multiplicity-to-radix ratio is at least `α` at every link depth.
This permits local contractions paid for by earlier expansion. -/
def PrefixExpansion {k : ℕ} (n m : Fin k → ℕ) (α : ℚ) : Prop :=
  ∀ l : Fin k, α * (prefixProduct n (l.val + 1) : ℚ) ≤ prefixProduct m (l.val + 1)

end MultirateClos
