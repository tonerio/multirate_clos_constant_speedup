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

public import MultirateClos.Balance

/-! Inductive preservation of the non-accumulating discrepancy invariant `Bound` across
all future port intervals `u` and recursion depths `T ≤ k`. -/

@[expose] public section

namespace MultirateClos

open Finset

variable {N m n k : ℕ}

theorem subnetworkPath_succ (c : Fin k → Fin n) (t : ℕ) (ht : t < k) :
    subnetworkPath c (t + 1) = subnetworkPath c t ++ [c ⟨t, ht⟩] := by
  simp [subnetworkPath, ht]

theorem subnetworkPath_same (a b : Fin k → Fin n) (l : ℕ)
    (h : ∀ j : Fin k, j.val < l → a j = b j) :
    subnetworkPath a l = subnetworkPath b l := by
  induction l with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < k
    · simp only [subnetworkPath, ht, ↓reduceDIte]
      rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h ⟨t, ht⟩ (Nat.lt_succ_self t)]
    · simp only [subnetworkPath, ht, ↓reduceDIte]
      exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj))

/-- Requests belonging to port quotient block `a` at stride `u` and rate bucket `i`. -/
def group (x : Fin m → Fin N) (w : Fin m → ℕ) (u a i : ℕ) : Finset (Fin m) :=
  univ.filter fun r => (x r).val / u = a ∧ w r = i

def sectionKey (x : Fin m → Fin N) (w : Fin m → ℕ) (rte : Fin m → Fin k → Fin n)
    (t i : ℕ) (p : List (Fin n)) (r : Fin m) : ℕ :=
  if w r = i ∧ subnetworkPath (rte r) t = p then (x r).val else N

theorem group_segment (x : Fin m → Fin N) (w : Fin m → ℕ) (rte : Fin m → Fin k → Fin n)
    (t u a i : ℕ) (p : List (Fin n)) : Segment (sectionKey x w rte t i p)
      ((group x w u a i).filter fun r => subnetworkPath (rte r) t = p) := by
  intro b hb d hd e h1 h2
  simp only [group, mem_filter, mem_univ, true_and] at hb hd ⊢
  unfold sectionKey at h1 h2
  rw [ite_eq_left (And.intro hb.1.2 hb.2)] at h1
  rw [ite_eq_left (And.intro hd.1.2 hd.2)] at h2
  split_ifs at h1 h2 with he
  · refine ⟨⟨le_antisymm ((Nat.div_le_div_right h2).trans hd.1.1.le)
      (hb.1.1.ge.trans (Nat.div_le_div_right h1)), he.1⟩, he.2⟩
  · exact (not_le.mpr (x d).isLt h2).elim

def Bound (x : Fin m → Fin N) (w : Fin m → ℕ) (rte : Fin m → Fin k → Fin n) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ u a i : ℕ, ∀ p : List (Fin n),
    (#((group x w u a i).filter fun r => subnetworkPath (rte r) t = p) - 2) * n ^ t ≤
      #(group x w u a i)

theorem start (x : Fin m → Fin N) (w : Fin m → ℕ) (rte : Fin m → Fin k → Fin n) :
    Bound x w rte 0 := by
  intro t ht u a i p
  have et : t = 0 := by omega
  rw [et, pow_zero, mul_one]
  exact (Nat.sub_le _ _).trans (card_filter_le _ _)

def step (rte : Fin m → Fin k → Fin n) (w : Fin m → ℕ) (t : ℕ) (ht : t < k)
    (c : ℕ → List (Fin n) → Fin m → Fin n) (r : Fin m) : Fin k → Fin n :=
  Function.update (rte r) (⟨t, ht⟩ : Fin k) (c (w r) (subnetworkPath (rte r) t) r)

theorem advance {x : Fin m → Fin N} {w : Fin m → ℕ} {rte : Fin m → Fin k → Fin n} {t : ℕ}
    (prev : Bound x w rte t) (ht : t < k) (c : ℕ → List (Fin n) → Fin m → Fin n)
    (hc : ∀ i p, Balanced (sectionKey x w rte t i p) (c i p)) :
    Bound x w (step rte w t ht c) (t + 1) := by
  intro s hs u a i p
  have early (r : Fin m) (l : ℕ) (hl : l ≤ t) :
      subnetworkPath (step rte w t ht c r) l = subnetworkPath (rte r) l := by
    apply subnetworkPath_same
    intro j hj
    exact Function.update_of_ne
      (show j ≠ (⟨t, ht⟩ : Fin k) from fun h => by subst j; simp at hj; omega) _ _
  by_cases e : s ≤ t
  · simp_rw [fun r => early r s e]
    exact prev s e u a i p
  have es : s = t + 1 := by omega
  subst s
  have late (r : Fin m) : subnetworkPath (step rte w t ht c r) (t + 1) =
      subnetworkPath (rte r) t ++ [c (w r) (subnetworkPath (rte r) t) r] := by
    rw [subnetworkPath_succ _ t ht, early r t le_rfl]
    exact congrArg (fun b => subnetworkPath (rte r) t ++ [b]) (Function.update_self _ _ _)
  simp_rw [late]
  have done (q : List (Fin n)) (j : Fin n) (hp : p = q ++ [j]) :
      ((group x w u a i).filter fun r => subnetworkPath (rte r) t ++
        [c (w r) (subnetworkPath (rte r) t) r] = p) =
      (((group x w u a i).filter fun r => subnetworkPath (rte r) t = q).filter
        fun r => c i q r = j) := by
    ext r
    simp only [mem_filter, hp, ← List.concat_eq_append, List.concat_inj]
    constructor
    · rintro ⟨hr, hq, hj⟩
      rw [(mem_filter.mp hr).2.2, hq] at hj
      exact ⟨⟨hr, hq⟩, hj⟩
    · rintro ⟨⟨hr, hq⟩, hj⟩
      exact ⟨hr, hq, by rw [(mem_filter.mp hr).2.2, hq, hj]⟩
  by_cases ep : ∃ q j, p = q ++ [j]
  · obtain ⟨q, j, hp⟩ := ep
    rw [done q j hp, pow_succ', ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (hc i q _ (group_segment x w rte t u a i q) j)).trans
      (prev t le_rfl u a i q)
  · have ne (r : Fin m) : subnetworkPath (rte r) t ++ [c (w r) (subnetworkPath (rte r) t) r] ≠ p :=
      fun eq => ep ⟨_, _, eq.symm⟩
    simp [ne]

theorem balanced_prefixes (hn : 0 < n) (x y : Fin m → Fin N) (w : Fin m → ℕ)
    (T : ℕ) (hT : T ≤ k) : ∃ rte : Fin m → Fin k → Fin n, Bound x w rte T ∧ Bound y w rte T := by
  induction T with
  | zero => exact ⟨fun _ _ => ⟨0, hn⟩, start _ _ _, start _ _ _⟩
  | succ t ih =>
    obtain ⟨rte, hx, hy⟩ := ih (by omega)
    choose c cx cy using fun i p =>
      split_both hn (sectionKey x w rte t i p) (sectionKey y w rte t i p)
    exact ⟨_, advance hx hT c cx, advance hy hT c cy⟩

end MultirateClos
