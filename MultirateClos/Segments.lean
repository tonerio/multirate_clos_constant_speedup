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
public import MultirateClos.Refinement

/-! Arbitrary segments, not just nested port blocks. Retaining the shift on the
right at every split gives the same shift at all depths, even if the splitting
factor is different at every level. The sharper ceiling theorem uses other routes. -/

@[expose] public section
namespace MultirateClos
open Finset

variable {k d : ℕ} {m : Fin k → ℕ}

def activeKey (f : Fin d → ℕ) (r : Fin d → Choices m) (t : ℕ) (p : List ℕ) (e : Fin d) : ℕ :=
  if path (r e) t = p then f e else univ.sup f + 1

theorem active_segment {f : Fin d → ℕ} {s : Finset (Fin d)} (h : Segment f s)
    (r : Fin d → Choices m) (t : ℕ) (p : List ℕ) :
    Segment (activeKey f r t p) (s.filter fun e => path (r e) t = p) := by
  intro a ha b hb e l u
  obtain ⟨as, ap⟩ := mem_filter.mp ha
  obtain ⟨bs, bp⟩ := mem_filter.mp hb
  by_cases ep : path (r e) t = p
  · simp only [activeKey, ap, bp, ep, ↓reduceIte] at l u
    exact mem_filter.mpr ⟨h a as b bs e l u, ep⟩
  · simp only [activeKey, bp, ep, ↓reduceIte] at u
    exact (not_lt_of_ge (le_sup (f := f) (mem_univ b)) u).elim

def SegmentQuota (f : Fin d → ℕ) (r : Fin d → Choices m) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ p : List ℕ, ∀ s : Finset (Fin d), Segment f s →
    (#(s.filter fun e => path (r e) t = p) - 2) * prefixProduct m t ≤ #s - 2

theorem segment_routes (f g : Fin d → ℕ) (hm : ∀ i, 1 ≤ m i) (T : ℕ) (ht : T ≤ k) :
    ∃ r : Fin d → Choices m, SegmentQuota f r T ∧ SegmentQuota g r T := by
  induction T with
  | zero =>
    let r : Fin d → Choices m := fun _ i => ⟨0, hm i⟩
    have base (u : Fin d → ℕ) : SegmentQuota u r 0 := by
      intro t h p s _
      rw [Nat.eq_zero_of_le_zero h, prefixProduct_zero, mul_one]
      exact Nat.sub_le_sub_right (card_filter_le _ _) _
    exact ⟨r, base f, base g⟩
  | succ t ih =>
    let l : Fin k := ⟨t, ht⟩
    obtain ⟨r, left, right⟩ := ih (by omega)
    choose c cf cg using fun p : List ℕ => split_both (hm l) (activeKey f r t p) (activeKey g r t p)
    let z (e : Fin d) : Choices m := Function.update (r e) l (c (path (r e) t) e)
    have early (e : Fin d) (u : ℕ) (hu : u ≤ t) : path (z e) u = path (r e) u := by
      apply path_same
      intro i hi
      exact Function.update_of_ne (show i ≠ l from fun h => by subst i; exact (not_lt_of_ge hu) hi) _ _
    have late (e : Fin d) : path (z e) (t + 1) = path (r e) t ++ [(c (path (r e) t) e).val] := by
      rw [path_succ (z e) l, early e t le_rfl]
      simp only [z, Function.update_self]
    have next (v : Fin d → ℕ) (prev : SegmentQuota v r t)
        (color : ∀ p, Balanced (activeKey v r t p) (c p)) : SegmentQuota v z (t + 1) := by
      intro u hu p s seg
      by_cases before : u ≤ t
      · simp_rw [fun e => early e u before]
        exact prev u before p s seg
      obtain rfl : u = t + 1 := by omega
      simp_rw [late]
      by_cases endPath : ∃ (q : List ℕ) (j : Fin (m l)), p = q ++ [j.val]
      · obtain ⟨q, j, rfl⟩ := endPath
        have eq : (s.filter fun e => path (r e) t ++ [(c (path (r e) t) e).val] = q ++ [j.val]) =
            ((s.filter fun e => path (r e) t = q).filter fun e => c q e = j) := by
          ext e
          simp only [mem_filter, ← List.concat_eq_append, List.concat_inj, Fin.ext_iff]
          by_cases pe : path (r e) t = q <;> simp [pe]
        rw [eq, prefixProduct_succ m l, mul_comm _ (m l), ← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (color q _ (active_segment seg r t q) j)).trans
          (prev t le_rfl q s seg)
      · have impossible (e) : path (r e) t ++ [(c (path (r e) t) e).val] ≠ p :=
          fun he => endPath ⟨_, _, he.symm⟩
        simp [impossible]
    exact ⟨z, next f left cf, next g right cg⟩

end MultirateClos
