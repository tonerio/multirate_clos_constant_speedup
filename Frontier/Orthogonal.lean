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

public import Std

@[expose] public section

/-!
# A sharp obstruction for monotone rate classes

Rates 1/j for 1 ≤ j ≤ 22. An interval (a,b] groups consecutive denominators.
Take k+1 requests from a class. Its strict quota costs k/b, and its first k+1
rank caps have sum ∑_{j=1}^{k+1} 1/max(a+1,j). Both quantities are scaled by D.

This file proves the exact minimax value of this integer problem, independently
of any routing theorem. It models consecutive-band partitions for the
MultirateClos.Ranked relaxation, separate from unrestricted optimal routing.
-/

namespace Frontier.Orthogonal

abbrev Band := Nat × Nat
def D : Nat := 232792560
def threshold : Nat := 698605908

theorem scale_exact (j : Nat) (hj : 0 < j) (h : j ≤ 22) : D / j * j = D := by
  have h' : ∀ j ∈ List.range 23, 0 < j → D / j * j = D := by decide +kernel
  exact h' j (List.mem_range.mpr (by omega)) hj

theorem value_exact : threshold * 1020 = 3061 * D ∧ 3 * D < threshold := by decide

/-- Consecutive nonempty bands, starting after a, next endpoint at least lo. -/
inductive Cuts : Nat → Nat → List Band → Prop where
  | stop {lo} : Cuts 22 lo []
  | more {a lo b t} : a < b → lo ≤ b → b ≤ 22 → Cuts b (b+1) t →
      Cuts a lo ((a,b) :: t)

def gain (a : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => gain a r + D / max (a+1) (r+1)

/-- Every band gets its first rank for free. k counts additional ranks. -/
inductive Pick : List Band → Nat → Nat → Prop where
  | nil : Pick [] 0 0
  | take {a b t c v k} : k < b → Pick t c v →
      Pick ((a,b)::t) (c + k * (D / b)) (v + gain a (k+1))

def Hits (s : List Band) : Prop := ∃ c v, Pick s c v ∧ c < D ∧ threshold ≤ v

private theorem extendHits {s t : List Band} {a lo : Nat}
    (h : Cuts a lo t) (hs : Hits s) : Hits (t.reverse ++ s) := by
  induction h generalizing s with
  | stop => exact hs
  | @more a lo b t hab _ _ _ ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply ih
    obtain ⟨c,v,hp,hc,hv⟩ := hs
    refine ⟨_,_, Pick.take (k:=0) (by omega) hp, ?_, ?_⟩
    · simpa using hc
    · exact Nat.le_add_right_of_le hv

private theorem liftLast {a lo b : Nat} {s : List Band}
    (hlo : 0 < lo) (hb : lo ≤ b) (h : Hits ((a,lo)::s)) : Hits ((a,b)::s) := by
  obtain ⟨_,_,hp,hc,hv⟩ := h
  cases hp with
  | @take _ _ _ c v k hk ht =>
    refine ⟨_,_, Pick.take (k:=k) (by omega) ht, ?_, hv⟩
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.div_le_div_left hb hlo)) c) hc

/- A leaf supplies a vector of extra ranks, in reverse band order.
   A branch tries the least remaining endpoint, then all larger ones. -/
private inductive Cert where
  | leaf : List Nat → Cert
  | branch : Cert → Cert → Cert

private def score : List Band → List Nat → Option (Nat × Nat)
  | [], [] => some (0,0)
  | (a,b)::t, k::ks =>
    if k < b then
      (score t ks).map fun (c,v) => (c + k * (D/b), v + gain a (k+1))
    else none
  | _, _ => none

private theorem score_sound {s : List Band} {ks : List Nat} {c v : Nat}
    (h : score s ks = some (c,v)) : Pick s c v := by
  induction s generalizing ks c v with
  | nil =>
    cases ks <;> simp [score] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .nil
  | cons ab t ih =>
    obtain ⟨a,b⟩ := ab
    cases ks with
    | nil => simp [score] at h
    | cons k ks =>
      simp only [score] at h
      split at h
      · rename_i hk
        cases hs : score t ks with
        | none => simp [hs] at h
        | some p =>
          obtain ⟨c',v'⟩ := p
          simp [hs] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .take hk (ih hs)
      · contradiction

private def verify : Cert → List Band → Nat → Nat → Bool
  | .leaf ks, s, a, lo =>
    match score ((a,lo)::s) ks with
    | none => false
    | some (c,v) => decide (c < D ∧ threshold ≤ v)
  | .branch l r, s, a, lo =>
    decide (lo < 22) && verify l ((a,lo)::s) lo (lo+1) && verify r s a (lo+1)

private theorem verify_sound {z : Cert} {s t : List Band} {a lo : Nat}
    (ok : verify z s a lo = true) (ha : a < 22) (hl : a < lo)
    (ht : Cuts a lo t) : Hits (t.reverse ++ s) := by
  induction z generalizing s t a lo with
  | leaf ks =>
    cases ht with
    | stop => omega
    | @more a lo b t _ h _ ht =>
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      apply extendHits ht
      apply liftLast (lo:=lo) (by omega) h
      simp only [verify] at ok
      cases hs : score ((a,lo)::s) ks with
      | none => simp [hs] at ok
      | some p =>
        obtain ⟨c,v⟩ := p
        simp only [hs, decide_eq_true_eq] at ok
        exact ⟨c,v,score_sound hs,ok⟩
  | branch l r il ir =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases ht with
    | stop => omega
    | @more a lo b t hab h hb ht =>
      rcases Nat.eq_or_lt_of_le h with e | e
      · subst b
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact il ok.1.2 ok.1.1 (Nat.lt_succ_self _) ht
      · exact ir ok.2 ha (by omega) (.more hab e hb ht)

/- BEGIN GENERATED CERTIFICATE -/
private def node0 : Cert :=
  (.branch (.branch (.branch (.leaf [4,0,0,1,1,0])
    (.leaf [1,1,1,2,0]))
    (.branch (.leaf [0,2,1,2,0])
    (.branch (.leaf [2,4,0,1,0])
    (.leaf [7,1,0,0]))))
    (.branch (.branch (.leaf [0,1,2,2,0])
    (.branch (.branch (.leaf [4,0,0,2,1,0])
    (.leaf [2,1,1,2,0]))
    (.branch (.leaf [1,2,1,2,0])
    (.branch (.leaf [3,7,0,0,0])
    (.leaf [9,1,0,0])))))
    (.branch (.branch (.leaf [1,0,4,1,0])
    (.branch (.leaf [2,0,2,2,0])
    (.branch (.leaf [2,1,5,0,0])
    (.leaf [6,3,0,0]))))
    (.branch (.leaf [1,5,1,0])
    (.branch (.leaf [3,6,0,0])
    (.leaf [7,1,0]))))))

private def node1 : Cert :=
  (.branch (.branch (.branch (.branch (.leaf [5,0,1,0,0,0])
    (.leaf [5,0,1,0,0]))
    (.branch (.leaf [2,4,0,0,0])
    (.branch (.leaf [4,3,0,0,0])
    (.leaf [7,0,0,0]))))
    (.branch (.branch (.leaf [0,1,4,0,0])
    (.branch (.leaf [2,1,3,0,0])
    (.branch (.leaf [3,5,0,0,0])
    (.leaf [7,1,0,0]))))
    (.branch (.branch (.leaf [3,2,2,0,0])
    (.branch (.leaf [4,0,3,0,0])
    (.leaf [4,3,0,0])))
    (.branch (.leaf [3,4,0,0])
    (.leaf [5,1,0])))))
    (.branch node0
    (.branch (.branch (.branch (.leaf [3,0,0,3,0])
    (.branch (.leaf [4,1,0,2,0])
    (.leaf [5,0,2,0])))
    (.branch (.branch (.leaf [4,0,1,2,0])
    (.branch (.leaf [3,0,2,2,0])
    (.branch (.leaf [5,0,1,2,0])
    (.leaf [6,0,2,0]))))
    (.branch (.leaf [0,3,3,0])
    (.branch (.leaf [1,4,2,0])
    (.branch (.leaf [3,5,1,0])
    (.leaf [8,1,0]))))))
    (.branch (.branch (.leaf [1,0,5,0])
    (.branch (.leaf [2,2,3,0])
    (.branch (.leaf [2,1,4,0])
    (.leaf [3,4,0]))))
    (.branch (.leaf [1,6,0])
    (.branch (.leaf [4,4,0])
    (.branch (.leaf [5,4,0])
    (.leaf [9,0]))))))))

private def node2 : Cert :=
  (.branch (.branch (.branch (.leaf [5,0,0,0,0,1])
    (.branch (.leaf [4,0,0,1,0,1])
    (.leaf [4,0,1,0,1])))
    (.branch (.branch (.leaf [3,0,2,0,0,1])
    (.branch (.leaf [5,0,1,0,0,1])
    (.leaf [5,1,0,0,1])))
    (.branch (.leaf [1,4,0,0,1])
    (.branch (.leaf [3,3,0,0,1])
    (.leaf [6,0,0,1])))))
    (.branch (.branch (.branch (.leaf [3,0,1,1,0,1])
    (.branch (.leaf [3,0,0,2,0,1])
    (.branch (.leaf [5,2,0,0,0,1])
    (.leaf [9,0,1,0,0]))))
    (.branch (.branch (.leaf [3,0,0,2,0,1])
    (.branch (.leaf [4,0,1,1,0,1])
    (.branch (.leaf [3,3,1,0,0,1])
    (.leaf [6,1,0,0,1]))))
    (.branch (.leaf [1,5,0,0,1])
    (.branch (.leaf [1,4,1,0,1])
    (.leaf [7,0,0,1])))))
    (.branch (.branch (.leaf [2,0,3,0,1])
    (.branch (.leaf [0,2,3,0,1])
    (.branch (.leaf [1,0,4,0,1])
    (.branch (.leaf [1,3,2,0,1])
    (.leaf [6,1,0,1])))))
    (.branch (.leaf [0,5,0,1])
    (.branch (.leaf [2,4,0,1])
    (.leaf [6,0,1]))))))

private def node3 : Cert :=
  (.branch (.branch (.leaf [3,1,0,0,1,1])
    (.branch (.leaf [2,1,1,0,1,1])
    (.branch (.leaf [4,3,0,0,0,1])
    (.leaf [7,0,0,0,1]))))
    (.branch (.branch (.leaf [2,0,2,0,1,1])
    (.branch (.leaf [1,0,0,1,2,1])
    (.branch (.leaf [3,0,0,0,2,1])
    (.leaf [4,1,0,1,1]))))
    (.branch (.branch (.leaf [2,0,4,0,0,1])
    (.branch (.leaf [2,1,0,0,2,1])
    (.branch (.leaf [3,0,2,0,1,1])
    (.leaf [7,1,0,0,1]))))
    (.branch (.leaf [0,6,0,0,1])
    (.leaf [7,0,0,1])))))

private def node4 : Cert :=
  (.branch (.branch (.leaf [1,0,0,1,2,1])
    (.branch (.leaf [1,0,0,1,2,1])
    (.branch (.leaf [2,1,0,0,2,1])
    (.branch (.leaf [3,5,0,0,0,1])
    (.leaf [8,0,0,0,1])))))
    (.branch (.branch (.leaf [0,0,1,1,2,1])
    (.branch (.leaf [1,2,0,0,2,1])
    (.branch (.leaf [0,3,0,0,2,1])
    (.branch (.leaf [2,4,0,0,1,1])
    (.leaf [9,0,0,0,1])))))
    (.branch (.branch (.leaf [0,0,5,1,0,1])
    (.branch (.leaf [1,1,5,0,0,1])
    (.branch (.leaf [0,2,5,0,0,1])
    (.branch (.leaf [2,6,1,0,0,1])
    (.branch (.leaf [3,7,0,0,0,1])
    (.leaf [10,0,0,0,1]))))))
    (.branch (.branch (.leaf [2,0,4,1,0,1])
    (.branch (.leaf [2,0,4,1,0,1])
    (.branch (.leaf [3,0,5,0,0,1])
    (.branch (.leaf [2,1,5,0,0,1])
    (.branch (.leaf [4,1,4,0,0,1])
    (.leaf [11,0,0,0,1]))))))
    (.branch (.leaf [2,6,0,0,1])
    (.leaf [8,0,0,1]))))))

private def node5 : Cert :=
  (.branch (.branch (.leaf [1,0,1,2,1,1])
    (.branch (.leaf [1,0,0,3,1,1])
    (.branch (.leaf [2,0,0,4,0,1])
    (.branch (.leaf [3,1,0,3,0,1])
    (.leaf [9,0,0,0,1])))))
    (.branch (.branch (.leaf [1,0,0,3,1,1])
    (.branch (.leaf [2,0,0,4,0,1])
    (.branch (.leaf [1,0,0,3,1,1])
    (.branch (.leaf [1,1,0,4,0,1])
    (.leaf [8,0,1,0,1])))))
    (.branch (.branch (.leaf [2,0,0,4,0,1])
    (.branch (.leaf [1,0,0,3,1,1])
    (.branch (.leaf [1,0,1,4,0,1])
    (.branch (.leaf [1,0,1,4,0,1])
    (.branch (.leaf [1,8,1,0,0,1])
    (.leaf [11,0,0,0,1]))))))
    (.branch (.branch (.leaf [1,0,7,0,0,1])
    (.branch (.leaf [1,0,7,0,0,1])
    (.branch (.leaf [1,0,7,0,0,1])
    (.branch (.leaf [2,0,5,1,0,1])
    (.branch (.leaf [2,3,3,1,0,1])
    (.branch (.leaf [3,9,0,0,0,1])
    (.leaf [15,1,1,0,0])))))))
    (.branch (.leaf [1,6,1,0,1])
    (.leaf [9,0,0,1]))))))

private def node6 : Cert :=
  (.branch (.branch (.leaf [1,0,0,2,2,1])
    (.branch (.leaf [2,0,0,0,3,1])
    (.leaf [2,0,0,3,1])))
    (.branch (.branch (.leaf [2,0,0,0,3,1])
    (.branch (.leaf [3,0,0,1,2,1])
    (.leaf [1,1,0,3,1])))
    (.branch (.branch (.leaf [2,0,0,0,3,1])
    (.branch (.leaf [2,0,0,0,3,1])
    (.branch (.leaf [2,0,0,0,3,1])
    (.branch (.leaf [1,1,0,0,3,1])
    (.branch (.leaf [1,1,0,0,3,1])
    (.branch (.leaf [3,0,0,0,3,1])
    (.leaf [11,1,0,2,0])))))))
    (.branch (.leaf [0,2,0,3,1])
    (.branch (.leaf [0,2,0,3,1])
    (.branch (.leaf [1,9,0,2,0])
    (.branch (.leaf [2,6,0,3,0])
    (.leaf [14,0,1,0]))))))))

private def node7 : Cert :=
  (.branch (.branch (.leaf [3,0,0,1,2,1])
    (.branch (.leaf [2,0,0,0,3,1])
    (.branch (.leaf [2,0,0,0,3,1])
    (.branch (.leaf [2,0,0,0,3,1])
    (.leaf [2,0,2,2,1])))))
    (.branch (.branch (.leaf [2,0,0,0,3,1])
    (.branch (.leaf [2,0,0,0,3,1])
    (.branch (.leaf [2,0,0,2,2,1])
    (.leaf [1,0,1,3,1]))))
    (.branch (.branch (.leaf [2,0,0,0,3,1])
    (.branch (.leaf [2,0,0,2,2,1])
    (.leaf [1,0,1,3,1])))
    (.branch (.branch (.leaf [2,0,0,2,2,1])
    (.leaf [1,0,1,3,1]))
    (.branch (.leaf [1,0,1,3,1])
    (.branch (.leaf [0,2,2,2,1])
    (.branch (.leaf [1,10,0,2,0])
    (.leaf [13,1,1,0]))))))))

private def node8 : Cert :=
  (.branch (.branch (.leaf [0,1,0,3,1])
    (.branch (.leaf [0,0,1,3,1])
    (.branch (.leaf [0,0,1,3,1])
    (.branch (.branch (.leaf [3,0,1,0,2,1])
    (.leaf [2,0,0,3,1]))
    (.branch (.leaf [1,7,0,2,0])
    (.leaf [8,0,2,0]))))))
    (.branch (.branch (.branch (.leaf [2,0,0,1,2,1])
    (.branch (.leaf [1,0,0,0,3,1])
    (.branch (.leaf [3,1,0,0,2,1])
    (.leaf [4,0,0,2,1]))))
    (.branch (.branch (.leaf [1,0,0,0,3,1])
    (.branch (.leaf [3,0,1,0,2,1])
    (.leaf [2,0,0,3,1])))
    (.branch (.branch (.leaf [3,0,1,0,2,1])
    (.leaf [2,0,0,3,1]))
    (.branch (.leaf [1,1,0,3,1])
    (.branch (.leaf [1,1,0,3,1])
    (.branch (.leaf [2,5,0,3,0])
    (.leaf [8,1,2,0])))))))
    (.branch node6
    (.branch node7
    (.branch (.branch (.leaf [0,0,5,3,0])
    (.branch (.leaf [1,0,1,3,1])
    (.branch (.leaf [1,0,1,3,1])
    (.branch (.leaf [1,1,4,3,0])
    (.branch (.leaf [2,0,6,2,0])
    (.branch (.leaf [1,1,6,2,0])
    (.branch (.leaf [1,7,6,0,0])
    (.leaf [12,2,1,0]))))))))
    (.branch (.leaf [1,7,2,0])
    (.branch (.leaf [3,8,1,0])
    (.leaf [11,1,0]))))))))

private def node9 : Cert :=
  (.branch node2
    (.branch (.branch node3
    (.branch node4
    (.branch node5
    (.branch (.branch (.leaf [1,0,5,0,1])
    (.branch (.leaf [1,0,5,0,1])
    (.branch (.leaf [1,0,5,0,1])
    (.branch (.leaf [0,1,5,0,1])
    (.branch (.leaf [1,2,4,0,1])
    (.branch (.leaf [2,8,3,0,0])
    (.leaf [12,2,0,0])))))))
    (.branch (.branch (.leaf [3,0,4,0,1])
    (.branch (.leaf [2,0,5,0,1])
    (.leaf [2,5,0,1])))
    (.leaf [7,0,1]))))))
    (.branch node8
    (.branch (.branch (.branch (.leaf [2,0,0,3,1])
    (.branch (.leaf [2,0,0,3,1])
    (.leaf [1,0,4,1])))
    (.branch (.branch (.leaf [1,1,0,3,1])
    (.leaf [1,0,4,1]))
    (.branch (.leaf [1,0,4,1])
    (.branch (.leaf [0,1,4,1])
    (.branch (.leaf [0,5,4,0])
    (.branch (.leaf [1,6,3,0])
    (.branch (.leaf [3,7,2,0])
    (.leaf [10,2,0]))))))))
    (.branch (.branch (.leaf [1,0,4,1])
    (.branch (.leaf [1,2,3,1])
    (.branch (.leaf [0,1,4,1])
    (.branch (.leaf [2,0,4,1])
    (.leaf [2,4,1])))))
    (.branch (.leaf [1,5,1])
    (.leaf [6,1])))))))

private def node10 : Cert :=
  (.branch (.branch (.branch (.leaf [4,0,0,0,0,2])
    (.branch (.leaf [4,3,0,0,0,1])
    (.leaf [7,0,0,0,1])))
    (.branch (.branch (.leaf [3,0,0,1,0,2])
    (.branch (.leaf [4,1,0,0,0,2])
    (.leaf [8,0,0,0,1])))
    (.branch (.leaf [0,4,0,0,2])
    (.branch (.leaf [2,3,0,0,2])
    (.leaf [8,0,0,1])))))
    (.branch (.branch (.branch (.leaf [3,0,0,1,0,2])
    (.branch (.leaf [4,1,0,0,0,2])
    (.leaf [4,1,0,0,2])))
    (.branch (.branch (.leaf [4,0,1,0,0,2])
    (.branch (.leaf [4,0,0,1,0,2])
    (.branch (.leaf [5,0,1,0,0,2])
    (.leaf [8,1,0,0,1]))))
    (.branch (.leaf [1,4,0,0,2])
    (.branch (.leaf [1,7,0,0,1])
    (.leaf [7,1,0,1])))))
    (.branch (.branch (.leaf [1,0,5,0,1])
    (.branch (.leaf [0,1,5,0,1])
    (.branch (.leaf [0,1,5,0,1])
    (.branch (.leaf [1,8,0,0,1])
    (.leaf [8,1,0,1])))))
    (.branch (.branch (.leaf [2,1,4,0,1])
    (.branch (.leaf [2,0,5,0,1])
    (.branch (.leaf [2,0,5,0,1])
    (.leaf [1,6,0,1]))))
    (.branch (.leaf [1,6,0,1])
    (.leaf [8,0,1]))))))

private def node11 : Cert :=
  (.branch (.branch (.leaf [3,0,0,0,1,2])
    (.branch (.leaf [3,1,1,0,0,2])
    (.branch (.leaf [2,2,1,0,0,2])
    (.branch (.leaf [4,5,0,0,0,1])
    (.leaf [9,0,0,0,1])))))
    (.branch (.branch (.leaf [3,0,2,0,0,2])
    (.branch (.leaf [2,1,2,0,0,2])
    (.branch (.leaf [3,3,0,0,0,2])
    (.leaf [6,0,0,0,2]))))
    (.branch (.branch (.leaf [2,0,3,0,0,2])
    (.branch (.leaf [3,0,1,0,1,2])
    (.branch (.leaf [3,0,1,0,1,2])
    (.leaf [9,1,0,0,1]))))
    (.branch (.leaf [1,7,0,0,1])
    (.branch (.leaf [3,6,0,0,1])
    (.leaf [9,0,0,1]))))))

private def node12 : Cert :=
  (.branch (.branch (.leaf [2,0,0,1,1,2])
    (.branch (.leaf [1,0,1,1,1,2])
    (.branch (.leaf [2,4,0,0,0,2])
    (.branch (.leaf [4,6,0,0,0,1])
    (.leaf [10,0,0,0,1])))))
    (.branch (.branch (.leaf [0,0,0,1,2,2])
    (.branch (.leaf [2,0,0,0,2,2])
    (.branch (.leaf [2,3,0,1,0,2])
    (.branch (.leaf [3,4,0,0,0,2])
    (.leaf [11,0,0,0,1])))))
    (.branch (.branch (.leaf [2,0,0,0,2,2])
    (.branch (.leaf [2,0,2,0,1,2])
    (.branch (.leaf [2,0,4,0,0,2])
    (.branch (.leaf [2,4,1,0,0,2])
    (.leaf [9,2,0,0,1])))))
    (.branch (.branch (.leaf [2,0,7,0,0,1])
    (.branch (.leaf [2,0,7,0,0,1])
    (.branch (.leaf [2,3,5,0,0,1])
    (.branch (.leaf [3,1,6,0,0,1])
    (.leaf [7,4,0,0,1])))))
    (.branch (.leaf [1,7,1,0,1])
    (.leaf [10,0,0,1]))))))

private def node13 : Cert :=
  (.branch (.branch (.leaf [2,0,1,2,0,2])
    (.branch (.leaf [2,0,0,3,0,2])
    (.branch (.leaf [2,0,0,3,0,2])
    (.branch (.leaf [3,1,0,2,0,2])
    (.leaf [11,0,0,0,1])))))
    (.branch (.branch (.leaf [2,0,0,3,0,2])
    (.branch (.leaf [2,0,0,3,0,2])
    (.branch (.leaf [2,2,0,2,0,2])
    (.branch (.leaf [3,3,0,1,0,2])
    (.leaf [10,0,1,0,1])))))
    (.branch (.branch (.leaf [1,1,0,3,0,2])
    (.branch (.leaf [1,0,1,3,0,2])
    (.branch (.leaf [2,1,1,2,0,2])
    (.branch (.leaf [2,3,1,1,0,2])
    (.branch (.leaf [2,5,1,0,0,2])
    (.leaf [13,0,0,0,1]))))))
    (.branch (.branch (.leaf [2,0,8,0,0,1])
    (.branch (.leaf [2,0,8,0,0,1])
    (.branch (.leaf [2,0,2,2,0,2])
    (.branch (.leaf [2,0,5,0,0,2])
    (.branch (.leaf [3,2,3,0,0,2])
    (.leaf [14,0,0,0,1]))))))
    (.branch (.leaf [1,6,0,0,2])
    (.leaf [11,0,0,1]))))))

private def node14 : Cert :=
  (.branch (.branch (.leaf [2,0,0,0,4,1])
    (.branch (.leaf [3,1,0,0,3,1])
    (.leaf [1,1,0,4,1])))
    (.branch (.branch (.leaf [2,0,0,0,4,1])
    (.branch (.leaf [2,0,0,0,4,1])
    (.branch (.leaf [3,0,0,0,2,2])
    (.leaf [1,0,0,3,2]))))
    (.branch (.leaf [0,2,0,4,1])
    (.branch (.branch (.leaf [2,1,0,0,2,2])
    (.leaf [1,0,0,3,2]))
    (.branch (.branch (.leaf [2,0,5,0,0,2])
    (.branch (.leaf [3,0,8,0,0,1])
    (.branch (.leaf [3,0,8,0,0,1])
    (.branch (.leaf [3,0,8,0,0,1])
    (.leaf [2,9,0,0,1])))))
    (.leaf [9,0,1,1]))))))

private def node15 : Cert :=
  (.branch (.branch (.leaf [2,0,0,0,4,1])
    (.leaf [1,0,1,4,1]))
    (.branch (.branch (.leaf [3,0,0,1,3,1])
    (.branch (.leaf [2,1,0,0,2,2])
    (.leaf [1,0,0,3,2])))
    (.branch (.leaf [0,1,1,4,1])
    (.branch (.branch (.leaf [1,0,0,1,4,1])
    (.branch (.leaf [3,0,0,0,4,1])
    (.branch (.leaf [3,0,0,0,4,1])
    (.branch (.leaf [2,1,0,0,4,1])
    (.leaf [2,1,0,4,1])))))
    (.branch (.leaf [0,1,0,3,2])
    (.branch (.leaf [2,10,0,0,1])
    (.leaf [11,1,0,1])))))))

private def node16 : Cert :=
  (.branch (.leaf [0,0,5,2,1])
    (.branch (.leaf [0,0,5,2,1])
    (.branch (.branch (.leaf [2,0,0,2,3,1])
    (.branch (.leaf [3,0,0,0,4,1])
    (.branch (.leaf [2,1,0,0,4,1])
    (.branch (.leaf [2,0,0,7,0,1])
    (.branch (.leaf [2,0,1,0,4,1])
    (.leaf [2,0,4,2,1]))))))
    (.branch (.branch (.leaf [3,0,0,0,4,1])
    (.branch (.leaf [2,0,0,7,0,1])
    (.branch (.leaf [2,0,0,7,0,1])
    (.branch (.leaf [2,0,1,0,4,1])
    (.branch (.leaf [2,1,0,5,1,1])
    (.leaf [1,0,3,3,1]))))))
    (.branch (.branch (.leaf [2,0,1,0,4,1])
    (.branch (.leaf [2,0,1,0,4,1])
    (.branch (.leaf [2,0,2,1,3,1])
    (.branch (.leaf [2,0,2,1,3,1])
    (.leaf [1,0,3,3,1])))))
    (.branch (.leaf [0,11,1,0,1])
    (.branch (.leaf [2,9,0,1,1])
    (.leaf [14,0,0,1]))))))))

private def node17 : Cert :=
  (.branch (.branch (.leaf [0,0,0,5,1])
    (.branch (.branch (.leaf [3,0,1,0,1,2])
    (.leaf [2,0,0,4,1]))
    (.branch (.leaf [1,1,0,4,1])
    (.branch (.leaf [1,1,0,4,1])
    (.leaf [6,0,2,1])))))
    (.branch node14
    (.branch node15
    (.branch node16
    (.branch (.branch (.leaf [1,0,8,0,1])
    (.branch (.leaf [1,0,8,0,1])
    (.branch (.leaf [1,0,8,0,1])
    (.branch (.leaf [1,0,8,0,1])
    (.branch (.leaf [0,1,8,0,1])
    (.branch (.leaf [2,1,7,0,1])
    (.leaf [3,7,0,1])))))))
    (.branch (.leaf [0,6,2,1])
    (.leaf [10,0,1])))))))

private def node18 : Cert :=
  (.branch (.branch (.leaf [1,0,1,4,1])
    (.branch (.leaf [1,0,0,5,1])
    (.branch (.leaf [3,0,0,4,1])
    (.leaf [3,0,4,1]))))
    (.branch (.branch (.leaf [1,0,0,5,1])
    (.branch (.leaf [3,0,0,4,1])
    (.branch (.leaf [2,1,0,4,1])
    (.branch (.leaf [2,0,1,4,1])
    (.branch (.leaf [1,2,0,4,1])
    (.branch (.leaf [3,1,0,4,1])
    (.leaf [11,1,0,1])))))))
    (.branch (.branch (.leaf [3,0,0,4,1])
    (.branch (.leaf [2,0,1,4,1])
    (.branch (.leaf [2,0,1,4,1])
    (.branch (.leaf [1,1,1,4,1])
    (.branch (.leaf [3,1,0,4,1])
    (.leaf [4,0,4,1]))))))
    (.branch (.branch (.leaf [2,0,1,4,1])
    (.branch (.leaf [1,1,1,4,1])
    (.branch (.leaf [1,1,1,4,1])
    (.branch (.leaf [2,0,0,5,1])
    (.leaf [2,0,5,1])))))
    (.branch (.leaf [0,3,4,1])
    (.branch (.leaf [1,6,2,1])
    (.branch (.leaf [1,6,2,1])
    (.branch (.leaf [3,9,0,1])
    (.leaf [12,0,1])))))))))

private def node19 : Cert :=
  (.branch node10
    (.branch (.branch node11
    (.branch node12
    (.branch node13
    (.branch (.branch (.leaf [1,0,4,0,2])
    (.branch (.leaf [1,0,5,1,1])
    (.branch (.leaf [2,0,6,0,1])
    (.branch (.leaf [1,1,6,0,1])
    (.branch (.leaf [1,1,6,0,1])
    (.branch (.leaf [2,10,0,0,1])
    (.leaf [12,0,0,1])))))))
    (.branch (.leaf [0,8,0,1])
    (.branch (.leaf [3,6,0,1])
    (.leaf [9,0,1])))))))
    (.branch node17
    (.branch node18
    (.branch (.branch (.leaf [2,0,5,1])
    (.branch (.leaf [2,0,5,1])
    (.branch (.leaf [1,1,5,1])
    (.leaf [1,6,1]))))
    (.branch (.leaf [1,4,2])
    (.leaf [8,1])))))))

private def node20 : Cert :=
  (.branch (.branch (.leaf [2,0,0,1,3])
    (.branch (.leaf [1,1,0,1,3])
    (.branch (.leaf [3,3,0,0,2])
    (.leaf [6,0,0,2]))))
    (.branch (.branch (.leaf [1,0,1,1,3])
    (.branch (.leaf [3,0,1,0,3])
    (.branch (.leaf [2,1,1,0,3])
    (.leaf [7,0,0,2]))))
    (.branch (.branch (.leaf [2,1,1,0,3])
    (.branch (.leaf [3,0,3,0,2])
    (.branch (.leaf [2,1,3,0,2])
    (.leaf [2,4,0,2]))))
    (.branch (.leaf [1,5,0,2])
    (.branch (.leaf [1,5,0,2])
    (.leaf [9,0,1]))))))

private def node21 : Cert :=
  (.branch (.branch (.leaf [1,0,0,2,3])
    (.branch (.leaf [1,0,0,2,3])
    (.branch (.leaf [1,4,0,1,2])
    (.leaf [7,0,0,2]))))
    (.branch (.branch (.leaf [0,0,1,2,3])
    (.branch (.leaf [0,0,1,2,3])
    (.branch (.leaf [0,7,0,0,2])
    (.branch (.leaf [3,5,0,0,2])
    (.leaf [8,0,0,2])))))
    (.branch (.branch (.leaf [1,0,5,0,2])
    (.branch (.leaf [0,1,5,0,2])
    (.branch (.leaf [0,1,5,0,2])
    (.branch (.leaf [1,6,1,0,2])
    (.branch (.leaf [3,6,0,0,2])
    (.leaf [9,0,0,2]))))))
    (.branch (.branch (.leaf [3,0,4,0,2])
    (.branch (.leaf [2,1,4,0,2])
    (.branch (.leaf [2,0,5,0,2])
    (.branch (.leaf [2,0,5,0,2])
    (.branch (.leaf [4,0,4,0,2])
    (.leaf [10,0,0,2]))))))
    (.branch (.leaf [1,6,0,2])
    (.branch (.leaf [3,5,0,2])
    (.leaf [11,0,1])))))))

private def node22 : Cert :=
  (.branch (.branch (.leaf [1,0,1,3,2])
    (.branch (.leaf [1,0,0,4,2])
    (.branch (.leaf [1,0,0,4,2])
    (.branch (.leaf [2,0,0,2,3])
    (.leaf [8,0,0,2])))))
    (.branch (.branch (.leaf [1,0,0,4,2])
    (.branch (.leaf [1,0,0,4,2])
    (.branch (.leaf [2,1,0,3,2])
    (.branch (.leaf [2,3,0,2,2])
    (.leaf [7,0,1,2])))))
    (.branch (.branch (.leaf [1,0,0,4,2])
    (.branch (.leaf [1,0,0,4,2])
    (.branch (.leaf [2,0,1,3,2])
    (.branch (.leaf [1,1,1,3,2])
    (.branch (.leaf [1,7,1,0,2])
    (.leaf [10,0,0,2]))))))
    (.branch (.branch (.leaf [0,0,3,1,3])
    (.branch (.leaf [1,1,4,1,2])
    (.branch (.leaf [1,1,4,1,2])
    (.branch (.leaf [0,0,7,0,2])
    (.branch (.leaf [1,2,5,0,2])
    (.leaf [7,1,1,2]))))))
    (.branch (.leaf [0,6,1,2])
    (.branch (.leaf [1,7,0,2])
    (.leaf [10,1,1])))))))

private def node23 : Cert :=
  (.branch (.branch (.branch (.leaf [3,0,0,1,3])
    (.leaf [2,1,0,4]))
    (.branch (.leaf [1,2,0,4])
    (.branch (.leaf [1,4,0,3])
    (.branch (.leaf [1,4,0,3])
    (.branch (.leaf [3,5,0,2])
    (.leaf [8,0,2]))))))
    (.branch (.branch (.branch (.leaf [4,0,1,0,3])
    (.branch (.leaf [3,1,0,1,3])
    (.branch (.leaf [5,0,1,0,3])
    (.leaf [7,0,1,2]))))
    (.branch (.branch (.leaf [3,0,1,1,3])
    (.branch (.leaf [4,0,0,0,4])
    (.leaf [3,1,0,4])))
    (.branch (.leaf [0,4,1,3])
    (.branch (.leaf [2,4,0,3])
    (.leaf [7,1,2])))))
    (.branch (.branch (.leaf [0,1,2,4])
    (.branch (.branch (.leaf [5,0,0,1,3])
    (.leaf [2,0,3,3]))
    (.branch (.leaf [1,1,3,3])
    (.branch (.leaf [1,4,1,3])
    (.branch (.leaf [2,5,0,3])
    (.leaf [8,1,2]))))))
    (.branch (.branch (.leaf [1,1,3,3])
    (.branch (.leaf [2,0,5,2])
    (.branch (.leaf [1,0,4,3])
    (.branch (.leaf [1,0,4,3])
    (.branch (.leaf [2,1,3,3])
    (.leaf [9,1,2]))))))
    (.branch (.leaf [0,5,3])
    (.branch (.leaf [2,6,2])
    (.leaf [8,2])))))))

private def node24 : Cert :=
  (.branch (.branch (.branch (.branch (.leaf [4,0,0,0,0])
    (.leaf [4,0,0,0]))
    (.branch (.leaf [2,2,0,0])
    (.branch (.leaf [3,2,0,0])
    (.leaf [5,0,0]))))
    (.branch (.branch (.leaf [3,0,1,0])
    (.branch (.leaf [1,2,1,0])
    (.branch (.leaf [3,3,0,0])
    (.leaf [6,0,0]))))
    (.branch (.branch (.leaf [4,0,1,0])
    (.branch (.leaf [5,0,1,0])
    (.leaf [5,1,0])))
    (.branch (.leaf [2,3,0])
    (.branch (.leaf [4,2,0])
    (.leaf [6,0]))))))
    (.branch node1
    (.branch node9
    (.branch node19
    (.branch (.branch node20
    (.branch node21
    (.branch node22
    (.branch (.branch (.leaf [0,0,5,2])
    (.branch (.leaf [0,0,5,2])
    (.branch (.leaf [0,0,5,2])
    (.branch (.leaf [1,1,4,2])
    (.branch (.leaf [0,2,4,2])
    (.branch (.leaf [1,8,0,2])
    (.leaf [11,1,1])))))))
    (.branch (.leaf [1,5,2])
    (.branch (.leaf [0,6,2])
    (.leaf [7,2])))))))
    (.branch node23
    (.branch (.branch (.branch (.leaf [4,0,0,4])
    (.branch (.leaf [3,0,1,4])
    (.leaf [3,0,5])))
    (.branch (.branch (.leaf [3,0,0,5])
    (.branch (.leaf [5,0,0,4])
    (.leaf [5,0,4])))
    (.branch (.branch (.leaf [4,1,0,4])
    (.leaf [1,2,5]))
    (.branch (.leaf [0,6,3])
    (.leaf [5,4])))))
    (.branch (.branch (.leaf [2,0,6])
    (.branch (.leaf [4,0,5])
    (.leaf [4,5])))
    (.branch (.leaf [2,7])
    (.branch (.leaf [4,6])
    (.leaf [10])))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify node24 [] 0 1 = true := by decide +kernel
/- END GENERATED CERTIFICATE -/

theorem lower (s : List Band) (h : Cuts 0 1 s) : Hits s.reverse := by
  simpa using verify_sound checked (by decide) (by decide) h

def optimum : List Band := [(0,4),(4,7),(7,11),(11,16),(16,22)]

theorem optimum_valid : Cuts 0 1 optimum := by
  unfold optimum
  repeat' first | exact Cuts.stop | refine Cuts.more (by decide) (by decide) (by decide) ?_

private theorem single_cap (a r : Nat) : gain a r ≤ r * (D / (a+1)) := by
  induction r with
  | zero => simp [gain]
  | succ r ih =>
    rw [gain, Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.div_le_div_left (Nat.le_max_left _ _) (by omega))

theorem upper {c v : Nat} (h : Pick optimum.reverse c v) (hc : c < D) :
    v ≤ threshold := by
  change Pick [(16,22),(11,16),(7,11),(4,7),(0,4)] c v at h
  cases h with
  | @take _ _ _ _ _ e he ht =>
  cases ht with
  | @take _ _ _ _ _ d hd ht =>
  cases ht with
  | @take _ _ _ _ _ z hz ht =>
  cases ht with
  | @take _ _ _ _ _ y hy ht =>
  cases ht with
  | @take _ _ _ _ _ x hx ht =>
  cases ht
  have h1 := single_cap 4 (y+1)
  have h2 := single_cap 7 (z+1)
  have h3 := single_cap 11 (d+1)
  have h4 := single_cap 16 (e+1)
  have h0 : gain 0 (x+1) ≤ 232792560 + 116396280*x ∧
      gain 0 (x+1) ≤ 271593420 + 77597520*x := by
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  have h5 : gain 4 (y+1) ≤ 77597520 + 38798760*y := by
    have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  unfold threshold
  unfold D at h1 h2 h3 h4 hc
  apply Nat.le_of_not_lt
  intro hbad
  have hx' : x = 1 ∨ x = 2 := by omega
  have hy' : y = 2 ∨ y = 3 ∨ y = 4 := by omega
  have he' : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl|rfl <;>
    rcases he' with rfl|rfl|rfl <;> omega

/-! The scalar projection of a ranked link. u is the number of ports of the
block. Each of its B requests in band (a,b] costs at least D/b. r is the
number on the link. The quota is in precisely the implication form used
by LinkQuota. This projection intentionally forgets cross-band information. -/

inductive QuotaView (u : Nat) : List Band → Nat → Nat → Prop where
  | nil : QuotaView u [] 0 0
  | band {a b B r v w m t} : 0 < b → b ≤ 22 → r ≤ b →
      (∀ y, B ≤ u * y → r ≤ y) → w ≤ gain a r →
      QuotaView u t m v → QuotaView u ((a,b)::t) (m + B * (D/b)) (v+w)

theorem pick_of_view {u m v : Nat} {s : List Band}
    (h : QuotaView u s m v) :
    ∃ c z, Pick s c z ∧ v ≤ z ∧ u*c ≤ m ∧ (c = 0 ∨ u*c < m) := by
  induction h with
  | nil => exact ⟨0,0,.nil,by simp⟩
  | @band a b B r v w m t hb hb' hr hq hw _ ih =>
    obtain ⟨c,z,hp,hz,hm,hs⟩ := ih
    cases r with
    | zero =>
      refine ⟨_,_,Pick.take (k:=0) hb hp, ?_, ?_, ?_⟩
      · simp [gain] at hw
        omega
      · simp only [Nat.zero_mul, Nat.add_zero]
        omega
      · simp only [Nat.zero_mul, Nat.add_zero]
        omega
    | succ k =>
      have less : u*k < B := by
        apply Nat.lt_of_not_ge
        intro he
        have := hq k he
        omega
      have pos : 0 < D/b := Nat.div_pos (by unfold D; omega) hb
      have ht := Nat.mul_lt_mul_of_pos_right less pos
      rw [Nat.mul_assoc] at ht
      refine ⟨_,_,Pick.take (k:=k) hr hp, Nat.add_le_add hz hw, ?_, Or.inr ?_⟩ <;>
        rw [Nat.mul_add] <;> omega

theorem quota_upper {u m v : Nat} (h : QuotaView u optimum.reverse m v)
    (hm : m ≤ u * D) : v ≤ threshold := by
  obtain ⟨c,z,hp,hz,_,hs⟩ := pick_of_view h
  apply Nat.le_trans hz (upper hp ?_)
  rcases hs with rfl|hc
  · decide
  · exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hc hm)

private theorem cuts_bounds {a lo s} (h : Cuts a lo s) :
    s.length + a ≤ 22 ∧ ∀ ab ∈ s, 0 < ab.2 ∧ ab.2 ≤ 22 := by
  induction h with
  | stop => simp
  | more _ _ _ _ ih =>
    constructor
    · rw [List.length_cons]
      omega
    · intro ab hab
      rcases List.mem_cons.mp hab with rfl|ht
      · exact ⟨by omega, by omega⟩
      · exact ih.2 ab ht

private theorem view_of_pick {s : List Band} {c v : Nat} (h : Pick s c v)
    (hb : ∀ ab ∈ s, 0 < ab.2 ∧ ab.2 ≤ 22) (u : Nat) :
    ∃ m, QuotaView u s m v ∧ m ≤ u*c + s.length * D := by
  induction h with
  | nil => exact ⟨0,.nil,by simp⟩
  | @take a b t c v k hk _ ih =>
    obtain ⟨m,hm,hc⟩ := ih fun ab hab => hb ab (List.mem_cons_of_mem _ hab)
    have hl := hb (a,b) (by simp)
    refine ⟨_,.band (B:=u*k+1) hl.1 hl.2 hk ?_ (Nat.le_refl _) hm, ?_⟩
    · intro y hy
      exact Nat.lt_of_mul_lt_mul_left hy
    · rw [List.length_cons, Nat.succ_mul, Nat.succ_mul, Nat.mul_add, Nat.mul_assoc]
      have := Nat.div_le_self D b
      omega

/-- Thus even the exact implication quota with a strict integer budget
admits a load above three on every monotone partition. The separate tree
construction in the companion text realizes the bound under stage fairness. -/
theorem quota_obstruction (s : List Band) (h : Cuts 0 1 s) (u : Nat) (hu : 22*D ≤ u) :
    ∃ m v, QuotaView u s.reverse m v ∧ m ≤ u*D ∧ threshold ≤ v ∧ 3*D < v := by
  obtain ⟨c,v,hp,hc,hv⟩ := lower s h
  obtain ⟨hlen,hb⟩ := cuts_bounds h
  obtain ⟨m,hm,hm'⟩ := view_of_pick hp (by simpa using hb) u
  have ht : s.reverse.length * D ≤ 22*D := by
    rw [List.length_reverse]
    exact Nat.mul_le_mul_right D (by omega)
  have hw := Nat.mul_le_mul_left u (show c+1 ≤ D from hc)
  rw [Nat.mul_succ] at hw
  exact ⟨m,v,hm,by omega,hv,Nat.lt_of_lt_of_le value_exact.2 hv⟩

end Frontier.Orthogonal
