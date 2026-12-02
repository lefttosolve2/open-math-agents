import Mathlib

/-! Jérémy Blanc, MathOverflow 285808, "Graph contained in a metric space".
https://mathoverflow.net/questions/285808

A general local test for exact greedy routing, followed by one transitive
counterexample to distance control in both directions. In the local test set
r to the graph distance: a nearest neighbor must lie one graph-distance
layer nearer the target. A greedy walk stops as soon as it reaches the target.
In the example the least length of an unrestricted walk is proved explicitly.
Translations of the additive group of integer pairs act transitively.
-/

namespace OMA.S_mo_285808

abbrev Vertex := ℤ × ℤ

def gap (i j : ℤ) : ℕ := (i-j).natAbs

def hops (u t : Vertex) : ℕ := (if u.1=t.1 then 0 else 1) + gap u.2 t.2

def adj (u v : Vertex) : Prop := (u.1 ≠ v.1 ∧ u.2=v.2) ∨ (u.1=v.1 ∧ gap u.2 v.2=1)

noncomputable def squash (n : ℕ) : ℝ := if n=0 then 0 else 2-1/(n+1:ℝ)

noncomputable def ambient (u t : Vertex) : ℝ := 3*(gap u.1 t.1:ℝ) + squash (gap u.2 t.2)

def walk {V : Type*} (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u=v
  | n+1, u, v => ∃ w, R u w ∧ walk R n w v

def routing {V : Type*} (R : V → V → Prop) (d : V → V → ℝ) (t u v : V) : Prop :=
  u≠t ∧ R u v ∧ ∀ w, R u w → d v t ≤ d w t

theorem main :
    (∀ (V : Type) (R : V → V → Prop) (d : V → V → ℝ) (r : V → V → ℕ),
      (∀ u t, r u t=0 ↔ u=t) →
      (∀ u t, u≠t → ∃ v, routing R d t u v) →
      ((∀ u t v, routing R d t u v → r v t+1=r u t) ↔
        ((∀ u t, walk (routing R d t) (r u t) u t) ∧
         (∀ u t n, walk (routing R d t) n u t → n=r u t) ∧
         (∀ u t v n, walk (routing R d t) n u v → n≤r u t)))) ∧
    ((∀ u v, 0 ≤ ambient u v) ∧ (∀ u v, ambient u v=0 ↔ u=v) ∧
      (∀ u v, ambient u v=ambient v u) ∧
      (∀ u v t, ambient u t ≤ ambient u v + ambient v t)) ∧
    ((∀ u, ¬adj u u) ∧ (∀ u v, adj u v ↔ adj v u)) ∧
    ((∀ u t, IsLeast {n | walk adj n u t} (hops u t)) ∧
      (∀ u t, u ≠ t → ∃ v, routing adj ambient t u v) ∧
      (∀ u t, walk (routing adj ambient t) (hops u t) u t) ∧
      (∀ u t n, walk (routing adj ambient t) n u t → n=hops u t) ∧
      (∀ u t v n, walk (routing adj ambient t) n u v → n≤hops u t)) ∧
    (∀ u : Vertex, Set.Infinite {v | adj u v}) ∧
    (∀ a u v : Vertex, ambient (a+u) (a+v)=ambient u v ∧
      (adj (a+u) (a+v) ↔ adj u v)) ∧ (∀ u v : Vertex, ∃ a : Vertex, a+u=v) ∧
    (∀ u (N : ℕ), ∃ v, adj u v ∧ (N:ℝ)<ambient u v) ∧
    (∀ u (N : ℕ), ∃ v, N<hops u v ∧ ambient u v<2) := by
  sorry

end OMA.S_mo_285808
