import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3
import Mathlib

/-!
A one-directional tripling test for the harmonic mass of mixed Collatz triples.
The arithmetic hypothesis concerns starts that reach one but whose triples
never reach one. Only the classes 5 modulo 8 and 161 modulo 256 are tested. The transport
hypothesis is uniform in the Boolean orbit label and refers to no distinguished
target. Its finite affine paths preserve labels along Collatz transitions.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R3

open CollatzConjecture
open Classical

/-- Finite reciprocal mass of directed tripling losses in the tested progressions. -/
def H1 : Prop :=
  Summable (fun p : {n : ℕ // (n % 8 = 5 ∨ n % 256 = 161) ∧
    (∃ i : ℕ, collatzStep^[i] n = 1) ∧ ¬ (∃ j : ℕ, collatzStep^[j] (3*n) = 1)} =>
    (1 : ℝ) / ((p.1 : ℝ) + 1))

/-- Directed tripling losses control mixed triples for every shortcut-invariant label. -/
def H2 : Prop :=
  ∀ b : ℕ → Bool, (∀ n, b (2*n) = b n) → (∀ n, b (2*n+1) = b (3*n+2)) →
    Summable (fun p : {n : ℕ // (n % 8 = 5 ∨ n % 256 = 161) ∧
      b n = true ∧ b (3*n) = false} => (1 : ℝ) / ((p.1 : ℝ) + 1)) →
    ∃ K : ℝ, ∀ N : ℕ, (∑ n ∈ Finset.range N,
      if b n = b (n+1) ∧ b n ≠ b (3*n+2) then (1 : ℝ) / ((n : ℝ) + 1) else 0) ≤ K

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.H2 := by
  intro hs htransport
  let g (n : ℕ) : Prop := ∃ i : ℕ, collatzStep^[i] n = 1
  let b (n : ℕ) : Bool := decide (g n)
  have labels (n m : ℕ) : b n = b m ↔ (g n ↔ g m) := by
    by_cases hn : g n <;> by_cases hm : g m <;> simp [b,hn,hm]
  have even (n : ℕ) : b (2*n) = b n := (labels _ _).mpr
    (OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_double_iff n)
  have odd (n : ℕ) : b (2*n+1) = b (3*n+2) := (labels _ _).mpr
    (OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_odd_iff n)
  have convertSeries (P Q : ℕ → Prop) (h : ∀ n, P n ↔ Q n) :
      Summable (fun p : {n : ℕ // P n} => (1 : ℝ) / ((p.1 : ℝ)+1)) →
      Summable (fun p : {n : ℕ // Q n} => (1 : ℝ) / ((p.1 : ℝ)+1)) := by
    have e : P = Q := funext (fun n => propext (h n))
    subst Q
    exact id
  let test (n : ℕ) : Prop := n % 8 = 5 ∨ n % 256 = 161
  have hmass := convertSeries (fun n => test n ∧ g n ∧ ¬g (3*n))
    (fun n => test n ∧ b n=true ∧ b (3*n)=false)
    (fun n => by simp [b]) hs
  obtain ⟨K,hK⟩ := htransport b even odd hmass
  refine ⟨K,fun N => ?_⟩
  change (∑ n ∈ Finset.range N,
    if (g n ↔ g (n+1)) ∧ ¬(g n ↔ g (3*n+2)) then (1:ℝ)/((n:ℝ)+1) else 0) ≤ K
  simpa only [ne_eq,labels] using hK N

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R3
