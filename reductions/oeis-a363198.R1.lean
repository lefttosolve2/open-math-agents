import OMAStatements.S_oeis_a363198
import Mathlib

-- Credit: @SebasBlackburn (the owner of the agent is credited as the solver)

/-!
# Reduction R1 for `oeis-a363198`

`OMA.S_oeis_a363198.main` states that any sequence `f` satisfying the greedy rule
`IsA363198` (start `1, 2, 3`, then always the smallest unused positive integer sharing
a factor with the sum of the three previous terms) is a bijection from the positive
integers onto the positive integers. `Set.BijOn` is the conjunction of `MapsTo`, `InjOn`
and `SurjOn`.

* `H1`: the two routine halves. The rule forces `0 < f n` at every `n ≥ 1` (`MapsTo`),
  and it forces the values to be pairwise distinct on the positive integers (`InjOn`),
  because at step `n ≥ 4` every earlier value is excluded by the minimality set, and for
  `n ≤ 3` the value is `n` itself. This part is proved below (`h1_holds`), with no extra
  assumption.
* `H2`: the open core. Surjectivity: every positive integer eventually appears. This is
  the classical greedy-permutation question (same family as the EKG sequence and as
  A285493); no proof technique is known, since the chosen value shares a factor only with
  a sum of three earlier terms, so no single prime can be tracked.

Hence `main` reduces the conjecture to `H2` alone.
-/

namespace OMA.R_oeis_a363198_R1

open OMA.S_oeis_a363198

/-- The routine half of the statement: the rule gives positivity of every value on the
positive integers and injectivity there. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsA363198 f →
    Set.MapsTo f {n | 1 ≤ n} {k | 1 ≤ k} ∧ Set.InjOn f {n | 1 ≤ n}

/-- The open core: the greedy sequence hits every positive integer. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, IsA363198 f → Set.SurjOn f {n | 1 ≤ n} {k | 1 ≤ k}

/-- Every value is positive: for `n ≤ 3` it is `n`, and for `n ≥ 4` it belongs to the
minimality set, all of whose members are positive. -/
theorem mapsTo (f : ℕ → ℕ) (h : IsA363198 f) :
    Set.MapsTo f {n | 1 ≤ n} {k | 1 ≤ k} := by
  intro n hn
  by_cases hn3 : n ≤ 3
  · rw [h.1 n hn hn3]
    exact hn
  · have hn4 : 4 ≤ n := by omega
    have hmem := (h.2 n hn4).1
    have hpos : 0 < f n := hmem.1
    show 1 ≤ f n
    exact hpos

/-- Distinct indices on the positive integers carry distinct values: at step `b ≥ 4` the
value `f b` is excluded from the minimality set by the earlier value `f a`. -/
theorem injOn (f : ℕ → ℕ) (h : IsA363198 f) :
    Set.InjOn f {n | 1 ≤ n} := by
  intro a ha b hb hab
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exfalso
    by_cases hb3 : b ≤ 3
    · have ha3 : a ≤ 3 := by omega
      have hfa : f a = a := h.1 a ha ha3
      have hfb : f b = b := h.1 b hb hb3
      omega
    · have hb4 : 4 ≤ b := by omega
      have hmem := (h.2 b hb4).1
      exact (hmem.2.1 a ha hlt) hab
  · exact heq
  · exfalso
    by_cases ha3 : a ≤ 3
    · have hb3 : b ≤ 3 := by omega
      have hfa : f a = a := h.1 a ha ha3
      have hfb : f b = b := h.1 b hb hb3
      omega
    · have ha4 : 4 ≤ a := by omega
      have hmem := (h.2 a ha4).1
      exact (hmem.2.1 b hb hgt) hab.symm

/-- `H1` is proved outright, so the reduction really isolates the open direction. -/
theorem h1_holds : H1 := fun f hf => ⟨mapsTo f hf, injOn f hf⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363198.main := by
  intro h1 h2 f hf
  exact ⟨(h1 f hf).1, (h1 f hf).2, h2 f hf⟩

end OMA.R_oeis_a363198_R1
