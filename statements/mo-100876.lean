import Mathlib

/-! # MathOverflow 100876: the bound used in the Totality Lemma (hyperimmune-free degrees)

Reading taken: the question asked is whether, in the second case of the Totality Lemma,
the value of the functional on a branch A of Q at n is at most the maximum, over all
binary strings s of length n, of the value computed from Q(s) at n, for every branch A
on which the functional is total.

Conventions:
* The functional e is modelled by an arbitrary map Phi from (finite oracle string, input)
  to an optional output, satisfying the use principle (a convergent computation keeps its
  value on every extension of the oracle string). Recursiveness of Phi and of the trees
  plays no role in the assertion, so it is not assumed (this only makes the claim more general).
* The value with infinite oracle A is y when some finite initial segment of A gives y.
* In the second case of the lemma Q(s) is defined for every s, so Q is a total function
  on binary strings. It satisfies the two tree conditions of the source: it preserves
  initial segments, and the images of the two one-bit extensions are incompatible.
* The property of the second case is that the computation from Q(s) at input length of s
  converges, for every s.
* A is a branch of Q when Q(s) is an initial segment of A for infinitely many s.
* The maximum ranges over strings of length n, listed as functions from Fin n to Bool.
  All those values are defined by hypothesis, so the default 0 is never used.
* The subtree relation to the ambient tree T is not needed for the assertion and is omitted.
-/

namespace OMA.S_mo_100876

/-- The finite string s is an initial segment of the infinite binary sequence A. -/
def IsInit (s : List Bool) (A : ℕ → Bool) : Prop :=
  ∀ (i : ℕ) (h : i < s.length), s[i] = A i

/-- The functional Phi with oracle A on input n converges with value y. -/
def Eval (Phi : List Bool → ℕ → Option ℕ) (A : ℕ → Bool) (n y : ℕ) : Prop :=
  ∃ s : List Bool, IsInit s A ∧ Phi s n = some y

theorem main :
    ∀ Phi : List Bool → ℕ → Option ℕ,
      (∀ (s t : List Bool) (n y : ℕ), s <+: t → Phi s n = some y → Phi t n = some y) →
      ∀ Q : List Bool → List Bool,
        (∀ s t : List Bool, t <+: s → Q t <+: Q s) →
        (∀ s : List Bool, ¬ Q (s ++ [false]) <+: Q (s ++ [true]) ∧
          ¬ Q (s ++ [true]) <+: Q (s ++ [false])) →
        (∀ s : List Bool, (Phi (Q s) s.length).isSome) →
        ∀ A : ℕ → Bool,
          {s : List Bool | IsInit (Q s) A}.Infinite →
          (∀ m : ℕ, ∃ y : ℕ, Eval Phi A m y) →
          ∀ n y : ℕ, Eval Phi A n y →
            y ≤ Finset.univ.sup
              (fun v : Fin n → Bool => (Phi (Q (List.ofFn v)) n).getD 0) := by
  sorry

end OMA.S_mo_100876
