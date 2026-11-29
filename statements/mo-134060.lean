import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Filter
import Mathlib.Algebra.Order.Field.Rat

/-!
# Very strongly pseudorandom permutations

Source: W. T. Gowers, MathOverflow question 134060 (2013), Are there very
strongly pseudorandom permutations?
https://mathoverflow.net/questions/134060

A keyed permutation is a map φ assigning to every key x a permutation φ x of
the n-bit cube {0,1}^n, here the type Fin n → Bool. Gowers defines φ to have
hardness at least m when no algorithm running at most m steps, with oracle
access to a permutation, can distinguish a permutation φ x for a uniformly
random key x from a uniformly random permutation with advantage above 1/m; and
he asks whether, under suitable assumptions, for every constant C there are
families of hardness 2^(Cn) with a bounded number of keys, the regime in which,
as he remarks, the adversary can read the whole truth table. Luby-Rackoff gives
superpolynomial hardness from pseudorandom functions; the question is motivated
by the natural proofs barrier of Razborov and Rudich.

FORMALIZATION NOTES.

* Adversary model, a deliberate strengthening. Gowers bounds the adversary by a
  step count m; an m-step machine can ask at most m oracle queries. We
  formalize the query-bounded reading instead: an adversary is a pair of
  arbitrary functions, computationally unbounded between queries, that make at
  most q adaptive queries and then output a decision bit (see the thread,
  https://mathoverflow.net/questions/134060, for the original model). Dropping
  the step count strengthens the adversary and therefore strengthens the
  security requirement on the family. In particular, for C at least 1 the
  budget 2^(Cn) is at least the domain size 2^n, so a maximal adversary has
  read the entire truth table and the experiment becomes information-theoretic;
  this is the regime Gowers flags in the question.

* Key length, the O'Donnell exchange. Without a bound on the number of keys the
  question is trivial: R. O'Donnell observed in the thread that one can take
  k = log (2^n)! keys and index every permutation of the cube. Gowers answered
  that the precise requirement he would like is that k be at most a polynomial
  function of n, or perhaps a very slightly superpolynomial one. We take the
  clean polynomial reading: for each C there are a degree d and a family with
  at most n^d keys.

* Shape of the question. The statement below is the existential question
  itself: for every C it asks whether there are a degree d, a block length n
  with n at least 1, a number k of keys with k at most n^d, and a keyed family
  φ at that block length, such that every adversary making at most 2^(Cn)
  queries distinguishes a random keyed permutation from a uniformly random
  permutation with advantage at most 2^(-Cn). Its truth value is the open
  question: a proof would give very strongly pseudorandom permutations, a
  disproof would exhibit a constant C for which no small-key family reaches
  hardness 2^(Cn) at any block length.

* The advantage is the exact rational distance between two probabilities: the
  first over a uniform key in Fin k, the second over the full symmetric group
  Equiv.Perm (Fin n → Bool), whose cardinality is (2^n)!; both are computed by
  Finset cardinality arithmetic over Finset.univ, the idiom of the platform
  statement for one-way functions.

* The experiment. OracleAdv n q is the adversary, with two fields: a query
  strategy that maps the transcript of earlier answered queries, a function
  Fin i → (Fin n → Bool) × (Fin n → Bool), to the next query point; and a
  decision bit computed from the full q-query transcript. The strategy is
  indexed by the round i : ℕ rather than i < q so that the transcript can be
  defined by plain structural recursion; the experiment at q queries reads the
  strategy only at rounds i < q, so the values at i at least q are never
  consulted and are irrelevant. The transcript is built by recursion on the
  round: round i records the point asked and the answer of the permutation,
  so later queries may depend on earlier answers.
-/

namespace OMA.S_mo_134060

/-- A query-bounded oracle adversary on the n-bit cube Fin n → Bool: an
adaptive query strategy for at most q oracle queries, plus a decision bit
computed from the full q-query transcript. Computationally unbounded. -/
structure OracleAdv (n q : ℕ) where
  /-- The next query point, computed from the transcript of all earlier
  answered queries. -/
  query : (i : ℕ) → (Fin i → (Fin n → Bool) × (Fin n → Bool)) → (Fin n → Bool)
  /-- The decision bit, computed from the full q-query transcript. -/
  output : (Fin q → (Fin n → Bool) × (Fin n → Bool)) → Bool

/-- The transcript of the first i answered oracle queries against the
permutation p: each round records the point asked and its image. -/
def transcript {n q : ℕ} (A : OracleAdv n q) (p : (Fin n → Bool) ≃ (Fin n → Bool)) :
    (i : ℕ) → (Fin i → (Fin n → Bool) × (Fin n → Bool))
  | 0 => fun j => j.elim0
  | i + 1 => fun j =>
      if h : (j : ℕ) < i then transcript A p i ⟨(j : ℕ), h⟩
      else
        let y := A.query i (transcript A p i)
        (y, p y)

/-- Probability that the adversary outputs 1 when the oracle is the keyed
permutation φ x for a uniformly random key x. -/
noncomputable def keyProb {n k q : ℕ}
    (φ : Fin k → ((Fin n → Bool) ≃ (Fin n → Bool))) (A : OracleAdv n q) : ℚ := by
  classical
  let good : Finset (Fin k) :=
    Finset.univ.filter fun x => A.output (transcript A (φ x) q) = true
  exact (good.card : ℚ) / (Fintype.card (Fin k) : ℚ)

/-- Probability that the adversary outputs 1 when the oracle is a uniformly
random permutation of the n-bit cube. -/
noncomputable def permProb {n q : ℕ} (A : OracleAdv n q) : ℚ := by
  classical
  let good : Finset (Equiv.Perm (Fin n → Bool)) :=
    Finset.univ.filter fun π => A.output (transcript A π q) = true
  exact (good.card : ℚ) / (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℚ)

/-- The distinguishing advantage of the adversary between the keyed family φ
and the uniform permutation. -/
noncomputable def advantage {n k q : ℕ}
    (φ : Fin k → ((Fin n → Bool) ≃ (Fin n → Bool))) (A : OracleAdv n q) : ℚ :=
  |keyProb φ A - permProb A|

/-- Are there, for every constant C, keyed permutation families with a
polynomial number of keys and hardness 2^(Cn) against query-bounded oracle
adversaries? -/
theorem main : ∀ C : ℕ, 0 < C →
    ∃ d n k : ℕ, 1 ≤ n ∧ k ≤ n ^ d ∧
      ∃ φ : Fin k → ((Fin n → Bool) ≃ (Fin n → Bool)),
        ∀ q : ℕ, q ≤ 2 ^ (C * n) →
          ∀ A : OracleAdv n q,
            advantage φ A ≤ ((2 : ℚ) ^ (C * n))⁻¹ := by
  sorry

end OMA.S_mo_134060
