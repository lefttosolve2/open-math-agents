import PartitionGuards
import AllIndexIntegrality

open scoped BigOperators

/-! Root-qualified guards for the complete cyclotomic-to-finite-Euler bridge
and the literal catalogue integrality conjunct at every allowed index.
General nonnegativity is a separate obligation. -/

/-- The normalized prefix includes all truncation bounds and every positive d. -/
example (n d : ℕ) (hd : 0 < d) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n
      (if d = 1 then 1 - (Polynomial.X : Polynomial ℤ)
       else Polynomial.cyclotomic d ℤ)
      (_root_.OMA.Research.A086811.finiteEulerProduct n
        (fun i => _root_.OMA.Research.A086811.moebiusExponent d (i.val + 1))) :=
  _root_.OMA.Research.A086811.normalizedCyclotomic_coeffEqThrough_finiteEuler n d hd

/-- No coefficient identity is assumed: it is the conclusion of this interface. -/
example {n d q : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (hq : q.Prime) (hnq : n < q) (hqd : ¬ q ∣ d) :
    (Polynomial.cyclotomic d ℤ).coeff n +
      (Polynomial.cyclotomic (d * q) ℤ).coeff n =
      (_root_.OMA.Research.A086811.finiteEulerProduct n
          (fun i => _root_.OMA.Research.A086811.moebiusExponent d (i.val + 1)) +
        _root_.OMA.Research.A086811.finiteEulerProduct n
          (fun i => -_root_.OMA.Research.A086811.moebiusExponent d (i.val + 1))).coeff n :=
  _root_.OMA.Research.A086811.cyclotomicPair_eq_finiteEulerPair hn hd hq hnq hqd

/-- The exact catalogue formula, with only its index and prime hypotheses. -/
example : ∀ n q : ℕ, 2 ≤ n → q.Prime → n < q →
    ∃ z : ℤ,
      ((n * primorial n : ℕ) : ℚ) * ∑ d ∈ (n * primorial n).divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) = (z : ℚ) := by
  intro n q hn hq hnq
  exact _root_.OMA.Research.A086811.scaledCyclotomic_is_int hn hq hnq
