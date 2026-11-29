import OMAStatements.S_mo_177426
import Mathlib

/-! Proof. (1) `encode` is injective (read off the coefficients of `X⁰` and `X¹`), and
`(ZMod p)[X]` is a domain, so the discriminant is nonzero iff `F u ≠ F v` for all `u ≠ v`, i.e. iff
`F` is injective, which on the finite set `(ZMod p)²` is the same as bijective.
(2) If the minimal period is `p²` then `F^[p²] o = o`, and `F^[p] o = o` would force
`p² ∣ p`. Conversely `F^[p²] o = o` makes the minimal period a divisor `p^k` (`k ≤ 2`) of `p²`;
`k = 0, 1` would give `F^[p] o = o`, so `k = 2`. -/

open OMA.S_mo_177426 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_177426.main := by
  intro p d _ a b F o
  clear_value F o
  have hp : p.Prime := Fact.out
  have henc : ∀ v w : Point p, encode v = encode w → v = w := by
    intro v w h
    have h0 := congrArg (fun q => Polynomial.coeff q 0) h
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h
    simp [encode] at h0 h1
    exact Prod.ext h0 h1
  refine ⟨?_, ?_⟩
  · rw [← Finite.injective_iff_bijective]
    unfold discriminant
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, Finset.mem_erase,
      sub_ne_zero, ne_eq, and_true, forall_const]
    constructor
    · intro hinj u v hvu heq
      exact hvu (hinj (henc _ _ heq)).symm
    · intro h u v huv
      by_contra hne
      exact h u v (Ne.symm hne) (congrArg encode huv)
  · constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [← h]
        exact Function.iterate_minimalPeriod
      · intro hp'
        have hd : Function.minimalPeriod F o ∣ p := Function.IsPeriodicPt.minimalPeriod_dvd hp'
        rw [h] at hd
        have hle := Nat.le_of_dvd hp.pos hd
        nlinarith [hp.two_le]
    · rintro ⟨h1, h2⟩
      have hdvd : Function.minimalPeriod F o ∣ p ^ 2 := Function.IsPeriodicPt.minimalPeriod_dvd h1
      rw [Nat.dvd_prime_pow hp] at hdvd
      obtain ⟨k, hk, hk'⟩ := hdvd
      interval_cases k
      · exfalso
        apply h2
        have h1' : Function.IsPeriodicPt F 1 o := by
          rw [← pow_zero p, ← hk']
          exact Function.isPeriodicPt_minimalPeriod F o
        have := h1'.mul_const p
        rw [one_mul] at this
        exact this
      · exfalso
        apply h2
        have h1' := Function.isPeriodicPt_minimalPeriod F o
        rw [hk', pow_one] at h1'
        exact h1'
      · exact hk'
