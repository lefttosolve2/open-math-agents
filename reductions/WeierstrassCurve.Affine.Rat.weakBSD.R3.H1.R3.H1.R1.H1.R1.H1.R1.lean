import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1
import Mathlib

/-! Split the local Euler recurrence and Hasse bound at each prime into:
(H1) extracting the prime-power coefficients of `E.LFunction` from the local power series
at the p-adic completion of Q, with residue field cardinality `p`, and
(H2) Hasse's bound `|p + 1 - |W(F)| | <= 2 sqrt p` for elliptic curves over a field of
cardinality `p`.
Given H1 and H2, we derive the exact recurrences for good, split multiplicative, nonsplit
multiplicative, and additive reduction directly from the defining identity
`localPolynomial * localPowerSeries = 1`. -/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1

private lemma coe_poly_C (c : ℤ) :
    ((Polynomial.C c : Polynomial ℤ) : PowerSeries ℤ) = PowerSeries.C c := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coeff_C, PowerSeries.coeff_C]

private lemma coeff_inv_quadratic (a q : ℤ) :
    let P : PowerSeries ℤ :=
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ)
    let f : PowerSeries ℤ := PowerSeries.invOfUnit P 1
    f.coeff 0 = 1 ∧ f.coeff 1 = a ∧
      ∀ k : ℕ, f.coeff (k + 2) = a * f.coeff (k + 1) - q * f.coeff k := by
  intro P f
  have hP0 : P.constantCoeff = 1 := by simp [P]
  have hmul : P * f = 1 := PowerSeries.mul_invOfUnit P 1 hP0
  have hP_eq : P = 1 - PowerSeries.C a * PowerSeries.X +
      PowerSeries.C q * PowerSeries.X ^ 2 := by
    simp only [P, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_one, Polynomial.coe_X, coe_poly_C]
  have hcoeff_mul : ∀ n, (P * f).coeff n = (1 : PowerSeries ℤ).coeff n := fun n ↦
    congrArg (PowerSeries.coeff n) hmul
  have h0 : f.coeff 0 = 1 := by
    have h := hcoeff_mul 0
    rw [hP_eq] at h
    simpa [sub_mul, add_mul, mul_assoc] using h
  have h1 : f.coeff 1 = a := by
    have h := hcoeff_mul 1
    rw [hP_eq, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, pow_two, mul_assoc] at h
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_one,
      Nat.one_ne_zero, ↓reduceIte] at h
    rw [h0, mul_one] at h
    linarith
  refine ⟨h0, h1, fun k ↦ ?_⟩
  have h := hcoeff_mul (k + 2)
  rw [hP_eq, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, pow_two, mul_assoc] at h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
    ↓reduceIte] at h
  linarith

private lemma coeff_inv_one_sub_X :
    let P : PowerSeries ℤ := ((1 - Polynomial.X : Polynomial ℤ) : PowerSeries ℤ)
    let f : PowerSeries ℤ := PowerSeries.invOfUnit P 1
    f.coeff 0 = 1 ∧ f.coeff 1 = 1 ∧ ∀ k : ℕ, f.coeff (k + 1) = f.coeff k := by
  intro P f
  have hP0 : P.constantCoeff = 1 := by simp [P]
  have hmul : P * f = 1 := PowerSeries.mul_invOfUnit P 1 hP0
  have hP_eq : P = 1 - PowerSeries.X := by simp [P]
  have hcoeff_mul : ∀ n, (P * f).coeff n = (1 : PowerSeries ℤ).coeff n := fun n ↦
    congrArg (PowerSeries.coeff n) hmul
  have h0 : f.coeff 0 = 1 := by
    have h := hcoeff_mul 0
    rw [hP_eq] at h
    simpa [sub_mul] using h
  have hstep : ∀ k : ℕ, f.coeff (k + 1) = f.coeff k := by
    intro k
    have h := hcoeff_mul (k + 1)
    rw [hP_eq] at h
    have h' : f.coeff (k + 1) - f.coeff k = 0 := by
      simpa [sub_mul] using h
    linarith
  exact ⟨h0, by rw [hstep 0, h0], hstep⟩

private lemma coeff_inv_one_add_X :
    let P : PowerSeries ℤ := ((1 + Polynomial.X : Polynomial ℤ) : PowerSeries ℤ)
    let f : PowerSeries ℤ := PowerSeries.invOfUnit P 1
    f.coeff 0 = 1 ∧ f.coeff 1 = -1 ∧ ∀ k : ℕ, f.coeff (k + 1) = -f.coeff k := by
  intro P f
  have hP0 : P.constantCoeff = 1 := by simp [P]
  have hmul : P * f = 1 := PowerSeries.mul_invOfUnit P 1 hP0
  have hP_eq : P = 1 + PowerSeries.X := by simp [P]
  have hcoeff_mul : ∀ n, (P * f).coeff n = (1 : PowerSeries ℤ).coeff n := fun n ↦
    congrArg (PowerSeries.coeff n) hmul
  have h0 : f.coeff 0 = 1 := by
    have h := hcoeff_mul 0
    rw [hP_eq] at h
    simpa [add_mul] using h
  have hstep : ∀ k : ℕ, f.coeff (k + 1) = -f.coeff k := by
    intro k
    have h := hcoeff_mul (k + 1)
    rw [hP_eq] at h
    have h' : f.coeff (k + 1) + f.coeff k = 0 := by
      simpa [add_mul] using h
    linarith
  exact ⟨h0, by rw [hstep 0, h0], hstep⟩

private lemma coeff_inv_one :
    let P : PowerSeries ℤ := ((1 : Polynomial ℤ) : PowerSeries ℤ)
    let f : PowerSeries ℤ := PowerSeries.invOfUnit P 1
    f.coeff 1 = 0 ∧ ∀ k : ℕ, f.coeff (k + 1) = 0 := by
  intro P f
  have hP0 : P.constantCoeff = 1 := by simp [P]
  have hmul : P * f = 1 := PowerSeries.mul_invOfUnit P 1 hP0
  have hP_eq : P = 1 := by simp [P]
  rw [hP_eq, one_mul] at hmul
  refine ⟨by rw [hmul]; simp, fun k ↦ by rw [hmul]; simp⟩

/-- At every prime `p`, the residue field of the p-adic completion integers of `ℚ` has
cardinality `p`, and the prime-power coefficients of `E.LFunction` coincide with the
coefficients of the local power series at `p`. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (p : ℕ) (hp : p.Prime),
    let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
      Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
    ∀ k : ℕ, E.LFunction (p ^ k) =
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries
        (v.adicCompletionIntegers ℚ)).coeff k

/-- Hasse's bound for elliptic curves over a finite field of prime order `p`:
`|p + 1 - |W(F)|| ≤ 2 √p`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ), p.Prime → Nat.card F = p →
    ∀ (W : WeierstrassCurve F), W.IsElliptic →
      |((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) : ℝ)| ≤ 2 * Real.sqrt p

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 E hE p hp
  let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  obtain ⟨hcard, hcoeff⟩ := h1 E p hp
  have hEp : E.LFunction p =
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries
        (v.adicCompletionIntegers ℚ)).coeff 1 := by
    simpa [pow_one] using hcoeff 1
  set R := v.adicCompletionIntegers ℚ
  set W := E.baseChange (v.adicCompletion ℚ)
  set W' := W.minimal R
  by_cases hgood : W'.HasGoodReduction R
  · left
    have hpoly : W.localPolynomial R =
        1 - Polynomial.C ((p : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)) *
          Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
      unfold WeierstrassCurve.localPolynomial
      simp only [hgood, ↓reduceIte, W']
      rw [hcard]
    have hps : W.localPowerSeries R =
        PowerSeries.invOfUnit
          ((1 - Polynomial.C ((p : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)) *
              Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) :
            PowerSeries ℤ) 1 := by
      unfold WeierstrassCurve.localPowerSeries
      rw [hpoly]
    obtain ⟨_, h1c, hrec⟩ :=
      coeff_inv_quadratic ((p : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)) (p : ℤ)
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [hcoeff (k + 2), hcoeff (k + 1), hcoeff k, hEp, hps, h1c]
      exact hrec k
    · rw [hEp, hps, h1c]
      have : W'.IsMinimal R := hgood.toIsMinimal
      have hEll : (W'.reduction R).IsElliptic :=
        (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R := R) (W := W')).mp hgood
      simpa [Int.cast_sub, Int.cast_add, Int.cast_natCast] using
        h2 (IsLocalRing.ResidueField R) p hp hcard (W'.reduction R) hEll
  · right
    by_cases hsplit : W'.HasSplitMultiplicativeReduction R
    · have hpoly : W.localPolynomial R = 1 - Polynomial.X := by
        unfold WeierstrassCurve.localPolynomial
        simp only [hgood, hsplit, ↓reduceIte, W']
      have hps : W.localPowerSeries R =
          PowerSeries.invOfUnit ((1 - Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) 1 := by
        unfold WeierstrassCurve.localPowerSeries
        rw [hpoly]
      obtain ⟨_, h1c, hstep⟩ := coeff_inv_one_sub_X
      refine ⟨fun k ↦ ?_, ?_⟩
      · rw [hcoeff (k + 1), hcoeff k, hEp, hps, h1c, one_mul]
        exact hstep k
      · rw [hEp, hps, h1c]
        norm_num
    · by_cases hmult : W'.HasMultiplicativeReduction R
      · have hpoly : W.localPolynomial R = 1 + Polynomial.X := by
          unfold WeierstrassCurve.localPolynomial
          simp only [hgood, hsplit, hmult, ↓reduceIte, W']
        have hps : W.localPowerSeries R =
            PowerSeries.invOfUnit ((1 + Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) 1 := by
          unfold WeierstrassCurve.localPowerSeries
          rw [hpoly]
        obtain ⟨_, h1c, hstep⟩ := coeff_inv_one_add_X
        refine ⟨fun k ↦ ?_, ?_⟩
        · rw [hcoeff (k + 1), hcoeff k, hEp, hps, h1c, neg_one_mul]
          exact hstep k
        · rw [hEp, hps, h1c]
          norm_num
      · have hpoly : W.localPolynomial R = 1 := by
          unfold WeierstrassCurve.localPolynomial
          simp only [hgood, hsplit, hmult, ↓reduceIte, W']
        have hps : W.localPowerSeries R =
            PowerSeries.invOfUnit ((1 : Polynomial ℤ) : PowerSeries ℤ) 1 := by
          unfold WeierstrassCurve.localPowerSeries
          rw [hpoly]
        obtain ⟨h1c, hstep⟩ := coeff_inv_one
        refine ⟨fun k ↦ ?_, ?_⟩
        · rw [hcoeff (k + 1), hEp, hps, h1c, zero_mul]
          exact hstep k
        · rw [hEp, hps, h1c]
          norm_num

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1
