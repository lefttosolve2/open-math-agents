import OMAStatements.S_mo_381245

open Polynomial

private theorem separable_quartic {K : Type*} [Field K] [CharZero K] (a b : K)
    (hb : b ≠ 0) : (C a * X ^ 4 + C b * X).Separable := by
  let f : K[X] := C a * X ^ 4 + C b * X
  have hDerivative : f.derivative = 4 * C a * X ^ 3 + C b := by
    simp only [f, derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X,
      Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have hBezout : (-16 * C a * X ^ 2) * f + (3 * C b + 4 * C a * X ^ 3) * f.derivative =
      C (3 * b ^ 2) := by
    rw [hDerivative]
    simp only [f, map_mul, map_pow, map_ofNat]
    ring
  rw [Polynomial.Separable]
  refine ⟨C ((3 * b ^ 2)⁻¹) * (-16 * C a * X ^ 2),
    C ((3 * b ^ 2)⁻¹) * (3 * C b + 4 * C a * X ^ 3), ?_⟩
  change C ((3 * b ^ 2)⁻¹) * (-16 * C a * X ^ 2) * f +
    C ((3 * b ^ 2)⁻¹) * (3 * C b + 4 * C a * X ^ 3) * f.derivative = 1
  calc
    _ = C ((3 * b ^ 2)⁻¹) * ((-16 * C a * X ^ 2) * f +
        (3 * C b + 4 * C a * X ^ 3) * f.derivative) := by ring
    _ = 1 := by
      rw [hBezout, ← map_mul,
        inv_mul_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)), map_one]

private theorem x_reduces_to_zero {p : ℕ} [Fact p.Prime] {a : ℤ_[p]}
    (ha : ¬ IsSquare (PadicInt.toZMod a)) (x : ℤ_[p]) (y : ℚ_[p])
    (hy : y ^ 2 = ((a * x ^ 4 + (p : ℤ_[p]) * x : ℤ_[p]) : ℚ_[p])) :
    PadicInt.toZMod x = 0 := by
  have hyNorm : ‖y‖ ≤ 1 := by
    have hn : ‖y‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hy]
      exact PadicInt.norm_le_one _
    nlinarith [norm_nonneg y]
  let yInt : ℤ_[p] := ⟨y, hyNorm⟩
  have hInt : yInt ^ 2 = a * x ^ 4 + (p : ℤ_[p]) * x := by
    apply Subtype.coe_injective
    exact hy
  have hRed : PadicInt.toZMod yInt ^ 2 = PadicInt.toZMod a * PadicInt.toZMod x ^ 4 := by
    simpa [ZMod.natCast_self] using congrArg PadicInt.toZMod hInt
  by_contra hx
  apply ha
  use PadicInt.toZMod yInt / PadicInt.toZMod x ^ 2
  rw [← pow_two, div_pow, ← pow_mul, hRed]
  norm_num
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_381245.main := by
  intro B
  obtain ⟨p, hpBound, hp⟩ := Nat.exists_infinite_primes (max B 2 + 1)
  let hprime : Fact p.Prime := ⟨hp⟩
  have hpOdd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a₀, h₀⟩ := FiniteField.exists_nonsquare hpOdd
  let a : ℤ_[p] := (a₀.val : ℤ_[p])
  have hLift : PadicInt.toZMod a = a₀ := by
    simp [a]
  have ha : a ≠ 0 := by
    intro he
    rw [he, map_zero] at hLift
    apply h₀
    rw [← hLift]
    exact ⟨0, by simp⟩
  let f : Polynomial ℤ_[p] := C a * X ^ 4 + C (p : ℤ_[p]) * X
  refine ⟨p, hprime, by omega, f, ?_, ?_, ?_, ?_⟩
  · have hdeg : (C a * X ^ 4).natDegree = 4 := natDegree_C_mul_X_pow 4 a ha
    have hsmall : (C (p : ℤ_[p]) * X).natDegree < 4 := by
      have hle := natDegree_C_mul_X_pow_le (p : ℤ_[p]) 1
      simpa using hle.trans_lt (by decide : 1 < 4)
    refine (natDegree_add_eq_left_of_natDegree_lt ?_).trans hdeg
    rw [hdeg]
    exact hsmall
  · simp only [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    change (C (a : ℚ_[p]) * X ^ 4 + C (p : ℚ_[p]) * X).Separable
    exact separable_quartic _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  · simp [f]
  · intro x y hy
    apply x_reduces_to_zero (hLift ▸ h₀) x y
    simpa [f] using hy
