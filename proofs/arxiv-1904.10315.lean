import OMAStatements.S_arxiv_1904_10315
import Mathlib

namespace OMA_Helpers

theorem key_alg {R : Type*} [CommRing R] (X T ca cb : R) (e1 : ca^2 = 1) (e2 : cb^2 = -1)
    (e3 : T^2 = 1 - 8*X) :
    (4*cb*X + ca*T)^2 - (1-4*X)^2 = 4*X*((4*cb*X + ca*T) + cb*(1-4*X))^2 := by
  linear_combination (16*X^2-4*X)*e2 + T^2*(1-4*X)*e1 + (1-4*X)*e3

theorem eq_alg {R : Type*} [CommRing R] (X M D N cb : R) (h : M*D = N)
    (key : N^2 - D^2 = 4*X*(N + cb*D)^2) :
    (M^2 - 1) * D^2 = 4*X*(M + cb)^2 * D^2 := by
  linear_combination (M*D+N)*h - 4*X*(M*D + N + 2*cb*D)*h + key

theorem diff_alg {R : Type*} [CommRing R] (X L M cb : R)
    (hL : L^2 - 1 = 4*X*(L+cb)^2) (hM : M^2 - 1 = 4*X*(M+cb)^2) :
    (L - M) * ((L + M) - 4*X*(L + M + 2 * cb)) = 0 := by
  linear_combination hL - hM

end OMA_Helpers

set_option maxHeartbeats 2000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10315.main := by
  intro α β hα hβ L
  have hS : PowerSeries.binomialSeries ℂ (1/2:ℂ) * PowerSeries.binomialSeries ℂ (1/2:ℂ) = (1 + X : PowerSeries ℂ) := by
    rw [← binomialSeries_add]
    have : (1/2:ℂ)+1/2 = ((1:ℕ):ℂ) := by norm_num
    rw [this, binomialSeries_nat]; simp
  have ha : 4*(β^2-1) = (-8:ℂ) := by rw [hβ]; norm_num
  obtain ⟨T, hT⟩ : ∃ T : PowerSeries ℂ, T = rescale (4*(β^2-1)) (PowerSeries.binomialSeries ℂ (1/2:ℂ)) := ⟨_, rfl⟩
  have hT2 : T^2 = 1 - 8*X := by
    rw [hT, sq, ← map_mul, hS, map_add, map_one, rescale_X, ha]
    have : (C (-8:ℂ) : PowerSeries ℂ) = -8 := by rw [map_neg, map_ofNat]
    rw [this]; ring
  have hT0 : constantCoeff T = 1 := by
    rw [hT, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, binomialSeries_constantCoeff]
  have hD0 : (1 - 4*X : PowerSeries ℂ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  obtain ⟨U, hU⟩ : ∃ U : PowerSeries ℂ, (1-4*X : PowerSeries ℂ) * U = 1 ∧ U = (1-4*X)⁻¹ :=
    ⟨_, PowerSeries.mul_inv_cancel _ (by simp), rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = OMA.S_arxiv_1904_10315.rootFormula α β := ⟨_, rfl⟩
  have hM : M = (C (4*β) * X + C α * T) * U := by
    rw [hMdef, hT, hU.2]; rfl
  have e1 : (C α : PowerSeries ℂ) ^ 2 = 1 := by rw [← map_pow, hα, map_one]
  have e2 : (C β : PowerSeries ℂ) ^ 2 = -1 := by rw [← map_pow, hβ, map_neg, map_one]
  have h4 : (C (4*β) : PowerSeries ℂ) = 4 * C β := by rw [map_mul, map_ofNat]
  have hMD : M * (1 - 4*X) = C (4*β) * X + C α * T := by
    rw [hM]
    linear_combination (C (4*β) * X + C α * T) * hU.1
  have hM0 : constantCoeff M = α := by
    have := congrArg constantCoeff hMD
    simp [hT0] at this
    simpa using this
  have key : (C (4*β) * X + C α * T)^2 - (1-4*X : PowerSeries ℂ)^2
      = 4*X*((C (4*β) * X + C α * T) + C β * (1-4*X))^2 := by
    rw [h4]
    exact OMA_Helpers.key_alg X T (C α) (C β) e1 e2 hT2
  have eqM : M^2 - 1 = 4*X*(M + C β)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hD0)
    exact OMA_Helpers.eq_alg X M (1 - 4*X) _ (C β) hMD key
  have hα0 : α ≠ 0 := by
    rintro rfl; norm_num at hα
  rw [← hMdef]
  constructor
  · rintro ⟨hL0, hL⟩
    have h := OMA_Helpers.diff_alg X L M (C β) hL eqM
    rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have := congrArg constantCoeff h
      simp only [map_add, map_sub, map_mul, map_zero, map_ofNat, constantCoeff_X, hL0, hM0] at this
      apply hα0
      linear_combination this/2
  · rintro rfl
    exact ⟨hM0, eqM⟩
