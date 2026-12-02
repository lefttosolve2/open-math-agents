import OMAStatements.S_mo_417010
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open MvPowerSeries OMA.S_mo_417010

private def V (n : ℕ) (f : Series) : Prop := ∀ d : Fin 2 →₀ ℕ, d 1 < n → coeff d f = 0

private lemma vZ {n : ℕ} {f : Series} (hf : V n f) : V (n + 1) (Z * f) := by
  intro d hd
  change coeff d (monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ) * f) = 0
  rw [coeff_monomial_mul]; split
  · next hle =>
    have : 1 ≤ d 1 := by simpa using hle 1
    rw [hf _ (by simp; omega), mul_zero]
  · rfl

private lemma vMul {n : ℕ} {f : Series} (hf : V n f) (g : Series) : V n (g * f) := by
  intro d hd; rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h1 := congrArg (· (1 : Fin 2)) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
  rw [Finsupp.add_apply] at h1; rw [hf p.2 (by omega), mul_zero]

private lemma fix0 (A f : Series) (F : Series → Series) (hF : ∀ n, V n f → V n (F f))
    (h : f = Z * (A * f + F f)) : f = 0 := by
  have hv (n : ℕ) : V n f := by
    induction n with
    | zero => exact fun _ hd => (Nat.not_lt_zero _ hd).elim
    | succ n ih =>
      have h1 := vZ (f := A * f + F f) fun d hd => by rw [map_add, vMul ih A d hd, hF n ih d hd, add_zero]
      exact fun d hd => (congrArg (coeff d) h).trans (h1 d hd)
  ext d; rw [map_zero]; exact hv (d 1 + 1) d (Nat.lt_succ_self _)

theorem OMA.solution : type_of% @OMA.S_mo_417010.main := by
  intro L₁ L₂ h₁ h₂
  set D := pderiv ℚ (0 : Fin 2)
  set T : Derivation ℚ Series Series := (2 * Z ^ 3) • pderiv ℚ (1 : Fin 2)
  have hDU : D U = 1 := pderiv_X_self
  have hDZ : D Z = 0 := pderiv_X_of_ne (by decide)
  have hTU : T U = 0 := by simp [T, U, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hTZ : T Z = 2 * Z ^ 3 := by simp [T, Z, pderiv_X_self]
  have hDT (f : Series) : D (T f) = T (D f) := by
    have hcomm : D (pderiv ℚ 1 f) = pderiv ℚ 1 (D f) := by
      ext d
      simp only [D, coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
      rw [add_right_comm d (Finsupp.single (0 : Fin 2) 1) (Finsupp.single 1 1)]; ring
    have h2 : D (2 : Series) = 0 := by simpa [D] using D.map_natCast 2
    simp [T, D, smul_eq_mul, h2, hDZ, hcomm]
  have h₂' : L₂ = U * Z + Z ^ 2 + Z * L₂ ^ 2 + Z * T L₂ := by
    change L₂ = U * Z + Z ^ 2 + Z * L₂ ^ 2 + Z * (2 * Z ^ 3 * pderiv ℚ 1 L₂)
    linear_combination h₂
  have hD : D L₂ = Z + 2 * Z * L₂ * D L₂ + Z * T (D L₂) := by
    have h := congrArg D h₂'
    simp only [map_add, pow_two, Derivation.leibniz, smul_eq_mul, hDU, hDZ, hDT,
      mul_zero, mul_one, add_zero, zero_add] at h
    linear_combination h
  have hT : Z + T L₂ = Z + 2 * Z * L₂ * (Z + T L₂) + Z * T (Z + T L₂) := by
    have h := congrArg T h₂'
    simp only [map_add, pow_two, Derivation.leibniz, smul_eq_mul, hTU, hTZ, mul_zero, add_zero] at h
    rw [map_add, hTZ]; linear_combination h - 2 * Z ^ 2 * h₂'
  have hrel : D L₂ = Z + T L₂ := sub_eq_zero.mp <| fix0 (2 * L₂) _ T (fun n hf => by
    cases n with
    | zero => exact fun _ hd => (Nat.not_lt_zero _ hd).elim
    | succ n =>
      have hd : V n (pderiv ℚ 1 _) := fun d h => by rw [coeff_pderiv, hf _ (by simp; omega), zero_mul]
      have hh := vMul (vZ (vZ (vZ hd))) (2 : Series)
      rw [show T (D L₂ - (Z + T L₂)) = 2 * (Z * (Z * (Z * pderiv ℚ 1 (D L₂ - (Z + T L₂))))) by simp only [T, Derivation.smul_apply, smul_eq_mul]; ring]
      exact fun d h => hh d (by omega)) (by rw [map_sub]; linear_combination hD - hT)
  have h₂'' : L₂ = U * Z + Z * L₂ ^ 2 + Z * D L₂ := by rw [hrel]; linear_combination h₂'
  exact sub_eq_zero.mp <| fix0 (L₁ + L₂) _ D (fun n hf d hd => by
    rw [coeff_pderiv, hf _ (by simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using hd), zero_mul])
    (by rw [map_sub]; change L₁ = _ + _ + _ * D L₁ at h₁; linear_combination h₁ - h₂'')
