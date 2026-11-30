import OMAStatements.S_mo_427442
import Mathlib

/-!
In characteristic two, the square of the second variable is killed by both partial
derivatives. Multiplying the second and third derivations by that square preserves the
required commutators. The new second derivation takes values in a proper ideal, whereas
a coordinate partial derivative sends its own coordinate to one.
-/

namespace CharacteristicTwoDerivations

open MvPolynomial

universe u

noncomputable section

private abbrev K := ULift.{u} (ZMod 2)
private abbrev R := MvPolynomial (Fin 2) K.{u}
private abbrev D := Derivation K.{u} R.{u} R.{u}
private def x : R.{u} := X 0
private def y : R.{u} := X 1

@[simp] private theorem dx_x : pderiv 0 x = 1 := pderiv_X_self _
@[simp] private theorem dx_y : pderiv 0 y = 0 := pderiv_X_of_ne (by decide)
@[simp] private theorem dy_x : pderiv 1 x = 0 := pderiv_X_of_ne (by decide)
@[simp] private theorem dy_y : pderiv 1 y = 1 := pderiv_X_self _

@[simp] private theorem add_self_eq_zero (a : R.{u}) : a + a = 0 := by
  have htwo : (2 : R.{u}) = 0 := by
    simpa using (CharP.cast_eq_zero R.{u} 2)
  rw [← two_mul, htwo, zero_mul]

@[simp] private theorem derivative_y_squared (i : Fin 2) : pderiv i (y.{u} * y) = 0 := by
  rw [Derivation.leibniz]
  change y * pderiv i y + y * pderiv i y = 0
  exact add_self_eq_zero _

@[simp] private theorem dx_xy_squared : pderiv 0 (x * (y * y)) = y * y := by
  simp [Derivation.leibniz, smul_eq_mul]

@[simp] private theorem dy_xy_squared : pderiv 1 (x * (y * y)) = 0 := by
  simp [Derivation.leibniz, smul_eq_mul]

private def d₀ : D.{u} := pderiv 0
private def d₁ : D.{u} := (y * y) • pderiv 1
private def d₂ : D.{u} := (x * (y * y)) • pderiv 1
private def triple : Fin 3 → D.{u} := ![d₀, d₁, d₂]

private theorem commutator_of_smul (d : D.{u}) (a : R.{u}) : ⁅d, a • d⁆ = d a • d := by
  apply Derivation.ext
  intro b
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

private theorem first_nonzero : d₀ ≠ 0 := by
  intro h
  have hh := congrArg (fun d : D => d x) h
  simp [d₀] at hh

private theorem second_nonzero : d₁ ≠ 0 := by
  intro h
  have hh := congrArg (fun d : D => d y) h
  simp [d₁, Derivation.smul_apply, smul_eq_mul, y, X_ne_zero] at hh

private theorem third_nonzero : d₂ ≠ 0 := by
  intro h
  have hh := congrArg (fun d : D => d y) h
  simp [d₂, Derivation.smul_apply, smul_eq_mul, x, y, X_ne_zero] at hh

private theorem first_two_commute : ⁅d₀, d₁⁆ = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;>
    simp [show (X 0 : R) = x from rfl, show (X 1 : R) = y from rfl,
      d₀, d₁, Derivation.smul_apply, smul_eq_mul, Derivation.commutator_apply]

private theorem first_third_bracket : ⁅d₀, d₂⁆ = d₁ := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;>
    simp [show (X 0 : R) = x from rfl, show (X 1 : R) = y from rfl,
      d₀, d₁, d₂, Derivation.smul_apply, smul_eq_mul, Derivation.commutator_apply]

private theorem last_two_commute : ⁅d₁, d₂⁆ = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;>
    simp [show (X 0 : R) = x from rfl, show (X 1 : R) = y from rfl,
      d₁, d₂, Derivation.smul_apply, smul_eq_mul, Derivation.commutator_apply]

private theorem second_iterate_on_variable (i : Fin 2) (j : Fin 3) :
    triple j (triple j (X i)) = 0 := by
  fin_cases j <;> fin_cases i <;>
    simp [show (X 0 : R) = x from rfl, show (X 1 : R) = y from rfl,
      triple, d₀, d₁, d₂, Derivation.smul_apply, smul_eq_mul]

theorem counterexample :
    OMA.S_mo_427442.Relations triple.{u} ∧ ¬ OMA.S_mo_427442.CoordinateTriple triple.{u} := by
  constructor
  · refine ⟨?_, first_two_commute, first_third_bracket, last_two_commute, ?_⟩
    · intro j
      fin_cases j
      · exact first_nonzero
      · exact second_nonzero
      · exact third_nonzero
    · intro i j
      rw [commutator_of_smul, commutator_of_smul, second_iterate_on_variable, zero_smul]
  · rintro ⟨e, he⟩
    have h : y * y * pderiv 1 (e y) = 1 := by
      simpa [y, triple, d₁, Derivation.smul_apply, smul_eq_mul] using (he (X 1)).2.1
    have hh := congrArg constantCoeff h
    simp [y] at hh

theorem disproof : ¬ (type_of% @OMA.S_mo_427442.main.{u}) := by
  intro h
  obtain ⟨hrel, hnot⟩ := counterexample.{u}
  exact hnot ((h (ULift.{u} (ZMod 2)) _).mp hrel)

end

end CharacteristicTwoDerivations

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427442.main) := by
  exact CharacteristicTwoDerivations.disproof
