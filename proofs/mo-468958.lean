import OMAStatements.S_mo_468958
import Mathlib

open OMA.S_mo_468958 MvPolynomial

/-- `(x_1, x_2^2)` is algebraically independent. -/
theorem OMA.z468958 :
    AlgebraicIndependent (ZMod 2)
      ![(X 0 : MvPolynomial (Fin 2) (ZMod 2)), X 1 ^ 2] := by
  have h := MvPolynomial.algebraicIndependent_polynomial_aeval_X (R := ZMod 2) (ι := Fin 2)
    ![Polynomial.X, Polynomial.X ^ 2] (by
      intro i
      fin_cases i
      · exact Polynomial.transcendental_X (ZMod 2)
      · exact (Polynomial.transcendental_X (ZMod 2)).pow (by norm_num))
  convert h using 1
  funext i
  fin_cases i <;> simp

/-- `(x_1 + x_2, x_1^2)` is algebraically independent. -/
theorem OMA.qa468958 :
    AlgebraicIndependent (ZMod 2)
      ![(X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2)), X 0 ^ 2] := by
  refine AlgebraicIndependent.of_comp
    (aeval ![(X 1 : MvPolynomial (Fin 2) (ZMod 2)), X 0 - X 1]) ?_
  convert OMA.z468958 using 1
  funext i
  fin_cases i <;> simp

/-- `(x_1 + x_2, x_2^2)` is algebraically independent. -/
theorem OMA.qb468958 :
    AlgebraicIndependent (ZMod 2)
      ![(X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2)), X 1 ^ 2] := by
  refine AlgebraicIndependent.of_comp
    (aeval ![(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2)), X 1]) ?_
  convert OMA.z468958 using 1
  funext i
  fin_cases i <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_468958.main := by
  refine ⟨?_, ?_, ?_⟩
  · have h := OMA.z468958.aeval_of_algebraicIndependent OMA.qa468958
    convert h using 1
    funext i
    fin_cases i
    · simp [f1]
    · simp [g]
  · have h := OMA.z468958.aeval_of_algebraicIndependent OMA.qb468958
    convert h using 1
    funext i
    fin_cases i
    · simp [f1]
    · simp [OMA.S_mo_468958.h]
      ring
  · intro hind
    have h0 := hind.eq_zero_of_aeval_eq_zero (X 1 - X 0 ^ 2) (by
      simp only [map_sub, map_pow, aeval_X]
      show f2 - f1 ^ 2 = 0
      have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := CharTwo.two_eq_zero
      simp only [f2, f1, g, OMA.S_mo_468958.h]
      linear_combination (-(X 0 * X 1 ^ 2)) * h2)
    have h1 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ZMod 2)) h0
    simp at h1
