import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2
import Mathlib

/-! A square root of the polynomial 1 + X² in the fraction field is integral
over the polynomial ring, hence lies in it. A linear polynomial over ℝ
cannot have this square. -/
open Polynomial

theorem OMA.solution : OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2.H2 := by
  rintro ⟨f,hf⟩
  let R := MvPolynomial (Fin 1) ℝ
  let F := MvRatFunc (Fin 1) ℝ
  let t : R := MvPolynomial.X 0
  have hsq : (f 0)^2 = algebraMap R F (1+t^2) := by
    simpa [R,F,t,Fin.sum_univ_one,pow_two] using hf.symm
  have hi : IsIntegral R ((f 0)^2) := hsq ▸ isIntegral_algebraMap
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hi
  have hpoly : p^2 = 1+t^2 := by
    apply IsFractionRing.injective R F
    rwa [map_pow,hp]
  let g := MvPolynomial.aeval (R := ℝ) (fun _ : Fin 1 => (X : ℝ[X]))
  let q := g p
  have hq : q^2 = 1+(X : ℝ[X])^2 := by simpa [q,g,t] using congrArg g hpoly
  have hd : q.natDegree ≤ 1 := by
    have h := Polynomial.natDegree_add_le (1 : ℝ[X]) (X^2)
    rw [← hq,Polynomial.natDegree_pow] at h
    simp at h
    omega
  obtain ⟨a,b,hform⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hd
  rw [hform] at hq
  have value (u : ℝ) : (a*u+b)^2 = 1+u^2 := by
    simpa using congrArg (Polynomial.eval u) hq
  have hzero := value 0
  have hpos := value 1
  have hneg := value (-1)
  have hab : a*b=0 := by nlinarith
  rcases mul_eq_zero.mp hab with h | h <;> rw [h] at hzero hpos <;> nlinarith
