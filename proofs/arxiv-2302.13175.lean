import OMAStatements.S_arxiv_2302_13175
import Mathlib

instance OMA.intJac : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm ?_ Ideal.le_jacobson
    intro x hx
    rw [Ideal.mem_jacobson_bot] at hx
    have h1 := hx 1
    have h2 := hx (-1)
    rw [Int.isUnit_iff] at h1 h2
    have : x = 0 := by omega
    simp [this]
  · have := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  intro k J hJ
  let _ : Field (MvPolynomial (Fin k) ℤ ⧸ J) := Ideal.Quotient.field J
  have : Module.Finite ℤ (MvPolynomial (Fin k) ℤ ⧸ J) :=
    finite_of_finite_type_of_isJacobsonRing ℤ _
  apply Module.finite_of_fg_torsion
  have hni : ¬ Function.Injective (algebraMap ℤ (MvPolynomial (Fin k) ℤ ⧸ J)) := by
    intro hinj
    exact Int.not_isField (isField_of_isIntegral_of_isField hinj (Field.toIsField _))
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨n, hn, hn0⟩ := hni
  intro x
  refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn0⟩, ?_⟩
  change n • x = 0
  rw [← algebraMap_smul (MvPolynomial (Fin k) ℤ ⧸ J) n x, hn, zero_smul]
