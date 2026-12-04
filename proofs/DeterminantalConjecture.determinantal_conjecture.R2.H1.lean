import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R2

-- Step DeterminantalConjecture.determinantal_conjecture.R2.H1: hypothesis H1 of reduction DeterminantalConjecture.determinantal_conjecture.R2
-- Credit: @ehsanmok
-- Cayley chart after a phase rotation; the argument is the one recorded as phase_chart in the reduction file (by davegoldblatt).

open Matrix

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R2.H1 := by
  classical
  intro n _ _ U
  have : Nontrivial Circle := ⟨1, -1, fun h => by
    have e := congrArg (fun t : Circle => (t : ℂ)) h
    norm_num at e⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  have finite_bad : ((fun t : Circle => (t : ℂ)) ⁻¹' spectrum ℂ (-U.val)).Finite :=
    (-U.val).finite_spectrum.preimage Circle.coe_injective.injOn
  obtain ⟨s, hs⟩ := finite_bad.exists_notMem
  have hunit := spectrum.notMem_iff.mp (show (s : ℂ) ∉ spectrum ℂ (-U.val) from hs)
  let z := (s : ℂ)⁻¹
  let Q := z • U.val
  let A := 1 + Q
  have hz : z * star z = 1 := by
    change (↑(s⁻¹) : ℂ) * (starRingEnd ℂ) (↑(s⁻¹) : ℂ) = 1
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hQ : Q * star Q = 1 := by
    simp only [Q, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (star z) z, hz, one_smul]
    exact Unitary.coe_mul_star_self U
  have hAeq : A = z • (algebraMap ℂ (Matrix n n ℂ) (s : ℂ) - -U.val) := by
    simp [A, Q, z, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  have hA : IsUnit A.det := by
    rw [hAeq, det_smul]
    exact ((inv_ne_zero (Circle.coe_ne_zero s)).isUnit.pow _).mul
      ((isUnit_iff_isUnit_det _).mp hunit)
  let X := A⁻¹
  have hAX : A * X = 1 := mul_nonsing_inv _ hA
  have hXA : X * A = 1 := nonsing_inv_mul _ hA
  have hQstar : Q * star A = A := by simp [A, mul_add, hQ, add_comm]
  have hstar : star X = X * Q := by
    calc
      star X = (X * A) * star X := by rw [hXA, one_mul]
      _ = X * (Q * (star A * star X)) := by rw [← mul_assoc Q, hQstar, mul_assoc]
      _ = X * Q := by rw [← star_mul, hXA, star_one, mul_one]
  have hsum : X + star X = 1 := by
    rw [hstar]
    simpa [A, mul_add] using hXA
  have hD : 1 + (X - star X) = (2 : ℂ) • X := by
    rw [show (2 : ℂ) • X = X + X by rw [← one_add_one_eq_two, add_smul, one_smul]]
    rw [← hsum]
    abel
  have hB : 1 - (X - star X) = (2 : ℂ) • star X := by
    rw [show (2 : ℂ) • star X = star X + star X by rw [← one_add_one_eq_two, add_smul, one_smul]]
    rw [← hsum]
    abel
  refine ⟨z, X, hz, ?_, ?_⟩
  · rw [hD, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (A.isUnit_nonsing_inv_det hA).ne_zero
  · rw [hB, hD, hstar, smul_mul_assoc, smul_comm z (2 : ℂ)]
    simp [Q]

