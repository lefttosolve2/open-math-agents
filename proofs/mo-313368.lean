import OMAStatements.S_mo_313368

open scoped MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  classical
  intro G _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun v : MonoidAlgebra ℂ G => v.coeff (1 : G)) h
    norm_num [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hc
  · rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single,
      one_mul]
    congr 1
    norm_num
  · have hr : ‖(-1 / 2 : ℂ)‖ < 1 := by
      rw [norm_div, norm_neg, norm_one]
      norm_num
    have h := hasSum_geometric_of_norm_lt_one hr
    have hterms : (fun n : ℕ => (-1 / 2 : ℂ) ^ n) =
        (fun n : ℕ => (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) := by
      funext n
      rw [← mul_pow]
      congr 1
      ring
    have hv : (1 - (-1 / 2 : ℂ))⁻¹ = 2 / 3 := by norm_num
    rw [hterms, hv] at h
    exact h
