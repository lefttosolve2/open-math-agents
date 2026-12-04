import OMAStatements.S_mo_313368

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (MonoidAlgebra.lift ℂ ℂ G (1 : G →* ℂ)) h
    simp [MonoidAlgebra.lift_single] at h0
  · have h1 : (1 : MonoidAlgebra ℂ G) = MonoidAlgebra.single (1 : G) (1 : ℂ) := rfl
    rw [h1, ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single, mul_one]
    congr 1
    norm_num
  · have hnorm : ‖(-1 / 2 : ℂ)‖ < 1 := by
      norm_num
    have hsum := hasSum_geometric_of_norm_lt_one hnorm
    have hval : (1 - (-1 / 2 : ℂ))⁻¹ = (2 / 3 : ℂ) := by norm_num
    rw [hval] at hsum
    refine hsum.congr_fun fun n => ?_
    rw [← mul_pow]
    ring_nf
