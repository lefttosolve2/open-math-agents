import OMAStatements.S_mo_202874
import Mathlib

theorem mo202874_norm {N : ℕ} (a : Fin N → ℂ) (hA : Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (i : Fin N) : ‖a i‖ = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hA) i) i
  simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Complex.mul_conj] at h
  have h2 : ‖a i‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast h
  nlinarith [norm_nonneg (a i)]

theorem OMA.solution : type_of% @OMA.S_mo_202874.main := by
  intro N a b U hU hA hB
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ hA hU) hB, ?_⟩
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, mo202874_norm a hA i,
    mo202874_norm b hB j]
  ring
