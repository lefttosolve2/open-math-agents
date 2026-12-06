import OMAStatements.S_mo_346449
import Mathlib

/-!
The least eigenvalue of a Hermitian matrix is at most the mean of its eigenvalues, which is its
trace divided by its size. Applied to the Schur complement, this bounds its least eigenvalue by
the trace quotient, and the hypothesis bounds that quotient by the least eigenvalue of the
positive definite block.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_346449.main := by
  intro m n hm hn _ A B hA _ h
  refine le_trans ?_ h
  have hS : (B * A⁻¹ * Bᵀ).IsHermitian := OMA.S_mo_346449.schurHermitian hA B
  have hmin : ∀ i, OMA.S_mo_346449.leastEigenvalue hm hS ≤ hS.eigenvalues i := fun i =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have htr : (B * A⁻¹ * Bᵀ).trace = ∑ i, hS.eigenvalues i := by
    have h1 := hS.trace_eq_sum_eigenvalues
    simpa using h1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  show OMA.S_mo_346449.leastEigenvalue hm hS ≤ (B * A⁻¹ * Bᵀ).trace / m
  rw [le_div_iff₀ hm', htr]
  calc OMA.S_mo_346449.leastEigenvalue hm hS * (m : ℝ)
      = ∑ _i : Fin m, OMA.S_mo_346449.leastEigenvalue hm hS := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i, hS.eigenvalues i := Finset.sum_le_sum (fun i _ => hmin i)
