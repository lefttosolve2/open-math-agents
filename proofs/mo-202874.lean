import OMAStatements.S_mo_202874
import Mathlib

/-!
# Proof of mo-202874

Uses `Submonoid.mul_mem` to prove `diagonal a * U * diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ`,
and extracts `‖a i‖ = 1` and `‖b j‖ = 1` from the diagonal entries of `A * star A = 1` and
`B * star B = 1` to conclude `‖(diagonal a * U * diagonal b) i j‖ = ‖U i j‖`.
-/

open OMA.S_mo_202874

private lemma norm_eq_one_of_diag_unitary {N : ℕ} {d : Fin N → ℂ}
    (hd : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) :
    ‖d i‖ = 1 := by
  have hmul : Matrix.diagonal d * star (Matrix.diagonal d) = 1 :=
    (Matrix.mem_unitaryGroup_iff.mp hd)
  have hii := congrFun (congrFun hmul i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply,
    ↓reduceIte] at hii
  have hsum : (∑ j : Fin N, (if i = j then d i else 0) * star (if i = j then d i else 0)) =
      d i * star (d i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx
      simp [hx.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [hsum] at hii
  have hnorm : (‖d i‖ ^ 2 : ℂ) = 1 := by
    have : (‖d i‖ ^ 2 : ℂ) = d i * star (d i) := by
      rw [show star (d i) = starRingEnd ℂ (d i) from rfl, Complex.mul_conj]
      norm_cast
      rw [Complex.normSq_eq_norm_sq]
    rw [this, hii]
  have hnorm_real : ‖d i‖ ^ 2 = 1 := by exact_mod_cast hnorm
  nlinarith [norm_nonneg (d i)]

theorem OMA.solution : type_of% @OMA.S_mo_202874.main := by
  intro N a b U hU ha hb
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ ha hU) hb, ?_⟩
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [norm_mul, norm_eq_one_of_diag_unitary ha i, norm_eq_one_of_diag_unitary hb j,
    one_mul, mul_one]
