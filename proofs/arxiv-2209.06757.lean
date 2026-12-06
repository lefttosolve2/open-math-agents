import OMAStatements.S_arxiv_2209_06757
import Mathlib

open scoped Matrix Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06757.main := by
  intro n A₀ Aτ τ _hτ root ⟨v, hv_ne, hv_eq⟩
  let M := OMA.S_arxiv_2209_06757.characteristicMatrix A₀ Aτ τ root
  let w : EuclideanSpace ℂ (Fin n) := (WithLp.equiv 2 (Fin n → ℂ)).symm v
  have hw_ne : w ≠ 0 := by
    intro hw
    apply hv_ne
    simpa [w] using congrArg (WithLp.equiv 2 (Fin n → ℂ)) hw
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hle : ‖(WithLp.equiv 2 (Fin n → ℂ)).symm (M *ᵥ v)‖ ≤ ‖M‖ * ‖w‖ := by
    exact Matrix.l2_opNorm_mulVec M w
  have heq : (WithLp.equiv 2 (Fin n → ℂ)).symm (M *ᵥ v) = root • w := by
    change (WithLp.equiv 2 (Fin n → ℂ)).symm (M *ᵥ v) = root • (WithLp.equiv 2 (Fin n → ℂ)).symm v
    rw [hv_eq]
    rfl
  rw [heq, norm_smul] at hle
  exact le_of_mul_le_mul_right hle hnorm_pos
