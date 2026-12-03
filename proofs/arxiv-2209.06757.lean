import OMAStatements.S_arxiv_2209_06757
import Mathlib

/-!
An eigenvector `v` of the matrix `M` with eigenvalue `root` gives
`‖root‖ * ‖v‖ = ‖M v‖ ≤ ‖M‖ * ‖v‖` for the Euclidean norm, and `‖v‖ > 0`.
-/

open scoped Matrix in
open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06757.main := by
  intro n A₀ Aτ τ _ root hroot
  obtain ⟨v, hv, h⟩ := hroot
  set M := OMA.S_arxiv_2209_06757.characteristicMatrix A₀ Aτ τ root
  have key := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  have e1 : (EuclideanSpace.equiv (Fin n) ℂ).symm (M *ᵥ (WithLp.toLp 2 v).ofLp)
      = root • WithLp.toLp 2 v := by
    change WithLp.toLp 2 (M *ᵥ v) = _
    rw [h]
    rfl
  rw [e1, norm_smul] at key
  have hw : 0 < ‖WithLp.toLp 2 v‖ := by
    apply norm_pos_iff.2
    intro h0
    apply hv
    have := congrArg (WithLp.ofLp (p := 2)) h0
    simpa using this
  exact le_of_mul_le_mul_right key hw
