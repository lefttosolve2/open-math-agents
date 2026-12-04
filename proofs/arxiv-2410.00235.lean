import OMAStatements.S_arxiv_2410_00235

-- Proof against a statement another account has sent (pull request 138632); not merged yet.
-- T = x^j is self-adjoint for B; then range T is B-orthogonal to ker T, and the dimensions agree
-- by rank-nullity and finrank of an orthogonal complement for a nondegenerate reflexive form.

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_00235.main := by
  intro n V _ _ _ hV B hB halt x hx j
  have hT : ∀ v w : V, B ((x ^ j) v) w = B v ((x ^ j) w) := by
    induction j with
    | zero => intro v w; simp
    | succ k ih =>
      intro v w
      calc B ((x ^ (k + 1)) v) w = B (x ((x ^ k) v)) w := by rw [pow_succ', Module.End.mul_apply]
        _ = B ((x ^ k) v) (x w) := hx _ _
        _ = B v ((x ^ k) (x w)) := ih _ _
        _ = B v ((x ^ (k + 1)) w) := by rw [pow_succ, Module.End.mul_apply]
  have hle : LinearMap.range (x ^ j) ≤ B.orthogonal (LinearMap.ker (x ^ j)) := by
    rintro m ⟨v, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    show B w ((x ^ j) v) = 0
    rw [← hT, hw, map_zero, LinearMap.zero_apply]
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [LinearMap.BilinForm.finrank_orthogonal hB]
  have := LinearMap.finrank_range_add_finrank_ker (x ^ j)
  omega
