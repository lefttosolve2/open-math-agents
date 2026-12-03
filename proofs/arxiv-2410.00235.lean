import OMAStatements.S_arxiv_2410_00235
import Mathlib

/-!
Every power of a self-adjoint endomorphism is self-adjoint, so its image is perpendicular to its
kernel. For a nondegenerate form the perpendicular space of the kernel has dimension
`dim V - dim ker`, which is the dimension of the image by rank-nullity, so the two spaces agree.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_00235.main := by
  intro _ V _ _ _ _ B hB _ x hx j
  have hxj : ∀ (k : ℕ) (v w : V), B ((x ^ k) v) w = B v ((x ^ k) w) := by
    intro k
    induction k with
    | zero =>
      intro v w
      simp only [pow_zero, Module.End.one_apply]
    | succ k ih =>
      intro v w
      have e1 : (x ^ (k + 1)) v = (x ^ k) (x v) := by
        rw [pow_succ, Module.End.mul_apply]
      have e2 : (x ^ (k + 1)) w = x ((x ^ k) w) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [e1, e2, ih, hx]
  have hle : LinearMap.range (x ^ j) ≤ B.orthogonal (LinearMap.ker (x ^ j)) := by
    rintro m ⟨v, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rw [← hxj j w v, LinearMap.mem_ker.mp hw]
    exact LinearMap.BilinForm.zero_left v
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearMap.BilinForm.finrank_orthogonal hB]
  have h1 := LinearMap.finrank_range_add_finrank_ker (x ^ j)
  omega
