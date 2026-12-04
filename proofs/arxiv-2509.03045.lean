import OMAStatements.S_arxiv_2509_03045
import Mathlib

/-!
Both sides of the first identity expand to `⟪p, q⟫ ⟪x, y⟫ - ⟪p, y⟫ ⟪q, x⟫`. For the second, expand
`‖y - T x‖²` and use the first identity (`T x` is the transport of `x`).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03045.main := by
  intro d _ p q x y _ _ _ _
  have h1 : inner ℝ x (OMA.S_arxiv_2509_03045.transport q p y)
      = inner ℝ (OMA.S_arxiv_2509_03045.transport p q x) y := by
    unfold OMA.S_arxiv_2509_03045.transport
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm p q, real_inner_comm q x]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, norm_sub_sq_real, real_inner_comm (OMA.S_arxiv_2509_03045.transport p q x) y]
  ring
