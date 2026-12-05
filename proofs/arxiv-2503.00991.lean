import OMAStatements.S_arxiv_2503_00991
import Mathlib

-- Credit: @Oceanswave
-- Expand the rotations in coordinates. The vertical identity also uses
-- linearity of the depth integral in the two horizontal divergences.
open OMA.S_arxiv_2503_00991

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main := by
  refine ⟨?_,?_,?_⟩
  · intro α β u vx vy
    apply Prod.ext <;> simp [rotate,advect,perpendicular,Real.cos_add,Real.sin_add,
      Real.cos_sub,Real.sin_sub] <;> ring
  · intro α β ux uy v
    apply Prod.ext <;> simp [rotate,divergence,perpendicular,Real.cos_add,Real.sin_add,
      Real.cos_sub,Real.sin_sub] <;> ring
  · intro α z d dp vz hd hp
    have h : verticalVelocity (fun t => Real.cos α * d t - Real.sin α * dp t) z =
        Real.cos α * verticalVelocity d z - Real.sin α * verticalVelocity dp z := by
      unfold verticalVelocity
      rw [intervalIntegral.integral_sub (hd.const_mul _) (hp.const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      ring
    rw [h]
    apply Prod.ext <;> simp [rotate,perpendicular] <;> ring
