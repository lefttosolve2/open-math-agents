import OMAReductions.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1
import Mathlib

/-! Explicit coordinates for the trace-free rank-one projector, as in the
nine-dimensional Borsuk construction of OpenAI. The three diagonal coordinates
are the nonconstant rows of the order-four Hadamard matrix, divided by two. -/
open Real Finset
open scoped RealInnerProductSpace
/-- Three orthonormal trace-free diagonal coordinates, followed by the six
off-diagonal coordinates of the symmetric rank-one projector. -/
private noncomputable def q1 (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 9) :=
  !₂[(x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2)/2,
     (x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2)/2,
     (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2)/2,
     sqrt 2 * (x 0*x 1), sqrt 2 * (x 0*x 2), sqrt 2 * (x 0*x 3),
     sqrt 2 * (x 1*x 2), sqrt 2 * (x 1*x 3), sqrt 2 * (x 2*x 3)]

private lemma q2 (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪q1 x,q1 y⟫ = ⟪x,y⟫^2 - ‖x‖^2*‖y‖^2/4 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp [q1,PiLp.inner_apply,Fin.sum_univ_succ]
  ring_nf
  norm_num

theorem OMA.solution : OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1.H1 := by
  have norm_on_sphere (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1) :
      ‖q1 x‖ ^ 2 = 3 / 4 := by
    have h := q2 x x
    norm_num [real_inner_self_eq_norm_sq, hx] at h ⊢
    exact h
  refine ⟨q1, norm_on_sphere, ?_⟩
  intro x y hx hy
  rw [dist_eq_norm, norm_sub_sq_real, norm_on_sphere x hx, norm_on_sphere y hy,
    q2, hx, hy]
  ring
