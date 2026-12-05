import OMAStatements.S_mo_445912
import Mathlib

/-!
# Eigenvalues of the complexification of a real symmetric operator

Take inner products of the two real equations with the opposite components.
The mixed terms cancel by symmetry, leaving b (‖x‖² + ‖y‖²) = 0.
For a nonzero pair the sum of squares is positive. Both components then
satisfy the real eigenvector equation and either can supply a nonzero vector.
This is the elementary symmetry argument behind the reality observation
in Giorgio Metafune's comment on MathOverflow question 445912.
-/

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro V _ _ T symm
  have real_eigenvalue (a b : ℝ) (x y : V)
      (hx : T x = a • x - b • y) (hy : T y = a • y + b • x)
      (hne : (x,y) ≠ (0,0)) : b = 0 := by
    have paired := symm x y
    rw [hx,hy,inner_sub_left,inner_add_right] at paired
    simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at paired
    have product : b * (‖x‖^2 + ‖y‖^2) = 0 := by linarith
    rcases mul_eq_zero.mp product with hb | hs
    · exact hb
    · have x0 : x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖y‖] : ‖x‖ = 0)
      have y0 : y = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x‖] : ‖y‖ = 0)
      exact (hne (by simp [x0,y0])).elim
  refine ⟨real_eigenvalue,?_⟩
  intro a b
  constructor
  · rintro ⟨x,y,hne,hx,hy⟩
    obtain rfl := real_eigenvalue a b x y hx hy hne
    refine ⟨rfl,?_⟩
    by_cases h : x = 0
    · exact ⟨y,fun e => hne (by simp [h,e]),by simpa using hy⟩
    · exact ⟨x,h,by simpa using hx⟩
  · rintro ⟨rfl,v,hv,eigen⟩
    exact ⟨v,0,fun h => hv (congrArg Prod.fst h),by simpa using eigen,by simp⟩
