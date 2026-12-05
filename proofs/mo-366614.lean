import OMAStatements.S_mo_366614
import Mathlib

open OMA.S_mo_366614

private def shift {A : Type} [CommRing A] [Algebra ℂ A] (ε : A →ₐ[ℂ] ℂ) (z w : ℂ) : Lift ε z ≃ Lift ε w where
  toFun a := ⟨a.val + algebraMap ℂ A (w-z), by simp [a.property]⟩
  invFun b := ⟨b.val - algebraMap ℂ A (w-z), by simp [b.property]⟩
  left_inv a := Subtype.ext (add_sub_cancel_right ..)
  right_inv b := Subtype.ext (sub_add_cancel ..)

theorem OMA.solution : type_of% @OMA.S_mo_366614.main := by
  refine ⟨(star : ℂ → ℂ), continuous_star, ?_, fun A _ _ _ ε _ z => shift ε z (star z), ?_, ?_⟩
  · intro hd
    have hr := (hd 0).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have he : (Complex.conjCLE : ℂ →L[ℝ] ℂ) = _ := Complex.conjCLE.hasFDerivAt.unique hr
    have h1 := congrArg (fun k : ℂ →L[ℝ] ℂ => k 1) he
    have hi := congrArg (fun k : ℂ →L[ℝ] ℂ => k Complex.I) he
    simp at h1 hi
    rw [← h1] at hi
    simp at hi
    have := congrArg Complex.im hi
    norm_num at this
  · intro A B _ _ _ _ _ _ ε δ hε hδ g hg z a
    change g a.val + algebraMap ℂ B (star z-z) = g (a.val + algebraMap ℂ A (star z-z))
    simp
  · intro ε hε z a
    change a.val.snd + 0 = a.val.snd
    exact add_zero _
