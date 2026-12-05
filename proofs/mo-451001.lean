import OMAStatements.S_mo_451001
import Mathlib

open MvPolynomial

namespace OMA.P_mo_451001

/-- Embed coordinates into the hyperplane where the new coordinate vanishes. -/
noncomputable def emb (n : ℕ) :
    (Fin n → ℝ) ≃ₜ {x : Option (Fin n) → ℝ // eval x (X none : MvPolynomial (Option (Fin n)) ℝ) = 0} where
  toFun x := ⟨fun o => Option.elim o 0 x, by simp⟩
  invFun y := fun i => y.1 (some i)
  left_inv x := rfl
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    simp only [eval_X] at hy
    apply Subtype.ext
    funext o
    cases o with
    | none => simpa using hy.symm
    | some i => rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro o
    cases o with
    | none => exact continuous_const
    | some i => exact continuous_apply i
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact (continuous_apply (some i)).comp continuous_subtype_val

theorem emb_val (n : ℕ) (x : Fin n → ℝ) : (emb n x).val = fun o => Option.elim o 0 x := rfl

end OMA.P_mo_451001

open OMA.P_mo_451001 in
theorem OMA.solution : type_of% @OMA.S_mo_451001.main := by
  intro n F
  refine ⟨fun o => Option.elim o 0 (fun i => rename some (F i)), X none, emb n, X_ne_zero _, ?_⟩
  intro J γ
  refine ⟨?_, ?_⟩
  · constructor
    · intro h t ht o
      cases o with
      | none =>
        simp only [emb_val, Option.elim]
        show HasDerivWithinAt (fun _ => (0 : ℝ)) (eval _ (0 : MvPolynomial (Option (Fin n)) ℝ)) J t
        rw [map_zero]
        exact hasDerivWithinAt_const t J 0
      | some i =>
        have := h t ht i
        simp only [emb_val, Option.elim]
        rw [eval_rename]
        exact this
    · intro h t ht i
      have := h t ht (some i)
      simp only [emb_val, Option.elim] at this
      rw [eval_rename] at this
      exact this
  · rw [Homeomorph.image_closure, Set.image_image]
