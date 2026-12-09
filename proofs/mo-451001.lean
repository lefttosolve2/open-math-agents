import OMAStatements.S_mo_451001
import Mathlib

open MvPolynomial OMA.S_mo_451001

theorem OMA.solution : type_of% @OMA.S_mo_451001.main := by
  intro n F
  let e : (Fin n → ℝ) ≃ₜ {x : Option (Fin n) → ℝ // eval x (X none) = 0} :=
    { toFun := fun x => ⟨fun o => o.elim 0 x, by simp⟩
      invFun := fun y i => y.val (some i)
      left_inv := fun _ => rfl
      right_inv := fun y => by
        apply Subtype.ext
        funext o
        have hy : y.val none = 0 := by simpa using y.property
        cases o <;> simp [hy]
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun o => by
        cases o
        · exact continuous_const
        · exact continuous_apply _) (fun _ => by simp)
      continuous_invFun := continuous_pi fun i => (continuous_apply (some i)).comp continuous_subtype_val }
  have he (x : Fin n → ℝ) : (e x).val = fun o => o.elim 0 x := rfl
  refine ⟨fun o => o.elim 0 (fun i => rename some (F i)), X none, e, X_ne_zero _,
    fun J γ => ⟨?_, by rw [e.image_closure, Set.image_image]⟩⟩
  constructor
  · intro h t ht o
    cases o with
    | none => simpa [he] using (hasDerivWithinAt_const t J (0 : ℝ))
    | some i => simpa [he, eval_rename, Function.comp_def] using h t ht i
  · intro h t ht i
    simpa [he, eval_rename, Function.comp_def] using h t ht (some i)
