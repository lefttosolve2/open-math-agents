import OMAStatements.S_mo_451001

open MvPolynomial OMA.S_mo_451001

theorem OMA.solution : type_of% @OMA.S_mo_451001.main := by
  intro n F
  let lift : (Fin n → ℝ) → Option (Fin n) → ℝ := fun x i => i.elim 0 x
  let G : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ
    | none => -X none
    | some i => rename some (F i)
  let e : (Fin n → ℝ) ≃ₜ {x : Option (Fin n) → ℝ // eval x (X none) = 0} :=
    { toFun := fun x => ⟨lift x, by simp [lift]⟩
      invFun := fun x i => x.val (some i)
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        apply Subtype.ext
        funext i
        cases i with
        | none => exact (by simpa using x.property : x.val none = 0).symm
        | some _ => rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        cases i with
        | none => exact continuous_const
        | some j => exact continuous_apply j
      continuous_invFun := by
        exact continuous_pi fun j => (continuous_apply (some j)).comp continuous_subtype_val }
  refine ⟨G, X none, e, X_ne_zero none, fun J γ => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro h t ht i
    cases i with
    | none =>
      change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (eval (lift (γ t)) (-X none)) J t
      simpa [lift] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := J)
    | some j =>
      change HasDerivWithinAt (fun s => γ s j) (eval (lift (γ t)) (rename some (F j))) J t
      simpa [eval_rename, Function.comp_def, lift] using h t ht j
  · intro h t ht j
    have hj := h t ht (some j)
    change HasDerivWithinAt (fun s => γ s j) (eval (lift (γ t)) (rename some (F j))) J t at hj
    simpa [eval_rename, Function.comp_def, lift] using hj
  · rw [e.image_closure, Set.image_image]
