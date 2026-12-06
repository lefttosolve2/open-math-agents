import OMAStatements.S_mo_220132

theorem OMA.solution : type_of% @OMA.S_mo_220132.main := by
  refine ⟨fun n σ => ?_, fun n hn => ⟨?_, fun K _ _ => ?_⟩⟩
  · rw [Matrix.det_permutation]
  · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
    rw [Matrix.det_permutation, Equiv.Perm.sign_swap]
    · simp
    · intro h
      have := congrArg Fin.val h
      simp at this
  · let φ : Quot (OMA.S_mo_220132.Rel n K) → (Fin n → K) :=
      Quot.lift (fun p => p.2 ∘ p.1) (by
        rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨h, h1, h2⟩
        simp only at h1 h2
        subst h1 h2
        funext i
        simp [Equiv.Perm.mul_apply])
    have hφ : ∀ g v, φ (Quot.mk _ (g, v)) = v ∘ g := fun g v => rfl
    refine ⟨{ toFun := φ
              invFun := fun w => Quot.mk _ (1, w)
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }, ?_⟩
    · rintro ⟨g, v⟩
      apply Quot.sound
      refine ⟨g, (mul_one g).symm, ?_⟩
      funext i
      simp [hφ]
    · intro w
      funext i
      rfl
    · apply continuous_quot_lift
      apply continuous_prod_of_discrete_left.mpr
      intro g
      exact continuous_pi fun i => continuous_apply (g i)
    · exact continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
    · intro g
      exact ⟨LinearEquiv.funCongrLeft K K g, fun v => rfl⟩
