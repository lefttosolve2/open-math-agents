import OMAStatements.S_mo_220132

open OMA.S_mo_220132 in
theorem OMA.solution : type_of% @OMA.S_mo_220132.main := by
  refine ⟨fun n σ => by rw [Matrix.det_permutation], fun n hn => ⟨?_, ?_⟩⟩
  · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
    rw [Matrix.det_permutation, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    simp
  · intro K _ _
    let f : G n × (Fin n → K) → (Fin n → K) := fun p => p.2 ∘ p.1
    have hf : ∀ a b, Rel n K a b → f a = f b := by
      rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨h, h1, h2⟩
      simp only at h1 h2
      subst h1 h2
      funext i
      simp [f, Equiv.Perm.mul_apply]
    have hfc : Continuous f := by
      rw [continuous_prod_of_discrete_left]
      intro a
      exact continuous_pi fun i => continuous_apply (a i)
    refine ⟨{ toFun := Quot.lift f hf
              invFun := fun w => Quot.mk _ (1, w)
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := continuous_quot_lift hf hfc
              continuous_invFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id) }, ?_⟩
    · rintro ⟨g, v⟩
      apply Quot.sound
      refine ⟨g, by simp, ?_⟩
      funext i
      simp [f]
    · intro w
      rfl
    · intro g
      refine ⟨LinearEquiv.funCongrLeft K K g, fun v => ?_⟩
      rfl
