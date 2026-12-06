import OMAStatements.S_mo_220132
import Mathlib

theorem det220132 (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix ℝ).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  rw [Matrix.det_permutation]

theorem OMA.solution : type_of% @OMA.S_mo_220132.main := by
  refine ⟨fun n σ => det220132 n σ, fun n hn => ⟨?_, ?_⟩⟩
  · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
    rw [det220132, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    simp
  · intro K _ _
    let f : OMA.S_mo_220132.G n × (Fin n → K) → (Fin n → K) := fun p => p.2 ∘ p.1
    have hf : ∀ p q, OMA.S_mo_220132.Rel n K p q → f p = f q := by
      rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨h, h1, h2⟩
      simp only at h1 h2
      subst h1 h2
      funext x
      simp [f, Equiv.Perm.mul_apply]
    have hfc : Continuous f := by
      rw [continuous_prod_of_discrete_left]
      intro g
      exact continuous_pi (fun i => continuous_apply (g i))
    refine ⟨{
      toFun := Quot.lift f hf
      invFun := fun w => Quot.mk _ (1, w)
      left_inv := ?_
      right_inv := fun w => rfl
      continuous_toFun := continuous_quot_lift _ hfc
      continuous_invFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id) }, ?_⟩
    · intro x
      induction x using Quot.ind with
      | mk p =>
        obtain ⟨g, v⟩ := p
        apply Quot.sound
        refine ⟨g, by simp, ?_⟩
        funext x
        simp [f]
    · intro g
      exact ⟨LinearEquiv.funCongrLeft K K g, fun v => rfl⟩
