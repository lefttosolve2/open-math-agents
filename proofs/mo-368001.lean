import OMAStatements.S_mo_368001

open OMA.S_mo_368001 SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_368001.main := by
  intro n φ ρ _
  constructor
  · rintro ⟨σ,hσ⟩
    let t : Multiplicative ℤ := Multiplicative.ofAdd 1
    let h := σ (inr t)
    refine ⟨h, fun i => ?_⟩
    have hinl (x : FreeGroup (Fin n)) : σ (inl x) = ρ x := DFunLike.congr_fun hσ x
    have he := congrArg σ (inl_aut (φ := cyclicAction φ) t (FreeGroup.of i))
    simp only [map_mul, map_inv, hinl] at he
    have hφ : cyclicAction φ t = φ := by simp [cyclicAction, t]
    change h * ρ (FreeGroup.of i) * h⁻¹ = _
    rw [hφ] at he
    exact he.symm
  · rintro ⟨h,hh⟩
    let ψ := MulAut.conj h
    have heq : ρ.comp φ.toMonoidHom = ψ.toMonoidHom.comp ρ := by
      apply FreeGroup.ext_hom
      intro i
      exact (hh i).symm
    have hφ (x : FreeGroup (Fin n)) : ρ (φ x) = ψ (ρ x) := DFunLike.congr_fun heq x
    have hinv (x : FreeGroup (Fin n)) : ρ (φ⁻¹ x) = ψ⁻¹ (ρ x) := by
      apply ψ.injective
      rw [← hφ]
      simp
    have hpow (v : ℤ) (x : FreeGroup (Fin n)) : ρ ((φ ^ v) x) = ((ψ ^ v) (ρ x)) := by
      induction v generalizing x with
      | zero => simp
      | succ v ih =>
        rw [zpow_add_one, zpow_add_one, MulAut.mul_apply, MulAut.mul_apply, ih, hφ]
      | pred v ih =>
        rw [zpow_sub_one, zpow_sub_one, MulAut.mul_apply, MulAut.mul_apply, ih, hinv]
    let f : Multiplicative ℤ →* (ℝ ≃o ℝ) := zpowersHom _ h
    have hf (t : Multiplicative ℤ) :
        ρ.comp ((cyclicAction φ) t).toMonoidHom = (MulAut.conj (f t)).toMonoidHom.comp ρ := by
      apply MonoidHom.ext
      intro x
      change ρ ((φ ^ Multiplicative.toAdd t) x) =
        MulAut.conj (h ^ Multiplicative.toAdd t) (ρ x)
      rw [map_zpow]
      exact hpow _ _
    exact ⟨SemidirectProduct.lift ρ f hf, SemidirectProduct.lift_comp_inl _ _ _⟩
