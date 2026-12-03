import OMAStatements.S_mo_368001

namespace OMA.S_mo_368001_Proof

open OMA.S_mo_368001

theorem conj_all {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (ρ : FreeGroup (Fin n) →* (ℝ ≃o ℝ)) (h : ℝ ≃o ℝ)
    (hh : ∀ i : Fin n, h * ρ (FreeGroup.of i) * h⁻¹ = ρ (φ (FreeGroup.of i))) :
    ∀ x, ρ (φ x) = h * ρ x * h⁻¹ := by
  have : ρ.comp φ.toMonoidHom = (MulAut.conj h).toMonoidHom.comp ρ := by
    apply FreeGroup.ext_hom
    intro i
    simp [hh i]
  intro x
  have := congrArg (fun f => f x) this
  simpa using this

theorem conj_pow {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (ρ : FreeGroup (Fin n) →* (ℝ ≃o ℝ)) (h : ℝ ≃o ℝ)
    (H : ∀ x, ρ (φ x) = h * ρ x * h⁻¹) :
    ∀ k : ℤ, ∀ x, ρ ((φ ^ k) x) = h ^ k * ρ x * (h ^ k)⁻¹ := by
  have Hinv : ∀ x, ρ (φ⁻¹ x) = h⁻¹ * ρ x * h := by
    intro x
    have := H (φ⁻¹ x)
    have e : φ (φ⁻¹ x) = x := by
      change (φ * φ⁻¹) x = x
      simp
    rw [e] at this
    rw [this]; group
  intro k
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [zpow_add_one, zpow_add_one, MulAut.mul_apply, ih, H]
    group
  | pred k ih =>
    intro x
    rw [zpow_sub_one, zpow_sub_one, MulAut.mul_apply, ih, Hinv]
    group

theorem key (n : ℕ) (φ : MulAut (FreeGroup (Fin n)))
    (ρ : FreeGroup (Fin n) →* (ℝ ≃o ℝ)) :
    ((∃ σ : (FreeGroup (Fin n) ⋊[cyclicAction φ] Multiplicative ℤ) →* (ℝ ≃o ℝ),
        σ.comp SemidirectProduct.inl = ρ) ↔
      ∃ h : ℝ ≃o ℝ, ∀ i : Fin n,
        h * ρ (FreeGroup.of i) * h⁻¹ = ρ (φ (FreeGroup.of i))) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ (SemidirectProduct.inr (Multiplicative.ofAdd 1)), fun i => ?_⟩
    have e := SemidirectProduct.inl_aut (φ := cyclicAction φ)
      (Multiplicative.ofAdd (1 : ℤ)) (FreeGroup.of i)
    have e2 : (cyclicAction φ) (Multiplicative.ofAdd (1 : ℤ)) = φ := by
      simp [cyclicAction]
    rw [e2] at e
    rw [← hσ]
    simp only [MonoidHom.comp_apply]
    rw [e, map_mul, map_mul]
    simp [map_inv]
  · rintro ⟨h, hh⟩
    have H := conj_all φ ρ h hh
    have P := conj_pow φ ρ h H
    refine ⟨SemidirectProduct.lift ρ (zpowersHom _ h) ?_, ?_⟩
    · intro g
      refine MonoidHom.ext fun x => ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      simp only [cyclicAction, zpowersHom_apply]
      exact P _ x
    · ext1 x
      simp

end OMA.S_mo_368001_Proof

theorem OMA.solution : type_of% @OMA.S_mo_368001.main := by
  intro n φ ρ _
  exact OMA.S_mo_368001_Proof.key n φ ρ
