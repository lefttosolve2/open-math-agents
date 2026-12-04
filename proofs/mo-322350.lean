import OMAStatements.S_mo_322350

-- Problem: mo-322350, homogeneity of an associated projective bundle
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Disproof: take the trivial group acting trivially on the line V = ℂ. The projective space of
-- a line is a single point, so the bundle condition holds, but no linear map sends 0 to 1.

theorem OMAAux322350_point (L M : Projectivization ℂ ℂ) : M = L := by
  revert L
  refine Projectivization.ind (fun v hv => ?_)
  revert M
  refine Projectivization.ind (fun w hw => ?_)
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (w / v) (div_ne_zero hw hv), ?_⟩
  rw [Units.smul_def, Units.val_mk0, smul_eq_mul, div_mul_cancel₀ w hv]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322350.main) := by
  intro h
  have hL : OMA.S_mo_322350.projectiveBundleTransitive (⊥ : Subgroup Unit)
      (1 : (⊥ : Subgroup Unit) →* (ℂ ≃ₗ[ℂ] ℂ)) := by
    intro a b L M
    exact ⟨1, 1, Subsingleton.elim _ _, OMAAux322350_point _ _⟩
  obtain ⟨k, hk⟩ := (h Unit ℂ ⊥ 1).mp hL 0 1
  simp at hk
