import OMAStatements.S_mo_63636

/-! Additive groups of the line and the plane, written multiplicatively so that they are Lie groups. -/
namespace OMA.X_mo_63636

abbrev GA : Type := Multiplicative ℝ
abbrev GB : Type := Multiplicative (ℝ × ℝ)

instance : ChartedSpace ℝ GA := chartedSpaceSelf ℝ
instance : ChartedSpace (ℝ × ℝ) GB := chartedSpaceSelf (ℝ × ℝ)

instance : LieGroup (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) GA where
  toIsManifold := inferInstanceAs (IsManifold (modelWithCornersSelf ℝ ℝ) _ ℝ)
  contMDiff_mul := contMDiff_add (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (G := ℝ)
  contMDiff_inv := contMDiff_neg (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (G := ℝ)

instance : LieGroup (modelWithCornersSelf ℝ (ℝ × ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞) GB where
  toIsManifold := inferInstanceAs (IsManifold (modelWithCornersSelf ℝ (ℝ × ℝ)) _ (ℝ × ℝ))
  contMDiff_mul := contMDiff_add (modelWithCornersSelf ℝ (ℝ × ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞) (G := ℝ × ℝ)
  contMDiff_inv := contMDiff_neg (modelWithCornersSelf ℝ (ℝ × ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞) (G := ℝ × ℝ)

theorem iso : Nonempty (GA ≃* GB) := by
  have h : Module.rank ℚ ℝ = Module.rank ℚ (ℝ × ℝ) := by
    rw [rank_prod', Real.rank_rat_real, Cardinal.continuum_add_self]
  obtain ⟨f⟩ := nonempty_linearEquiv_of_rank_eq h
  exact ⟨AddEquiv.toMultiplicative f.toAddEquiv⟩

theorem not_homeo (h : ℝ ≃ₜ ℝ × ℝ) : False := by
  have h1 : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [rank_prod', Module.rank_self]; norm_num
  have hc := (isConnected_compl_singleton_of_one_lt_rank h1 (h 0)).image h.symm
    h.symm.continuous.continuousOn
  have himg : h.symm '' {h 0}ᶜ = {(0 : ℝ)}ᶜ := by
    rw [Homeomorph.image_symm, Set.preimage_compl]
    congr 1
    ext x; simp
  rw [himg] at hc
  have := hc.isPreconnected.Icc_subset (a := -1) (b := 1) (by simp) (by simp)
  have h0 : (0 : ℝ) ∈ Set.Icc (-1) 1 := by constructor <;> norm_num
  exact (this h0) rfl

end OMA.X_mo_63636

open OMA.X_mo_63636 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_63636.main) := by
  intro hmain
  obtain ⟨e, he1, he2⟩ := hmain ℝ GA (ℝ × ℝ) GB iso
  exact not_homeo
    { toEquiv := (e.toEquiv : ℝ ≃ ℝ × ℝ)
      continuous_toFun := he1.continuous
      continuous_invFun := he2.continuous }
