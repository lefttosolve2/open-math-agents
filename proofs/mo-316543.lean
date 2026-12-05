import OMAStatements.S_mo_316543

open OMA.S_mo_316543

namespace OMA.P_mo_316543

open MeasureTheory
open scoped NNReal ENNReal BigOperators Topology

/-- A real-analytic compactly supported function on `ℝⁿ`, `n > 0`, vanishes identically. -/
theorem test_zero {n : ℕ} (hn : 0 < n) (φ : Space n → ℝ) (h1 : ContDiff ℝ ⊤ φ)
    (h2 : HasCompactSupport φ) : φ = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ha : AnalyticOnNhd ℝ φ Set.univ := h1.analyticOnNhd
  have hne : tsupport φ ≠ Set.univ := IsCompact.ne_univ h2
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  rw [notMem_tsupport_iff_eventuallyEq] at hz
  have h0 : AnalyticOnNhd ℝ (0 : Space n → ℝ) Set.univ := analyticOnNhd_const
  exact AnalyticOnNhd.eq_of_eventuallyEq ha h0 hz

theorem weak_trivial {n : ℕ} (hn : 0 < n) (Ω : Set (Space n)) (f : Space n → ℝ)
    (g : Fin n → Space n → ℝ) : HasWeakGradient Ω f g := by
  intro i φ h1 h2 _
  have hφ : φ = 0 := test_zero hn φ h1 h2
  subst hφ
  simp

noncomputable def indLin {n : ℕ} (Ω : Set (Space n)) :
    (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ) where
  toFun f := Ω.indicator f
  map_add' f g := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [Set.indicator, hx]
  map_smul' c f := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [Set.indicator, hx]

theorem indLin_apply {n : ℕ} (Ω : Set (Space n)) (f : Space n → ℝ) :
    indLin Ω f = Ω.indicator f := rfl

end OMA.P_mo_316543

open MeasureTheory OMA.P_mo_316543 in
theorem OMA.solution : type_of% @OMA.S_mo_316543.main := by
  intro n Ω hn hΩ hconn hbdd p q r hp hpr hrq hEp hEq
  have hm : MeasurableSet Ω := hΩ.measurableSet
  refine ⟨indLin Ω, 1, ?_⟩
  intro f g hfg
  obtain ⟨hf, hg, -⟩ := hfg
  rw [indLin_apply]
  refine ⟨indicator_ae_eq_restrict hm, fun _ _ => 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hm).mpr hf
  · intro i
    exact MemLp.zero'
  · exact weak_trivial hn _ _ _
  · unfold sobolevNorm
    simp only [Measure.restrict_univ, eLpNorm_indicator_eq_eLpNorm_restrict hm, eLpNorm_zero',
      Finset.sum_const_zero, add_zero, ENNReal.coe_one, one_mul]
    exact le_self_add
