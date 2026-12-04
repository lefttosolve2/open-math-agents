import OMAStatements.S_mo_88475
open OMA.S_mo_88475
namespace OMAAux_S_mo_88475

theorem main_aux : ∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)), Continuous x → x 0 = 0 →
    ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ,
      (∃ t ∈ Set.Icc 0 T, ‖x t‖ = M) ∧
      (∀ r : ℝ, (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ r) ↔ M ≤ r) ∧
      (∀ R : ℝ, 0 < R → (R ≤ M ↔
        ∃ τ ∈ Set.Icc 0 T, ‖x τ‖ = R ∧
          ∀ s : ℝ, 0 ≤ s → s < τ → ‖x s‖ < R))  := by
  intro x hx h0 T hT
  have hf : Continuous (fun t => ‖x t‖) := hx.norm
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hf.continuousOn
  refine ⟨‖x tm‖, ⟨tm, htm, rfl⟩, fun r => ⟨fun h => h tm htm, fun h t ht => le_trans (hmax ht) h⟩,
    fun R hR => ⟨fun hRM => ?_, ?_⟩⟩
  · have hS : IsCompact (Set.Icc 0 T ∩ {t | R ≤ ‖x t‖}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const hf)
    obtain ⟨τ, hτ, hmin⟩ := hS.exists_isLeast ⟨tm, htm, hRM⟩
    have h1 : R ∈ Set.Icc ‖x 0‖ ‖x τ‖ := ⟨by rw [h0, norm_zero]; exact hR.le, hτ.2⟩
    obtain ⟨c, hc, hcR⟩ := intermediate_value_Icc hτ.1.1 hf.continuousOn h1
    have hcS : c ∈ Set.Icc 0 T ∩ {t | R ≤ ‖x t‖} := ⟨⟨hc.1, hc.2.trans hτ.1.2⟩, ge_of_eq hcR⟩
    have hct : c = τ := le_antisymm hc.2 (hmin hcS)
    refine ⟨τ, hτ.1, hct ▸ hcR, fun s hs hst => ?_⟩
    by_contra hcon
    exact absurd (hmin ⟨⟨hs, hst.le.trans hτ.1.2⟩, not_lt.mp hcon⟩) (not_le.mpr hst)
  · rintro ⟨τ, hτ, hτR, _⟩
    exact hτR ▸ hmax hτ
end OMAAux_S_mo_88475

theorem OMA.solution : type_of% @OMA.S_mo_88475.main := by exact @OMAAux_S_mo_88475.main_aux
