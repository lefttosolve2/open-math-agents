import OMAStatements.S_mo_484326
open OMA.S_mo_484326
namespace OMAAux_S_mo_484326

theorem main_aux :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (T : ℝ) (g : ℝ × ℝ → V),
      ContinuousOn g (Δ₂ T) →
        ((∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T → g (s, t) - g (s, u) - g (u, t) = 0) ↔
          ∃ f : ℝ → V, ContinuousOn f (Set.Icc 0 T) ∧
            ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → g (s, t) = f t - f s)  := by
  intro V _ _ T g hg
  constructor
  · intro h
    refine ⟨fun t => g (0, t), ?_, ?_⟩
    · refine hg.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro t ht
      exact ⟨le_refl _, ht.1, ht.2⟩
    · intro s t hs hst ht
      have := h 0 s t le_rfl hs hst ht
      rw [sub_sub, sub_eq_zero] at this
      show g (s, t) = g (0, t) - g (0, s)
      rw [this]
      abel
  · rintro ⟨f, -, hf⟩ s u t hs hsu hut ht
    rw [hf s t hs (hsu.trans hut) ht, hf s u hs hsu (hut.trans ht), hf u t (hs.trans hsu) hut ht]
    abel
end OMAAux_S_mo_484326

theorem OMA.solution : type_of% @OMA.S_mo_484326.main := by exact @OMAAux_S_mo_484326.main_aux
