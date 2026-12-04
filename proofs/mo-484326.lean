import OMAStatements.S_mo_484326
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484326.main := by
  intro V _ _ T g hg
  constructor
  · intro H
    refine ⟨fun t => g (0, t), ?_, ?_⟩
    · have hc : ContinuousOn (fun t : ℝ => ((0 : ℝ), t)) (Set.Icc 0 T) :=
        (Continuous.prodMk continuous_const continuous_id).continuousOn
      have hm : Set.MapsTo (fun t : ℝ => ((0 : ℝ), t)) (Set.Icc 0 T) (OMA.S_mo_484326.Δ₂ T) := by
        intro t ht
        show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ t ∧ t ≤ T
        exact ⟨le_rfl, ht.1, ht.2⟩
      exact hg.comp hc hm
    · intro s t hs hst htT
      have h := H 0 s t le_rfl hs hst htT
      have h2 : g (0, t) - g (0, s) = g (s, t) := sub_eq_zero.mp h
      exact h2.symm
  · rintro ⟨f, -, hf⟩ s u t hs hsu hut htT
    rw [hf s t hs (hsu.trans hut) htT, hf s u hs hsu (hut.trans htT),
      hf u t (hs.trans hsu) hut htT]
    abel
