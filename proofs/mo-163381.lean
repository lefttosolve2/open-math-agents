import OMAStatements.S_mo_163381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_163381.main := by
  intro n u
  refine ⟨fun x t => ⟨?_, ?_⟩, fun x => rfl, ?_, ?_, ?_⟩
  · exact hasDerivAt_id' t
  · exact hasFDerivAt_const t x
  · exact LipschitzWith.prod_snd
  · intro T _ p hp
    have h2 : p.2 ∈ Set.Icc 0 T := hp.2
    show ‖p.2‖ ≤ T
    rw [Real.norm_eq_abs, abs_of_nonneg h2.1]
    exact h2.2
  · rintro ⟨M, hM⟩
    have h0 : (0 : ℝ) ≤ max M 0 + 1 := by
      have := le_max_right M 0
      linarith
    have hmem : (max M 0 + 1 : ℝ) ∈ u '' (Set.univ ×ˢ Set.Ici 0) :=
      ⟨(0, max M 0 + 1), ⟨Set.mem_univ _, h0⟩, rfl⟩
    have := hM hmem
    linarith [le_max_left M 0]
