import OMAReductions.R_mo_448657_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_448657_R1.H1 := by
  intro X _ _ _ e he hinj f hf
  let d : X → ℝ := fun x => e (f x) - e x
  have hd : Continuous d := (he.comp hf).sub he
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty he.continuousOn
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty he.continuousOn
  have ha' : 0 ≤ d a := sub_nonneg.mpr (isMinOn_univ_iff.mp ha (f a))
  have hb' : d b ≤ 0 := sub_nonpos.mpr (isMaxOn_univ_iff.mp hb (f b))
  obtain ⟨x, hx⟩ := intermediate_value_univ b a hd ⟨hb', ha'⟩
  exact ⟨x, hinj (sub_eq_zero.mp (show e (f x) - e x = 0 from hx))⟩
