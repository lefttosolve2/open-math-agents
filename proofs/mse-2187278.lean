import OMAStatements.S_mse_2187278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2187278.main := by
  intro f hf p hp hper
  have hP : Function.Periodic f p := hper
  have hne : (Set.Icc 0 p).Nonempty := Set.nonempty_Icc.mpr hp.le
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMaxOn hne hf.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_isMinOn hne hf.continuousOn
  refine ⟨⟨a, fun x => ?_⟩, ⟨b, fun x => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := hP.exists_mem_Ico₀ hp x
    rw [hxy]
    exact isMaxOn_iff.mp ha y (Set.Ico_subset_Icc_self hy)
  · obtain ⟨y, hy, hxy⟩ := hP.exists_mem_Ico₀ hp x
    rw [hxy]
    exact isMinOn_iff.mp hb y (Set.Ico_subset_Icc_self hy)
