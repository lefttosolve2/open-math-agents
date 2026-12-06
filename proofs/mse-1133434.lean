import OMAStatements.S_mse_1133434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1133434.main := by
  intro f hf hq a b
  by_contra hne
  have key : ∀ u v : ℝ, f u < f v → False := by
    intro u v huv
    obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn huv
    have hmem : r ∈ Set.uIcc (f u) (f v) := Set.mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩)
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hf.continuousOn hmem
    obtain ⟨q, hq'⟩ := hq c
    exact hr ⟨q, hq'.symm.trans hc⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h
  · exact key b a h
