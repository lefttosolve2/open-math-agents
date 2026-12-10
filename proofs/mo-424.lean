import OMAStatements.S_mo_424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424.main := by
  intro G _ _ _ _ _ _ X _ _ _ _ _
  have hfin : Finite X := by
    rcases isEmpty_or_nonempty X with h | ⟨⟨x0⟩⟩
    · exact Finite.of_subsingleton
    · have hc : Continuous fun g : G => g • x0 := continuous_id.smul continuous_const
      have hk : IsCompact (Set.range fun g : G => g • x0) := isCompact_range hc
      have hf := hk.finite_of_discrete
      have : (Set.range fun g : G => g • x0) = Set.univ := by
        ext y
        simp only [Set.mem_range, Set.mem_univ, iff_true]
        exact MulAction.exists_smul_eq G x0 y
      rw [this] at hf
      exact Set.finite_univ_iff.mp hf
  exact ⟨hfin, fun g a => Set.toFinite _⟩
