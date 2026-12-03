import OMAStatements.S_mo_162458

namespace OMA.P_mo_162458

open OMA.S_mo_162458 MeasureTheory

theorem solution : ¬ ∃ A B C : Set ℝ,
    Disjoint A B ∧ A = B ∧ Set.Icc (0 : ℝ) 1 ⊆ A ∪ B ∪ C ∧ volume C = 0 := by
  rintro ⟨A, B, C, hdisj, rfl, hsub, hvol⟩
  have hA : A = ∅ := Set.bot_eq_empty ▸ disjoint_self.mp hdisj
  subst hA
  simp only [Set.empty_union] at hsub
  have hle : volume (Set.Icc (0 : ℝ) 1) ≤ volume C := measure_mono hsub
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, hvol] at hle
  exact not_le.mpr zero_lt_one hle

end OMA.P_mo_162458

theorem OMA.solution : type_of% @OMA.S_mo_162458.main := OMA.P_mo_162458.solution
