import OMAReductions.R_Erdos1199_erdos_1199_R1

/-! Proof of H1 for Erdos1199.erdos_1199.R1. -/

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos1199_erdos_1199_R1.H1 := by
  intro h2 color
  let c : ℕ → Bool := fun n => decide (color n = 0)
  obtain ⟨a, b, hstep, hmono_col⟩ := h2 c
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ hstep
  refine ⟨Set.range a, Set.infinite_range_of_injective ha_mono.injective, fun n hn m hm => ?_⟩
  rcases Set.mem_add.mp hn with ⟨_, ⟨i₁, rfl⟩, _, ⟨j₁, rfl⟩, rfl⟩
  rcases Set.mem_add.mp hm with ⟨_, ⟨i₂, rfl⟩, _, ⟨j₂, rfl⟩, rfl⟩
  have hc1 : c (a i₁ + a j₁) = b := by
    rcases le_total i₁ j₁ with h | h
    · exact hmono_col i₁ j₁ h
    · rw [add_comm]; exact hmono_col j₁ i₁ h
  have hc2 : c (a i₂ + a j₂) = b := by
    rcases le_total i₂ j₂ with h | h
    · exact hmono_col i₂ j₂ h
    · rw [add_comm]; exact hmono_col j₂ i₂ h
  have hceq : decide (color (a i₁ + a j₁) = 0) = decide (color (a i₂ + a j₂) = 0) :=
    hc1.trans hc2.symm
  generalize hc1_eq : color (a i₁ + a j₁) = c₁
  generalize hc2_eq : color (a i₂ + a j₂) = c₂
  rw [hc1_eq, hc2_eq] at hceq
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all
