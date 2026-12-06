import OMAReductions.R_oeis_a320574_R1_H2_R1_H1_R1

-- Step oeis-a320574.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a320574.R1.H2.R1.H1.R1
-- Credit: @markgoho

namespace OMAaux

set_option maxRecDepth 100000 in
theorem sym5 : ∀ σ : Equiv.Perm (Fin 5), Fin.revPerm * σ * Fin.revPerm = σ →
    OMA.S_oeis_a320574.numD 5 σ < 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem best5 : ∃ τ : Equiv.Perm (Fin 5), OMA.S_oeis_a320574.numD 5 τ = 8 := by decide +kernel

end OMAaux

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H1_R1.H2 := by
  intro n hn σ hσ
  subst hn
  obtain ⟨τ, hτ⟩ := OMAaux.best5
  exact ⟨τ, by rw [hτ]; exact lt_trans (OMAaux.sym5 σ hσ) (by norm_num)⟩
