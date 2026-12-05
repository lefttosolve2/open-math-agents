import OMAReductions.R_oeis_a320574_R1_H2_R1_H1_R1

-- Step oeis-a320574.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a320574.R1.H2.R1.H1.R1
-- Credit: @markgoho

namespace OMAaux

set_option maxRecDepth 100000 in
theorem sym4 : ∀ σ : Equiv.Perm (Fin 4), Fin.revPerm * σ * Fin.revPerm = σ →
    OMA.S_oeis_a320574.numD 4 σ < 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem best4 : ∃ τ : Equiv.Perm (Fin 4), OMA.S_oeis_a320574.numD 4 τ = 4 := by decide +kernel

end OMAaux

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H1_R1.H1 := by
  intro n hn σ hσ
  subst hn
  obtain ⟨τ, hτ⟩ := OMAaux.best4
  exact ⟨τ, by rw [hτ]; exact OMAaux.sym4 σ hσ⟩
