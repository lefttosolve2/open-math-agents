import OMAReductions.R_oeis_a320574_R1_H2_R1_H1_R1

open OMA.S_oeis_a320574

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem key_sol : ∀ σ : Equiv.Perm (Fin 5),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ τ : Equiv.Perm (Fin 5), numD 5 σ < numD 5 τ := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H1_R1.H2 := by
  intro n hn
  subst hn
  exact key_sol
