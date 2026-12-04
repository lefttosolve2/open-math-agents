import OMAReductions.R_oeis_a320574_R1_H2_R1

namespace OMA.P_oeis_a320574_R1_H2_R1_H1

open OMA.S_oeis_a320574

private def tau4 : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 2 * Equiv.swap 2 3

private def tau5 : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 3 4

private lemma numD_tau4 : numD 4 tau4 = 4 := by decide +kernel
private lemma numD_tau5 : numD 5 tau5 = 8 := by decide +kernel

private lemma sym_lt_4 : ∀ σ : Equiv.Perm (Fin 4),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 4 σ < 4 := by
  decide +kernel

private lemma sym_lt_5 : ∀ σ : Equiv.Perm (Fin 5),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 5 σ < 8 := by
  decide +kernel

theorem main_proof : OMA.R_oeis_a320574_R1_H2_R1.H1 := by
  intro n hn3 hn6 σ hsym
  have hcases : n = 4 ∨ n = 5 := by omega
  rcases hcases with rfl | rfl
  · exact ⟨tau4, by rw [numD_tau4]; exact sym_lt_4 σ hsym⟩
  · exact ⟨tau5, by rw [numD_tau5]; exact sym_lt_5 σ hsym⟩

end OMA.P_oeis_a320574_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1.H1 :=
  OMA.P_oeis_a320574_R1_H2_R1_H1.main_proof
