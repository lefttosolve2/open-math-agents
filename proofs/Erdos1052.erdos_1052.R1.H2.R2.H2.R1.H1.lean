import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1
import Mathlib

/-! Proof that a non-squarefree odd part has a repeated odd prime factor. -/

namespace ProofR1H2R2H2R1H1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H1 := by
  intro n hn hnsq
  have hn0 : n ≠ 0 := hn.2.ne'
  change ¬ Squarefree (ordCompl[2] n) at hnsq
  have hm0 : ordCompl[2] n ≠ 0 := (Nat.ordCompl_pos 2 hn0).ne'
  rw [Nat.squarefree_iff_factorization_le_one hm0] at hnsq
  push_neg at hnsq
  obtain ⟨r, hr⟩ := hnsq
  have hr2le : 2 ≤ (ordCompl[2] n).factorization r := by omega
  have hfac : (ordCompl[2] n).factorization = n.factorization.erase 2 :=
    Nat.factorization_ordCompl n 2
  have hrne2 : r ≠ 2 := by
    intro rfl
    have hz : (ordCompl[2] n).factorization 2 = 0 := by
      rw [hfac]
      simp
    omega
  have hnfac : n.factorization r = (ordCompl[2] n).factorization r := by
    rw [hfac]
    simp [hrne2]
  have hrn2le : 2 ≤ n.factorization r := by omega
  have hrmem : r ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  exact ⟨r, hrmem, hrne2, hrn2le⟩

end ProofR1H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H1 :=
  ProofR1H2R2H2R1H1.h1
