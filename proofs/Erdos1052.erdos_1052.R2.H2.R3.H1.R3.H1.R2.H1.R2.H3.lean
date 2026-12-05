import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R2
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1.R2.H3 | PR 95510 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1k3

theorem v2_facts : ∀ p : ℕ, p.Prime → 3 ≤ p → 1 ≤ (1 + p).factorization 2 ∧
    (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧ (p % 4 = 1 → (1 + p).factorization 2 = 1) := by
  intro p hp h3
  have hodd : p % 2 = 1 := by
    by_contra hc
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have hne : 1 + p ≠ 0 := by omega
  have key := fun k => (Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + p) (k := k) hne)
  refine ⟨?_, ?_, ?_⟩
  · exact (key 1).mp (by rw [pow_one]; omega)
  · intro h4
    exact (key 2).mp (by norm_num; omega)
  · intro h4
    have h1 : 1 ≤ (1 + p).factorization 2 := (key 1).mp (by rw [pow_one]; omega)
    have h2 : ¬ 2 ≤ (1 + p).factorization 2 := by
      intro h
      have := (key 2).mpr h
      norm_num at this
      omega
    omega

end LB1k3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R2.H3 :=
  LB1k3.v2_facts
