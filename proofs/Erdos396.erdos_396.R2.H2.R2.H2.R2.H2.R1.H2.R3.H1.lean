import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3
-- Credit: @weed1231
-- Kummer (Mathlib: Nat.factorization_choose'): v_p(C(2m, m)) counts the carry positions of m + m,
-- so p dividing C(2m, m) gives a positive count and hence one carry position.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro p m hp hdvd
  have hne : m.centralBinom ≠ 0 := Nat.centralBinom_ne_zero m
  have hpos : 0 < m.centralBinom.factorization p :=
    (Nat.Prime.dvd_iff_one_le_factorization hp hne).mp hdvd
  have hfac : m.centralBinom.factorization p =
      ((Finset.Ico 1 (Nat.log p (m + m) + 1)).filter
        fun i => p ^ i ≤ m % p ^ i + m % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
  rw [hfac] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  exact ⟨j, hj.1.1, by omega⟩
