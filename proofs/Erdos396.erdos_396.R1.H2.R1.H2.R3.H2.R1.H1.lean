import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1.H1 := by
  classical
  intro p n hp ⟨j, hj1, hj_log, hj_c⟩
  have hlog : Nat.log p (n + n) < 2 * n + 1 := by
    rw [← two_mul]
    exact (Nat.log_le_self p (2 * n)).trans_lt (Nat.lt_succ_self _)
  have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := 2 * n + 1) hp hlog
  have hj_lt : j < 2 * n + 1 := by
    have hself : Nat.log p (2 * n) ≤ 2 * n := Nat.log_le_self p (2 * n)
    omega
  have hj_mem : j ∈ (Finset.Ico 1 (2 * n + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    rw [Finset.mem_filter, Finset.mem_Ico, ← two_mul]
    exact ⟨⟨hj1, hj_lt⟩, hj_c⟩
  have hpos_card : 1 ≤ ((Finset.Ico 1 (2 * n + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card :=
    Finset.card_pos.mpr ⟨j, hj_mem⟩
  have hfac : 1 ≤ n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
    exact hpos_card
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mpr hfac
