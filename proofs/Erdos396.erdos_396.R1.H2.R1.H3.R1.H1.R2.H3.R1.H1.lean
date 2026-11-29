import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R1.H1 := by
  intro p m hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hlog : Nat.log p (2 * m) < 2 * m + 1 :=
    Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero (2 * m)) <|
      lt_of_lt_of_le (Nat.lt_succ_self (2 * m)) <|
        le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp.two_le (2 * m + 1))
  have hku :=
    padicValNat_choose (n := 2 * m) (k := m) (b := 2 * m + 1) (by omega) hlog
  have hset :
      ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)) =
        ((Finset.Ico 1 (2 * m + 1)).filter fun r =>
          p ^ r ≤ m % p ^ r + (2 * m - m) % p ^ r) := by
    refine Finset.filter_congr ?_
    intro r hr
    have hm : 2 * m - m = m := by omega
    rw [hm, two_mul]
  calc
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card
        = ((Finset.Ico 1 (2 * m + 1)).filter fun r =>
            p ^ r ≤ m % p ^ r + (2 * m - m) % p ^ r).card := by rw [hset]
    _ = padicValNat p (Nat.choose (2 * m) m) := by
      simpa [Finset.card_filter] using hku.symm
    _ = (Nat.centralBinom m).factorization p := by
      rw [← Nat.centralBinom_eq_two_mul_choose, ← Nat.factorization_def _ hp]
