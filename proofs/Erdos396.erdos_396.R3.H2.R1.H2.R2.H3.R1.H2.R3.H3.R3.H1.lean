import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R3.H1 := by
  intro p X hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hlog : Nat.log p (2 * X) < 2 * X + 1 := by
    by_cases h0 : 2 * X = 0
    · rw [h0, Nat.log_zero_right]
      omega
    · exact Nat.lt_succ_of_lt (Nat.log_lt_self p h0)
  have hk : X ≤ 2 * X := by omega
  have hval :=
    padicValNat.padicValNat_choose (p := p) (n := 2 * X) (k := X) (b := 2 * X + 1) hk hlog
  have hset :
      (Finset.Ico 1 (2 * X + 1)).filter (fun j => p ^ j ≤ 2 * (X % p ^ j)) =
        (Finset.Ico 1 (2 * X + 1)).filter
          (fun i => p ^ i ≤ X % p ^ i + (2 * X - X) % p ^ i) := by
    refine Finset.filter_congr ?_
    intro r _hr
    have hm : 2 * X - X = X := by omega
    simp [hm, two_mul]
  have heq :
      (Nat.centralBinom X).factorization p =
        ((Finset.Ico 1 (2 * X + 1)).filter (fun j => p ^ j ≤ 2 * (X % p ^ j))).card := by
    calc
      (Nat.centralBinom X).factorization p = padicValNat p (Nat.choose (2 * X) X) := by
        rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.factorization_def _ hp]
      _ = ((Finset.Ico 1 (2 * X + 1)).filter
            (fun i => p ^ i ≤ X % p ^ i + (2 * X - X) % p ^ i)).card := hval
      _ = ((Finset.Ico 1 (2 * X + 1)).filter (fun j => p ^ j ≤ 2 * (X % p ^ j))).card := by
        rw [hset]
  exact le_of_eq heq
