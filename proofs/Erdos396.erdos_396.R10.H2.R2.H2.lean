import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2
import Mathlib.Data.Nat.Choose.Factorization

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2.H2 := by
  intro n p hp
  have bound := Nat.lt_succ_of_le (Nat.log_le_self p (n + n))
  simpa only [Nat.centralBinom, two_mul, Nat.succ_eq_add_one,
    Finset.Ico_add_one_right_eq_Icc] using
    (Nat.factorization_choose' (n := n) (k := n) hp bound).symm
