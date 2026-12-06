import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R2_H2_R3
import Mathlib

theorem aux_desc (n p : ℕ) (hp : p.Prime) : ∀ k, k ≤ n →
    (Nat.descFactorial n k).factorization p = ∑ i ∈ Finset.range k, padicValNat p (n - i) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 : n - k ≠ 0 := by omega
    have h2 : Nat.descFactorial n k ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    rw [Nat.descFactorial_succ, Nat.factorization_mul h1 h2, Finsupp.add_apply,
      ih (by omega), Finset.sum_range_succ, add_comm, Nat.factorization_def _ hp]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R2_H2_R3.H1 := by
  intro n k p hp hk
  exact aux_desc n p hp (k+1) hk
