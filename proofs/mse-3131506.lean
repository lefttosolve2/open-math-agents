import OMAStatements.S_mse_3131506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hsum
    rcases le_total a b with hab | hba
    · refine ⟨b, hb, ?_, ?_, ?_⟩
      · omega
      · have ha2 := ha.two_le
        omega
      · intro hn
        have hne : b ≠ n := by
          intro heq
          exact hn (heq ▸ hb)
        omega
    · refine ⟨a, ha, ?_, ?_, ?_⟩
      · omega
      · have hb2 := hb.two_le
        omega
      · intro hn
        have hne : a ≠ n := by
          intro heq
          exact hn (heq ▸ ha)
        omega
  · intro n p q r hn hnp hpp hr1 hr2 hrprime hgap
    have hpr : p < r := by omega
    have hqr : q ≤ r := by
      by_contra hc
      have hrq : r < q := by omega
      exact (hgap r hpr hrq) hrprime
    have hn2 : 0 < n ^ 2 := pow_pos hn _
    calc
      q * n ^ 2 ≤ r * n ^ 2 := Nat.mul_le_mul_right _ hqr
      _ < (n + 2) ^ 2 * n ^ 2 := Nat.mul_lt_mul_of_pos_right hr2 hn2
      _ ≤ p * (n + 2) ^ 2 := by
        nlinarith [Nat.mul_le_mul_left ((n + 2) ^ 2) hnp]
