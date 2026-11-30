import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1

/-! The interval valuation formula follows from Legendre’s factorial formula. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k p hkn hp
  let : Fact p.Prime := ⟨hp⟩
  have telescope (m : ℕ) (hm : m ≤ n) :
      (∑ i ∈ range m, padicValNat p (n - i)) + padicValNat p (n - m).factorial =
        padicValNat p n.factorial := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hs : n - m = (n - (m + 1)) + 1 := by omega
      have step : padicValNat p (n - m).factorial =
          padicValNat p (n - m) + padicValNat p (n - (m + 1)).factorial := by
        conv_lhs => rw [hs, Nat.factorial_succ]
        rw [padicValNat.mul (by omega) (Nat.factorial_ne_zero _), ← hs]
      rw [sum_range_succ, Nat.add_assoc, ← step]
      exact ih (by omega)
  have leg (a : ℕ) (ha : a ≤ n) :
      padicValNat p a.factorial = ∑ j ∈ Icc 1 (Nat.log p n), a / p ^ j := by
    have hb : Nat.log p a < (Nat.log p n).succ :=
      Nat.lt_succ_of_le (Nat.log_mono_right ha)
    rw [padicValNat_factorial hb]
    congr 1
  have total := telescope (k + 1) (by omega)
  rw [leg _ (Nat.sub_le _ _), leg n le_rfl] at total
  have recombine :
      (∑ j ∈ Icc 1 (Nat.log p n), (n / p ^ j - (n - (k + 1)) / p ^ j)) +
        (∑ j ∈ Icc 1 (Nat.log p n), (n - (k + 1)) / p ^ j) =
        ∑ j ∈ Icc 1 (Nat.log p n), n / p ^ j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (Nat.div_le_div_right (Nat.sub_le _ _))
  exact Nat.add_right_cancel (total.trans recombine.symm)
