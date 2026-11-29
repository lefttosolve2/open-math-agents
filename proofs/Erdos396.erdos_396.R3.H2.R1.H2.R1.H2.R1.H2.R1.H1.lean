import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private lemma window_factorial (p n L : ℕ) [Fact p.Prime] (hL : L ≤ n) :
    (∑ i ∈ range L, padicValNat p (n - i)) + padicValNat p (n - L).factorial =
      padicValNat p n.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, Nat.add_assoc, ← ih (by omega)]
    congr 1
    have h : n - L = (n - (L + 1)) + 1 := by omega
    conv_rhs => rw [h, Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    rw [h]

private lemma quotient_window (a L q : ℕ) (hq : 0 < q) :
    (L / q + if (a + L) % q < L % q then 1 else 0) + a / q = (a + L) / q := by
  rw [Nat.add_div hq, Nat.add_mod_eq_ite]
  have := Nat.mod_lt a hq
  split_ifs <;> omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k p hkn hp
  letI : Fact p.Prime := ⟨hp⟩
  have h := window_factorial p n (k + 1) (by omega)
  have hn := Nat.log_le_self p n
  have ha := Nat.log_le_self p (n - (k + 1))
  rw [padicValNat_factorial (b := n + 1) (by omega),
      padicValNat_factorial (b := n + 1) (by omega)] at h
  apply Nat.add_right_cancel (m := ∑ j ∈ Ico 1 (n + 1), (n - (k + 1)) / p ^ j)
  rw [h, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have e := quotient_window (n - (k + 1)) (k + 1) (p ^ j) (pow_pos hp.pos j)
  rw [Nat.sub_add_cancel (by omega)] at e
  exact e.symm
