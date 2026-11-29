import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1
import Mathlib

/-! Multiplying by the base only appends a zero digit, so the digit sum formula gives the same
valuation. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H1 := by
  intro p q hp
  haveI : Fact p.Prime := ⟨hp⟩
  have key : ∀ m, (Nat.digits p (p * m)).sum = (Nat.digits p m).sum := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.digits_def' hp.one_lt (Nat.mul_pos hp.pos hm), Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ hp.pos, List.sum_cons, zero_add]
  have f : ∀ n, (p - 1) * padicValNat p (Nat.choose (2 * n) n)
      = (Nat.digits p n).sum + (Nat.digits p n).sum - (Nat.digits p (2 * n)).sum := by
    intro n
    have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := n) (n := 2 * n)
      (by omega)
    have e : 2 * n - n = n := by omega
    rwa [e] at h
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose]
  have h1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  apply Nat.eq_of_mul_eq_mul_left h1
  rw [f, f, show 2 * (p * q) = p * (2 * q) by ring, key, key]
