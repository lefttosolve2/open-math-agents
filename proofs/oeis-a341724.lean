import OMAStatements.S_oeis_a341724
import Mathlib

/-! The binomial cofactor used in the previous proof gives a direct
divisibility argument. In every summand, multiplying by the odd index
produces a multiple of the full row number. -/

open OMA.S_oeis_a341724 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a341724.main := by
  constructor
  · intro p k hp hk h
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self hk.ne' h)) _) _
  intro m k hk
  unfold T
  refine dvd_mul_of_dvd_right ?_ _
  norm_cast
  have cofactor (n k : ℕ) : n ∣ n.choose k * (n-k) := by
    cases n with
    | zero => simp
    | succ n => rw [← choose_mul_succ_eq]; exact dvd_mul_left _ _
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hk).ne'
  have h := cofactor (2^m) k
  rw [ht] at h ⊢
  rw [M, mul_left_comm, Finset.mul_sum]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => ?_) _
  obtain ⟨lim, odd⟩ := Finset.mem_filter.mp j.property
  have cop : Coprime (2^m) j.val := (coprime_two_left.mpr odd).pow_left _
  rw [← mul_assoc]
  apply dvd_mul_of_dvd_left
  apply cop.dvd_of_dvd_mul_right
  rw [mul_assoc]
  apply h.trans
  apply Nat.mul_dvd_mul_left
  rw [← Nat.choose_symm (Nat.le_of_lt_succ (Finset.mem_range.mp lim))]
  simpa [Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp lim))] using
    cofactor (t+1) (t+1-j.val)
