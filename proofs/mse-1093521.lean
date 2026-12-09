import OMAStatements.S_mse_1093521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1093521.main := by
  intro p hp hN
  have hp2 := hp.two_le
  have hLne : Nat.digits 10 p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero
  have hlen : 1 ≤ (Nat.digits 10 p).length := by
    rw [Nat.length_digits 10 p (by norm_num) hp.ne_zero]
    omega
  have hval : Nat.ofDigits 10 ((Nat.digits 10 p).reverse ++ Nat.digits 10 p) = Nat.ofDigits 10 (Nat.digits 10 p).reverse + 10 ^ (Nat.digits 10 p).length * p := by
    rw [Nat.ofDigits_append, List.length_reverse, Nat.ofDigits_digits]
  have h10 : 10 ≤ 10 ^ (Nat.digits 10 p).length := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (Nat.digits 10 p).length := Nat.pow_le_pow_right (by norm_num) hlen
  have hbig : 20 ≤ Nat.ofDigits 10 ((Nat.digits 10 p).reverse ++ Nat.digits 10 p) := by
    rw [hval]
    have := Nat.mul_le_mul h10 hp2
    omega
  have hdig : Nat.digits 10 (Nat.ofDigits 10 ((Nat.digits 10 p).reverse ++ Nat.digits 10 p)) = (Nat.digits 10 p).reverse ++ Nat.digits 10 p := by
    apply Nat.digits_ofDigits _ (by norm_num)
    · intro l hl
      rw [List.mem_append, List.mem_reverse] at hl
      rcases hl with hl | hl <;> exact Nat.digits_lt_base (by norm_num) hl
    · intro h
      rw [List.getLast_append_of_right_ne_nil _ _ hLne]
      exact Nat.getLast_digit_ne_zero 10 hp.ne_zero
  have h11 : 11 ∣ Nat.ofDigits 10 ((Nat.digits 10 p).reverse ++ Nat.digits 10 p) := by
    apply Nat.eleven_dvd_of_palindrome
    · rw [hdig]
      exact List.Palindrome.of_reverse_eq (by simp)
    · rw [hdig, List.length_append, List.length_reverse]
      exact ⟨_, rfl⟩
  rcases hN.eq_one_or_self_of_dvd 11 h11 with h | h
  · omega
  · omega
