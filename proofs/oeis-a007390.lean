import OMAStatements.S_oeis_a007390
import Mathlib

namespace OMA.ProofA007390

open OMA.S_oeis_a007390 PowerSeries

lemma lucas_step (n : ℕ) : lucas (n+2) = lucas (n+1) + lucas n := by
  unfold lucas
  rw [Nat.fib_add_two (n := n+1), Nat.fib_add_two (n := n)]
  push_cast
  ring

lemma parity_step (n : ℕ) (hn : 2 ≤ n) : b (n+4) = 2*b (n+2)-b n := by
  unfold b
  simp only [if_neg (show n+4 ≠ 0 by omega), if_neg (show n+4 ≠ 1 by omega),
    if_neg (show n+2 ≠ 0 by omega), if_neg (show n+2 ≠ 1 by omega),
    if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
    show (n+4)%2 = n%2 by omega, show (n+2)%2 = n%2 by omega]
  by_cases he : n%2 = 0 <;> simp [he, Nat.cast_add] <;> ring

lemma residual (n : ℕ) (hn : 2 ≤ n) :
    a (n+6) - a (n+5) - 3*a (n+4) + 2*a (n+3) + 3*a (n+2) - a (n+1) - a n = 0 := by
  unfold a
  linear_combination lucas_step (n+4) - 2*lucas_step (n+2) + lucas_step n -
    parity_step (n+2) (by omega) + parity_step (n+1) (by omega) + parity_step n hn

lemma recurrence (n : ℕ) (hn : 7 < n) :
    a n = a (n-1)+3*a (n-2)-2*a (n-3)-3*a (n-4)+a (n-5)+a (n-6) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+6 := ⟨n-6, by omega⟩
  change a (m+6) = a (m+5)+3*a (m+4)-2*a (m+3)-3*a (m+2)+a (m+1)+a m
  linear_combination residual m (by omega)

lemma generating :
    (1-X)^2*(1+X)^2*(1-X-X^2) * mk a =
      (X^4*(4+X-2*X^2-X^3) : PowerSeries ℤ) := by
  let f := mk a
  change (1-X)^2*(1+X)^2*(1-X-X^2) * f = _
  have hleft : (1-X)^2*(1+X)^2*(1-X-X^2) * f =
    f - f*X - (C (3:ℤ)*f)*X^2 + (C (2:ℤ)*f)*X^3 + (C (3:ℤ)*f)*X^4 - f*X^5 - f*X^6 := by
    simp only [map_ofNat]
    ring
  have hright : (X^4*(4+X-2*X^2-X^3) : PowerSeries ℤ) =
      X^4*C (4:ℤ) + X^5 - X^6*C (2:ℤ) - X^7 := by
    simp only [map_ofNat]
    ring
  rw [hleft, hright]
  apply PowerSeries.ext
  intro n
  have shift : coeff n (f*X) = if 1 ≤ n then coeff (n-1) f else 0 := by
    simpa only [pow_one] using PowerSeries.coeff_mul_X_pow' f 1 n
  dsimp [f] at shift ⊢
  simp only [map_sub, map_add, shift, coeff_mul_X_pow', coeff_C_mul, coeff_mul_C, coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals
    first
    | have h := residual (n+2) (by omega)
      simp only [if_pos (show 1 ≤ n+8 by omega), if_pos (show 2 ≤ n+8 by omega),
        if_pos (show 3 ≤ n+8 by omega), if_pos (show 4 ≤ n+8 by omega),
        if_pos (show 5 ≤ n+8 by omega), if_pos (show 6 ≤ n+8 by omega),
        if_neg (show n+8 ≠ 4 by omega), if_neg (show n+8 ≠ 5 by omega),
        if_neg (show n+8 ≠ 6 by omega), if_neg (show n+8 ≠ 7 by omega),
        zero_mul, zero_add, sub_zero]
      exact h
    | norm_num [a, b, lucas, Nat.fib_zero, Nat.fib_one, Nat.fib_add_two] <;> decide

end OMA.ProofA007390

open OMA.ProofA007390 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007390.main := ⟨generating, recurrence⟩
