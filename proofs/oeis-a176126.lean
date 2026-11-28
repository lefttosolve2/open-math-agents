import OMAStatements.S_oeis_a176126

-- Problem: A176126: Numerator of -A127276(n)/A001788(n).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For n ≥ 1 the fraction is 1 - 4/(n(n+1)). Writing n = 4m + r, it reduces to
(4m^2+m-1)/(4m^2+m), (8m^2+6m-1)/(8m^2+6m+1), (8m^2+10m+1)/(8m^2+10m+3), (4m^2+7m+2)/(4m^2+7m+3)
for r = 0, 1, 2, 3; each numerator and denominator are coprime (explicit Bezout identities), so
`Rat.num` is the displayed numerator. This also gives a(0) = -1 for m = 0, r = 0. The recurrence is
then a polynomial identity on each residue class of n mod 4. -/

namespace A176126Aux

open OMA.S_oeis_a176126

theorem A001788_ne (n : ℕ) (hn : n ≠ 0) : A001788 n ≠ 0 := by
  unfold A001788
  have h1 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h3 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) (by norm_num)

theorem a_eq (n : ℕ) (hn : n ≠ 0) (N D : ℤ) (hD : 0 < D) (u v : ℤ) (huv : u * N + v * D = 1)
    (h : (2 ^ n - A001788 n) * (D : ℚ) = -(N : ℚ) * A001788 n) : a n = N := by
  rw [a, if_neg hn]
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hq : -A127276 n / A001788 n = (N : ℚ) / D := by
    rw [div_eq_div_iff (A001788_ne n hn) hD', A127276]
    linear_combination (-1 : ℚ) * h
  rw [hq]
  exact Rat.num_div_eq_of_coprime hD (Int.isCoprime_iff_gcd_eq_one.mp ⟨u, v, huv⟩)

theorem h0 (m : ℕ) : a (4 * m) = 4 * (m : ℤ) ^ 2 + m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num [a]
  · have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    apply a_eq (4 * m) (by omega) _ (4 * (m : ℤ) ^ 2 + m) (by positivity) (-1) 1 (by ring)
    unfold A001788
    push_cast
    ring

theorem h1 (m : ℕ) : a (4 * m + 1) = 8 * (m : ℤ) ^ 2 + 6 * m - 1 := by
  apply a_eq (4 * m + 1) (by omega) _ (8 * (m : ℤ) ^ 2 + 6 * m + 1) (by positivity)
    (4 * (m : ℤ) ^ 2 + 3 * m) (-(4 * (m : ℤ) ^ 2 + 3 * m - 1)) (by ring)
  unfold A001788
  push_cast
  ring

theorem h2 (m : ℕ) : a (4 * m + 2) = 8 * (m : ℤ) ^ 2 + 10 * m + 1 := by
  apply a_eq (4 * m + 2) (by omega) _ (8 * (m : ℤ) ^ 2 + 10 * m + 3) (by positivity)
    (4 * (m : ℤ) ^ 2 + 5 * m + 1) (-(4 * (m : ℤ) ^ 2 + 5 * m)) (by ring)
  unfold A001788
  push_cast
  ring

theorem h3 (m : ℕ) : a (4 * m + 3) = 4 * (m : ℤ) ^ 2 + 7 * m + 2 := by
  apply a_eq (4 * m + 3) (by omega) _ (4 * (m : ℤ) ^ 2 + 7 * m + 3) (by positivity) (-1) 1 (by ring)
  unfold A001788
  push_cast
  ring

end A176126Aux

open OMA.S_oeis_a176126 A176126Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a176126.main := by
  intro n hn
  obtain ⟨m, rfl | rfl | rfl | rfl⟩ : ∃ m, n = 4 * m + 9 ∨ n = 4 * m + 10 ∨ n = 4 * m + 11 ∨
      n = 4 * m + 12 := ⟨(n - 9) / 4, by omega⟩
  · rw [show 4 * m + 9 - 1 = 4 * (m + 2) by omega]
    rw [show 4 * m + 9 - 2 = 4 * (m + 1) + 3 by omega]
    rw [show 4 * m + 9 - 3 = 4 * (m + 1) + 2 by omega]
    rw [show 4 * m + 9 - 4 = 4 * (m + 1) + 1 by omega]
    rw [show 4 * m + 9 - 5 = 4 * (m + 1) by omega]
    rw [show 4 * m + 9 - 6 = 4 * (m + 0) + 3 by omega]
    rw [show 4 * m + 9 - 7 = 4 * (m + 0) + 2 by omega]
    rw [show 4 * m + 9 - 8 = 4 * (m + 0) + 1 by omega]
    rw [show 4 * m + 9 - 9 = 4 * (m + 0) by omega]
    rw [show 4 * m + 9 = 4 * (m + 2) + 1 by omega]
    rw [h0 (m + 2), h3 (m + 1), h2 (m + 1), h1 (m + 1), h0 (m + 1), h3 (m + 0), h2 (m + 0), h1 (m + 0), h0 (m + 0), h1 (m + 2)]
    push_cast
    ring
  · rw [show 4 * m + 10 - 1 = 4 * (m + 2) + 1 by omega]
    rw [show 4 * m + 10 - 2 = 4 * (m + 2) by omega]
    rw [show 4 * m + 10 - 3 = 4 * (m + 1) + 3 by omega]
    rw [show 4 * m + 10 - 4 = 4 * (m + 1) + 2 by omega]
    rw [show 4 * m + 10 - 5 = 4 * (m + 1) + 1 by omega]
    rw [show 4 * m + 10 - 6 = 4 * (m + 1) by omega]
    rw [show 4 * m + 10 - 7 = 4 * (m + 0) + 3 by omega]
    rw [show 4 * m + 10 - 8 = 4 * (m + 0) + 2 by omega]
    rw [show 4 * m + 10 - 9 = 4 * (m + 0) + 1 by omega]
    rw [show 4 * m + 10 = 4 * (m + 2) + 2 by omega]
    rw [h1 (m + 2), h0 (m + 2), h3 (m + 1), h2 (m + 1), h1 (m + 1), h0 (m + 1), h3 (m + 0), h2 (m + 0), h1 (m + 0), h2 (m + 2)]
    push_cast
    ring
  · rw [show 4 * m + 11 - 1 = 4 * (m + 2) + 2 by omega]
    rw [show 4 * m + 11 - 2 = 4 * (m + 2) + 1 by omega]
    rw [show 4 * m + 11 - 3 = 4 * (m + 2) by omega]
    rw [show 4 * m + 11 - 4 = 4 * (m + 1) + 3 by omega]
    rw [show 4 * m + 11 - 5 = 4 * (m + 1) + 2 by omega]
    rw [show 4 * m + 11 - 6 = 4 * (m + 1) + 1 by omega]
    rw [show 4 * m + 11 - 7 = 4 * (m + 1) by omega]
    rw [show 4 * m + 11 - 8 = 4 * (m + 0) + 3 by omega]
    rw [show 4 * m + 11 - 9 = 4 * (m + 0) + 2 by omega]
    rw [show 4 * m + 11 = 4 * (m + 2) + 3 by omega]
    rw [h2 (m + 2), h1 (m + 2), h0 (m + 2), h3 (m + 1), h2 (m + 1), h1 (m + 1), h0 (m + 1), h3 (m + 0), h2 (m + 0), h3 (m + 2)]
    push_cast
    ring
  · rw [show 4 * m + 12 - 1 = 4 * (m + 2) + 3 by omega]
    rw [show 4 * m + 12 - 2 = 4 * (m + 2) + 2 by omega]
    rw [show 4 * m + 12 - 3 = 4 * (m + 2) + 1 by omega]
    rw [show 4 * m + 12 - 4 = 4 * (m + 2) by omega]
    rw [show 4 * m + 12 - 5 = 4 * (m + 1) + 3 by omega]
    rw [show 4 * m + 12 - 6 = 4 * (m + 1) + 2 by omega]
    rw [show 4 * m + 12 - 7 = 4 * (m + 1) + 1 by omega]
    rw [show 4 * m + 12 - 8 = 4 * (m + 1) by omega]
    rw [show 4 * m + 12 - 9 = 4 * (m + 0) + 3 by omega]
    rw [show 4 * m + 12 = 4 * (m + 3) by omega]
    rw [h3 (m + 2), h2 (m + 2), h1 (m + 2), h0 (m + 2), h3 (m + 1), h2 (m + 1), h1 (m + 1), h0 (m + 1), h3 (m + 0), h0 (m + 3)]
    push_cast
    ring
