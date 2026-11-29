import OMAStatements.S_oeis_a304490
import Mathlib.Tactic

-- Problem: A304490: a(1) = a(2) = a(3) = 1, a(4) = 5, a(5) = 6, a(6) = 4; a(n) = a(n-a(n-2)) + a(n-a(n-4)) for n > 6.
-- Upstream: formal-conjectures statements/oeis-a304490.lean:0 (declaration OMA.S_oeis_a304490.main)
-- Proof idea: for k >= 0 the sequence is explicit on blocks of six,
--   a(6k+8) = a(6k+9) = 6k+6, a(6k+10) = 6k+9, a(6k+11) = 6k+10, a(6k+12) = 5, a(6k+13) = 6,
-- by induction on k from the nested recurrence. The linear recurrence and the generating
-- function then follow by a finite case check.

set_option maxHeartbeats 4000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a304490.main := by
  intro a h0 h1 h2 h3 h4 h5 h6 hrec
  have h7 : a 7 = 5 := by
    have := hrec 7 (by norm_num)
    simp [h5, h3, h1, h6] at this; exact this
  -- block structure
  have Q : ∀ k : ℕ, a (6 * k + 8) = 6 * k + 6 ∧ a (6 * k + 9) = 6 * k + 6 ∧
      a (6 * k + 10) = 6 * k + 9 ∧ a (6 * k + 11) = 6 * k + 10 ∧
      a (6 * k + 12) = 5 ∧ a (6 * k + 13) = 6 := by
    intro k
    induction k with
    | zero =>
      have e8 : a 8 = 6 := by
        have := hrec 8 (by norm_num); simp [h6, h4, h3] at this; exact this
      have e9 : a 9 = 6 := by
        have := hrec 9 (by norm_num); simp [h7, h5, h4, h3] at this; exact this
      have e10 : a 10 = 9 := by
        have := hrec 10 (by norm_num); simp [e8, h6, h4] at this; exact this
      have e11 : a 11 = 10 := by
        have := hrec 11 (by norm_num); simp [e9, h7, h5, h6] at this; exact this
      have e12 : a 12 = 5 := by
        have := hrec 12 (by norm_num); simp [e10, e8, h3, h6] at this; exact this
      have e13 : a 13 = 6 := by
        have := hrec 13 (by norm_num); simp [e11, e9, h3, h7] at this; exact this
      exact ⟨e8, e9, e10, e11, e12, e13⟩
    | succ k ih =>
      obtain ⟨i8, i9, i10, i11, i12, i13⟩ := ih
      have e8 : a (6 * (k + 1) + 8) = 6 * (k + 1) + 6 := by
        have := hrec (6 * (k + 1) + 8) (by omega)
        rw [show 6 * (k + 1) + 8 - 2 = 6 * k + 12 by omega,
          show 6 * (k + 1) + 8 - 4 = 6 * k + 10 by omega, i12, i10,
          show 6 * (k + 1) + 8 - 5 = 6 * k + 9 by omega,
          show 6 * (k + 1) + 8 - (6 * k + 9) = 5 by omega, i9, h5] at this
        omega
      have e9 : a (6 * (k + 1) + 9) = 6 * (k + 1) + 6 := by
        have := hrec (6 * (k + 1) + 9) (by omega)
        rw [show 6 * (k + 1) + 9 - 2 = 6 * k + 13 by omega,
          show 6 * (k + 1) + 9 - 4 = 6 * k + 11 by omega, i13, i11,
          show 6 * (k + 1) + 9 - 6 = 6 * k + 9 by omega,
          show 6 * (k + 1) + 9 - (6 * k + 10) = 5 by omega, i9, h5] at this
        omega
      have e10 : a (6 * (k + 1) + 10) = 6 * (k + 1) + 9 := by
        have := hrec (6 * (k + 1) + 10) (by omega)
        rw [show 6 * (k + 1) + 10 - 2 = 6 * (k + 1) + 8 by omega,
          show 6 * (k + 1) + 10 - 4 = 6 * k + 12 by omega, e8, i12,
          show 6 * (k + 1) + 10 - (6 * (k + 1) + 6) = 4 by omega,
          show 6 * (k + 1) + 10 - 5 = 6 * k + 11 by omega, i11, h4] at this
        omega
      have e11 : a (6 * (k + 1) + 11) = 6 * (k + 1) + 10 := by
        have := hrec (6 * (k + 1) + 11) (by omega)
        rw [show 6 * (k + 1) + 11 - 2 = 6 * (k + 1) + 9 by omega,
          show 6 * (k + 1) + 11 - 4 = 6 * k + 13 by omega, e9, i13,
          show 6 * (k + 1) + 11 - (6 * (k + 1) + 6) = 5 by omega,
          show 6 * (k + 1) + 11 - 6 = 6 * k + 11 by omega, i11, h5] at this
        omega
      have e12 : a (6 * (k + 1) + 12) = 5 := by
        have := hrec (6 * (k + 1) + 12) (by omega)
        rw [show 6 * (k + 1) + 12 - 2 = 6 * (k + 1) + 10 by omega,
          show 6 * (k + 1) + 12 - 4 = 6 * (k + 1) + 8 by omega, e10, e8,
          show 6 * (k + 1) + 12 - (6 * (k + 1) + 9) = 3 by omega,
          show 6 * (k + 1) + 12 - (6 * (k + 1) + 6) = 6 by omega, h3, h6] at this
        omega
      have e13 : a (6 * (k + 1) + 13) = 6 := by
        have := hrec (6 * (k + 1) + 13) (by omega)
        rw [show 6 * (k + 1) + 13 - 2 = 6 * (k + 1) + 11 by omega,
          show 6 * (k + 1) + 13 - 4 = 6 * (k + 1) + 9 by omega, e11, e9,
          show 6 * (k + 1) + 13 - (6 * (k + 1) + 10) = 3 by omega,
          show 6 * (k + 1) + 13 - (6 * (k + 1) + 6) = 7 by omega, h3, h7] at this
        omega
      exact ⟨e8, e9, e10, e11, e12, e13⟩
  have key : ∀ m : ℕ, 8 ≤ m →
      (m % 6 = 0 ∧ a m = 5) ∨ (m % 6 = 1 ∧ a m = 6) ∨ (m % 6 = 2 ∧ a m = m - 2) ∨
      (m % 6 = 3 ∧ a m = m - 3) ∨ (m % 6 = 4 ∧ a m = m - 1) ∨ (m % 6 = 5 ∧ a m = m - 1) := by
    intro m hm
    obtain ⟨i8, i9, i10, i11, i12, i13⟩ := Q ((m - 8) / 6)
    have hr : (m - 8) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hd := Nat.div_add_mod (m - 8) 6
    generalize (m - 8) / 6 = k at *
    generalize hrr : (m - 8) % 6 = r at *
    interval_cases r
    · rw [show m = 6 * k + 8 by omega]; omega
    · rw [show m = 6 * k + 9 by omega]; omega
    · rw [show m = 6 * k + 10 by omega]; omega
    · rw [show m = 6 * k + 11 by omega]; omega
    · rw [show m = 6 * k + 12 by omega]; omega
    · rw [show m = 6 * k + 13 by omega]; omega
  have lin : ∀ n : ℕ, 17 < n → (a n : ℤ) = 2 * (a (n - 1) : ℤ) - 3 * a (n - 2) + 4 * a (n - 3) - 5 * a (n - 4) + 6 * a (n - 5) - 5 * a (n - 6) + 4 * a (n - 7) - 3 * a (n - 8) + 2 * a (n - 9) - a (n - 10) := by
    intro n hn
    rcases key n (by omega) with h|h|h|h|h|h <;>
    (rcases key (n - 1) (by omega) with h1|h1|h1|h1|h1|h1 <;> try (exfalso; omega)) <;>
    (rcases key (n - 2) (by omega) with h2|h2|h2|h2|h2|h2 <;> try (exfalso; omega)) <;>
    (rcases key (n - 3) (by omega) with h3|h3|h3|h3|h3|h3 <;> try (exfalso; omega)) <;>
    (rcases key (n - 4) (by omega) with h4|h4|h4|h4|h4|h4 <;> try (exfalso; omega)) <;>
    (rcases key (n - 5) (by omega) with h5|h5|h5|h5|h5|h5 <;> try (exfalso; omega)) <;>
    (rcases key (n - 6) (by omega) with h6|h6|h6|h6|h6|h6 <;> try (exfalso; omega)) <;>
    (rcases key (n - 7) (by omega) with h7|h7|h7|h7|h7|h7 <;> try (exfalso; omega)) <;>
    (rcases key (n - 8) (by omega) with h8|h8|h8|h8|h8|h8 <;> try (exfalso; omega)) <;>
    (rcases key (n - 9) (by omega) with h9|h9|h9|h9|h9|h9 <;> try (exfalso; omega)) <;>
    (rcases key (n - 10) (by omega) with h10|h10|h10|h10|h10|h10 <;> try (exfalso; omega)) <;>
    omega
  refine ⟨lin, ?_⟩
  obtain ⟨i8, i9, i10, i11, i12, i13⟩ := Q 0
  obtain ⟨i14, i15, i16, i17, -, -⟩ := Q 1
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at i8 i9 i10 i11 i12 i13 i14 i15 i16 i17
  norm_num at i14 i15 i16 i17
  set F : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ)) with hF
  have hL : (1 - X) ^ 2 * (1 - X + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2 * F =
      (1 : ℤ) • (X ^ 0 * F) + (-2 : ℤ) • (X ^ 1 * F) + (3 : ℤ) • (X ^ 2 * F) + (-4 : ℤ) • (X ^ 3 * F) + (5 : ℤ) • (X ^ 4 * F) + (-6 : ℤ) • (X ^ 5 * F) + (5 : ℤ) • (X ^ 6 * F) + (-4 : ℤ) • (X ^ 7 * F) + (3 : ℤ) • (X ^ 8 * F) + (-2 : ℤ) • (X ^ 9 * F) + (1 : ℤ) • (X ^ 10 * F) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have hR : (X * (1 - X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 - X ^ 6 + 4 * X ^ 7 - 3 * X ^ 8 + X ^ 9 -
        X ^ 10 - 2 * X ^ 11 + 2 * X ^ 12 - X ^ 13 + X ^ 14 + X ^ 15 - X ^ 16) : PowerSeries ℤ) =
      (1 : ℤ) • (X ^ 1 : PowerSeries ℤ) + (-1 : ℤ) • (X ^ 2 : PowerSeries ℤ) + (2 : ℤ) • (X ^ 3 : PowerSeries ℤ) + (2 : ℤ) • (X ^ 4 : PowerSeries ℤ) + (2 : ℤ) • (X ^ 6 : PowerSeries ℤ) + (-1 : ℤ) • (X ^ 7 : PowerSeries ℤ) + (4 : ℤ) • (X ^ 8 : PowerSeries ℤ) + (-3 : ℤ) • (X ^ 9 : PowerSeries ℤ) + (1 : ℤ) • (X ^ 10 : PowerSeries ℤ) + (-1 : ℤ) • (X ^ 11 : PowerSeries ℤ) + (-2 : ℤ) • (X ^ 12 : PowerSeries ℤ) + (2 : ℤ) • (X ^ 13 : PowerSeries ℤ) + (-1 : ℤ) • (X ^ 14 : PowerSeries ℤ) + (1 : ℤ) • (X ^ 15 : PowerSeries ℤ) + (1 : ℤ) • (X ^ 16 : PowerSeries ℤ) + (-1 : ℤ) • (X ^ 17 : PowerSeries ℤ) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_zsmul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, hF,
    PowerSeries.coeff_mk, smul_eq_mul]
  by_cases hn : 17 < n
  · have := lin n hn
    simp only [show 0 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 13 by omega, show n ≠ 14 by omega, show n ≠ 15 by omega, show n ≠ 16 by omega, show n ≠ 17 by omega, if_true, if_false, Nat.sub_zero]
    omega
  · have hn' : n ≤ 17 := by omega
    interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17]
