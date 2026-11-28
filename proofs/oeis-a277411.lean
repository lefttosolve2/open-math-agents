import OMAStatements.S_oeis_a277411

namespace OMA.P277411

open OMA.S_oeis_a277411

private theorem base_succ (n : ℕ) : base (n + 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change base (n+1) + (if n+1 = 0 then 1 else 0) = 1
    simp [ih]

private theorem base_positive {n : ℕ} (hn : 0 < n) : base n = 1 := by
  cases n with
  | zero => omega
  | succ n => exact base_succ n

private theorem complete_row (r i : ℕ) (hr : 2 ≤ r) (hi : i ≤ r) :
    productTerm r i + (if i = 0 then 1 else 0) +
      (if i = 1 then r else 0) + (if i = r then 1 else 0) = r.choose i := by
  by_cases h0 : i = 0
  · subst i
    simp [productTerm, base, show 0 ≠ r by omega]
  by_cases h1 : i = 1
  · subst i
    simp [productTerm, base, show 1 ≠ r by omega]
  by_cases he : i = r
  · subst i
    simp [productTerm, h0, h1, base]
  have hb : base i = 1 := base_positive (by omega)
  have hd : base (r-i) = 1 := base_positive (by omega)
  simp [productTerm, h0, h1, he, hb, hd]

private theorem row_sum (r : ℕ) (hr : 2 ≤ r) :
    (∑ i ∈ Finset.range (r+1), productTerm r i) + r + 2 = 2 ^ r := by
  calc
    _ = (∑ i ∈ Finset.range (r+1), productTerm r i) +
          (∑ i ∈ Finset.range (r+1), if i = 0 then 1 else 0) +
          (∑ i ∈ Finset.range (r+1), if i = 1 then r else 0) +
          (∑ i ∈ Finset.range (r+1), if i = r then 1 else 0) := by
            simp [show 1 < r+1 by omega]
            omega
    _ = ∑ i ∈ Finset.range (r+1), (productTerm r i + (if i = 0 then 1 else 0) +
          (if i = 1 then r else 0) + (if i = r then 1 else 0)) := by
            simp only [Finset.sum_add_distrib]
    _ = ∑ i ∈ Finset.range (r+1), r.choose i := by
            apply Finset.sum_congr rfl
            intro i hi
            exact complete_row r i hr (by simpa using hi)
    _ = 2 ^ r := Nat.sum_range_choose r

private theorem step (n : ℕ) :
    a (n+1) + (n+2) + 2 = a n + 2 ^ (n+2) := by
  change linear (n+1) + (∑ i ∈ Finset.range (n+3), productTerm (n+2) i) +
    (n+2) + 2 = linear (n+1) + 2 ^ (n+2)
  rw [← row_sum (n+2) (by omega)]
  simp only [Nat.add_assoc]

private theorem controls :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 3 ∧ a 3 = 13 ∧ a 4 = 38 ∧ a 5 = 94 ∧ a 6 = 213 := by
  decide

private theorem closed_all (n : ℕ) :
    (a n : ℚ) = (8 * ((2 : ℚ)^n - 1) - n * ((n : ℚ) + 7)) / 2 := by
  induction n with
  | zero => norm_num [controls.1]
  | succ n ih =>
    have inc : (a (n+1) : ℚ) + ((n : ℚ)+2) + 2 = (a n : ℚ) + 2 ^ (n+2) := by
      exact_mod_cast step n
    push_cast
    rw [pow_succ, pow_succ] at inc
    rw [pow_succ]
    linear_combination inc + ih

private theorem recurrence (n : ℕ) (hn : 4 < n) :
    (a n : ℚ) = 5 * a (n-1) - 9 * a (n-2) + 7 * a (n-3) - 2 * a (n-4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+5 := ⟨n-5, by omega⟩
  simp only [show m+5-1 = m+4 by omega, show m+5-2 = m+3 by omega,
    show m+5-3 = m+2 by omega, show m+5-4 = m+1 by omega, closed_all,
    Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

open PowerSeries in
private theorem series_identity :
    gf * ((1-X)^3 * (1-2*X)) = X^2 * (3-2*X) := by
  have hd : gf * ((1-X)^3 * (1-2*X)) =
      gf - C 5 * (gf * X^1) + C 9 * (gf * X^2) -
      C 7 * (gf * X^3) + C 2 * (gf * X^4) := by
    simp only [map_ofNat]
    ring
  have hp : (X : PowerSeries ℚ)^2 * (3-2*X) = C 3 * X^2 - C 2 * X^3 := by
    simp only [map_ofNat]
    ring
  rw [hd, hp]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, gf, coeff_mk]
  by_cases hn : n ≤ 4
  · obtain ⟨h0, h1, h2, h3, h4, _, _⟩ := controls
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4]
  · have hrec := recurrence n (by omega)
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show n-2 ≠ 0 by omega, show n-3 ≠ 0 by omega,
      if_true, if_false]
    linarith

theorem solution : type_of% @OMA.S_oeis_a277411.main := by
  exact ⟨series_identity, recurrence, fun n _ => closed_all n⟩

end OMA.P277411

theorem OMA.solution : type_of% @OMA.S_oeis_a277411.main := OMA.P277411.solution
