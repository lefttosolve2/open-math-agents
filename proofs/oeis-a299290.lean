import OMAStatements.S_oeis_a299290
import Mathlib

namespace OMA.S_oeis_a299290

lemma interior_eq (r m : ℕ) : interiorLayers r m = 4 * (r : ℚ) * m - m * (m + 1) := by
  induction m with
  | zero => simp [interiorLayers]
  | succ m ih =>
    unfold interiorLayers at *
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma shell_even (k : ℕ) : shell (2 * k + 1) = 6 * ((2 * k : ℕ) : ℚ) ^ 2 + 10 * ((2 * k : ℕ) : ℚ) + 4 + 2 * ((k : ℚ) + 1) * ((k : ℚ) + 2) := by
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 2) / 2 = k + 1 := by omega
  show 4 * (((2 * k : ℕ) : ℚ) + 1) + 2 * interiorLayers (2 * k + 1) (2 * k) + 2 * ((((2 * k + 1) / 2 : ℕ) : ℚ) + 1) * ((((2 * k + 2) / 2 : ℕ) : ℚ) + 1) = _
  rw [interior_eq, h1, h2]
  push_cast
  ring

lemma shell_odd (k : ℕ) : shell (2 * k + 2) = 6 * ((2 * k + 1 : ℕ) : ℚ) ^ 2 + 10 * ((2 * k + 1 : ℕ) : ℚ) + 4 + 2 * ((k : ℚ) + 2) ^ 2 := by
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h2 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
  show 4 * (((2 * k + 1 : ℕ) : ℚ) + 1) + 2 * interiorLayers (2 * k + 1 + 1) (2 * k + 1) + 2 * ((((2 * k + 1 + 1) / 2 : ℕ) : ℚ) + 1) * ((((2 * k + 1 + 2) / 2 : ℕ) : ℚ) + 1) = _
  rw [interior_eq, h1, h2]
  push_cast
  ring

lemma a_succ (n : ℕ) : a (n + 1) = a n + shell (n + 1) := by
  simp [a, Finset.sum_range_succ]

lemma a_both (k : ℕ) :
    a (2 * k) = (12 + 34 * ((2 * k : ℕ) : ℚ) + 39 * ((2 * k : ℕ) : ℚ) ^ 2 + 26 * ((2 * k : ℕ) : ℚ) ^ 3) / 12 ∧
    a (2 * k + 1) = (9 + 34 * ((2 * k + 1 : ℕ) : ℚ) + 39 * ((2 * k + 1 : ℕ) : ℚ) ^ 2 + 26 * ((2 * k + 1 : ℕ) : ℚ) ^ 3) / 12 := by
  induction k with
  | zero =>
    refine ⟨by simp [a, shell], ?_⟩
    rw [a_succ]
    simp [a, shell, interiorLayers]
    norm_num
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have e1 : a (2 * (k + 1)) = a (2 * k + 1) + shell (2 * k + 2) := a_succ (2 * k + 1)
    have e2 : a (2 * (k + 1) + 1) = a (2 * (k + 1)) + shell (2 * (k + 1) + 1) := a_succ _
    have s1 := shell_odd k
    have s2 := shell_even (k + 1)
    have : 2 * (k + 1) + 1 = 2 * (k + 1) + 1 := rfl
    constructor
    · rw [e1, h1, s1]; push_cast; ring
    · rw [e2, e1, h1, s1, s2]; push_cast; ring

lemma gf5 (b : ℕ → ℚ) (n : ℕ) : PowerSeries.coeff n (PowerSeries.mk b * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X))) =
    b n - 3 * (if 1 ≤ n then b (n - 1) else 0) + 2 * (if 2 ≤ n then b (n - 2) else 0)
      + 2 * (if 3 ≤ n then b (n - 3) else 0) - 3 * (if 4 ≤ n then b (n - 4) else 0)
      + (if 5 ≤ n then b (n - 5) else 0) := by
  open PowerSeries in
  have : ((1 - X) ^ 4 * (1 + X) : PowerSeries ℚ) = 1 - C 3 * X ^ 1 + C 2 * X ^ 2 + C 2 * X ^ 3 - C 3 * X ^ 4 + X ^ 5 := by
    simp only [map_ofNat]; ring
  rw [this]
  open PowerSeries in
  simp only [mul_sub, mul_add, map_sub, map_add, mul_one]
  open PowerSeries in
  rw [show mk b * (C 3 * X ^ 1) = C 3 * (mk b * X ^ 1) by ring, show mk b * (C 2 * X ^ 2) = C 2 * (mk b * X ^ 2) by ring,
    show mk b * (C 2 * X ^ 3) = C 2 * (mk b * X ^ 3) by ring, show mk b * (C 3 * X ^ 4) = C 3 * (mk b * X ^ 4) by ring]
  open PowerSeries in
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]

lemma a_val (n : ℕ) : a n = ((if n % 2 = 0 then 12 else 9) + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h : 2 * k % 2 = 0 := by omega
    rw [(a_both k).1]; simp [h]
  · have h : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [(a_both k).2]; simp [h]

lemma a_rec (m : ℕ) : a (m + 5) = 3 * a (m + 4) - 2 * a (m + 3) - 2 * a (m + 2) + 3 * a (m + 1) - a m := by
  rw [a_val (m + 5), a_val (m + 4), a_val (m + 3), a_val (m + 2), a_val (m + 1), a_val m]
  split_ifs <;> first | (exfalso; omega) | (push_cast; ring)

end OMA.S_oeis_a299290

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a299290.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    ext n
    show coeff n (mk OMA.S_oeis_a299290.a * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X))) = coeff n (1 + 6 * PowerSeries.X + 12 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4)
    have hr : (1 + 6 * PowerSeries.X + 12 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 : PowerSeries ℚ) =
        1 + C 6 * PowerSeries.X ^ 1 + C 12 * PowerSeries.X ^ 2 + C 6 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
      simp only [map_ofNat]; ring
    rw [OMA.S_oeis_a299290.gf5, hr]
    simp only [map_add, coeff_C_mul, coeff_X_pow, coeff_one]
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> simp [OMA.S_oeis_a299290.a_val] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have := OMA.S_oeis_a299290.a_rec m
      simp only [show 1 ≤ m + 5 by omega, show 2 ≤ m + 5 by omega, show 3 ≤ m + 5 by omega, show 4 ≤ m + 5 by omega,
        show 5 ≤ m + 5 by omega, if_true, show m + 5 - 1 = m + 4 from rfl, show m + 5 - 2 = m + 3 from rfl,
        show m + 5 - 3 = m + 2 from rfl, show m + 5 - 4 = m + 1 from rfl, show m + 5 - 5 = m from rfl]
      simp only [show m + 5 ≠ 0 by omega, show m + 5 ≠ 1 by omega, show m + 5 ≠ 2 by omega, show m + 5 ≠ 3 by omega,
        show m + 5 ≠ 4 by omega, if_false]
      linarith
  · intro n hn
    obtain ⟨k, rfl⟩ := hn
    rw [OMA.S_oeis_a299290.a_val]
    have h : (k + k) % 2 = 0 := by omega
    simp [h]
  · intro n hn
    obtain ⟨k, rfl⟩ := hn
    rw [OMA.S_oeis_a299290.a_val]
    have h : (2 * k + 1) % 2 ≠ 0 := by omega
    simp [h]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have := OMA.S_oeis_a299290.a_rec m
    simp only [show m + 5 - 1 = m + 4 from rfl, show m + 5 - 2 = m + 3 from rfl,
        show m + 5 - 3 = m + 2 from rfl, show m + 5 - 4 = m + 1 from rfl, show m + 5 - 5 = m from rfl]
    exact this
