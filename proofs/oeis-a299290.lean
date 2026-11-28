import OMAStatements.S_oeis_a299290
import Mathlib

namespace OMA.A299290Proof

open OMA.S_oeis_a299290

private theorem band (r m : ℕ) :
    interiorLayers r m = 4 * (r : ℚ) * m - (m : ℚ) * ((m : ℚ) + 1) := by
  induction m with
  | zero => simp [interiorLayers]
  | succ m ih =>
    unfold interiorLayers at *
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem shell_odd (k : ℕ) :
    shell (2 * k + 1) = (13 * (2 * (k : ℚ) + 1) ^ 2 + 3) / 2 := by
  rw [shell, band]
  rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 2) / 2 = k + 1 by omega]
  push_cast
  ring

private theorem shell_even (k : ℕ) :
    shell (2 * k + 2) = (13 * (2 * (k : ℚ) + 2) ^ 2 + 4) / 2 := by
  change shell ((2 * k + 1) + 1) = _
  rw [shell, band]
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega,
    show (2 * k + 1 + 2) / 2 = k + 1 by omega]
  push_cast
  ring

private def evenForm (y : ℚ) := (12 + 34 * y + 39 * y ^ 2 + 26 * y ^ 3) / 12
private def oddForm (y : ℚ) := (9 + 34 * y + 39 * y ^ 2 + 26 * y ^ 3) / 12

private theorem a_step (n : ℕ) : a (n + 1) = a n + shell (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

private theorem forms (k : ℕ) :
    a (2 * k) = evenForm (2 * (k : ℚ)) ∧
    a (2 * k + 1) = oddForm (2 * (k : ℚ) + 1) := by
  induction k with
  | zero => norm_num [a, shell, interiorLayers, evenForm, oddForm, Finset.sum_range_succ]
  | succ k ih =>
    have e : a (2 * k + 2) = evenForm (2 * (k : ℚ) + 2) := by
      rw [show a (2 * k + 2) = a (2 * k + 1) + shell (2 * k + 2) from a_step _, ih.2, shell_even]
      unfold evenForm oddForm
      ring
    have o : a (2 * (k + 1) + 1) = oddForm (2 * ((k : ℚ) + 1) + 1) := by
      rw [a_step, shell_odd, show 2 * (k + 1) = 2 * k + 2 by omega, e]
      unfold oddForm evenForm
      push_cast
      ring
    constructor
    · rw [show 2 * (k + 1) = 2 * k + 2 by omega, e]
      push_cast
      ring_nf
    · push_cast
      exact o

private theorem closed (n : ℕ) :
    a n = (12 - 3 * ((n % 2 : ℕ) : ℚ) + 34 * (n : ℚ) +
       39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12 := by
  by_cases h : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [(forms k).1, h]
    push_cast
    simp [evenForm]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [(forms k).2, show (2 * k + 1) % 2 = 1 by omega]
    push_cast
    norm_num [oddForm]

private theorem initialValues :
    a 0 = 1 ∧ a 1 = 9 ∧ a 2 = 37 ∧ a 3 = 97 ∧ a 4 = 203 ∧ a 5 = 367 := by
  norm_num [a, shell, interiorLayers, Finset.sum_range_succ]

private theorem recurrence (n : ℕ) (hn : 4 < n) :
    a n = 3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp_rw [closed]
  rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega, show k + 5 - 5 = k by omega]
  have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hm with hm | hm
  all_goals
    rw [show (k + 5) % 2 = 1 - k % 2 by omega, show (k + 4) % 2 = k % 2 by omega,
      show (k + 3) % 2 = 1 - k % 2 by omega, show (k + 2) % 2 = k % 2 by omega,
      show (k + 1) % 2 = 1 - k % 2 by omega, hm]
    norm_num
    ring

private theorem generating :
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X)) = 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4) := by
  open PowerSeries in
  let A : PowerSeries ℚ := mk a
  let X : PowerSeries ℚ := PowerSeries.X
  have lhs : A * ((1 - X) ^ 4 * (1 + X)) =
      A - (A + A + A) * X ^ 1 + (A + A) * X ^ 2 + (A + A) * X ^ 3 -
        (A + A + A) * X ^ 4 + A * X ^ 5 := by ring
  have rhs : 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 =
      PowerSeries.C (1 : ℚ) + PowerSeries.C 6 * X ^ 1 + PowerSeries.C 12 * X ^ 2 +
      PowerSeries.C 6 * X ^ 3 + X ^ 4 := by norm_num [map_ofNat]
  change A * ((1 - X) ^ 4 * (1 + X)) = _
  rw [lhs, rhs]
  ext n
  simp only [map_add, map_sub, X, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C, A, PowerSeries.coeff_mk]
  by_cases big : 4 < n
  · simp (disch := omega) only [if_neg, if_pos]
    linarith [recurrence n big]
  · interval_cases n <;> norm_num [closed]

end OMA.A299290Proof

open OMA.S_oeis_a299290 OMA.A299290Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a299290.main := by
  refine ⟨generating, ?_, ?_, recurrence⟩
  · intro n h
    rw [closed, show n % 2 = 0 from Nat.even_iff.mp h]
    norm_num
  · intro n h
    rw [closed, show n % 2 = 1 from Nat.odd_iff.mp h]
    norm_num
