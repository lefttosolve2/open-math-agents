import OMAStatements.S_oeis_a127069
import Mathlib

/-!
# Proof of OEIS A127069

Proves Colin Barker's three conjectured formulas for OEIS A127069:
1. Generating function over Z:
   (Sum_{n>=2} a(n) x^n) * ((1 - x)(1 - 2x)(1 - 4x)) = 3 x^2 (5 - 20x + 16x^2).
2. Linear recurrence for n > 4:
   a(n) = 7 a(n-1) - 14 a(n-2) + 8 a(n-3).
3. Closed form for n > 1:
   a(n) = (2 + 3 * 2^n + 4^n) / 2.
-/

namespace OMA.A127069Proof

open OMA.S_oeis_a127069

private lemma two_mul_a {n : ℕ} (hn : 1 ≤ n) : 2 * a n = 2 + 3 * 2 ^ n + 4 ^ n := by
  unfold a
  set t : ℕ := 2 ^ (n - 1)
  set alfa : ℕ := 2 ^ t - 1
  have ht : 1 ≤ t := Nat.one_le_two_pow
  have hpow : 2 ≤ 2 ^ t := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have halfa : 0 < alfa := by omega
  have hnum : (t + 1) * (2 * alfa * t + alfa) = (t + 1) * (2 * t + 1) * alfa := by ring
  rw [hnum, Nat.mul_div_cancel _ halfa]
  have h2t : 2 * t = 2 ^ n := by
    change 2 * 2 ^ (n - 1) = 2 ^ n
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have h4n : 4 ^ n = (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4n, ← h2t]
  ring

private lemma two_mul_a_int {n : ℕ} (hn : 1 ≤ n) :
    2 * (a n : ℤ) = 2 + 3 * 2 ^ n + 4 ^ n := by
  exact_mod_cast two_mul_a hn

theorem closed_form : ∀ n : ℕ, 1 < n → a n = (2 + 3 * 2 ^ n + 4 ^ n) / 2 := by
  intro n hn
  have h := two_mul_a (by omega : 1 ≤ n)
  omega

theorem recurrence : ∀ n : ℕ, 4 < n → (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h0 := two_mul_a_int (n := m + 5) (by omega)
  have h1 := two_mul_a_int (n := m + 4) (by omega)
  have h2 := two_mul_a_int (n := m + 3) (by omega)
  have h3 := two_mul_a_int (n := m + 2) (by omega)
  have hlin : 2 * ((a (m + 5) : ℤ) - (7 * a (m + 4) - 14 * a (m + 3) + 8 * a (m + 2))) = 0 := by
    calc
      2 * ((a (m + 5) : ℤ) - (7 * a (m + 4) - 14 * a (m + 3) + 8 * a (m + 2)))
          = 2 * (a (m + 5) : ℤ) - 7 * (2 * (a (m + 4) : ℤ)) +
              14 * (2 * (a (m + 3) : ℤ)) - 8 * (2 * (a (m + 2) : ℤ)) := by ring
      _ = (2 + 3 * 2 ^ (m + 5) + 4 ^ (m + 5)) - 7 * (2 + 3 * 2 ^ (m + 4) + 4 ^ (m + 4)) +
            14 * (2 + 3 * 2 ^ (m + 3) + 4 ^ (m + 3)) -
              8 * (2 + 3 * 2 ^ (m + 2) + 4 ^ (m + 2)) := by rw [h0, h1, h2, h3]
      _ = 0 := by ring
  show (a (m + 5) : ℤ) = 7 * a (m + 4) - 14 * a (m + 3) + 8 * a (m + 2)
  linarith

theorem gf :
    PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0) *
        ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X)) =
      3 * PowerSeries.X ^ 2 * (5 - 20 * PowerSeries.X + 16 * PowerSeries.X ^ 2) := by
  set f : PowerSeries ℤ := PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0)
  have hlhs :
      f * ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X)) =
        f - (7 : ℤ) • (PowerSeries.X ^ 1 * f) + (14 : ℤ) • (PowerSeries.X ^ 2 * f) -
          (8 : ℤ) • (PowerSeries.X ^ 3 * f) := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  have hrhs :
      (3 : PowerSeries ℤ) * PowerSeries.X ^ 2 * (5 - 20 * PowerSeries.X + 16 * PowerSeries.X ^ 2) =
        (15 : ℤ) • PowerSeries.X ^ 2 - (60 : ℤ) • PowerSeries.X ^ 3 +
          (48 : ℤ) • PowerSeries.X ^ 4 := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [hlhs, hrhs]
  ext n
  simp only [map_sub, map_add, map_zsmul]
  simp only [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, zsmul_eq_mul]
  have ha2 : (a 2 : ℤ) = 15 := by
    have := two_mul_a_int (n := 2) (by omega)
    omega
  have ha3 : (a 3 : ℤ) = 45 := by
    have := two_mul_a_int (n := 3) (by omega)
    omega
  have ha4 : (a 4 : ℤ) = 153 := by
    have := two_mul_a_int (n := 4) (by omega)
    omega
  match n with
  | 0 => simp [f]
  | 1 => simp [f]
  | 2 => simp [f, ha2]
  | 3 => simp [f, ha2, ha3]
  | 4 => simp [f, ha2, ha3, ha4]
  | m + 5 =>
    have hm : (a (m + 5) : ℤ) = 7 * a (m + 4) - 14 * a (m + 3) + 8 * a (m + 2) :=
      recurrence (m + 5) (by omega)
    simp [f]
    linarith

end OMA.A127069Proof

open OMA.A127069Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a127069.main :=
  ⟨gf, recurrence, closed_form⟩
