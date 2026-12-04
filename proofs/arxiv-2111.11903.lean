import OMAStatements.S_arxiv_2111_11903
import Mathlib

open PowerSeries

lemma ct_rec : (catalanSeries : PowerSeries ℕ) = 1 + X * catalanSeries ^ 2 := by
  refine PowerSeries.ext (fun n => ?_)
  rcases n with _ | n
  · simp [catalanSeries]
  · rw [map_add, PowerSeries.coeff_succ_X_mul, pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero n), zero_add]
    simp only [catalanSeries, PowerSeries.coeff_mk]
    rw [catalan_succ']

lemma ct_pow (k : ℕ) : (catalanSeries : PowerSeries ℕ) ^ (k + 1) =
    catalanSeries ^ k + X * catalanSeries ^ (k + 2) := by
  rw [pow_succ]
  conv_lhs => arg 2; rw [ct_rec]
  ring

lemma ct_main (m k : ℕ) :
    ((2 * m + k : ℕ) : ℚ) * ((coeff m ((catalanSeries : PowerSeries ℕ) ^ k) : ℕ) : ℚ) =
      (k : ℚ) * ((2 * m + k).choose m : ℚ) := by
  induction m generalizing k with
  | zero =>
    simp only [mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    simp [catalanSeries]
  | succ m ih =>
    induction k with
    | zero =>
      simp [PowerSeries.coeff_one]
    | succ k ihk =>
      rw [ct_pow, map_add, PowerSeries.coeff_succ_X_mul]
      push_cast
      have h1 := ihk
      have h2 := ih (k + 2)
      push_cast at h1 h2
      -- binomial facts
      set N := 2 * m + k + 2 with hN
      have hc1 : ((2 * (m + 1) + k).choose (m + 1) : ℚ) * (m + 1) =
          ((2 * m + (k + 2)).choose m : ℚ) * (m + k + 2) := by
        have := Nat.choose_succ_right_eq (2 * m + k + 2) m
        rw [show 2 * (m + 1) + k = 2 * m + k + 2 by ring, show 2 * m + (k + 2) = 2 * m + k + 2 by ring]
        rw [show 2 * m + k + 2 - m = m + k + 2 by omega] at this
        exact_mod_cast this
      have hc2 : ((2 * (m + 1) + (k + 1)).choose (m + 1) : ℚ) * (m + 1) =
          ((2 * m + (k + 2)).choose m : ℚ) * (2 * m + k + 3) := by
        have := Nat.add_one_mul_choose_eq (2 * m + k + 2) m
        have h' : (((2 * m + k + 2 + 1 : ℕ) : ℚ)) * ((2 * m + k + 2).choose m : ℚ) =
            ((2 * m + k + 2 + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) := by exact_mod_cast this
        rw [show 2 * (m + 1) + (k + 1) = 2 * m + k + 2 + 1 by ring,
          show 2 * m + (k + 2) = 2 * m + k + 2 by ring]
        push_cast at h' ⊢
        linarith
      have hm1 : (0 : ℚ) < m + 1 := by positivity
      have hden : (0 : ℚ) < 2 * (m + 1) + k := by positivity
      have hden2 : (0 : ℚ) < 2 * m + (k + 2) := by positivity
      rw [show 2 * (m + 1) + k = 2 * m + k + 2 by ring] at h1 hc1
      rw [show 2 * m + (k + 2) = 2 * m + k + 2 by ring] at h2 hc1 hc2
      rw [show 2 * (m + 1) + (k + 1) = 2 * m + k + 2 + 1 by ring] at hc2 ⊢
      generalize ((coeff (m + 1) ((catalanSeries : PowerSeries ℕ) ^ k) : ℕ) : ℚ) = a1 at h1 ⊢
      generalize ((coeff m ((catalanSeries : PowerSeries ℕ) ^ (k + 2)) : ℕ) : ℚ) = a2 at h2 ⊢
      generalize (((2 * m + k + 2).choose m : ℕ) : ℚ) = c at hc1 hc2 h2
      generalize (((2 * m + k + 2).choose (m + 1) : ℕ) : ℚ) = c1 at hc1 h1
      generalize (((2 * m + k + 2 + 1).choose (m + 1) : ℕ) : ℚ) = c2 at hc2 ⊢
      push_cast at h1 h2 hc1 hc2 ⊢
      have hN : (0 : ℚ) < 2 * m + k + 2 := by positivity
      have e1 : a1 = k * c1 / (2 * m + k + 2) := by field_simp; linarith
      have e2 : a2 = (k + 2) * c / (2 * m + k + 2) := by field_simp; linarith
      have e3 : c1 = c * (m + k + 2) / (m + 1) := by field_simp; linarith
      have e4 : c2 = c * (2 * m + k + 3) / (m + 1) := by field_simp; linarith
      rw [e1, e2, e3, e4]
      field_simp
      ring

theorem ct_final : ∀ n l : ℕ, l ≤ n →
    2 * n * PowerSeries.coeff (n - l) (PowerSeries.catalanSeries ^ (2 * l))
      = 2 * l * (2 * n).choose (n - l) := by
  intro n l hl
  have h := ct_main (n - l) (2 * l)
  rw [show 2 * (n - l) + 2 * l = 2 * n by omega] at h
  exact_mod_cast h

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11903.main := by
  exact ct_final
