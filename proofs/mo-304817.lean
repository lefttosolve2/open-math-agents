import OMAStatements.S_mo_304817
import Mathlib

open OMA.S_mo_304817

private theorem candidates (a b c : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 5)
    (hd : 0 ≤ 2 * a + 2 * b + 5 * c)
    (hs : 144 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 5 * (2 * a + 2 * b + 5 * c) ^ 2)
    (hp : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    c = 2 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by
  have bound (m : ℤ) (hm : m ^ 2 ≤ 5) : -2 ≤ m ∧ m ≤ 2 := by
    constructor
    · by_contra! hn
      have hn' : 3 ≤ -m := by omega
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 3) hn' 2]
    · by_contra! hn
      have hn' : 3 ≤ m := by omega
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 3) hn' 2]
  obtain ⟨ha₁, ha₂⟩ := bound a (by nlinarith [sq_nonneg b, sq_nonneg c])
  obtain ⟨hb₁, hb₂⟩ := bound b (by nlinarith [sq_nonneg a, sq_nonneg c])
  obtain ⟨hc₁, hc₂⟩ := bound c (by nlinarith [sq_nonneg a, sq_nonneg b])
  interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals norm_num at *

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro h
  let x : Fin 3 → ℝ := ![2, 2, 5] / fun _ => Real.sqrt 33
  let z : Fin 3 → ℤ := ![0, 1, 2]
  have h33 : 0 < Real.sqrt 33 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hx : (∑ i, x i ^ 2) = 1 := by
    rw [Fin.sum_univ_three]
    change (2 / Real.sqrt 33) ^ 2 + (2 / Real.sqrt 33) ^ 2 + (5 / Real.sqrt 33) ^ 2 = 1
    norm_num [x, Fin.sum_univ_three, div_pow, Real.sq_sqrt]
  have hz : admissible (Real.sqrt 5) z := by
    unfold admissible normSq
    rw [Fin.sum_univ_three]
    change 0 < (0 : ℤ) ^ 2 + 1 ^ 2 + 2 ^ 2 ∧
      (((0 : ℤ) ^ 2 + 1 ^ 2 + 2 ^ 2 : ℤ) : ℝ) ≤ Real.sqrt 5 ^ 2
    norm_num [admissible, normSq, z, Fin.sum_univ_three, Real.sq_sqrt]
  obtain ⟨y, hy, hmax, t, _, ht⟩ := h 3 x (Real.sqrt 5) hx h5 ⟨z, hz⟩
  let a := y 0
  let b := y 1
  let c := y 2
  let s : ℤ := a ^ 2 + b ^ 2 + c ^ 2
  let d : ℤ := 2 * a + 2 * b + 5 * c
  have hnorm : normSq y = s := by simp [normSq, Fin.sum_univ_three, s, a, b, c]
  have hs₁ : 0 < s := hnorm ▸ hy.1
  have hs₂ : s ≤ 5 := by
    have hh := hy.2
    rw [hnorm, Real.sq_sqrt (by norm_num)] at hh
    exact_mod_cast hh
  have hsqrt : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hs₁)
  have hscore := hmax z hz
  have hscore' : (12 / Real.sqrt 33) / Real.sqrt 5 ≤
      ((d : ℝ) / Real.sqrt 33) / Real.sqrt (s : ℝ) := by
    convert hscore using 1
    · unfold score normSq
      simp only [Fin.sum_univ_three]
      change (12 / Real.sqrt 33) / Real.sqrt 5 =
        ((2 / Real.sqrt 33) * (0 : ℤ) + (2 / Real.sqrt 33) * (1 : ℤ) +
          (5 / Real.sqrt 33) * (2 : ℤ)) /
            Real.sqrt (((0 : ℤ) ^ 2 + 1 ^ 2 + 2 ^ 2 : ℤ) : ℝ)
      norm_num
      ring
    · simp only [score, hnorm]
      simp [x, Fin.sum_univ_three, d, a, b, c]
      ring
  have hcross : 12 * Real.sqrt (s : ℝ) ≤ (d : ℝ) * Real.sqrt 5 := by
    have hh := (div_le_div_iff₀ h5 hsqrt).mp hscore'
    simp only [div_mul_eq_mul_div] at hh
    exact (div_le_div_iff_of_pos_right h33).mp hh
  have hdp : 0 ≤ (d : ℝ) := by
    by_contra! hn
    linarith [mul_neg_of_neg_of_pos hn h5, mul_pos (by norm_num : (0 : ℝ) < 12) hsqrt]
  have hsq : 144 * (s : ℝ) ≤ 5 * (d : ℝ) ^ 2 := by
    have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hsqrt.le) hcross 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by exact_mod_cast hs₁.le),
      Real.sq_sqrt (by norm_num)] at hh
    linarith
  have hd : 0 ≤ d := by exact_mod_cast hdp
  have hs : 144 * s ≤ 5 * d ^ 2 := by exact_mod_cast hsq
  obtain ⟨hc, hab⟩ := candidates a b c hs₂ hd hs hs₁
  have ht2 := (abs_le.mp (ht 2)).1
  change -(1 / 2 : ℝ) ≤ t * (5 / Real.sqrt 33) - (c : ℝ) at ht2
  rw [hc] at ht2
  norm_num at ht2
  rcases hab with ⟨ha, _⟩ | ⟨_, hb⟩
  · have ht0 := (abs_le.mp (ht 0)).2
    change t * (2 / Real.sqrt 33) - (a : ℝ) ≤ 1 / 2 at ht0
    rw [ha] at ht0
    norm_num at ht0
    ring_nf at ht0 ht2
    linarith
  · have ht1 := (abs_le.mp (ht 1)).2
    change t * (2 / Real.sqrt 33) - (b : ℝ) ≤ 1 / 2 at ht1
    rw [hb] at ht1
    norm_num at ht1
    ring_nf at ht1 ht2
    linarith
