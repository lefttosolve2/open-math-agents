import OMAStatements.S_mo_361276
import Mathlib

noncomputable def mo361276S (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (mo361276S b k + 1) / b

theorem mo361276S_nonneg {b : ℝ} (hb : 0 < b) : ∀ k, 0 ≤ mo361276S b k
  | 0 => le_refl _
  | k + 1 => by
    have := mo361276S_nonneg hb k
    simp only [mo361276S]; positivity

theorem mo361276_iter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) (hx : 0 < x) :
    ∀ k : ℕ, (fun y : ℝ => (y / a) ^ (1 / b))^[k] x =
      a ^ (-mo361276S b k) * x ^ (b ^ (-(k : ℝ))) := by
  intro k
  induction k with
  | zero => simp [mo361276S]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1 : a ^ (-mo361276S b k) * x ^ b ^ (-(k : ℝ)) / a =
        a ^ (-(mo361276S b k + 1)) * x ^ b ^ (-(k : ℝ)) := by
      rw [neg_add, Real.rpow_add ha, Real.rpow_neg_one]; ring
    rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha.le,
      ← Real.rpow_mul hx.le]
    congr 2
    · simp only [mo361276S]; ring
    · push_cast
      rw [neg_add, Real.rpow_add hb, Real.rpow_neg_one]; ring

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ : ∃ b ∈ Set.Icc (1 : ℝ) 2, b ^ (n + 1) - b ^ n - 1 = 0 := by
    have hc : ContinuousOn (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) (Set.Icc 1 2) := by fun_prop
    have h0 : (0 : ℝ) ∈ Set.Icc ((fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 1)
        ((fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 2) := by
      simp only [one_pow, pow_succ]
      constructor
      · norm_num
      · have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        nlinarith
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc (by norm_num) hc h0
    exact ⟨c, hc1, hc2⟩
  have hb0 : 0 < b := by linarith
  set s := mo361276S b n with hs
  have hs0 : 0 ≤ s := mo361276S_nonneg hb0 n
  set a := b ^ (-(1 / (1 + s))) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hb0 _
  refine ⟨a, b, ha0, hb0, hb, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ ha0.ne', ← Real.rpow_mul hx.le, mul_one_div_cancel hb0.ne',
      Real.rpow_one]
  · intro y hy
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hb0.ne', Real.rpow_one]
    field_simp
  · intro x hx
    rw [mo361276_iter ha0 hb0 x hx n]
    have hd : HasDerivAt (fun t : ℝ => a * t ^ b) (a * (b * x ^ (b - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul a
    convert hd using 1
    have e1 : b - 1 = b ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg hb0.le, Real.rpow_natCast]
      have : b ^ n * (b - 1) = 1 := by rw [pow_succ] at hb; linarith
      field_simp; linarith
    have e2 : a ^ (-s) = a * b := by
      have : a ^ (1 + s) = b⁻¹ := by
        rw [ha, ← Real.rpow_mul hb0.le]
        rw [show -(1 / (1 + s)) * (1 + s) = -1 by field_simp]
        rw [Real.rpow_neg_one]
      rw [show -s = 1 - (1 + s) by ring, Real.rpow_sub ha0, Real.rpow_one, this]
      field_simp
    rw [e1, e2]; ring
