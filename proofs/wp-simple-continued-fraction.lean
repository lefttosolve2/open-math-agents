import OMAStatements.S_wp_simple_continued_fraction
import Mathlib

open OMA.S_wp_simple_continued_fraction

theorem aux (n : ℕ) : 0 < (pair n).1 ∧ 0 < (pair n).2 ∧ (pair n).2 ≤ (pair n).1 ∧
    convergent n = ((pair n).1 : ℝ) / ((pair n).2 : ℝ) ∧
    (pair n).1^2 - 2*(pair n).2^2 = (-1 : ℤ)^(n+1) := by
  induction n with
  | zero => simp [pair, convergent]
  | succ n ih =>
    obtain ⟨hp, hq, hle, hc, hid⟩ := ih
    have e : pair (n+1) = ((pair n).1 + 2*(pair n).2, (pair n).1 + (pair n).2) := rfl
    rw [e]
    generalize (pair n).1 = p at *
    generalize (pair n).2 = q at *
    refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, ?_, ?_⟩
    · have hq' : (0:ℝ) < q := by exact_mod_cast hq
      have hp' : (0:ℝ) < p := by exact_mod_cast hp
      rw [convergent, hc]
      push_cast
      field_simp
      ring
    · simp only
      have : (p + 2*q)^2 - 2*(p+q)^2 = -(p^2 - 2*q^2) := by ring
      rw [this, hid]; ring

theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  intro n
  intro p q
  obtain ⟨hp, hq, hle, hc, hid⟩ := aux n
  refine ⟨hp, hq, hc, hid, ?_⟩
  have hq' : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hp1 : (1:ℝ) ≤ (p:ℝ) / q := by
    rw [le_div_iff₀ hq']; simpa using (by exact_mod_cast hle : (q:ℝ) ≤ p)
  have hs : (1:ℝ) < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [hc]
  have key : ((p:ℝ))^2 - 2*(q:ℝ)^2 = (-1:ℝ)^(n+1) := by exact_mod_cast hid
  have habs : |(p:ℝ)^2 - 2*(q:ℝ)^2| = 1 := by rw [key]; simp
  have hr : ((p:ℝ)/q) * q = p := div_mul_cancel₀ _ hq'.ne'
  have hpos : (0:ℝ) < (q:ℝ)^2 * ((p:ℝ)/q + Real.sqrt 2) := by positivity
  have : (p:ℝ)/q - Real.sqrt 2 = ((p:ℝ)^2 - 2*(q:ℝ)^2) / ((q:ℝ)^2 * ((p:ℝ)/q + Real.sqrt 2)) := by
    rw [eq_div_iff hpos.ne']
    generalize (p:ℝ)/q = r at *
    rw [← hr]
    linear_combination (-(q:ℝ)^2) * hs2
  rw [this, abs_div, habs, abs_of_pos hpos]
  rw [div_lt_div_iff₀ hpos (by positivity)]
  nlinarith [sq_nonneg (q:ℝ), mul_pos hq' hq']
