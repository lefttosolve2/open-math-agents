import OMAStatements.S_mo_386903
import Mathlib

open OMA.S_mo_386903 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_386903.main := by
  have hE : ∀ (p : ℝ[X]) (x : ℝ), HasDerivAt (fun t => p.eval (Real.exp t))
      (p.derivative.eval (Real.exp x) * Real.exp x) x :=
    fun p x => (p.hasDerivAt (Real.exp x)).comp x (Real.hasDerivAt_exp x)
  have hL : ∀ (p : ℝ[X]) (x : ℝ), 0 < x → HasDerivAt (fun t => p.eval (Real.log t))
      (p.derivative.eval (Real.log x) * x⁻¹) x :=
    fun p x hx => (p.hasDerivAt (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')
  have main1 : ∀ p : ℝ[X],
      ((∃ x : ℝ, MultipleZero (fun t => p.eval (Real.exp t)) x) ↔
        ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0) ∧
      ((∃ x : ℝ, 0 < x ∧ MultipleZero (fun t => p.eval (Real.log t)) x) ↔
        ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0) := by
    intro p
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨x, hx0, hx1⟩
      rw [(hE p x).deriv] at hx1
      exact ⟨Real.exp x, Real.exp_pos x, hx0,
        (mul_eq_zero.1 hx1).resolve_right (Real.exp_pos x).ne'⟩
    · rintro ⟨y, hy, h0, h1⟩
      refine ⟨Real.log y, ?_, ?_⟩
      · show p.eval (Real.exp (Real.log y)) = 0
        rw [Real.exp_log hy]
        exact h0
      · rw [(hE p (Real.log y)).deriv, Real.exp_log hy, h1, zero_mul]
    · rintro ⟨x, hxpos, hx0, hx1⟩
      rw [(hL p x hxpos).deriv] at hx1
      exact ⟨Real.log x, hx0, (mul_eq_zero.1 hx1).resolve_right (inv_ne_zero hxpos.ne')⟩
    · rintro ⟨y, h0, h1⟩
      refine ⟨Real.exp y, Real.exp_pos y, ?_, ?_⟩
      · show p.eval (Real.log (Real.exp y)) = 0
        rw [Real.log_exp]
        exact h0
      · rw [(hL p (Real.exp y) (Real.exp_pos y)).deriv, Real.log_exp, h1, zero_mul]
  refine ⟨main1, ?_⟩
  intro a b c ha
  obtain ⟨p, hp⟩ : ∃ p : ℝ[X], p = C a * X ^ 2 + C b * X + C c := ⟨_, rfl⟩
  have hp0 : ∀ y, p.eval y = a * y ^ 2 + b * y + c := by
    intro y
    rw [hp]
    simp
  have hp1 : ∀ y, p.derivative.eval y = 2 * a * y + b := by
    intro y
    rw [hp]
    simp
    ring
  have hfe : (fun t => a * Real.exp t ^ 2 + b * Real.exp t + c)
      = fun t => p.eval (Real.exp t) := by
    funext t
    rw [hp0]
  have hfl : (fun t => a * Real.log t ^ 2 + b * Real.log t + c)
      = fun t => p.eval (Real.log t) := by
    funext t
    rw [hp0]
  have hkey : ∀ y : ℝ, (a * y ^ 2 + b * y + c = 0 ∧ 2 * a * y + b = 0)
      ↔ (discrim a b c = 0 ∧ y = -b / (2 * a)) := by
    intro y
    have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    unfold discrim
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨by linear_combination (2 * a * y + b) * h1 - 4 * a * h0, ?_⟩
      rw [eq_div_iff h2a]
      linear_combination h1
    · rintro ⟨hd, rfl⟩
      have h3 : 2 * a * (-b / (2 * a)) = -b := by
        field_simp
      have h1 : 2 * a * (-b / (2 * a)) + b = 0 := by linarith
      refine ⟨?_, h1⟩
      have h4 : 4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) = 0 := by
        linear_combination (2 * a * (-b / (2 * a)) + b) * h1 - hd
      exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero four_ne_zero ha)
  rw [hfe, hfl, (main1 p).1, (main1 p).2]
  simp only [hp0, hp1, hkey]
  constructor
  · constructor
    · rintro ⟨y, hy, hd, rfl⟩
      exact ⟨hd, hy⟩
    · rintro ⟨hd, hpos⟩
      exact ⟨_, hpos, hd, rfl⟩
  · constructor
    · rintro ⟨y, hd, -⟩
      exact hd
    · intro hd
      exact ⟨_, hd, rfl⟩
