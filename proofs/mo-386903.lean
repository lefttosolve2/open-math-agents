import OMAStatements.S_mo_386903

/-!
Independent formalization of the standard change-of-variable and quadratic
repeated-root tests. Statement: @marcusbuffett, PR #135379; original question:
user164469, MathOverflow 386903. Generic calculus ingredients are from Mathlib.
-/

open Polynomial

namespace D8Discriminant

lemma deriv_exp_eval (p : ℝ[X]) (x : ℝ) :
    deriv (fun t => p.eval (Real.exp t)) x =
      p.derivative.eval (Real.exp x) * Real.exp x :=
  ((p.hasDerivAt (Real.exp x)).comp x (Real.hasDerivAt_exp x)).deriv

lemma deriv_log_eval (p : ℝ[X]) (x : ℝ) (hx : x ≠ 0) :
    deriv (fun t => p.eval (Real.log t)) x =
      p.derivative.eval (Real.log x) * x⁻¹ :=
  ((p.hasDerivAt (Real.log x)).comp x (Real.hasDerivAt_log hx)).deriv

lemma exp_iff (p : ℝ[X]) :
    (∃ x : ℝ, p.eval (Real.exp x) = 0 ∧
      deriv (fun t => p.eval (Real.exp t)) x = 0) ↔
    ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0 := by
  constructor
  · rintro ⟨x, hx, hd⟩
    refine ⟨Real.exp x, Real.exp_pos x, hx, ?_⟩
    rw [deriv_exp_eval] at hd
    exact (mul_eq_zero.mp hd).resolve_right (Real.exp_ne_zero x)
  · rintro ⟨y, hy, hv, hd⟩
    refine ⟨Real.log y, ?_, ?_⟩
    · simpa only [Real.exp_log hy] using hv
    · rw [deriv_exp_eval, Real.exp_log hy, hd, zero_mul]

lemma log_iff (p : ℝ[X]) :
    (∃ x : ℝ, 0 < x ∧ p.eval (Real.log x) = 0 ∧
      deriv (fun t => p.eval (Real.log t)) x = 0) ↔
    ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0 := by
  constructor
  · rintro ⟨x, hx, hv, hd⟩
    refine ⟨Real.log x, hv, ?_⟩
    rw [deriv_log_eval p x (ne_of_gt hx)] at hd
    exact (mul_eq_zero.mp hd).resolve_right (inv_ne_zero (ne_of_gt hx))
  · rintro ⟨y, hv, hd⟩
    refine ⟨Real.exp y, Real.exp_pos y, ?_, ?_⟩
    · simpa only [Real.log_exp] using hv
    · rw [deriv_log_eval p _ (Real.exp_ne_zero y), Real.log_exp, hd, zero_mul]

noncomputable def quad (a b c : ℝ) : ℝ[X] :=
  C a * X ^ 2 + C b * X + C c

lemma eval_quad (a b c y : ℝ) :
    (quad a b c).eval y = a * y ^ 2 + b * y + c := by
  simp [quad]

lemma eval_deriv_quad (a b c y : ℝ) :
    (quad a b c).derivative.eval y = 2 * a * y + b := by
  simp [quad]
  ring

lemma repeated_quad_iff (a b c y : ℝ) (ha : a ≠ 0) :
    (a * y ^ 2 + b * y + c = 0 ∧ 2 * a * y + b = 0) ↔
      discrim a b c = 0 ∧ y = -b / (2 * a) := by
  have hid : 4 * a * (a * y ^ 2 + b * y + c) =
      (2 * a * y + b) ^ 2 - discrim a b c := by
    simp only [discrim]
    ring
  have h2a : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  constructor
  · rintro ⟨hv, hd⟩
    constructor
    · rw [hv, hd] at hid
      nlinarith [hid]
    · apply (eq_div_iff h2a).2
      nlinarith [hd]
  · rintro ⟨hD, hy⟩
    have hd : 2 * a * y + b = 0 := by
      have := (eq_div_iff h2a).1 hy
      nlinarith [this]
    refine ⟨?_, hd⟩
    rw [hd, hD] at hid
    have hz : (4 * a) * (a * y ^ 2 + b * y + c) = 0 := by
      simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) ha)

lemma positive_quad_iff (a b c : ℝ) (ha : a ≠ 0) :
    (∃ y : ℝ, 0 < y ∧ (quad a b c).eval y = 0 ∧
      (quad a b c).derivative.eval y = 0) ↔
      discrim a b c = 0 ∧ 0 < -b / (2 * a) := by
  simp only [eval_quad, eval_deriv_quad]
  constructor
  · rintro ⟨y, hy, hv, hd⟩
    rcases (repeated_quad_iff a b c y ha).1 ⟨hv, hd⟩ with ⟨hD, heq⟩
    exact ⟨hD, heq ▸ hy⟩
  · rintro ⟨hD, hy⟩
    exact ⟨_, hy, (repeated_quad_iff a b c _ ha).2 ⟨hD, rfl⟩⟩

lemma any_quad_iff (a b c : ℝ) (ha : a ≠ 0) :
    (∃ y : ℝ, (quad a b c).eval y = 0 ∧
      (quad a b c).derivative.eval y = 0) ↔ discrim a b c = 0 := by
  simp only [eval_quad, eval_deriv_quad]
  constructor
  · rintro ⟨y, hv, hd⟩
    exact ((repeated_quad_iff a b c y ha).1 ⟨hv, hd⟩).1
  · intro hD
    exact ⟨_, (repeated_quad_iff a b c _ ha).2 ⟨hD, rfl⟩⟩

theorem whole :
    (∀ p : ℝ[X],
      ((∃ x : ℝ, p.eval (Real.exp x) = 0 ∧
        deriv (fun t => p.eval (Real.exp t)) x = 0) ↔
        ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0) ∧
      ((∃ x : ℝ, 0 < x ∧ p.eval (Real.log x) = 0 ∧
        deriv (fun t => p.eval (Real.log t)) x = 0) ↔
        ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0)) ∧
    (∀ a b c : ℝ, a ≠ 0 →
      ((∃ x : ℝ, a * Real.exp x ^ 2 + b * Real.exp x + c = 0 ∧
        deriv (fun t => a * Real.exp t ^ 2 + b * Real.exp t + c) x = 0) ↔
        discrim a b c = 0 ∧ 0 < -b / (2 * a)) ∧
      ((∃ x : ℝ, 0 < x ∧ a * Real.log x ^ 2 + b * Real.log x + c = 0 ∧
        deriv (fun t => a * Real.log t ^ 2 + b * Real.log t + c) x = 0) ↔
        discrim a b c = 0)) := by
  constructor
  · intro p
    exact ⟨exp_iff p, log_iff p⟩
  · intro a b c ha
    constructor
    · have hp := (exp_iff (quad a b c)).trans (positive_quad_iff a b c ha)
      simpa only [eval_quad] using hp
    · have hp := (log_iff (quad a b c)).trans (any_quad_iff a b c ha)
      simpa only [eval_quad] using hp

end D8Discriminant

theorem OMA.solution : type_of% @OMA.S_mo_386903.main := by
  simpa only [OMA.S_mo_386903.MultipleZero] using D8Discriminant.whole
