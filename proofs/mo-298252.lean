import OMAStatements.S_mo_298252
import Mathlib
open OMA.S_mo_298252

theorem Y298252_abs (f : ℤ × ℤ → ℝ) (k : ℕ) : ∀ x, |walk f k x| ≤ walk (fun y => |f y|) k x := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rintro ⟨a, b⟩
    simp only [walk, abs_div, Nat.abs_ofNat]
    gcongr
    refine (abs_add_le _ _).trans ?_
    grw [abs_add_three]
    gcongr <;> exact ih _

theorem Y298252_part1 (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) (R : NNReal) (z : ℂ) (hz : ‖z‖ < (R : ℝ))
    (hs : Summable (fun k : ℕ => walk (fun y => |f y|) k x / k.factorial * (R : ℝ)^k)) :
    AnalyticAt ℂ (mean f x) z := by
  set p := FormalMultilinearSeries.ofScalars ℂ fun k => ((walk f k x / k.factorial : ℝ) : ℂ)
  have hrad : (R : ENNReal) ≤ p.radius := p.le_radius_of_summable_norm
    (Summable.of_nonneg_of_le (fun n => by positivity) (fun k => by
      simp only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      gcongr
      exact Y298252_abs f k x) hs)
  have hzR : ‖z‖ₑ < p.radius := lt_of_lt_of_le (by rw [enorm_eq_nnnorm]; exact_mod_cast hz) hrad
  have heq : mean f x = fun w => Complex.exp (-w) * p.sum w := by
    funext w
    simp [mean, FormalMultilinearSeries.sum, p, mul_comm]
  rw [heq]
  exact (by fun_prop : AnalyticAt ℂ (fun w : ℂ => Complex.exp (-w)) z).mul
    ((p.hasFPowerSeriesOnBall (zero_le.trans_lt hzR)).analyticAt_of_mem (by simpa using hzR))

theorem OMA.solution : type_of% @OMA.S_mo_298252.main := by
  refine ⟨fun f x R z hz hs => Y298252_part1 f x R z hz hs, ?_⟩
  rintro f ⟨C, hC⟩ x z
  have bdd : ∀ k x, walk (fun y => |f y|) k x ≤ C := by
    intro k
    induction k with
    | zero => simp [walk, hC]
    | succ k ih =>
      rintro ⟨a, b⟩
      simp only [walk]
      linarith [ih (a + 1, b), ih (a - 1, b), ih (a, b + 1), ih (a, b - 1)]
  refine Y298252_part1 f x (‖z‖₊ + 1) z (by simp) (Summable.of_nonneg_of_le
    (fun k => by have := (abs_nonneg _).trans (Y298252_abs f k x); positivity)
    (fun k => ?_) ((Real.summable_pow_div_factorial (‖z‖₊ + 1 : NNReal)).mul_left C))
  rw [div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  exact bdd k x
