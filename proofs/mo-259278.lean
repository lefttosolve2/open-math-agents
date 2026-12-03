import OMAStatements.S_mo_259278
import Mathlib

open Filter Topology Real OMA.S_mo_259278

private lemma stepT (q : ℝ) (n : ℕ) : tower q (n+1) = exp (q / exp q * tower q n) := by
  rw [tower, Real.rpow_def_of_pos (exp_pos _), Real.log_exp]

private lemma errT (q : ℝ) (hq : 0 < q) (n : ℕ) : 0 ≤ exp q - tower q n ∧ exp q - tower q n ≤ q^n * (exp q - 1) := by
  have hp := exp_pos q
  have he : q / exp q * exp q = q := div_mul_cancel₀ _ hp.ne'
  induction n with
  | zero => simp [tower, Real.one_le_exp hq.le]
  | succ n ih =>
    rw [stepT]
    constructor
    · apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ q / exp q * exp q := mul_le_mul_of_nonneg_left (sub_nonneg.mp ih.1) (by positivity)
        _ = _ := he
    · have h := Real.add_one_le_exp (q / exp q * tower q n - q)
      have h' := mul_le_mul_of_nonneg_right h hp.le
      rw [← Real.exp_add] at h'
      ring_nf at h' ⊢
      calc
        _ ≤ q * (exp q - tower q n) := by field_simp [ne_of_gt hp] at h' ⊢ <;> nlinarith
        _ ≤ q * (q^n * (exp q - 1)) := mul_le_mul_of_nonneg_left ih.2 hq.le
        _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q hq h1
  refine ⟨strictMono_nat_of_lt_succ ?_, errT q hq, ?_⟩
  · intro n
    induction n with
    | zero => rw [stepT]; simp [tower, Real.one_lt_exp_iff, hq, div_pos hq (exp_pos q)]
    | succ n ih =>
      calc
        tower q (n+1) = exp (q / exp q * tower q n) := stepT q n
        _ < exp (q / exp q * tower q (n+1)) :=
          Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ih (by positivity))
        _ = tower q (n+2) := (stepT q (n+1)).symm
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).mul_const (exp q - 1)
    simp only [zero_mul] at h
    have he : Tendsto (fun n => exp q - tower q n) atTop (𝓝 0) := squeeze_zero (fun n => (errT q hq n).1) (fun n => (errT q hq n).2) h
    simpa using (tendsto_const_nhds (x := exp q)).sub he
