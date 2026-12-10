import OMAStatements.S_mo_452101
import Mathlib

theorem OMA.mo452101.lower (a b : ℂ) (ha : 1 < ‖a‖) (hab : ‖b‖ < ‖a‖) (i : ℕ) :
    (‖a‖ - ‖b‖) * ‖a‖ ^ i ≤ ‖a ^ (i + 1) - b ^ (i + 1)‖ := by
  have h1 := norm_sub_norm_le (a ^ (i + 1)) (b ^ (i + 1))
  rw [norm_pow, norm_pow] at h1
  have h2 : ‖b‖ ^ i ≤ ‖a‖ ^ i := pow_le_pow_left₀ (norm_nonneg _) hab.le i
  have h3 : ‖b‖ * ‖b‖ ^ i ≤ ‖b‖ * ‖a‖ ^ i := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  rw [pow_succ, pow_succ] at h1
  nlinarith

theorem OMA.mo452101.summ (a b : ℂ) (ha : 1 < ‖a‖) (hab : ‖b‖ < ‖a‖) :
    Summable (fun i : ℕ => ‖1 / (a ^ (i + 1) - b ^ (i + 1))‖) := by
  have hd : 0 < ‖a‖ - ‖b‖ := by linarith
  have hr0 : 0 ≤ 1 / ‖a‖ := by positivity
  have hr1 : 1 / ‖a‖ < 1 := by rw [div_lt_one (by linarith)]; exact ha
  have hg : Summable (fun i : ℕ => (1 / (‖a‖ - ‖b‖)) * (1 / ‖a‖) ^ i) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hg
  have hl := OMA.mo452101.lower a b ha hab i
  have hpos : 0 < (‖a‖ - ‖b‖) * ‖a‖ ^ i := by positivity
  rw [norm_div, norm_one, div_pow, one_pow, div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le hpos hl

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  intro x y hx hy hxy
  have hn : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · have := OMA.mo452101.summ y x hy h
      refine this.congr (fun i => ?_)
      rw [norm_div, norm_div, norm_sub_rev]
    · exact OMA.mo452101.summ x y hx h
  exact ⟨hn.of_norm, hn⟩
