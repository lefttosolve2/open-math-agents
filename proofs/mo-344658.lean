import OMAStatements.S_mo_344658
import Mathlib

open OMA.S_mo_344658

/-- One term of Gibbs' inequality, from `log t ≤ t - 1`. -/
theorem OMA.term344658 (ε y p Z : ℝ) (hε : 0 < ε) (hZ : 0 < Z) (hp : 0 ≤ p) :
    p * y - ε * (p * Real.log p) ≤ ε * (p * Real.log Z + Real.exp (y / ε) / Z - p) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul, mul_zero, sub_zero, zero_add]
    positivity
  · have hE : 0 < Real.exp (y / ε) := Real.exp_pos _
    have hp0 : p ≠ 0 := h.ne'
    have h1 := Real.log_le_sub_one_of_pos (div_pos hE (mul_pos hZ h))
    rw [Real.log_div hE.ne' (mul_pos hZ h).ne', Real.log_exp, Real.log_mul hZ.ne' hp0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hε h).le
    have e0 : ε * (y / ε) = y := mul_div_cancel₀ y hε.ne'
    have e3 : p * (Real.exp (y / ε) / (Z * p)) = Real.exp (y / ε) / Z := by
      rw [mul_div_assoc', mul_comm p, mul_div_mul_right _ _ hp0]
    have e1 : ε * p * (y / ε - (Real.log Z + Real.log p))
        = p * y - ε * (p * Real.log p) - ε * (p * Real.log Z) := by
      linear_combination p * e0
    have e2 : ε * p * (Real.exp (y / ε) / (Z * p) - 1) = ε * (Real.exp (y / ε) / Z - p) := by
      linear_combination ε * e3
    rw [e1, e2] at h2
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  have hval : ∀ y : ι → ℝ,
      entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
    intro y
    have hZ : 0 < ∑ i, Real.exp (y i / ε) :=
      Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
    have hmem : (fun i => Real.exp (y i / ε) / ∑ j, Real.exp (y j / ε)) ∈ stdSimplex ℝ ι := by
      refine And.intro (fun i => by positivity) ?_
      rw [← Finset.sum_div, div_self hZ.ne']
    unfold OMA.S_mo_344658.entropyConjugate
    refine IsGreatest.csSup_eq ⟨⟨_, hmem, ?_⟩, ?_⟩
    · unfold OMA.S_mo_344658.entropyValue
      have hterm : ∀ i, (Real.exp (y i / ε) / ∑ j, Real.exp (y j / ε)) * y i
          - ε * ((Real.exp (y i / ε) / ∑ j, Real.exp (y j / ε))
            * Real.log (Real.exp (y i / ε) / ∑ j, Real.exp (y j / ε)))
          = (Real.exp (y i / ε) / ∑ j, Real.exp (y j / ε))
            * (ε * Real.log (∑ j, Real.exp (y j / ε))) := by
        intro i
        rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
        have e0 : ε * (y i / ε) = y i := mul_div_cancel₀ _ hε.ne'
        linear_combination (-(Real.exp (y i / ε) / ∑ j, Real.exp (y j / ε))) * e0
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, ← Finset.sum_div,
        div_self hZ.ne', one_mul]
    · rintro _ ⟨p, hp, rfl⟩
      unfold OMA.S_mo_344658.entropyValue
      refine (Finset.sum_le_sum fun i _ =>
        OMA.term344658 ε (y i) (p i) _ hε hZ (hp.1 i)).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, hp.2, div_self hZ.ne']
      ring
  refine ⟨hval, ?_⟩
  have hfun : entropyConjugate (ι := ι) ε
      = fun y => ε * Real.log (∑ i, Real.exp (y i / ε)) := funext hval
  rw [hfun]
  refine contDiff_const.mul (ContDiff.log (ContDiff.sum fun i _ =>
    Real.contDiff_exp.comp ((contDiff_apply ℝ ℝ i).div_const ε)) fun y => ?_)
  exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'
