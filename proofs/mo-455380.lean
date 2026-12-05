import OMAStatements.S_mo_455380
import Mathlib

open OMA.S_mo_455380 Filter
open scoped ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_455380.main := by
  let p := expNegInvGlue
  let a : ℝ → ℝ := fun t => p t + p (-t)
  let b : ℝ → ℝ := fun t => p t - p (-t)
  have hp : ContDiff ℝ ∞ p := expNegInvGlue.contDiff
  have hm : ContDiff ℝ ∞ (fun t => p (-t)) := hp.comp contDiff_id.neg
  have hz : p 0 = 0 := expNegInvGlue.zero_of_nonpos le_rfl
  refine ⟨Complex.ofReal ∘ a, Complex.ofReal ∘ b,
    Complex.ofRealCLM.contDiff.comp (hp.add hm),
    Complex.ofRealCLM.contDiff.comp (hp.sub hm), ?_, ?_, ?_, ?_⟩
  · simp [a, hz]
  · simp [b, hz]
  · funext x
    apply Quotient.sound
    change ((a x : ℂ) = b x ∨ (a x : ℂ) = -(b x : ℂ))
    by_cases h : 0 ≤ x
    · have e : p (-x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      exact Or.inl (by simp [a,b,e])
    · have e : p x = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      exact Or.inr (by simp [a,b,e])
  · rintro (h|h)
    · obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.mp h
      have hu : 0 < d/2 := by linarith
      have HH := H (y := -(d/2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hu]; linarith)
      have e : p (-(d/2)) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      have he := Complex.ofReal_injective HH
      simp only [a,b,neg_neg,e,zero_add,zero_sub] at he
      have : 0 < p (d/2) := expNegInvGlue.pos_of_pos hu
      linarith
    · obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.mp h
      have hu : 0 < d/2 := by linarith
      have HH := H (y := d/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hu]; linarith)
      change (↑(a (d/2)) : ℂ) = -↑(b (d/2)) at HH
      rw [← Complex.ofReal_neg] at HH
      have he := Complex.ofReal_injective HH
      have e : p (-(d/2)) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      simp only [a,b,e,add_zero,sub_zero] at he
      have : 0 < p (d/2) := expNegInvGlue.pos_of_pos hu
      linarith
