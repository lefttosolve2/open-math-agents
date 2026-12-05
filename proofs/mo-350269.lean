import OMAStatements.S_mo_350269
import Mathlib
open MeasureTheory Set OMA.S_mo_350269
open scoped Topology

private theorem detect {n : ℕ} {D : Set (E n)} (hD : IsOpen D) {g : E n → ℝ} (hg : ContinuousOn g D)
    (hi : ∀ f, Test D f → IntegrableOn (fun y => g y * f y) D ∧ 0 ≤ ∫ y in D, g y * f y) : ∀ y ∈ D, 0 ≤ g y := by
  intro y hy
  by_contra! hn
  have hnh : {z | g z < 0} ∩ D ∈ 𝓝 y := by
    have hh := (hg y hy).continuousAt (hD.mem_nhds hy)
    exact Filter.inter_mem (hh (Iio_mem_nhds hn)) (hD.mem_nhds hy)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnh
  let f : E n → ℝ := fun z => max 0 (r / 2 - dist z y)
  have hf : Test D f := by
    refine ⟨continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)), fun z => le_max_left _ _, Metric.closedBall y (r / 2), isCompact_closedBall _ _, ?_, ?_⟩
    · intro z hz
      exact (hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)))).2
    · intro z hz
      exact max_eq_left (by have := not_le.mp (mt Metric.mem_closedBall.mpr hz); linarith)
  obtain ⟨hfi, hfpos⟩ := hi f hf
  let a : E n → ℝ := fun z => -(g z * f z)
  have han : ∀ z, 0 ≤ a z := by
    intro z
    by_cases hz : z ∈ Metric.ball y r
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hball hz).1.le (hf.2.1 z))
    · have hz' : r ≤ dist z y := not_lt.mp (mt Metric.mem_ball.mpr hz)
      have hh : f z = 0 := max_eq_left (by linarith)
      simp [a, hh]
  have hsupp : Metric.ball y (r / 2) ⊆ Function.support a ∩ D := by
    intro z hz
    have hz' := Metric.mem_ball.mp hz
    have hh := hball (Metric.mem_ball.mpr (show dist z y < r by linarith))
    refine ⟨?_, hh.2⟩
    have hp : 0 < f z := lt_max_of_lt_right (by linarith)
    exact neg_ne_zero.mpr (mul_ne_zero (ne_of_lt hh.1) (ne_of_gt hp))
  have hμ := (Metric.isOpen_ball.measure_pos (volume : Measure (E n)) ⟨y, Metric.mem_ball_self (by linarith)⟩ : 0 < volume (Metric.ball y (r / 2)))
  have hpos : 0 < ∫ z in D, a z := (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall han) hfi.neg).mpr (lt_of_lt_of_le hμ (measure_mono hsupp))
  simp only [a, integral_neg] at hpos
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_350269.main := by
  intro n hn D ho hb s c hs hs' hc cmp cmpG k hk hsol x hx y hy t ht
  let zero : E n → ℝ → ℝ := fun _ _ => 0
  have zr : Regular zero := ⟨continuous_const, fun T hT => ⟨0, fun _ _ _ => by simp [zero]⟩⟩
  have zh (B : Set (E n)) : Heat s c B zero := by
    intro x hx τ hτ
    have he : integrand s (fun _ : E n => 0) x = 0 := by funext z; simp [integrand]
    simp only [zero,he,Pi.zero_apply,integral_zero,mul_zero]
    exact ⟨integrable_zero _ _ _, hasDerivAt_const _ _⟩
  have hcmp (f) (hf : Test D f) : IntegrableOn (fun y => k x y t * f y) D ∧ IntegrableOn (fun y => free s x y t * f y) D ∧ 0 ≤ (∫ y in D, k x y t * f y) ∧ (∫ y in D, k x y t * f y) ≤ ∫ y in D, free s x y t * f y := by
    obtain ⟨u,v,ur,vr,uh,vh,hi,he,hur,hvr⟩ := hsol f hf
    have up := cmp zero u zr ur (zh D) uh (fun z => by simpa [zero,(hi z).1] using hf.2.1 z) (fun z hz τ hτ => by simp [zero,he z hz τ hτ])
    have vp := cmpG zero v zr vr (zh univ) vh (fun z => by simpa [zero,(hi z).2] using hf.2.1 z) (fun z hz => (hz (mem_univ z)).elim)
    have uv := cmp u v ur vr uh (fun z _ => vh z (mem_univ z)) (fun z => by simp [(hi z).1,(hi z).2]) (fun z hz τ hτ => by rw [he z hz τ hτ]; exact vp z (mem_univ z) τ hτ)
    obtain ⟨h1,h2,h3⟩ := hur x hx t ht
    exact ⟨h1,h2,h3 ▸ up x hx t ht, by rw [← h3, ← hvr x hx t ht]; exact uv x hx t ht⟩
  obtain ⟨kd,kg⟩ := hk x hx t ht
  refine ⟨detect ho kd (fun f hf => ⟨(hcmp f hf).1, (hcmp f hf).2.2.1⟩) y hy, sub_nonneg.mp (detect ho (kg.sub kd) (fun f hf => ?_) y hy)⟩
  obtain ⟨h1,h2,h3,h4⟩ := hcmp f hf
  simp only [Pi.sub_apply, sub_mul]
  exact ⟨h2.sub h1, by rw [integral_sub h2 h1]; exact sub_nonneg.mpr h4⟩
