import OMAStatements.S_arxiv_2104_12382
import Mathlib

open Set Finset
open OMA.S_arxiv_2104_12382

namespace Arxiv210412382Proof

private noncomputable def gamma (t : ℝ) : Point :=
  ![Real.cos t, Real.sin t, 0]

private noncomputable def rVec (sgn : ℝ) (t : ℝ) : Point :=
  ![(3 / 10 : ℝ) * Real.cos t, (3 / 10 : ℝ) * Real.sin t, sgn * (4 / 10 : ℝ)]

private lemma dot_eq (u v : Point) :
    dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  unfold dot
  rw [Fin.sum_univ_three]

private lemma deriv_gamma (t : ℝ) :
    deriv gamma t = ![-Real.sin t, Real.cos t, 0] := by
  have h : HasDerivAt gamma ![-Real.sin t, Real.cos t, 0] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
    · exact hasDerivAt_const t (0 : ℝ)
  exact h.deriv

private lemma deriv_rVec (sgn t : ℝ) :
    deriv (rVec sgn) t = ![-(3 / 10 : ℝ) * Real.sin t, (3 / 10 : ℝ) * Real.cos t, 0] := by
  have h : HasDerivAt (rVec sgn) ![-(3 / 10 : ℝ) * Real.sin t, (3 / 10 : ℝ) * Real.cos t, 0] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [rVec, neg_mul] using (Real.hasDerivAt_cos t).const_mul (3 / 10 : ℝ)
    · simpa [rVec] using (Real.hasDerivAt_sin t).const_mul (3 / 10 : ℝ)
    · exact hasDerivAt_const t (sgn * (4 / 10 : ℝ))
  exact h.deriv

private lemma smooth_gamma : ContDiff ℝ ⊤ gamma := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

private lemma smooth_rVec (sgn : ℝ) : ContDiff ℝ ⊤ (rVec sgn) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const

private lemma dot_deriv_gamma (t : ℝ) : dot (deriv gamma t) (deriv gamma t) = 1 := by
  rw [deriv_gamma, dot_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [Real.sin_sq_add_cos_sq t]

private lemma dot_deriv_gamma_rVec (sgn t : ℝ) : dot (deriv gamma t) (rVec sgn t) = 0 := by
  rw [deriv_gamma, rVec, dot_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma dot_rVec (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (t : ℝ) :
    dot (rVec sgn t) (rVec sgn t) = (1 / 2 : ℝ) ^ 2 := by
  rw [rVec, dot_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [Real.sin_sq_add_cos_sq t, hsgn]

private lemma param_apply (sgn : ℝ) (t s : ℝ) :
    parametrization gamma (rVec sgn) (t, s) =
      ![(1 + (3 / 10 : ℝ) * s) * Real.cos t, (1 + (3 / 10 : ℝ) * s) * Real.sin t, s * (sgn * (4 / 10 : ℝ))] := by
  ext i
  fin_cases i <;> simp [parametrization, gamma, rVec] <;> ring

private lemma isRibbon_rVec (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    IsRibbon 1 (1 / 2) gamma (rVec sgn) := by
  have hsgn_ne : sgn ≠ 0 := by
    intro h0; rw [h0] at hsgn; norm_num at hsgn
  refine
    { smooth := smooth_rVec sgn
      embedded := ?_
      compact := ?_
      regular := ?_
      transverse := ?_
      constantWidth := ?_
      flat := ?_
      nonplanar := ?_ }
  · intro ⟨t₁, s₁⟩ h₁ ⟨t₂, s₂⟩ h₂ heq
    rw [param_apply, param_apply] at heq
    have h2 := congr_fun heq 2
    have h0 := congr_fun heq 0
    have h1 := congr_fun heq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hs : s₁ = s₂ := by
      have hmul : sgn * (4 / 10 : ℝ) ≠ 0 := mul_ne_zero hsgn_ne (by norm_num)
      exact mul_right_cancel₀ hmul h2
    subst hs
    have hrad : (1 + (3 / 10 : ℝ) * s₁) ≠ 0 := by
      have hs1 : s₁ ∈ Icc (-1 : ℝ) 1 := h₁.2
      linarith [hs1.1, hs1.2]
    have hcos : Real.cos t₁ = Real.cos t₂ := mul_left_cancel₀ hrad h0
    have ht1 : t₁ ∈ Icc (0 : ℝ) Real.pi := ⟨h₁.1.1, h₁.1.2.trans (by linarith [Real.pi_gt_three])⟩
    have ht2 : t₂ ∈ Icc (0 : ℝ) Real.pi := ⟨h₂.1.1, h₂.1.2.trans (by linarith [Real.pi_gt_three])⟩
    have ht : t₁ = t₂ := Real.injOn_cos ht1 ht2 hcos
    exact Prod.ext ht rfl
  · unfold surface strip
    have hcont : Continuous (parametrization gamma (rVec sgn)) := by
      unfold parametrization
      exact (smooth_gamma.continuous.comp continuous_fst).add
        (continuous_snd.smul ((smooth_rVec sgn).continuous.comp continuous_fst))
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  · intro t _ s hs ⟨a, ha⟩
    rw [deriv_gamma, deriv_rVec, rVec] at ha
    have h2 := congr_fun ha 2
    have h0 := congr_fun ha 0
    have h1 := congr_fun ha 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at h0 h1 h2
    have ha0 : a = 0 := by
      have hmul : sgn * (4 / 10 : ℝ) ≠ 0 := mul_ne_zero hsgn_ne (by norm_num)
      exact (mul_eq_zero.mp h2.symm).resolve_right hmul
    rw [ha0, zero_mul] at h0 h1
    have hrad : (1 + (3 / 10 : ℝ) * s) ≠ 0 := by linarith [hs.1, hs.2]
    have hsin : Real.sin t = 0 := by
      have : -(1 + (3 / 10 : ℝ) * s) * Real.sin t = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hrad)
    have hcos : Real.cos t = 0 := by
      have : (1 + (3 / 10 : ℝ) * s) * Real.cos t = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hrad
    nlinarith [Real.sin_sq_add_cos_sq t]
  · intro t _
    unfold spanSq
    rw [dot_rVec sgn hsgn t, dot_deriv_gamma_rVec sgn t, dot_deriv_gamma t]
    norm_num
  · intro t _
    unfold spanSq
    rw [dot_rVec sgn hsgn t, dot_deriv_gamma_rVec sgn t, dot_deriv_gamma t]
    norm_num
  · intro t _
    rw [deriv_gamma, rVec, deriv_rVec, triple]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · intro J K hJ_open hJ_ne hJ_sub hK_open hK_ne hK_sub n c hplane
    obtain ⟨t₀, ht₀⟩ := hJ_ne
    obtain ⟨s₀, hs₀⟩ := hK_ne
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hK_open s₀ hs₀
    let s₁ : ℝ := s₀ + δ / 2
    have hs₁ : s₁ ∈ K := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [s₁]
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith)
    have hlin : ∀ t ∈ J, (3 / 10 : ℝ) * (n 0 * Real.cos t + n 1 * Real.sin t) + n 2 * (sgn * (4 / 10 : ℝ)) = 0 := by
      intro t ht
      have hp0 := hplane t ht s₀ hs₀
      have hp1 := hplane t ht s₁ hs₁
      rw [param_apply, dot_eq] at hp0 hp1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp0 hp1
      have hdiff : (s₁ - s₀) * ((3 / 10 : ℝ) * (n 0 * Real.cos t + n 1 * Real.sin t) +
          n 2 * (sgn * (4 / 10 : ℝ))) = 0 := by linarith
      have hsne : s₁ - s₀ ≠ 0 := by dsimp [s₁]; linarith
      exact (mul_eq_zero.mp hdiff).resolve_left hsne
    let g : ℝ → ℝ := fun t => (3 / 10 : ℝ) * (n 0 * Real.cos t + n 1 * Real.sin t) + n 2 * (sgn * (4 / 10 : ℝ))
    have hdg_all : ∀ t : ℝ, HasDerivAt g ((3 / 10 : ℝ) * (-n 0 * Real.sin t + n 1 * Real.cos t)) t := by
      intro t
      have h1 : HasDerivAt (fun x => n 0 * Real.cos x + n 1 * Real.sin x)
          (n 0 * (-Real.sin t) + n 1 * Real.cos t) t :=
        ((Real.hasDerivAt_cos t).const_mul (n 0)).add ((Real.hasDerivAt_sin t).const_mul (n 1))
      have h2 := (h1.const_mul (3 / 10 : ℝ)).add (hasDerivAt_const t (n 2 * (sgn * (4 / 10 : ℝ))))
      exact h2.congr_deriv (by ring)
    have hg0 : g =ᶠ[nhds t₀] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (hJ_open.mem_nhds ht₀) hlin
    have hdg1_zero : deriv g t₀ = 0 := by
      rw [hg0.deriv_eq, deriv_const]
    have hlin1 : -n 0 * Real.sin t₀ + n 1 * Real.cos t₀ = 0 := by
      have := (hdg_all t₀).deriv.symm.trans hdg1_zero
      linarith
    have hdg1_ev : (fun t => (3 / 10 : ℝ) * (-n 0 * Real.sin t + n 1 * Real.cos t)) =ᶠ[nhds t₀]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hg0.eventually_nhds] with t hgt
      have hgt' : g =ᶠ[nhds t] (fun _ => (0 : ℝ)) := hgt
      rw [← (hdg_all t).deriv, hgt'.deriv_eq, deriv_const]
    have hdg2 : HasDerivAt (fun t => (3 / 10 : ℝ) * (-n 0 * Real.sin t + n 1 * Real.cos t))
        ((3 / 10 : ℝ) * (-n 0 * Real.cos t₀ - n 1 * Real.sin t₀)) t₀ := by
      have h1 : HasDerivAt (fun t => -n 0 * Real.sin t + n 1 * Real.cos t)
          (-n 0 * Real.cos t₀ + n 1 * (-Real.sin t₀)) t₀ :=
        ((Real.hasDerivAt_sin t₀).const_mul (-n 0)).add ((Real.hasDerivAt_cos t₀).const_mul (n 1))
      exact (h1.const_mul (3 / 10 : ℝ)).congr_deriv (by ring)
    have hdg2_zero : deriv (fun t => (3 / 10 : ℝ) * (-n 0 * Real.sin t + n 1 * Real.cos t)) t₀ = 0 := by
      rw [hdg1_ev.deriv_eq, deriv_const]
    have hlin2 : n 0 * Real.cos t₀ + n 1 * Real.sin t₀ = 0 := by
      have := hdg2.deriv.symm.trans hdg2_zero
      linarith
    have hn0 : n 0 = 0 := by
      have hsq := Real.sin_sq_add_cos_sq t₀
      have hcomb : n 0 * (Real.sin t₀ ^ 2 + Real.cos t₀ ^ 2) = 0 := by
        calc
          n 0 * (Real.sin t₀ ^ 2 + Real.cos t₀ ^ 2)
              = Real.cos t₀ * (n 0 * Real.cos t₀ + n 1 * Real.sin t₀) -
                  Real.sin t₀ * (-n 0 * Real.sin t₀ + n 1 * Real.cos t₀) := by ring
          _ = 0 := by rw [hlin2, hlin1]; ring
      rw [hsq, mul_one] at hcomb
      exact hcomb
    have hn1 : n 1 = 0 := by
      have hsq := Real.sin_sq_add_cos_sq t₀
      have hcomb : n 1 * (Real.sin t₀ ^ 2 + Real.cos t₀ ^ 2) = 0 := by
        calc
          n 1 * (Real.sin t₀ ^ 2 + Real.cos t₀ ^ 2)
              = Real.sin t₀ * (n 0 * Real.cos t₀ + n 1 * Real.sin t₀) +
                  Real.cos t₀ * (-n 0 * Real.sin t₀ + n 1 * Real.cos t₀) := by ring
          _ = 0 := by rw [hlin2, hlin1]; ring
      rw [hsq, mul_one] at hcomb
      exact hcomb
    have hn2 : n 2 = 0 := by
      have h0 := hlin t₀ ht₀
      rw [hn0, hn1] at h0
      have hmul : sgn * (4 / 10 : ℝ) ≠ 0 := mul_ne_zero hsgn_ne (by norm_num)
      have h20 : n 2 * (sgn * (4 / 10 : ℝ)) = 0 := by linarith
      exact (mul_eq_zero.mp h20).resolve_right hmul
    ext i
    fin_cases i
    · exact hn0
    · exact hn1
    · exact hn2

private lemma rulingAngle_rVec (sgn t : ℝ) :
    rulingAngle (deriv gamma t) (rVec sgn t) = Real.pi / 2 := by
  unfold rulingAngle
  rw [dot_deriv_gamma_rVec sgn t, zero_div, Real.arccos_zero]

private lemma surfaces_ne :
    surface 1 gamma (rVec 1) ≠ surface 1 gamma (rVec (-1)) := by
  intro heq
  have hmem0 : parametrization gamma (rVec 1) (0, 1) ∈ surface 1 gamma (rVec 1) :=
    ⟨(0, 1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  rw [heq] at hmem0
  rcases hmem0 with ⟨⟨t, s⟩, _, hpt⟩
  rw [param_apply, param_apply] at hpt
  have h0 := congr_fun hpt 0
  have h1 := congr_fun hpt 1
  have h2 := congr_fun hpt 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_zero, Real.sin_zero] at h0 h1 h2
  have hs : s = -1 := by linarith
  rw [hs] at h0 h1
  have hsq : ((1 + (3 / 10 : ℝ) * (-1)) * Real.cos t) ^ 2 +
      ((1 + (3 / 10 : ℝ) * (-1)) * Real.sin t) ^ 2 =
      ((1 + (3 / 10 : ℝ) * 1) * 1) ^ 2 + ((1 + (3 / 10 : ℝ) * 1) * 0) ^ 2 := by
    rw [h0, h1]
  nlinarith [Real.sin_sq_add_cos_sq t]

end Arxiv210412382Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_12382.main) := by
  intro hdet
  have h := hdet 1 (1 / 2) (by norm_num) (by norm_num)
    Arxiv210412382Proof.gamma (fun _ => Real.pi / 2)
    Arxiv210412382Proof.smooth_gamma
    (fun t _ h0 => by
      have h1 := Arxiv210412382Proof.dot_deriv_gamma t
      rw [h0] at h1
      simp [OMA.S_arxiv_2104_12382.dot] at h1)
    (fun _ _ => ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (Arxiv210412382Proof.rVec 1) (Arxiv210412382Proof.rVec (-1))
    (Arxiv210412382Proof.isRibbon_rVec 1 (by norm_num))
    (Arxiv210412382Proof.isRibbon_rVec (-1) (by norm_num))
    (fun t _ => Arxiv210412382Proof.rulingAngle_rVec 1 t)
    (fun t _ => Arxiv210412382Proof.rulingAngle_rVec (-1) t)
  exact Arxiv210412382Proof.surfaces_ne h
