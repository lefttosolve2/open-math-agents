import OMAStatements.S_arxiv_2104_12382

/-!
# Counterexample to Ruled-Structure Determination (`arXiv:2104.12382`)

We disprove `OMA.S_arxiv_2104_12382.Determination` using the circular arc
`γ(t) = (cos t, sin t, 0)` on `[0, 1]` with constant ruling angle `π / 2` and
width `w = 1`, together with the two opposite conical ribbons
`r₀(t) = (-3/5 cos t, -3/5 sin t, 4/5)` and `r₁(t) = (-3/5 cos t, -3/5 sin t, -4/5)`.
Both satisfy `IsRibbon 1 1 γ r_i` and have ruling angle `π / 2`, yet their
surfaces are distinct since `(2/5, 0, 4/5)` lies in `surface 1 γ r₀` (at `(0, 1)`)
and not in `surface 1 γ r₁`.
-/

namespace OMA.S_arxiv_2104_12382

open Set

private noncomputable def arc (t : ℝ) : Point := ![Real.cos t, Real.sin t, 0]

private noncomputable def coneRuling (c t : ℝ) : Point :=
  ![-(3 / 5 : ℝ) * Real.cos t, -(3 / 5 : ℝ) * Real.sin t, c]

private lemma contDiff_arc : ContDiff ℝ ⊤ arc := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

private lemma contDiff_coneRuling (c : ℝ) : ContDiff ℝ ⊤ (coneRuling c) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const

private lemma hasDerivAt_arc (t : ℝ) :
    HasDerivAt arc ![-Real.sin t, Real.cos t, 0] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [arc] using Real.hasDerivAt_cos t
  · simpa [arc] using Real.hasDerivAt_sin t
  · simpa [arc] using hasDerivAt_const t (0 : ℝ)

private lemma deriv_arc (t : ℝ) : deriv arc t = ![-Real.sin t, Real.cos t, 0] :=
  (hasDerivAt_arc t).deriv

private lemma hasDerivAt_coneRuling (c t : ℝ) :
    HasDerivAt (coneRuling c) ![(3 / 5 : ℝ) * Real.sin t, -(3 / 5 : ℝ) * Real.cos t, 0] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [coneRuling, neg_mul] using (Real.hasDerivAt_cos t).const_mul (-(3 / 5 : ℝ))
  · simpa [coneRuling, neg_mul] using (Real.hasDerivAt_sin t).const_mul (-(3 / 5 : ℝ))
  · simpa [coneRuling] using hasDerivAt_const t c

private lemma deriv_coneRuling (c t : ℝ) :
    deriv (coneRuling c) t = ![(3 / 5 : ℝ) * Real.sin t, -(3 / 5 : ℝ) * Real.cos t, 0] :=
  (hasDerivAt_coneRuling c t).deriv

private lemma dot_arc_deriv (t : ℝ) : dot (deriv arc t) (deriv arc t) = 1 := by
  rw [deriv_arc]
  simp only [dot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linarith [Real.sin_sq_add_cos_sq t]

private lemma deriv_arc_ne_zero (t : ℝ) : deriv arc t ≠ 0 := by
  intro h
  have h0 : dot (deriv arc t) (deriv arc t) = 0 := by simp [dot, h]
  linarith [dot_arc_deriv t]

private lemma dot_arc_deriv_coneRuling (c t : ℝ) :
    dot (deriv arc t) (coneRuling c t) = 0 := by
  rw [deriv_arc]
  simp only [coneRuling, dot, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma dot_coneRuling {c : ℝ} (hc : c ^ 2 = 16 / 25) (t : ℝ) :
    dot (coneRuling c t) (coneRuling c t) = 1 := by
  simp only [coneRuling, dot, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [Real.sin_sq_add_cos_sq t]

private lemma spanSq_coneRuling {c : ℝ} (hc : c ^ 2 = 16 / 25) (t : ℝ) :
    spanSq (deriv arc t) (coneRuling c t) = 1 := by
  rw [spanSq, dot_coneRuling hc t, dot_arc_deriv_coneRuling c t, dot_arc_deriv t]
  norm_num

private lemma rulingAngle_coneRuling (c t : ℝ) :
    rulingAngle (deriv arc t) (coneRuling c t) = Real.pi / 2 := by
  rw [rulingAngle, dot_arc_deriv_coneRuling c t]
  simp

private lemma isRibbon_coneRuling {c : ℝ} (hc : c ^ 2 = 16 / 25) :
    IsRibbon 1 1 arc (coneRuling c) where
  smooth := contDiff_coneRuling c
  embedded := by
    intro p hp q hq heq
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0] at hc
      norm_num at hc
    have h2 := congrFun heq 2
    simp only [parametrization, arc, coneRuling, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val] at h2
    have hs : p.2 = q.2 := mul_right_cancel₀ hc_ne (by linarith)
    have h0 := congrFun heq 0
    simp only [parametrization, arc, coneRuling, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero] at h0
    rw [hs] at h0
    have hs_mem : q.2 ∈ Icc (-1 : ℝ) 1 := hq.2
    have hfac_pos : 0 < 1 - (3 / 5 : ℝ) * q.2 := by linarith [hs_mem.1, hs_mem.2]
    have hcos : Real.cos p.1 = Real.cos q.1 := by nlinarith
    have hp1 : p.1 ∈ Icc 0 Real.pi := ⟨hp.1.1, le_trans hp.1.2 (by linarith [Real.pi_gt_three])⟩
    have hq1 : q.1 ∈ Icc 0 Real.pi := ⟨hq.1.1, le_trans hq.1.2 (by linarith [Real.pi_gt_three])⟩
    have ht : p.1 = q.1 := Real.injOn_cos hp1 hq1 hcos
    exact Prod.ext ht hs
  compact := by
    have hstrip : IsCompact (strip 1) := isCompact_Icc.prod isCompact_Icc
    have hcont : Continuous (parametrization arc (coneRuling c)) :=
      (contDiff_arc.continuous.comp continuous_fst).add
        (continuous_snd.smul ((contDiff_coneRuling c).continuous.comp continuous_fst))
    exact hstrip.image hcont
  regular := by
    rintro t _ s hs ⟨a, ha⟩
    have h2 := congrFun ha 2
    rw [deriv_arc, deriv_coneRuling] at h2
    simp only [coneRuling, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val] at h2
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0] at hc
      norm_num at hc
    have ha0 : a = 0 := (mul_eq_zero.mp (by linarith : a * c = 0)).resolve_right hc_ne
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    rw [deriv_arc, deriv_coneRuling, ha0] at h0 h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hfac : 0 < 1 - (3 / 5 : ℝ) * s := by linarith [hs.1, hs.2]
    have hsin : Real.sin t = 0 := by nlinarith
    have hcos : Real.cos t = 0 := by nlinarith
    nlinarith [Real.sin_sq_add_cos_sq t]
  transverse := fun t _ => by rw [spanSq_coneRuling hc t]; norm_num
  constantWidth := fun t _ => by rw [spanSq_coneRuling hc t]; norm_num
  flat := fun t _ => by
    rw [deriv_arc, deriv_coneRuling]
    simp only [triple, coneRuling, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  nonplanar := by
    intro J K hJ hJne _ hK hKne _ n d hconst
    obtain ⟨s₀, hs₀⟩ := hKne
    obtain ⟨ε, hε, hballK⟩ := Metric.isOpen_iff.mp hK s₀ hs₀
    let s₁ := s₀ + ε / 2
    have hs₁ : s₁ ∈ K := hballK (by simp [s₁, abs_of_pos hε]; linarith)
    have hr_zero : ∀ t ∈ J, dot n (coneRuling c t) = 0 := by
      intro t ht
      have he₀ := hconst t ht s₀ hs₀
      have he₁ := hconst t ht s₁ hs₁
      have hdiff : (s₁ - s₀) * dot n (coneRuling c t) = 0 := by
        simp only [dot, parametrization, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at he₀ he₁ ⊢
        linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (by simp [s₁]; linarith)
    have harc_const : ∀ t ∈ J, n 0 * Real.cos t + n 1 * Real.sin t = d := by
      intro t ht
      have he₀ := hconst t ht s₀ hs₀
      have hr₀ := hr_zero t ht
      simp only [dot, parametrization, arc, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he₀ hr₀ ⊢
      linear_combination he₀ - s₀ * hr₀
    obtain ⟨t₀, ht₀⟩ := hJne
    let f : ℝ → ℝ := fun t => n 0 * Real.cos t + n 1 * Real.sin t
    let f' : ℝ → ℝ := fun t => -(n 0 * Real.sin t) + n 1 * Real.cos t
    have hderiv_f : ∀ t : ℝ, HasDerivAt f (f' t) t := by
      intro t
      exact (((Real.hasDerivAt_cos t).const_mul (n 0)).fun_add
        ((Real.hasDerivAt_sin t).const_mul (n 1))).congr_deriv (by simp [f'])
    have hderiv_f' : ∀ t : ℝ, HasDerivAt f' (-f t) t := by
      intro t
      exact ((((Real.hasDerivAt_sin t).const_mul (n 0)).neg).fun_add
        ((Real.hasDerivAt_cos t).const_mul (n 1))).congr_deriv (by simp [f]; ring)
    have hnhds : J ∈ nhds t₀ := hJ.mem_nhds ht₀
    have hf_ev : f =ᶠ[nhds t₀] fun _ => d :=
      Filter.eventually_of_mem hnhds fun t ht => harc_const t ht
    have hf'_ev : f' =ᶠ[nhds t₀] fun _ => (0 : ℝ) := by
      filter_upwards [hf_ev.deriv] with t ht
      rw [← (hderiv_f t).deriv, ht, deriv_const']
    have hf'0 : f' t₀ = 0 := hf'_ev.eq_of_nhds
    have hf''_ev : (fun t => -f t) =ᶠ[nhds t₀] fun _ => (0 : ℝ) := by
      filter_upwards [hf'_ev.deriv] with t ht
      rw [← (hderiv_f' t).deriv, ht, deriv_const']
    have hf0 : f t₀ = 0 := by
      have := hf''_ev.eq_of_nhds
      linarith
    have hd0 : d = 0 := by
      have := harc_const t₀ ht₀
      change f t₀ = d at this
      linarith
    have hn01 : n 0 = 0 ∧ n 1 = 0 := by
      have hsq : (n 0) ^ 2 + (n 1) ^ 2 = (f t₀) ^ 2 + (f' t₀) ^ 2 := by
        simp only [f, f']
        have hsincos := Real.sin_sq_add_cos_sq t₀
        nlinarith
      rw [hf0, hf'0] at hsq
      have h0sq : (n 0) ^ 2 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
      have h1sq : (n 1) ^ 2 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
      exact ⟨sq_eq_zero_iff.mp h0sq, sq_eq_zero_iff.mp h1sq⟩
    have hn2 : n 2 = 0 := by
      have hr₀ := hr_zero t₀ ht₀
      simp only [dot, coneRuling, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hr₀
      rw [hn01.1, hn01.2] at hr₀
      have hc_ne : c ≠ 0 := by
        intro h0
        rw [h0] at hc
        norm_num at hc
      have hmul : n 2 * c = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hc_ne
    ext i
    fin_cases i
    · exact hn01.1
    · exact hn01.2
    · exact hn2

private lemma disproof_aux : ¬ (type_of% @OMA.S_arxiv_2104_12382.main) := by
  intro hdet
  have hsurf := hdet 1 1 (by norm_num) (by norm_num) arc (fun _ => Real.pi / 2)
    contDiff_arc (fun t _ => deriv_arc_ne_zero t)
    (fun _ _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (coneRuling (4 / 5)) (coneRuling (-(4 / 5)))
    (isRibbon_coneRuling (by norm_num))
    (isRibbon_coneRuling (by norm_num))
    (fun t _ => rulingAngle_coneRuling (4 / 5) t)
    (fun t _ => rulingAngle_coneRuling (-(4 / 5)) t)
  have hmem0 : ![((2 / 5 : ℝ)), 0, 4 / 5] ∈ surface 1 arc (coneRuling (4 / 5)) := by
    refine ⟨(0, 1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    ext i
    fin_cases i <;> (simp [parametrization, arc, coneRuling]; try norm_num)
  rw [hsurf] at hmem0
  rcases hmem0 with ⟨⟨t, s⟩, hts, heq⟩
  have h2 := congrFun heq 2
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  simp only [parametrization, arc, coneRuling, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have hs : s = -1 := by linarith
  rw [hs] at h0 h1
  have hcos : Real.cos t = 1 / 4 := by linarith
  have hsin : Real.sin t = 0 := by linarith
  nlinarith [Real.sin_sq_add_cos_sq t]

end OMA.S_arxiv_2104_12382

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_12382.main) :=
  OMA.S_arxiv_2104_12382.disproof_aux
