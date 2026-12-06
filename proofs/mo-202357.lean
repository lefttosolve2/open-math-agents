import OMAStatements.S_mo_202357
import Mathlib.Tactic

/-!
# Proof of mo-202357

Proves `OMA.S_mo_202357.main` by differentiating under the integral sign using
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` on the compact
product `Metric.closedBall z₀ 1 ×ˢ Set.Icc (0:ℝ) 1`, combining the pulled-back
closedness relations `ds B - dr A = dt C` and `ds Q - dr P = 0`, and applying
the Fundamental Theorem of Calculus to `dt C` with `C s r 1 = C s r 0`.
-/

namespace OMA.Proof.mo_202357

open OMA.S_mo_202357

private lemma reg_hasDerivAt_s {f : Coeff} (hf : Reg f) (s r t : ℝ) :
    HasDerivAt (fun z => f z r t) (fderiv ℝ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (s, r, t) (1, 0, 0)) s := by
  have hdiff : Differentiable ℝ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) :=
    (contDiff_one_iff_fderiv.mp hf).1
  have hline : HasDerivAt (fun z : ℝ => (z, r, t)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id' s).prodMk ((hasDerivAt_const s r).prodMk (hasDerivAt_const s t))
  exact (hdiff (s, r, t)).hasFDerivAt.comp_hasDerivAt s hline

private lemma reg_hasDerivAt_r {f : Coeff} (hf : Reg f) (s r t : ℝ) :
    HasDerivAt (fun z => f s z t) (fderiv ℝ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (s, r, t) (0, 1, 0)) r := by
  have hdiff : Differentiable ℝ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) :=
    (contDiff_one_iff_fderiv.mp hf).1
  have hline : HasDerivAt (fun z : ℝ => (s, z, t)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) r :=
    (hasDerivAt_const r s).prodMk ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))
  exact (hdiff (s, r, t)).hasFDerivAt.comp_hasDerivAt r hline

private lemma reg_hasDerivAt_t {f : Coeff} (hf : Reg f) (s r t : ℝ) :
    HasDerivAt (f s r) (fderiv ℝ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (s, r, t) (0, 0, 1)) t := by
  have hdiff : Differentiable ℝ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) :=
    (contDiff_one_iff_fderiv.mp hf).1
  have hline : HasDerivAt (fun z : ℝ => (s, r, z)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))
  exact (hdiff (s, r, t)).hasFDerivAt.comp_hasDerivAt t hline

private lemma reg_continuous {f : Coeff} (hf : Reg f) :
    Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) :=
  hf.continuous

private lemma reg_ds_continuous {f : Coeff} (hf : Reg f) :
    Continuous (fun p : ℝ × ℝ × ℝ => ds f p.1 p.2.1 p.2.2) := by
  have hcont : Continuous (fderiv ℝ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :=
    (contDiff_one_iff_fderiv.mp hf).2
  have heq : (fun p : ℝ × ℝ × ℝ => ds f p.1 p.2.1 p.2.2) =
      fun p => fderiv ℝ (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2) p (1, 0, 0) := by
    funext p
    exact (reg_hasDerivAt_s hf p.1 p.2.1 p.2.2).deriv
  rw [heq]
  exact hcont.clm_apply continuous_const

private lemma reg_dr_continuous {f : Coeff} (hf : Reg f) :
    Continuous (fun p : ℝ × ℝ × ℝ => dr f p.1 p.2.1 p.2.2) := by
  have hcont : Continuous (fderiv ℝ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :=
    (contDiff_one_iff_fderiv.mp hf).2
  have heq : (fun p : ℝ × ℝ × ℝ => dr f p.1 p.2.1 p.2.2) =
      fun p => fderiv ℝ (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2) p (0, 1, 0) := by
    funext p
    exact (reg_hasDerivAt_r hf p.1 p.2.1 p.2.2).deriv
  rw [heq]
  exact hcont.clm_apply continuous_const

private lemma reg_dt_continuous {f : Coeff} (hf : Reg f) :
    Continuous (fun p : ℝ × ℝ × ℝ => dt f p.1 p.2.1 p.2.2) := by
  have hcont : Continuous (fderiv ℝ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :=
    (contDiff_one_iff_fderiv.mp hf).2
  have heq : (fun p : ℝ × ℝ × ℝ => dt f p.1 p.2.1 p.2.2) =
      fun p => fderiv ℝ (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2) p (0, 0, 1) := by
    funext p
    exact (reg_hasDerivAt_t hf p.1 p.2.1 p.2.2).deriv
  rw [heq]
  exact hcont.clm_apply continuous_const

private lemma leibniz_interval_deriv
    (G Gx : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hGx_cont : Continuous (fun p : ℝ × ℝ => Gx p.1 p.2))
    (hG_deriv : ∀ z t, HasDerivAt (fun w => G w t) (Gx z t) z)
    (z₀ : ℝ) :
    HasDerivAt (fun z => ∫ t in (0:ℝ)..1, G z t) (∫ t in (0:ℝ)..1, Gx z₀ t) z₀ := by
  have hK : IsCompact (Metric.closedBall z₀ 1 ×ˢ Set.Icc (0:ℝ) 1) :=
    (isCompact_closedBall z₀ 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hGx_cont.continuousOn
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall fun z =>
      (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    ((hGx_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht z hz => by
      have htIcc : t ∈ Set.Icc (0:ℝ) 1 := by
        have ht' : t ∈ Set.uIcc (0:ℝ) 1 := Set.uIoc_subset_uIcc ht
        simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using ht'
      exact hM (z, t) ⟨hz, htIcc⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume 0 1)
    (Filter.Eventually.of_forall fun t _ z _ => hG_deriv z t)
  exact hres.2

end OMA.Proof.mo_202357

open OMA.Proof.mo_202357 OMA.S_mo_202357 in
theorem OMA.solution : type_of% @OMA.S_mo_202357.main := by
  intro A B C P Q hA hB hC hP hQ hrel1 hrel2 hper s r
  have hderiv1 : HasDerivAt (fun z => ∫ t in (0:ℝ)..1, B z r t - Q z r t)
      (∫ t in (0:ℝ)..1, ds B s r t - ds Q s r t) s := by
    refine leibniz_interval_deriv (fun z t => B z r t - Q z r t) (fun z t => ds B z r t - ds Q z r t)
      ?_ ?_ ?_ s
    · exact ((reg_continuous hB).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).sub
        ((reg_continuous hQ).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    · exact ((reg_ds_continuous hB).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).sub
        ((reg_ds_continuous hQ).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    · intro z t
      have hb := reg_hasDerivAt_s hB z r t
      have hq := reg_hasDerivAt_s hQ z r t
      change HasDerivAt (fun w => B w r t - Q w r t)
        (deriv (fun w => B w r t) z - deriv (fun w => Q w r t) z) z
      rw [hb.deriv, hq.deriv]
      exact hb.sub hq
  have hderiv2 : HasDerivAt (fun z => ∫ t in (0:ℝ)..1, A s z t - P s z t)
      (∫ t in (0:ℝ)..1, dr A s r t - dr P s r t) r := by
    refine leibniz_interval_deriv (fun z t => A s z t - P s z t) (fun z t => dr A s z t - dr P s z t)
      ?_ ?_ ?_ r
    · exact ((reg_continuous hA).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).sub
        ((reg_continuous hP).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    · exact ((reg_dr_continuous hA).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).sub
        ((reg_dr_continuous hP).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    · intro z t
      have ha := reg_hasDerivAt_r hA s z t
      have hp := reg_hasDerivAt_r hP s z t
      change HasDerivAt (fun w => A s w t - P s w t)
        (deriv (fun w => A s w t) z - deriv (fun w => P s w t) z) z
      rw [ha.deriv, hp.deriv]
      exact ha.sub hp
  rw [hderiv1.deriv, hderiv2.deriv]
  have hint1 : IntervalIntegrable (fun t => ds B s r t - ds Q s r t) MeasureTheory.volume 0 1 :=
    (((reg_ds_continuous hB).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub
      ((reg_ds_continuous hQ).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t => dr A s r t - dr P s r t) MeasureTheory.volume 0 1 :=
    (((reg_dr_continuous hA).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub
      ((reg_dr_continuous hP).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hcongr : (fun t => (ds B s r t - ds Q s r t) - (dr A s r t - dr P s r t)) =
      fun t => dt C s r t := by
    funext t
    have h1 := hrel1 s r t
    have h2 := hrel2 s r t
    linarith
  rw [hcongr]
  have hftc : ∫ t in (0:ℝ)..1, dt C s r t = C s r 1 - C s r 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      have hc := reg_hasDerivAt_t hC s r t
      change HasDerivAt (C s r) (deriv (C s r) t) t
      rw [hc.deriv]
      exact hc
    · exact ((reg_dt_continuous hC).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
  rw [hftc, hper s r, sub_self]
