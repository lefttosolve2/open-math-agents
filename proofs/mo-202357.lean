import OMAStatements.S_mo_202357
import Mathlib
open OMA.S_mo_202357 Set Filter MeasureTheory
private theorem diffint (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (x : ℝ) : deriv (fun z => ∫ t in (0:ℝ)..1, f (z,t)) x = ∫ t in (0:ℝ)..1, deriv (fun z => f (z,t)) x := by
 let g := fun p : ℝ × ℝ => fderiv ℝ f p (1,0)
 have hg : Continuous g := (hf.continuous_fderiv (by decide)).clm_apply continuous_const
 have hd (z t : ℝ) : HasDerivAt (fun y => f (y,t)) (g (z,t)) z := by
  convert (hf.differentiable (by decide) (z,t)).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z t)) using 1 <;> rfl
 obtain ⟨M,hM⟩ := ((isCompact_Icc (α := ℝ)).prod (isCompact_Icc (α := ℝ))).exists_bound_of_continuousOn (f := g) hg.continuousOn (s := (Icc (x-1) (x+1)) ×ˢ Icc 0 1)
 have hh := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun z t => f (z,t)) (F' := fun z t => g (z,t)) (bound := fun _ => M) (a := 0) (b := 1) (Icc_mem_nhds (show x-1<x by linarith) (show x<x+1 by linarith)) (Eventually.of_forall fun z => (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ((hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..) ((hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) (Eventually.of_forall fun t ht z hz => hM (z,t) ⟨hz, by simpa using (uIoc_subset_uIcc ht)⟩) (intervalIntegrable_const) (Eventually.of_forall fun t _ z _ => hd z t)
 simpa only [(hd _ _).deriv] using hh.2.deriv

theorem OMA.solution : type_of% @OMA.S_mo_202357.main := by
 intro A B C P Q hA hB hC hP hQ hw hH hp s r
 unfold Reg at *
 have hs (f : Coeff) (h : Reg f) : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 r p.2) := h.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
 have hr (f : Coeff) (h : Reg f) : ContDiff ℝ 1 (fun p : ℝ × ℝ => f s p.1 p.2) := h.comp (contDiff_const.prodMk contDiff_id)
 have hc : ContDiff ℝ 1 (C s r) := hC.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
 rw [diffint _ ((hs B hB).sub (hs Q hQ)) s, diffint _ ((hr A hA).sub (hr P hP)) r]
 have slice (f : ℝ × ℝ → ℝ) (h : ContDiff ℝ 1 f) (z : ℝ) : Continuous (fun t => deriv (fun y => f (y,t)) z) := by
  have he (t : ℝ) := ((h.differentiable (by decide) (z,t)).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z t))).deriv
  simp only [id_eq, Function.comp_def] at he
  simp_rw [he]
  exact ((h.continuous_fderiv (by decide)).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
 rw [← intervalIntegral.integral_sub ((slice _ ((hs B hB).sub (hs Q hQ)) s).intervalIntegrable ..) ((slice _ ((hr A hA).sub (hr P hP)) r).intervalIntegrable ..)]
 calc
  _ = ∫ t in (0:ℝ)..1, deriv (C s r) t := by
   apply intervalIntegral.integral_congr
   intro t _
   have dd (f : ℝ × ℝ → ℝ) (h : ContDiff ℝ 1 f) (z : ℝ) : DifferentiableAt ℝ (fun y => f (y,t)) z := (h.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) z
   change deriv (fun y => B y r t - Q y r t) s - deriv (fun y => A s y t - P s y t) r = deriv (C s r) t
   have e1 : deriv (fun y => B y r t - Q y r t) s = deriv (fun y => B y r t) s - deriv (fun y => Q y r t) s := deriv_sub (dd _ (hs B hB) s) (dd _ (hs Q hQ) s)
   have e2 : deriv (fun y => A s y t - P s y t) r = deriv (fun y => A s y t) r - deriv (fun y => P s y t) r := deriv_sub (dd _ (hr A hA) r) (dd _ (hr P hP) r)
   rw [e1, e2]
   change ds B s r t - ds Q s r t - (dr A s r t - dr P s r t) = dt C s r t
   linarith only [hw s r t, hH s r t]
  _ = 0 := by
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hc.differentiable (by decide) t).hasDerivAt) (hc.continuous_deriv (by decide) |>.intervalIntegrable ..), hp, sub_self]
