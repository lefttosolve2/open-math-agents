import OMAReductions.R_arxiv_2406_01778_R1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lower-endpoint sharpness of the planar Pólya functional

Bañuelos and Mariano, *On a conjecture of a Pólya functional for triangles and
rectangles*, arXiv:2406.01778, Theorem 1.2. A thin right triangle has functional
less than π²/24 + ε for every positive tolerance ε, with its length chosen
as a function of the tolerance.

The triangle of horizontal length L and initial height 1 has area L/2.
Integration by parts against half the slice height minus the vertical
coordinate bounds its variational torsional rigidity by L/48. A slowly
varying horizontal cutoff times a smooth truncation of the first sine
mode gives the upper bound on its first Dirichlet eigenvalue.

The rectangular test-function calculus is due to @moltobenegesserit in
OMA reduction arxiv-2406.01778.R1. The one-dimensional smooth ramp is
adapted from @mikkolaaks0's sibling-step proof, OMA pull request 240414.
-/

section
open MeasureTheory Set
open scoped ContDiff
open OMA.S_arxiv_2406_01778 OMA.R_arxiv_2406_01778_R1

namespace PolyaThinTriangle

noncomputable def height (L x : ℝ) := 1 - x / L

def triangle (L : ℝ) : Set Plane :=
  {p | p 0 ∈ Ioo 0 L ∧ p 1 ∈ Ioo 0 (height L (p 0))}

lemma height_pos {L x : ℝ} (hL : 0 < L) (hx : x < L) : 0 < height L x := by
  have := (div_lt_one hL).mpr hx
  simpa [height, sub_pos] using this

lemma triangle_domain {L : ℝ} (hL : 0 < L) : IsConvexDomain (triangle L) := by
  have hrect : triangle L ⊆ (univ.pi ![Ioo (0:ℝ) L, Ioo (0:ℝ) 1] : Set Plane) := by
    intro p hp i _
    obtain ⟨hx,hy⟩ := hp
    fin_cases i
    · exact hx
    · refine ⟨hy.1,hy.2.trans_le ?_⟩
      change 1 - p 0 / L ≤ 1
      linarith [div_nonneg hx.1.le hL.le]
  refine ⟨?_, ?_, (isConvexDomain_rect hL zero_lt_one).2.2.1.subset hrect, ?_⟩
  · exact (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) (continuous_const.sub (show Continuous (fun p : Plane => p 0 / L) by fun_prop))))
  · refine ⟨![L/2,1/4], ⟨?_,?_⟩, ⟨?_,?_⟩⟩
    all_goals simp [height] <;> field_simp <;> linarith
  · intro x hx y hy a b ha hb hab
    obtain ⟨⟨hx0,hxL⟩,⟨hx1,hxy⟩⟩ := hx
    obtain ⟨⟨hy0,hyL⟩,⟨hy1,hyy⟩⟩ := hy
    have av (s t u : ℝ) (hs : s < u) (ht : t < u) : a*s+b*t < u :=
      calc a*s+b*t < a*u+b*u := by
             rcases eq_or_lt_of_le ha with rfl|h
             · simp_all
             · nlinarith [mul_lt_mul_of_pos_left hs h,mul_le_mul_of_nonneg_left ht.le hb]
           _ = u := by nlinarith [congrArg (· * u) hab]
    change (0 < a*x 0+b*y 0 ∧ a*x 0+b*y 0 < L) ∧
      0 < a*x 1+b*y 1 ∧ a*x 1+b*y 1 < height L (a*x 0+b*y 0)
    refine ⟨⟨?_,av _ _ _ hxL hyL⟩,?_,?_⟩
    · linarith [av _ _ 0 (neg_neg_of_pos hx0) (neg_neg_of_pos hy0)]
    · linarith [av _ _ 0 (neg_neg_of_pos hx1) (neg_neg_of_pos hy1)]
    · unfold height at *
      have h := av _ _ 1 (show x 1+x 0/L < 1 by linarith)
        (show y 1+y 0/L < 1 by linarith)
      linarith only [show a*(x 1+x 0/L)+b*(y 1+y 0/L) =
        a*x 1+b*y 1+(a*x 0+b*y 0)/L by ring, h]

lemma sliceIntegral {L : ℝ} (hL : 0 < L) {F : Plane → ℝ} (hF : IntegrableOn F (triangle L)) :
    (∫ p in triangle L, F p) =
      ∫ x in (0:ℝ)..L, ∫ y in (0:ℝ)..height L x, F ![x,y] := by
  have hmeas := (triangle_domain hL).1.measurableSet
  rw [← integral_indicator hmeas, integral_plane_eq_prod]
  change (∫ p : ℝ × ℝ, (triangle L).indicator F ![p.1,p.2] ∂volume.prod volume) = _
  rw [integral_prod _ ((integrable_plane_iff_prod).mp ((integrable_indicator_iff hmeas).mpr hF))]
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioo 0 L
  · rw [indicator_of_mem hx, intervalIntegral.integral_of_le (height_pos hL hx.2).le,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Ioo 0 (height L x)
    · rw [indicator_of_mem hy, indicator_of_mem (show ![x,y] ∈ triangle L from ⟨hx,hy⟩)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show ![x,y] ∉ triangle L from fun h => hy h.2)]
  · rw [indicator_of_notMem hx]
    simp [indicator_of_notMem (s := triangle L) (a := ![x,_]) (fun h => hx h.1)]

lemma integrableOn_triangle {L : ℝ} (hL : 0 < L) {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn f (triangle L) :=
  (ContinuousOn.integrableOn_compact (triangle_domain hL).2.2.1.isCompact_closure
    hf.continuousOn).mono_set subset_closure

lemma height_moment {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (∫ x in (0:ℝ)..L, (height L x)^k) = L / (k+1) := by
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  let F := fun x : ℝ => -(L/((k:ℝ)+1)) * (height L x)^(k+1)
  have hd (x : ℝ) : HasDerivAt F ((height L x)^k) x := by
    have h := ((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).div_const L)).pow (k+1)).const_mul (-(L/((k:ℝ)+1))))
    apply h.congr_deriv
    change -(L / ((k:ℝ)+1)) * ((↑(k+1) : ℝ) * (height L x)^(k+1-1) * (0-1/L)) = _
    push_cast
    field_simp
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x => (height L x)^k) by unfold height; fun_prop).intervalIntegrable 0 L)]
  simp [F,height,hL.ne']

lemma triangle_area {L : ℝ} (hL : 0 < L) :
    (volume (triangle L)).toReal = L/2 := by
  have h := sliceIntegral hL (integrableOn_triangle hL (f := fun _ => (1:ℝ)) continuous_const)
  simpa [setIntegral_const, Measure.real, intervalIntegral.integral_const] using
    h.trans (by simpa [intervalIntegral.integral_const, show (1:ℝ)+1=2 by norm_num] using height_moment hL 1)

noncomputable def weight (L : ℝ) (p : Plane) := height L (p 0)/2 - p 1

lemma inner_moment (a : ℝ) :
    (∫ y in (0:ℝ)..a, (a/2-y)^2) = a^3/12 := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (-1/3:ℝ)*(a/2-y)^3) ((a/2-x)^2) x := by
    apply ((((hasDerivAt_const x (a/2)).sub (hasDerivAt_id x)).pow 3).const_mul (-1/3:ℝ)).congr_deriv
    change -1/3 * ((3:ℝ)*(a/2-x)^(3-1)*(0-1)) = _
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun y : ℝ => (a/2-y)^2) by fun_prop).intervalIntegrable 0 a)]
  ring

lemma weight_moment {L : ℝ} (hL : 0 < L) :
    (∫ p in triangle L, (weight L p)^2) = L/48 := by
  rw [sliceIntegral hL (integrableOn_triangle hL (by unfold weight height; fun_prop))]
  change (∫ x in (0:ℝ)..L, ∫ y in (0:ℝ)..height L x, (height L x/2-y)^2) = _
  simp_rw [inner_moment]
  rw [intervalIntegral.integral_div, height_moment hL]
  ring

end PolyaThinTriangle
end

section
open MeasureTheory Set
open scoped ContDiff
open OMA.S_arxiv_2406_01778 OMA.R_arxiv_2406_01778_R1

namespace PolyaThinTriangle

noncomputable def vertical (u : Plane → ℝ) (p : Plane) :=
  fderiv ℝ u p (Pi.single 1 (1:ℝ))

lemma vertical_cont {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) : Continuous (vertical u) :=
  (hu.continuous_fderiv (by decide)).clm_apply continuous_const

lemma torsion_identity {L : ℝ} (hL : 0 < L) {u : Plane → ℝ} (hu : DirichletTest (triangle L) u) :
    (∫ p in triangle L, weight L p * vertical u p) = ∫ p in triangle L, u p := by
  have hw : Continuous (weight L) := by unfold weight height; fun_prop
  rw [sliceIntegral (F := fun p => weight L p * vertical u p) hL (integrableOn_triangle hL (hw.mul (vertical_cont hu.1))),
    sliceIntegral hL (integrableOn_triangle hL hu.1.continuous)]
  apply intervalIntegral.integral_congr
  intro x _
  let a := height L x
  let v := fun y : ℝ => u ![x,y]
  let g := fun y : ℝ => vertical u ![x,y]
  have hder (y : ℝ) : HasDerivAt v (g y) y :=
    hasDerivAt_slice1 ((hu.1.differentiable (by simp)) _)
  have hgc : Continuous g := (vertical_cont hu.1).comp (by fun_prop)
  have outside {p : Plane} (hp : p ∉ triangle L) : u p = 0 := by
    by_contra h
    exact hp (hu.2.2.1 (subset_tsupport _ (show p ∈ Function.support u from h)))
  have hv0 : v 0 = 0 := outside (fun h => (lt_irrefl (0:ℝ)) h.2.1)
  have hva : v a = 0 := outside (fun h => (lt_irrefl a) h.2.2)
  have hwder (y : ℝ) : HasDerivAt (fun z : ℝ => a/2-z) (-1:ℝ) y := by
    exact ((hasDerivAt_const y (a/2)).sub (hasDerivAt_id y)).congr_deriv (by norm_num)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := a)
    (fun y _ => hwder y) (fun y _ => hder y) (intervalIntegrable_const) (hgc.intervalIntegrable _ _)
  change (∫ y in (0:ℝ)..a, (a/2-y)*g y) = ∫ y in (0:ℝ)..a, v y
  simpa only [hv0,hva,mul_zero,sub_zero,neg_one_mul,intervalIntegral.integral_neg,zero_sub,neg_neg] using h

lemma triangle_torsion {L : ℝ} (hL : 0 < L) : torsionalRigidity (triangle L) ≤ L/48 := by
  apply csSup_le
  · obtain ⟨u,hu,he,_⟩ := exists_dirichletTest_pos (triangle_domain hL).1 (triangle_domain hL).2.1
    exact ⟨_,u,hu,he,rfl⟩
  rintro q ⟨u,hu,hE,rfl⟩
  let I := ∫ p in triangle L, u p
  let D := L/48
  have hD : 0 < D := by dsimp [D]; positivity
  have hg := vertical_cont hu.1
  have hw : Continuous (weight L) := by unfold weight height; fun_prop
  have hcs : I^2 ≤ D * (∫ p in triangle L, (vertical u p)^2) := by
    have nn : 0 ≤ ∫ p in triangle L, (D * vertical u p - I * weight L p)^2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have eq : (fun p => (D * vertical u p - I * weight L p)^2) =
        (fun p => D^2 * (vertical u p)^2 - (2*D*I)*(weight L p*vertical u p) + I^2*(weight L p)^2) := by
      funext p; ring
    rw [eq, integral_add (integrableOn_triangle hL (by fun_prop)) (integrableOn_triangle hL (by fun_prop)),
      integral_sub (integrableOn_triangle hL (by fun_prop)) (integrableOn_triangle hL (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul, torsion_identity hL hu,
      weight_moment hL] at nn
    change 0 ≤ D^2 * _ - (2*D*I)*I + I^2*D at nn
    exact le_of_not_gt (fun h => by nlinarith [mul_pos (sub_pos.mpr h) hD])
  have hle : (∫ p in triangle L, (vertical u p)^2) ≤ energy (triangle L) u := by
    have h0 : Continuous (fun p : Plane => fderiv ℝ u p (Pi.single 0 (1:ℝ))) :=
      (hu.1.continuous_fderiv (by decide)).clm_apply continuous_const
    unfold energy
    simp_rw [Fin.sum_univ_two]
    apply integral_mono (integrableOn_triangle hL (hg.pow 2)) (integrableOn_triangle hL ((h0.pow 2).add (hg.pow 2)))
    intro p
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (div_le_iff₀ hE).mpr (hcs.trans (mul_le_mul_of_nonneg_left hle hD.le))

end PolyaThinTriangle
end

section
open MeasureTheory Set Filter
open scoped ContDiff Topology
open OMA.R_arxiv_2406_01778_R1

namespace PolyaThinTriangle

-- Smooth value truncation adapted from @mikkolaaks0, OMA PR 240414 (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/pull/240414
private theorem smooth_ramp {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t, t ≤ δ → F t = 0) ∧
      (∀ t, t - 2 * δ ≤ F t) ∧ (∀ t, 0 ≤ deriv F t ∧ deriv F t ≤ 1) ∧
      (∀ t, 2 * δ ≤ t → deriv F t = 1) := by
  let s : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ) / δ)
  let F : ℝ → ℝ := fun t => ∫ x in δ..t, s x
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp
    ((contDiff_fun_id.sub contDiff_const).div_const δ)
  have hD (t : ℝ) : HasDerivAt F (s t) t :=
    intervalIntegral.integral_hasDerivAt_right (hs.continuous.intervalIntegrable _ _)
      hs.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt
  have hF : deriv F = s := funext fun t => (hD t).deriv
  have hzero (t : ℝ) (ht : t ≤ δ) : F t = 0 := by
    calc
      F t = ∫ _ in δ..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_ge ht] at hx
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) hδ.le)
      _ = 0 := intervalIntegral.integral_zero
  have hone (t : ℝ) (ht : 2 * δ ≤ t) : s t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))
  refine ⟨F, contDiff_infty_iff_deriv.mpr ⟨fun t => (hD t).differentiableAt, hF.symm ▸ hs⟩,
    hzero, ?_, ?_, ?_⟩
  · intro t
    have hnn (u : ℝ) (hu : δ ≤ u) : 0 ≤ F u :=
      intervalIntegral.integral_nonneg_of_forall hu (fun _ => Real.smoothTransition.nonneg _)
    by_cases h : t ≤ δ
    · rw [hzero t h]
      linarith
    by_cases h' : t ≤ 2 * δ
    · linarith [hnn t (by linarith)]
    have hlast : (∫ x in (2 * δ)..t, s x) = t - 2 * δ := by
      calc
        _ = ∫ _ in (2 * δ)..t, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le (le_of_not_ge h')] at hx
          exact hone x hx.1
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hadd : F (2 * δ) + (∫ x in (2 * δ)..t, s x) = F t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hs.continuous.intervalIntegrable _ _) (hs.continuous.intervalIntegrable _ _)
    linarith [hnn (2 * δ) (by linarith)]
  · rw [hF]
    exact fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rwa [hF]

private lemma sin_mass :
    (∫ x in Ioo (0:ℝ) 1, Real.sin (Real.pi*x)^2) = 1/2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun t : ℝ => Real.sin t^2) Real.pi_ne_zero
  rw [h,mul_zero,mul_one,integral_sin_sq]
  simp [smul_eq_mul]
  field_simp

private lemma cos_energy :
    (∫ x in Ioo (0:ℝ) 1, (Real.pi * Real.cos (Real.pi*x))^2) = Real.pi^2/2 := by
  simp_rw [mul_pow]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun t : ℝ => Real.cos t^2) Real.pi_ne_zero
  rw [h,mul_zero,mul_one,integral_cos_sq]
  simp [smul_eq_mul]
  field_simp

lemma sine_trial {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 1 ∧
      0 < (∫ y, (g y)^2) ∧
      (∫ y, (deriv g y)^2) < (Real.pi^2 + η) * ∫ y, (g y)^2 := by
  let δ := min (1/32:ℝ) (η/(16*(Real.pi^2+η)))
  have ppos : 0 < Real.pi^2+η := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη (by positivity))
  obtain ⟨F,hF,hzero,hlo,hd,_⟩ := smooth_ramp hδ
  let s : ℝ → ℝ := fun y => Real.sin (Real.pi*y)
  let g : ℝ → ℝ := (Ioo 0 1).indicator (fun y => F (s y))
  have hs : ContDiff ℝ ∞ s := by dsimp [s]; fun_prop
  have heq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : g =ᶠ[𝓝 x] fun y => F (s y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s 1 = 0 := by simp [s]
  have hsub : tsupport g ⊆ Icc (0:ℝ) 1 ∩ {x | δ ≤ s x} := by
    apply closure_minimal _ (isClosed_Icc.inter (isClosed_le continuous_const hs.continuous))
    intro x hx
    have hm : x ∈ Ioo (0:ℝ) 1 := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    refine ⟨Ioo_subset_Icc_self hm, ?_⟩
    change δ ≤ s x
    by_contra! h
    exact hx ((indicator_of_mem hm _).trans (hzero _ h.le))
  have hts : tsupport g ⊆ Ioo 0 1 := by
    intro x hx
    obtain ⟨⟨ha,hb⟩,hc⟩ := hsub hx
    refine ⟨lt_of_le_of_ne ha ?_,lt_of_le_of_ne hb ?_⟩
    · rintro rfl
      exact (not_le_of_gt hδ) (hs0 ▸ hc)
    · rintro rfl
      exact (not_le_of_gt hδ) (hs1 ▸ hc)
  have hcs : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (fun x hx => (hsub hx).1)
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · exact (hF.comp hs).contDiffAt.congr_of_eventuallyEq (heq hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hts h)))
  have dts : tsupport (deriv g) ⊆ Ioo 0 1 := (tsupport_deriv_subset).trans hts
  have replace_sq (f : ℝ → ℝ) (hf : tsupport f ⊆ Ioo 0 1) :
      (∫ y : ℝ, (f y)^2) = ∫ y in Ioo 0 1, (f y)^2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have he : f x = 0 := by
      by_contra hn
      exact hx (hf (subset_tsupport _ hn))
    simp [he]
  have hint (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Ioo (0:ℝ) 1) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc hf.continuousOn).mono_set Ioo_subset_Icc_self
  have hmass : 1/2-4*δ ≤ ∫ y, (g y)^2 := by
    rw [replace_sq g hts]
    calc
      1/2-4*δ = ∫ y in Ioo (0:ℝ) 1, ((s y)^2-4*δ) := by
        rw [integral_sub (hint (fun y => (s y)^2) (hs.continuous.pow 2)) (hint _ continuous_const)]
        simp [s,sin_mass,Measure.real,Real.volume_Ioo]
      _ ≤ _ := by
        apply setIntegral_mono_on (hint _ (by fun_prop)) (hint _ (hg.continuous.pow 2)) measurableSet_Ioo
        intro x hx
        have hn : 0 ≤ s x := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1.le)
          (by simpa using mul_le_mul_of_nonneg_left hx.2.le Real.pi_pos.le)
        have h1 : s x ≤ 1 := Real.sin_le_one _
        have h2 : g x = F (s x) := indicator_of_mem hx _
        change (s x)^2-4*δ ≤ (g x)^2
        rw [h2]
        nlinarith [sq_nonneg (F (s x)-s x),
          mul_nonneg (sub_nonneg.mpr (hlo (s x))) hn, mul_nonneg hδ.le (sub_nonneg.mpr h1)]
  have henergy : (∫ y, (deriv g y)^2) ≤ Real.pi^2/2 := by
    rw [replace_sq _ dts, ← cos_energy]
    apply setIntegral_mono_on (hint _ ((hg.continuous_deriv (by simp)).pow 2))
      (hint _ (by fun_prop)) measurableSet_Ioo
    intro x hx
    have hsd : HasDerivAt s (Real.pi * Real.cos (Real.pi*x)) x := by
      simpa [s,mul_comm] using (((hasDerivAt_id x).const_mul Real.pi).sin)
    have d := ((hF.differentiable (by simp) (s x)).hasDerivAt.comp x hsd)
    change (deriv g x)^2 ≤ _
    have hdx : deriv g x = deriv F (s x) * (Real.pi * Real.cos (Real.pi*x)) :=
      (heq hx).deriv_eq.trans d.deriv
    rw [hdx,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ (hd (s x)).1 (hd (s x)).2 2)
  have hsmall : δ ≤ 1/32 := min_le_left _ _
  have hratio : δ * (16*(Real.pi^2+η)) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨g,hg,hcs,hts,by linarith,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hmass ppos.le,show δ * (16*(Real.pi^2+η)) ≤ η from hratio]

end PolyaThinTriangle
end

section
open MeasureTheory Set
open scoped ContDiff
open OMA.S_arxiv_2406_01778 OMA.R_arxiv_2406_01778_R1

namespace PolyaThinTriangle

lemma slow_trial {η : ℝ} (hη : 0 < η) :
    ∃ (a : ℝ) (f : ℝ → ℝ), 0 < a ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Ioo 0 a ∧ 0 < (∫ t, (f t)^2) ∧ (∫ t, (deriv f t)^2) < η * ∫ t, (f t)^2 := by
  obtain ⟨M,hM,hd⟩ := exists_smoothTransition_deriv_sq_bound
  let a := 9 + 2*M/η
  have h5 : 5 ≤ a := by dsimp [a]; linarith [div_nonneg (by positivity : 0 ≤ 2*M) hη.le]
  obtain ⟨f,hf,hcs,hts,hI,hm,_,he⟩ := longitudinal_ramp_bounds h5 hd
  refine ⟨a,f,by linarith,hf,hcs,hts,hm,?_⟩
  have hi (g : ℝ → ℝ) (hg : Continuous g) : IntegrableOn g (Ioo 0 a) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc hg.continuousOn).mono_set Ioo_subset_Icc_self
  have away {x : ℝ} (hx : x ∉ Ioo 0 a) : f x = 0 := by
    by_contra hn
    exact hx (hts (subset_tsupport _ hn))
  have i1 : (∫ t in Ioo 0 a, f t) = ∫ t, f t := setIntegral_eq_integral_of_forall_compl_eq_zero fun t => away
  have i2 : (∫ t in Ioo 0 a, (f t)^2) = ∫ t, (f t)^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by simp [away ht]
  have ineq : (∫ t in Ioo 0 a, 2 * f t - 1) ≤ ∫ t in Ioo 0 a, (f t)^2 := by
    apply setIntegral_mono_on (hi _ (by fun_prop)) (hi _ (hf.continuous.pow 2)) measurableSet_Ioo
    intro t _
    change 2 * f t - 1 ≤ (f t)^2
    nlinarith [sq_nonneg (f t-1)]
  rw [integral_sub (hi (fun t => 2*f t) (by fun_prop)) (hi _ continuous_const),
    integral_const_mul, i1,i2,setIntegral_const] at ineq
  have ha : 0 ≤ a := by linarith
  simp [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal ha] at ineq
  have hl : a-8 ≤ ∫ t, (f t)^2 := by linarith
  have hscale : (a-9)*η = 2*M := by dsimp [a]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right hl hη.le]

lemma support_below {g : ℝ → ℝ} (hs : HasCompactSupport g) (ht : tsupport g ⊆ Ioo 0 1) :
    ∃ c ∈ Ioo (0:ℝ) 1, tsupport g ⊆ Ioo 0 c := by
  rcases (tsupport g).eq_empty_or_nonempty with h|h
  · exact ⟨1/2,by constructor <;> norm_num,by simp [h]⟩
  obtain ⟨t,hts,hm⟩ := hs.exists_isMaxOn h continuous_id.continuousOn
  have h0 := (ht hts).1
  have h1 := (ht hts).2
  refine ⟨(1+t)/2,⟨by linarith,by linarith⟩,?_⟩
  intro x hx
  have hle : x ≤ t := hm hx
  exact ⟨(ht hx).1,by linarith⟩

lemma rectangle_inside {a c : ℝ} (ha : 0 < a) (hc : c ∈ Ioo (0:ℝ) 1) :
    ∃ L > (0:ℝ), (univ.pi ![Ioo 0 a,Ioo 0 c] : Set Plane) ⊆ triangle L := by
  have hgap : 0 < 1-c := sub_pos.mpr hc.2
  let L := 1+a/(1-c)
  have hL : 0 < L := by dsimp [L]; positivity
  have ht : a < L*(1-c) := by dsimp [L]; field_simp; nlinarith
  refine ⟨L,hL,?_⟩
  intro p hp
  have hx : p 0 ∈ Ioo 0 a := hp 0 (mem_univ _)
  have hy : p 1 ∈ Ioo 0 c := hp 1 (mem_univ _)
  have hsmall : p 0/L < 1-c := (div_lt_iff₀ hL).mpr (by nlinarith [hx.2])
  refine ⟨⟨hx.1,?_⟩,hy.1,?_⟩
  · nlinarith [hx.2, mul_pos hL hc.1]
  · dsimp [height]; linarith [hy.2]

theorem lower_sharpness {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set Plane, IsConvexDomain A ∧ polyaFunctional A < Real.pi^2/24+ε := by
  obtain ⟨g,hg,hgc,hgt,hgm,hge⟩ := sine_trial hε
  obtain ⟨a,f,ha,hf,hfc,hft,hfm,hfe⟩ := slow_trial hε
  obtain ⟨c,hc,hcut⟩ := support_below hgc hgt
  obtain ⟨L,hL,hbox⟩ := rectangle_inside ha hc
  let A := triangle L
  let u : Plane → ℝ := fun p => f (p 0)*g (p 1)
  obtain ⟨huc,hub⟩ := tsupport_sep_subset_and_compact hft hcut
  have hut : tsupport u ⊆ A := hub.trans hbox
  have hm := (integral_and_mass_sep hut).2
  have hE := energy_sep (hf.of_le (by simp)) hfc (hg.of_le (by simp)) hgc hut
  have hu : DirichletTest A u :=
    ⟨(hf.comp (contDiff_apply ℝ ℝ 0)).mul (hg.comp (contDiff_apply ℝ ℝ 1)),huc,hut,
      hm.symm ▸ mul_pos hfm hgm⟩
  have hbb : BddBelow {q | ∃ v : Plane → ℝ, DirichletTest A v ∧ q = energy A v / squaredMass A v} := by
    refine ⟨0,?_⟩
    rintro q ⟨v,hv,rfl⟩
    exact div_nonneg (energy_nonneg A v) hv.2.2.2.le
  have hEig : firstEigenvalue A ≤ energy A u / squaredMass A u :=
    csInf_le hbb ⟨u,hu,rfl⟩
  have htrial : energy A u / squaredMass A u < Real.pi^2+2*ε := by
    apply (div_lt_iff₀ hu.2.2.2).mpr
    change energy A (fun p => f (p 0)*g (p 1)) < _ * squaredMass A (fun p => f (p 0)*g (p 1))
    rw [hE,hm]
    nlinarith only [mul_lt_mul_of_pos_right hfe hgm,mul_lt_mul_of_pos_left hge hfm]
  refine ⟨A,triangle_domain hL,?_⟩
  unfold polyaFunctional
  rw [show (volume A).toReal = L/2 from triangle_area hL]
  calc
    firstEigenvalue A * torsionalRigidity A / (L/2)
        ≤ firstEigenvalue A * (L/48) / (L/2) := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (triangle_torsion hL)
            (firstEigenvalue_nonneg A)) (by positivity)
    _ = firstEigenvalue A / 24 := by field_simp; ring
    _ < _ := by linarith [hEig.trans_lt htrial]

end PolyaThinTriangle

theorem OMA.solution : OMA.R_arxiv_2406_01778_R1.H2 :=
  fun _ hε => PolyaThinTriangle.lower_sharpness hε
end
