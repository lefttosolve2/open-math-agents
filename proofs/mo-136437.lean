import OMAStatements.S_mo_136437
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace TangentialRegularity
open MeasureTheory Set Metric OMA.S_mo_136437
variable {n : ℕ} {u G : Space n → ℝ}

open Filter (Tendsto atTop Eventually Frequently eventually_ge_atTop eventually_gt_atTop)
open ENNReal (ofReal ofReal_ne_top ofReal_pos continuous_ofReal ofReal_le_ofReal)
open Real (norm_eq_abs sqrt log exp volume_Ioc)
open InnerProductSpace (toDual toDual_apply_apply)
open Bornology (IsBounded)
open Function (comp_def)

open scoped Topology Pointwise

private abbrev Eu (d : ℕ) := Space d

private abbrev Potential (d : ℕ) := Eu d → ℝ

private abbrev slopes {d : ℕ} := @subgradientImage d

private abbrev ConvexFn {d : ℕ} (f : Potential d) := ConvexOn ℝ univ f

private def dualDomain (u : Potential n) : Set (Eu n) :=
  {p | ∃ C : ℝ, ∀ y, inner ℝ p y - u y ≤ C}

private lemma imageSubsetDual (u : Potential n) (s : Set (Eu n)) :
    slopes u s ⊆ dualDomain u := by
  rintro p ⟨x,_,h⟩
  refine ⟨inner ℝ p x-u x,fun y => ?_⟩
  have hy := h y
  rw [inner_sub_right] at hy
  linarith

private lemma convexDual (u : Potential n) : Convex ℝ (dualDomain u) := by
  rintro p ⟨c,hc⟩ q ⟨d,hd⟩ a b ha hb hab
  refine ⟨a*c+b*d,fun y => ?_⟩
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left (hc y) ha, mul_le_mul_of_nonneg_left (hd y) hb,
    congrArg (fun z : ℝ => z * u y) hab]

private lemma outsideSlopesNull {Ω : Set (Eu n)}
    (ho : IsOpen Ω) (he : globalAlexandrov u Ω) :
    volume (slopes u Ωᶜ) = 0 := by
  rw [he _ ho.measurableSet.compl]
  simp

private lemma sourceSlopesVolume {Ω : Set (Eu n)}
    (ho : IsOpen Ω) (he : globalAlexandrov u Ω) :
    volume (slopes u Ω) = volume Ω := by
  rw [he _ ho.measurableSet,inter_self]

private lemma dualBound {L : NNReal} (hu : LipschitzWith L u) :
    dualDomain u ⊆ closedBall 0 (L:ℝ) := by
  rintro p ⟨C,hC⟩
  rw [mem_closedBall,dist_zero_right]
  by_contra! bad
  let D := ‖p‖^2-(L:ℝ)*‖p‖
  have hd : 0 < D := by
    dsimp [D]; nlinarith [mul_pos (sub_pos.mpr bad) (lt_of_le_of_lt L.coe_nonneg bad)]
  let t := (|C+u 0|+1)/D
  have ht : 0 ≤ t := div_nonneg (by positivity) hd.le
  have hf := hu.dist_le_mul (t • p) 0
  rw [Real.dist_eq,dist_zero_right,norm_smul,norm_eq_abs,abs_of_nonneg ht] at hf
  have h := hC (t • p)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  have htD : t*D=|C+u 0|+1 := div_mul_cancel₀ _ hd.ne'
  dsimp only [D] at htD
  nlinarith [le_abs_self (C+u 0), le_abs_self (u (t • p)-u 0)]

private theorem targetInteriorNonempty {Ω : Set (Eu n)}
    (ho : IsOpen Ω) (hne : Ω.Nonempty) (he : globalAlexandrov u Ω) :
    (interior (dualDomain u)).Nonempty := by
  by_contra! hempty
  have hz := (convexDual u).addHaar_frontier volume
  have hsub : dualDomain u ⊆ frontier (dualDomain u) := by
    rw [frontier,hempty,Set.sdiff_empty]
    exact subset_closure
  have hz' := measure_mono_null ((imageSubsetDual u Ω).trans hsub) hz
  rw [sourceSlopesVolume ho he] at hz'
  exact (ho.measure_pos volume hne).ne' hz'

private lemma compactTiltSublevel (hu : Continuous u)
    {p : Eu n} (hp : p ∈ interior (dualDomain u)) (M : ℝ) :
    IsCompact {x | u x - inner ℝ p x ≤ M} := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let t := ε/2
  have ht : 0 < t := half_pos hε
  let D (i : Fin n) := EuclideanSpace.single i (1:ℝ)
  have nearby (i : Fin n) (a : ℝ) (ha : (abs a)=t) : p+a • D i ∈ dualDomain u := by
    apply interior_subset (hball ?_)
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_abs,ha]
    simp [D, t, hε]
  have pair (i : Fin n) : ∃ A B : ℝ, ∀ x : Eu n,
      inner ℝ (p+t • D i) x - u x ≤ A ∧ inner ℝ (p+(-t) • D i) x - u x ≤ B := by
    obtain ⟨A,ha⟩ := nearby i t (abs_of_pos ht)
    obtain ⟨B,hb⟩ := nearby i (-t) (by simp [abs_of_pos ht])
    exact ⟨A,B,fun x => ⟨ha x,hb x⟩⟩
  choose A B hAB using pair
  let F (x : Eu n) := u x - inner ℝ p x
  let S := {x | F x ≤ M}
  have hF : Continuous F := hu.sub (continuous_const.inner continuous_id)
  let R (i : Fin n) := (|A i+M|+|B i+M|)/t
  have Rpos (i) : 0 ≤ R i := div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) ht.le
  have coords (x : Eu n) (hx : x ∈ S) (i : Fin n) : |x i| ≤ R i := by
    obtain ⟨h₁,h₂⟩ := hAB i x
    simp [D,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left] at h₁ h₂
    change u x-inner ℝ p x ≤ M at hx
    apply (le_div_iff₀ ht).2
    rcases le_total 0 (x i) with hx'|hx'
    · rw [abs_of_nonneg hx']; nlinarith [le_abs_self (A i+M),abs_nonneg (B i+M)]
    · rw [abs_of_nonpos hx']; nlinarith [le_abs_self (B i+M),abs_nonneg (A i+M)]
  have hbound : S ⊆ closedBall (0 : Eu n) (sqrt (∑ i, R i ^ 2)) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (abs_nonneg _) (coords x hx i) 2
    simpa using h
  exact (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_le hF continuous_const) hbound

private theorem interiorSlopesAttained (hu : Continuous u) :
    interior (dualDomain u) ⊆ slopes u univ := by
  intro p hp
  let F (x : Eu n) := u x - inner ℝ p x
  let S := {x | F x ≤ F 0}
  have hF : Continuous F := hu.sub (continuous_const.inner continuous_id)
  have compact : IsCompact S := compactTiltSublevel hu hp (F 0)
  obtain ⟨x,hx,hmin⟩ := compact.exists_isMinOn ⟨0,show F 0 ≤ F 0 from le_rfl⟩ hF.continuousOn
  refine ⟨x,Set.mem_univ _,fun y => ?_⟩
  have hxy : F x ≤ F y := by
    by_cases hy : y ∈ S
    · exact hmin hy
    · exact (show F x ≤ F 0 from hx).trans (le_of_lt (lt_of_not_ge hy))
  dsimp [F] at hxy
  rw [inner_sub_right]
  linarith

private lemma uniqueContactSlope {x p : Eu n}
    (hd : DifferentiableAt ℝ u x) (hs : ∀ y, u x + inner ℝ p (y-x) ≤ u y) :
    gradient u x = p := by
  let L := toDual ℝ (Eu n) p
  have hm : IsMinOn (fun y => u y - L y) univ x := by
    intro y _
    have h := hs y
    change u x - inner ℝ p x ≤ u y - inner ℝ p y
    rw [inner_sub_right] at h
    linarith
  have hz := (hm.isLocalMin (by simp)).fderiv_eq_zero
  rw [fderiv_fun_sub hd L.differentiableAt,L.hasFDerivAt.fderiv,sub_eq_zero] at hz
  apply (toDual ℝ (Eu n)).injective
  rw [toDual_gradient]
  exact hz

private lemma supportingSlope (hc : Continuous u)
    (hu : ConvexFn u) :
    ∃ p : Eu n, ∀ y, u 0 + inner ℝ p y ≤ u y := by
  let E := {q : Eu n × ℝ | u q.1 < q.2}
  have hE : Convex ℝ E := by simpa [E] using hu.convex_strict_epigraph
  have ho : IsOpen E := isOpen_lt (hc.comp continuous_fst) continuous_snd
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hE ho
    (show ((0 : Eu n),u 0) ∉ E by simp [E])
  let b := f ((0 : Eu n),(1 : ℝ))
  have split (y : Eu n) (t : ℝ) : f (y,t) = f (y,0) + t*b := by
    rw [show (y,t) = (y,(0:ℝ)) + t • ((0:Eu n),(1:ℝ)) by simp]
    rw [map_add,map_smul]
    rfl
  have hb : 0 < b := by
    have h := hf (0,u 0 + 1) (show _ ∈ E by simp [E])
    rw [split 0 (u 0),split 0 (u 0+1)] at h
    linarith
  let l := (-b⁻¹) • f.comp (ContinuousLinearMap.inl ℝ (Eu n) ℝ)
  let p := (toDual ℝ (Eu n)).symm l
  refine ⟨p,fun y => ?_⟩
  have hlim : f (0,u 0) ≤ f (y,u y) := by
    apply ge_of_tendsto (x := nhdsWithin (u y) (Ioi (u y)))
      ((f.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht using (hf (y,t) ht).le
  have hp : inner ℝ p y = -b⁻¹ * f (y,0) := by
    change (toDual ℝ (Eu n) p) y = _
    rw [show toDual ℝ (Eu n) p = l from
      (toDual ℝ (Eu n)).apply_symm_apply l]
    rfl
  rw [split 0 (u 0),split y (u y)] at hlim
  have hf0 : f ((0:Eu n),0) = 0 := f.map_zero
  rw [hf0,zero_add] at hlim
  rw [hp]
  apply (mul_le_mul_iff_of_pos_right hb).mp
  calc
    (u 0 + -b⁻¹ * f (y,0)) * b = u 0*b - f (y,0) := by field_simp; ring
    _ ≤ u y*b := by linarith

private noncomputable def tiltAtZero (u : Potential n) (a x : Eu n) : ℝ :=
  u x - inner ℝ a x - u 0

private lemma tiltConvex (hc : ConvexFn u) (a : Eu n) :
    ConvexFn (tiltAtZero u a) :=
  (hc.sub ((toDual ℝ (Eu n) a).toLinearMap.concaveOn convex_univ)).sub
    (concaveOn_const _ convex_univ)

private lemma tiltAlexandrov {Ω : Set (Eu n)}
    (he : globalAlexandrov u Ω) (a : Eu n) : globalAlexandrov (tiltAtZero u a) Ω := by
  intro S hS
  have H : slopes (tiltAtZero u a) S = (fun p => a+p) ⁻¹' slopes u S := by
    ext p
    constructor
    · rintro ⟨x,hx,hp⟩
      refine ⟨x,hx,fun y => ?_⟩
      have H := hp y
      dsimp [tiltAtZero] at H
      rw [inner_add_left,inner_sub_right a]; linarith
    · rintro ⟨x,hx,hp⟩
      refine ⟨x,hx,fun y => ?_⟩
      have H := hp y
      rw [inner_add_left,inner_sub_right a] at H
      dsimp [tiltAtZero]; linarith
  change volume (slopes (tiltAtZero u a) S) = _
  rw [H,measure_preimage_add]
  exact he S hS

private noncomputable def compactDual (D : Set (Eu n)) (u : Potential n) (p : Eu n) : ℝ :=
  sSup ((fun x => inner ℝ p x-u x) '' D)

private lemma compactDual_eq {D : Set (Eu n)} {u : Potential n} {p x : Eu n}
    (hx : x ∈ D) (hm : IsMaxOn (fun y => inner ℝ p y-u y) D x) :
    compactDual D u p = inner ℝ p x-u x := by
  apply IsGreatest.csSup_eq
  refine ⟨mem_image_of_mem _ hx,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hm hy

private lemma compactDual_attained {D : Set (Eu n)} (hD : IsCompact D) (hne : D.Nonempty)
    {u : Potential n} (hu : ContinuousOn u D) (p : Eu n) :
    ∃ x ∈ D, compactDual D u p = inner ℝ p x-u x ∧ ∀ y ∈ D, inner ℝ p y-u y ≤ compactDual D u p := by
  obtain ⟨x,hx,hm⟩ := hD.exists_isMaxOn hne ((continuous_const.inner continuous_id).continuousOn.sub hu :
    ContinuousOn (fun y => inner ℝ p y-u y) D)
  exact ⟨x,hx,compactDual_eq hx hm,fun y hy => (hm hy).trans_eq (compactDual_eq hx hm).symm⟩

private lemma compactDual_le_iff {D : Set (Eu n)} (hD : IsCompact D) (hne : D.Nonempty)
    {u : Potential n} (hu : ContinuousOn u D) {p : Eu n} {c : ℝ} :
    compactDual D u p ≤ c ↔ ∀ x ∈ D, inner ℝ p x-u x ≤ c := by
  obtain ⟨x,hx,he,hupp⟩ := compactDual_attained hD hne hu p
  exact ⟨fun h y hy => (hupp y hy).trans h,fun h => he.trans_le (h x hx)⟩

private lemma compactDual_convex {D : Set (Eu n)} (hD : IsCompact D) (hne : D.Nonempty)
    {u : Potential n} (hu : ContinuousOn u D) : ConvexFn (compactDual D u) := by
  refine ⟨convex_univ,fun p _ q _ a b ha hb hab => (compactDual_le_iff hD hne hu).mpr ?_⟩
  intro x hx
  have H := add_le_add (mul_le_mul_of_nonneg_left ((compactDual_le_iff hD hne hu).mp le_rfl x hx :
    inner ℝ p x-u x ≤ compactDual D u p) ha) (mul_le_mul_of_nonneg_left
    ((compactDual_le_iff hD hne hu).mp le_rfl x hx : inner ℝ q x-u x ≤ compactDual D u q) hb)
  simp only [inner_add_left,real_inner_smul_left,smul_eq_mul]
  nlinarith only [H,congrArg (fun t => t*u x) hab]

private lemma compactDual_gradient {D : Set (Eu n)} (hD : IsCompact D) (hne : D.Nonempty)
    {u : Potential n} (hu : ContinuousOn u D) {x p : Eu n} (hx : x ∈ D)
    (he : compactDual D u p = inner ℝ p x-u x)
    (hd : DifferentiableAt ℝ (compactDual D u) p) : gradient (compactDual D u) p = x := by
  apply uniqueContactSlope hd
  intro q
  have hq := (compactDual_le_iff hD hne hu (p := q)).mp le_rfl x hx
  rw [he,real_inner_comm (q-p) x,inner_sub_left]
  linarith

private lemma globalSupportAt {w : Potential n} (hc : ConvexFn w) (x : Eu n) :
    ∃ p : Eu n, ∀ y, w x+inner ℝ p (y-x) ≤ w y := by
  have hconv : ConvexFn (fun y => w (x+y)) := by
    refine ⟨convex_univ,?_⟩
    intro y _ z _ a b ha hb hab
    have h := hc.2 (mem_univ (x+y)) (mem_univ (x+z)) ha hb hab
    simpa only [smul_add,add_add_add_comm (a • x) (a • y) (b • x),← add_smul,hab,one_smul] using h
  obtain ⟨p,hp⟩ := supportingSlope (hc.locallyLipschitz.continuous.comp (continuous_const.add continuous_id)) hconv
  exact ⟨p,fun y => by simpa [add_comm x] using hp (y-x)⟩

private lemma convexAEDifferentiable {w : Potential n} (hc : ConvexFn w) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ w x := by
  have localAE (k : ℕ) : ∀ᵐ x ∂volume, x ∈ ball (0 : Eu n) (k:ℝ) → DifferentiableAt ℝ w x := by
    have hK := (isCompact_closedBall (0 : Eu n) ((k:ℝ)+1)).image hc.locallyLipschitz.continuous
    obtain ⟨L,hL⟩ := (hc.subset (subset_univ _) (convex_ball 0 ((k:ℝ)+1))).exists_lipschitzOnWith_of_isBounded
      (show (k:ℝ) < (k:ℝ)+1 by linarith) (hK.isBounded.subset (image_mono ball_subset_closedBall))
    filter_upwards [hL.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hmem
    exact (hx hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
  filter_upwards [ae_all_iff.mpr localAE] with x hx
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  exact hx k (by simpa [mem_ball] using hk)

open Filter Real
/-- A radial left sum for a potential, with its contact slopes evaluated
at every node. The weights are the exact increments of squared radius. -/
private lemma radialSum (f : Space n → ℝ) (P : Space n → (Space n)) (x : Space n) (r : ℕ → ℝ) (N : ℕ) (b : ℝ)
    (inc : ∀ i<N, r i ≤ r (i+1)) (pos : ∀ i<N, 0<r i)
    (support : ∀ i<N, ∀ z, f (r i • x)+inner ℝ (P (r i • x)) (z-r i • x) ≤ f z) :
    (r N ^ 2-r 0 ^ 2)*b-2*(f (r N • x)-f (r 0 • x)) ≤
      ∑ i ∈ Finset.range N, max 0 ((r (i+1)^2-r i^2)*b -
        2*(r (i+1)-r i)/r i * inner ℝ (P (r i • x)) (r i • x)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi => inc i (Nat.lt_succ_of_lt hi))
      (fun i hi => pos i (Nat.lt_succ_of_lt hi)) (fun i hi => support i (Nat.lt_succ_of_lt hi))
    have step := support k (Nat.lt_succ_self _) (r (k+1) • x)
    rw [← sub_smul,real_inner_smul_right] at step
    have ratio : (2*(r (k+1)-r k)/r k)*r k=2*(r (k+1)-r k) := div_mul_cancel₀ _ (pos k (Nat.lt_succ_self _)).ne'
    rw [Finset.sum_range_succ]
    have bd := le_max_right 0 ((r (k+1)^2-r k^2)*b -
      2*(r (k+1)-r k)/r k * inner ℝ (P (r k • x)) (r k • x))
    rw [real_inner_smul_right,← mul_assoc,ratio] at bd ⊢
    linarith only [prev,step,bd]

private noncomputable def radialCost (P : Space n → (Space n)) (x : Space n) (r : ℕ → ℝ) (N : ℕ) (b : ℝ) :=
  ∑ i ∈ Finset.range N, max 0 ((r (i+1)^2-r i^2)*b -
    2*(r (i+1)-r i)/r i * inner ℝ (P (r i • x)) (r i • x))

/-- The error term is the full Fenchel gap at the contracted pair.
This is a finite sum inequality for nonsmooth convex potentials. -/
private lemma twoRadialSums (f g : Space n → ℝ) (P Q : Space n → (Space n)) (x p : Space n)
    (r : ℕ → ℝ) (N : ℕ) (b : ℝ) (atOne : r N=1)
    (inc : ∀ i<N, r i ≤ r (i+1)) (pos : ∀ i<N, 0<r i)
    (hp : ∀ i<N, ∀ z, f (r i • x)+inner ℝ (P (r i • x)) (z-r i • x) ≤ f z)
    (hq : ∀ i<N, ∀ z, g (r i • p)+inner ℝ (Q (r i • p)) (z-r i • p) ≤ g z)
    (contact : f x+g p=inner ℝ p x) :
    2*(1-r 0^2)*(b-inner ℝ p x)+
      2*(f (r 0 • x)+g (r 0 • p)-r 0^2*inner ℝ p x) ≤
      radialCost P x r N b + radialCost Q p r N b := by
  have l := radialSum f P x r N b inc pos hp
  have h := radialSum g Q p r N b inc pos hq
  rw [atOne,one_smul,one_pow] at l h
  unfold radialCost
  linarith only [l,h,contact]

private lemma specifiedTarget {n : ℕ} {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (hl : LipschitzWith L u) (ho : IsOpen Ω) (hne : Ω.Nonempty) (he : globalAlexandrov u Ω) :
    ∃ K : Set (Space n), IsOpen K ∧ Convex ℝ K ∧ K.Nonempty ∧ K=interior (dualDomain u) ∧ K ⊆ closedBall 0 (L:ℝ) ∧
      subgradientImage u Ω =ᵐ[volume] K := by
  refine ⟨interior (dualDomain u),isOpen_interior,(convexDual u).interior,
    targetInteriorNonempty ho hne he,rfl,interior_subset.trans (dualBound hl),?_⟩
  filter_upwards [compl_mem_ae_iff.mpr ((convexDual u).addHaar_frontier volume),
    compl_mem_ae_iff.mpr (outsideSlopesNull ho he)] with p hfront hout
  apply propext
  constructor
  · intro hp
    by_contra notInterior
    exact hfront ⟨subset_closure (imageSubsetDual u Ω hp),notInterior⟩
  · intro hp
    obtain ⟨x,_,hx⟩ := interiorSlopesAttained hl.continuous hp
    by_cases hxΩ : x ∈ Ω
    · exact ⟨x,hxΩ,hx⟩
    · exact (hout ⟨x,hxΩ,hx⟩).elim

private lemma specifiedTransport {n : ℕ} {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (hl : LipschitzWith L u) (ho : IsOpen Ω) (hne : Ω.Nonempty) (he : globalAlexandrov u Ω) :
    ∃ K : Set (Space n), IsOpen K ∧ Convex ℝ K ∧ K.Nonempty ∧ K=interior (dualDomain u) ∧ K ⊆ closedBall 0 (L:ℝ) ∧
      (volume.restrict Ω).map (gradient u) = volume.restrict K := by
  obtain ⟨K,hKo,hKc,hKn,canon,hKb,hK⟩ := specifiedTarget hl ho hne he
  refine ⟨K,hKo,hKc,hKn,canon,hKb,?_⟩
  let bad := {x : Space n | ¬ DifferentiableAt ℝ u x}
  have hb : MeasurableSet bad := (measurableSet_of_differentiableAt ℝ u).compl
  have hnull : volume bad = 0 := ae_iff.mp (hl.ae_differentiableAt (μ := volume))
  have hbad : volume (subgradientImage u bad) = 0 := by
    rw [he bad hb]; exact measure_mono_null inter_subset_left hnull
  have hg : Measurable (gradient u) :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.measurable.comp (measurable_fderiv ℝ u)
  ext A hA
  rw [Measure.map_apply hg hA,Measure.restrict_apply (hg hA),Measure.restrict_apply hA,
    ← he _ (hg hA)]
  apply measure_congr
  filter_upwards [hK,compl_mem_ae_iff.mpr hbad,
    compl_mem_ae_iff.mpr (outsideSlopesNull ho he)] with p htarget hgood hsource
  apply propext
  constructor
  · rintro ⟨x,hx,hp⟩
    have hxd : DifferentiableAt ℝ u x := by
      by_contra nh; exact hgood ⟨x,nh,hp⟩
    have hxo : x ∈ Ω := by
      by_contra nh; exact hsource ⟨x,nh,hp⟩
    exact ⟨uniqueContactSlope hxd hp ▸ hx, (Iff.of_eq htarget).mp ⟨x,hxo,hp⟩⟩
  · rintro ⟨hA',hin⟩
    obtain ⟨x,hx,hp⟩ := (Iff.of_eq htarget).mpr hin
    have hxd : DifferentiableAt ℝ u x := by
      by_contra nh; exact hgood ⟨x,nh,hp⟩
    exact ⟨x,show gradient u x ∈ A by rwa [uniqueContactSlope hxd hp],hp⟩

private noncomputable def supportMap {f : Space n → ℝ} (hf : ConvexOn ℝ univ f) (x : Space n) : Space n :=
  Classical.choose (globalSupportAt hf x)

private lemma supportMap_spec {f : Space n → ℝ} (hf : ConvexOn ℝ univ f) (x y : Space n) :
    f x+inner ℝ (supportMap hf x) (y-x) ≤ f y := (Classical.choose_spec (globalSupportAt hf x)) y

/-- A finite-radius conjugate provides the reverse map on the actual gradient
graph. Both supporting maps exist at every radial sample, even at a crease. -/
private theorem pairedDomainMaps {f : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L f) (conv : ConvexOn ℝ univ f)
    (op : IsOpen Ω) (ne : Ω.Nonempty) (bd : Bornology.IsBounded Ω) (eqn : globalAlexandrov f Ω) :
    ∃ (K : Set (Space n)) (g : Space n → ℝ) (P Q : Space n → (Space n)),
      g = compactDual (closure Ω) f ∧ IsOpen K ∧ Convex ℝ K ∧ K.Nonempty ∧ K=interior (dualDomain f) ∧ K ⊆ closedBall 0 (L:ℝ) ∧
      P =ᵐ[volume] gradient f ∧ AEMeasurable P volume ∧ AEMeasurable Q volume ∧
      (volume.restrict Ω).map P=volume.restrict K ∧
      (volume.restrict K).map Q=volume.restrict Ω ∧
      (∀ x y, f x+inner ℝ (P x) (y-x) ≤ f y) ∧
      (∀ p q, g p+inner ℝ (Q p) (q-p) ≤ g q) ∧
      (∀ x ∈ closure Ω, ∀ p, inner ℝ p x ≤ f x+g p) ∧
      ∀ᵐ x ∂volume.restrict Ω, f x+g (P x)=inner ℝ (P x) x ∧ Q (P x)=x := by
  obtain ⟨K,opK,ck,nk,canonical,bk,hmap⟩ := specifiedTransport lip op ne eqn
  let D := closure Ω
  have cD : IsCompact D := bd.isCompact_closure
  let g := compactDual D f
  have cg := compactDual_convex cD ne.closure lip.continuous.continuousOn
  let P := supportMap conv
  let Q := supportMap cg
  have sel {F : Space n → ℝ} (cv : ConvexOn ℝ univ F) :
      supportMap cv =ᵐ[volume] gradient F := by
    filter_upwards [convexAEDifferentiable cv] with x hx
    exact (uniqueContactSlope hx (supportMap_spec cv x)).symm
  have measG (F : Space n → ℝ) : Measurable (gradient F) :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.measurable.comp (measurable_fderiv ℝ F)
  have mP : AEMeasurable P volume := (measG f).aemeasurable.congr (sel conv).symm
  have mQ : AEMeasurable Q volume := (measG g).aemeasurable.congr (sel cg).symm
  have push : (volume.restrict Ω).map P=volume.restrict K :=
    (Measure.map_congr (ae_restrict_of_ae (sel conv))).trans hmap
  have good : ∀ᵐ p ∂(volume.restrict Ω).map P, DifferentiableAt ℝ g p := by
    rw [push]; exact ae_restrict_of_ae (convexAEDifferentiable cg)
  have reg := (ae_map_iff (mP.mono_measure Measure.restrict_le_self) (measurableSet_of_differentiableAt ℝ g)).mp good
  have both : ∀ᵐ x ∂volume.restrict Ω, f x+g (P x)=inner ℝ (P x) x ∧ Q (P x)=x := by
    filter_upwards [reg,ae_restrict_mem op.measurableSet] with x hx xΩ
    have xd : x∈D := subset_closure xΩ
    have contact : g (P x)=inner ℝ (P x) x-f x := by
      apply compactDual_eq xd
      intro y _
      have s := supportMap_spec conv x y
      change inner ℝ (P x) y-f y ≤ inner ℝ (P x) x-f x
      change f x+inner ℝ (P x) (y-x) ≤ f y at s
      rw [inner_sub_right] at s
      linarith
    have inverse := compactDual_gradient cD ne.closure lip.continuous.continuousOn xd contact hx
    refine ⟨by linarith,?_⟩
    exact (uniqueContactSlope hx (supportMap_spec cg (P x))).symm.trans inverse
  have back : (volume.restrict K).map Q=volume.restrict Ω := by
    rw [← push]
    have qmap : AEMeasurable Q ((volume.restrict Ω).map P) := push ▸ mQ.mono_measure Measure.restrict_le_self
    rw [AEMeasurable.map_map_of_aemeasurable qmap (mP.mono_measure Measure.restrict_le_self)]
    exact (Measure.map_congr (both.mono fun x h => h.2)).trans Measure.map_id
  refine ⟨K,g,P,Q,rfl,opK,ck,nk,canonical,bk,sel conv,mP,mQ,push,back,supportMap_spec conv,supportMap_spec cg,?_,both⟩
  intro x hx p
  have h := (compactDual_le_iff cD ne.closure lip.continuous.continuousOn (p := p)).mp le_rfl x hx
  change inner ℝ p x - f x ≤ g p at h
  linarith

/-- Every mesh of positive contraction factors gives this defect bound on the
actual volume-preserving graph from the global Alexandrov equation. -/
private theorem radialGridOnTransport {f : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L f) (cv : ConvexOn ℝ univ f) (op : IsOpen Ω) (ne : Ω.Nonempty)
    (cc : Convex ℝ Ω) (bd : Bornology.IsBounded Ω) (origin : (0:Space n) ∈ closure Ω)
    (ma : globalAlexandrov f Ω) :
    ∃ (K : Set (Space n)) (g : Space n → ℝ) (P Q : Space n → Space n),
      g = compactDual (closure Ω) f ∧ IsOpen K ∧ Convex ℝ K ∧ K.Nonempty ∧ K=interior (dualDomain f) ∧ K ⊆ closedBall 0 (L:ℝ) ∧
      P =ᵐ[volume] gradient f ∧ AEMeasurable P volume ∧ AEMeasurable Q volume ∧
      (volume.restrict Ω).map P=volume.restrict K ∧ (volume.restrict K).map Q=volume.restrict Ω ∧
      (∀ x y, f x+inner ℝ (P x) (y-x) ≤ f y) ∧
      (∀ᵐ x ∂volume.restrict Ω, f x+g (P x)=inner ℝ (P x) x) ∧
      ∀ᵐ x ∂volume.restrict Ω, Q (P x)=x ∧ ∀ (r : ℕ → ℝ) (N : ℕ) (b : ℝ),
        r N=1 → 0≤r 0 → r 0≤1 → (∀ i<N, r i≤r (i+1)) → (∀ i<N, 0<r i) →
        let p := P x
        let gap := f (r 0 • x)+g (r 0 • p)-r 0^2*inner ℝ p x
        0≤gap ∧ (inner ℝ p x ≤ b →
          2*(1-r 0^2)*max 0 (b-inner ℝ p x) + 2*gap ≤
            radialCost P x r N b + radialCost Q p r N b) := by
  obtain ⟨K,g,P,Q,gcanon,ko,kc,kn,canonical,kb,gradP,mp,mq,push,back,hp,hq,fenchel,contact⟩ :=
    pairedDomainMaps lip cv op ne bd ma
  refine ⟨K,g,P,Q,gcanon,ko,kc,kn,canonical,kb,gradP,mp,mq,push,back,hp,contact.mono (fun _ h => h.1),?_⟩
  filter_upwards [contact,ae_restrict_mem op.measurableSet] with x h hx
  refine ⟨h.2,?_⟩
  intro r N b last low high inc pos
  dsimp only
  have ins : r 0 • x ∈ closure Ω := by
    simpa using cc.closure origin (subset_closure hx) (sub_nonneg.mpr high) low
      (by ring : 1-r 0+r 0=1)
  have gap := fenchel _ ins (r 0 • P x)
  rw [real_inner_smul_left,real_inner_smul_right] at gap
  refine ⟨by nlinarith only [gap],?_⟩
  intro le
  rw [max_eq_right (sub_nonneg.mpr le)]
  exact twoRadialSums f g P Q x (P x) r N b last inc pos (fun i _ => hp _) (fun i _ => hq _) h.1

private lemma contractedVolume {S : Set (Space n)} (ms : MeasurableSet S) {t : ℝ}
    (pt : 0<t) (st : ∀ x ∈ S, t • x ∈ S) :
    (volume.restrict S).map (fun x : Space n => t • x) ≤
      ENNReal.ofReal ((t^n)⁻¹) • volume.restrict S := by
  have md : Measurable (fun x : Space n => t • x) := continuous_id.const_smul t |>.measurable
  apply Measure.le_iff.mpr
  intro B mb
  rw [Measure.map_apply md mb,Measure.restrict_apply (md mb),Measure.smul_apply,Measure.restrict_apply mb]
  have sub : (fun x : Space n => t • x) ⁻¹' B ∩ S ⊆ (fun x : Space n => t • x) ⁻¹' (B ∩ S) :=
    fun x hx => ⟨hx.1,st x hx.2⟩
  apply (measure_mono sub).trans
  rw [← Measure.map_apply md (mb.inter ms),Measure.map_addHaar_smul volume pt.ne',Measure.smul_apply]
  simp [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg pt.le n))]

private noncomputable def capValue (P : Space n → Space n) (b : ℝ) (x : Space n) : ENNReal :=
  ENNReal.ofReal (b-inner ℝ (P x) x)
private noncomputable def capIntegral (P : Space n → Space n) (S : Set (Space n)) (b : ℝ) :=
  ∫⁻ x in S, capValue P b x

private lemma capMeas {P : Space n → Space n} (hp : AEMeasurable P volume) (b : ℝ) :
    AEMeasurable (capValue P b) volume :=
  ENNReal.continuous_ofReal.measurable.comp_aemeasurable (aemeasurable_const.sub (continuous_inner.measurable.comp_aemeasurable (hp.prodMk aemeasurable_id)))

private lemma scaledCap {P : Space n → Space n} {S : Set (Space n)} (ms : MeasurableSet S)
    (mp : AEMeasurable P volume) (b : ℝ) {t : ℝ} (pt : 0<t) (st : ∀ x ∈ S, t • x ∈ S) :
    (∫⁻ x in S, capValue P b (t • x)) ≤ ENNReal.ofReal ((t^n)⁻¹) * capIntegral P S b := by
  let m := volume.restrict S
  let d := fun x : Space n => t • x
  have md : Measurable d := (continuous_id.const_smul t).measurable
  have bd := contractedVolume ms pt st
  have aeC : AEMeasurable (capValue P b) (m.map d) :=
    ((capMeas mp b).mono_measure (Measure.restrict_le_self (s := S))).smul_measure
      (ENNReal.ofReal ((t^n)⁻¹)) |>.mono_measure bd
  rw [← lintegral_map' aeC md.aemeasurable]
  exact (lintegral_mono' bd (fun _ => le_rfl)).trans_eq (lintegral_smul_measure _ _)

private noncomputable def nodeWeight (t u : ℝ) := 2*(u-t)/t
private noncomputable def nodeHeight (t u b : ℝ) := t*(u+t)*b/2

private lemma liftedCost {P : Space n → Space n} (x : Space n) {r : ℕ → ℝ} {N : ℕ} (b : ℝ)
    (inc : ∀ i<N, r i ≤ r (i+1)) (pos : ∀ i<N, 0<r i) :
    ENNReal.ofReal (radialCost P x r N b) = ∑ i ∈ Finset.range N,
      ENNReal.ofReal (nodeWeight (r i) (r (i+1))) * capValue P (nodeHeight (r i) (r (i+1)) b) (r i • x) := by
  unfold radialCost
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left _ _)]
  apply Finset.sum_congr rfl; intro i hi
  have pp := pos i (Finset.mem_range.mp hi)
  have pw : 0 ≤ nodeWeight (r i) (r (i+1)) := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (inc i (Finset.mem_range.mp hi)))) pp.le
  rw [capValue,← ENNReal.ofReal_mul pw,ENNReal.ofReal_max]
  simp only [ENNReal.ofReal_zero,zero_le,sup_of_le_right]
  congr 1
  dsimp [nodeWeight,nodeHeight]
  field_simp; ring

private lemma capAfterScaling {P : Space n → Space n} (mp : AEMeasurable P volume) (b : ℝ)
    {t : ℝ} (pt : 0<t) : AEMeasurable (fun x => capValue P b (t • x)) volume := by
  apply (capMeas mp b).comp_quasiMeasurePreserving
  refine ⟨(continuous_id.const_smul t).measurable,?_⟩
  rw [Measure.map_addHaar_smul volume pt.ne']; exact Measure.smul_absolutelyContinuous

private lemma integratedCost {P : Space n → Space n} {S : Set (Space n)}
    (mp : AEMeasurable P volume) (ms : MeasurableSet S) {r : ℕ → ℝ} {N : ℕ} (b : ℝ)
    (inc : ∀ i<N, r i ≤ r (i+1)) (pos : ∀ i<N, 0<r i)
    (shrink : ∀ i<N, ∀ x∈S, r i • x ∈ S) :
    (AEMeasurable (fun x => ENNReal.ofReal (radialCost P x r N b)) volume) ∧
    (∫⁻ x in S, ENNReal.ofReal (radialCost P x r N b)) ≤
      ∑ i ∈ Finset.range N, ENNReal.ofReal (nodeWeight (r i) (r (i+1))) *
        (ENNReal.ofReal ((r i^n)⁻¹) * capIntegral P S (nodeHeight (r i) (r (i+1)) b)) := by
  let w i := ENNReal.ofReal (nodeWeight (r i) (r (i+1)))
  let c i := nodeHeight (r i) (r (i+1)) b
  let Z i (x : Space n) := w i * capValue P (c i) (r i • x)
  have meas (i) (hi : i ∈ Finset.range N) : AEMeasurable (Z i) volume :=
    aemeasurable_const.mul (capAfterScaling mp (c i) (pos i (Finset.mem_range.mp hi)))
  simp_rw [liftedCost _ b inc pos]
  refine ⟨(Finset.range N).aemeasurable_fun_sum meas,?_⟩
  rw [lintegral_finsetSum' _ (fun i hi => (meas i hi).mono_measure Measure.restrict_le_self)]
  apply Finset.sum_le_sum
  intro i hi
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (scaledCap ms mp (c i) (pos i (Finset.mem_range.mp hi))
    (shrink i (Finset.mem_range.mp hi))) _

/-- Both marginals give the same truncated first moment of the pairing. -/
private lemma capSwap {S K : Set (Space n)} {P Q : Space n → Space n}
    (mp : AEMeasurable P volume) (mq : AEMeasurable Q volume)
    (push : (volume.restrict S).map P=volume.restrict K)
    (back : ∀ᵐ x ∂volume.restrict S, Q (P x)=x) (b : ℝ) :
    capIntegral Q K b=capIntegral P S b := by
  unfold capIntegral
  have meas := (capMeas mq b).mono_measure (Measure.restrict_le_self (s := K))
  rw [← push] at meas ⊢
  rw [lintegral_map' meas (mp.mono_measure Measure.restrict_le_self)]
  apply lintegral_congr_ae
  filter_upwards [back] with x hx
  simp only [capValue,hx,real_inner_comm x (P x)]

private noncomputable def scaledGap (f g : Space n → ℝ) (P : Space n → Space n)
    (s b : ℝ) (x : Space n) : ENNReal :=
  if inner ℝ (P x) x ≤ b then ENNReal.ofReal (2*(f (s • x)+g (s • P x)-s^2*inner ℝ (P x) x)) else 0

private noncomputable def gapMoment (f g : Space n → ℝ) (P : Space n → Space n)
    (S : Set (Space n)) (s b : ℝ) : ℝ :=
  (∫⁻ x in S, scaledGap f g P s b x).toReal/2

private lemma radialMomentGrid {S K : Set (Space n)} (ms : MeasurableSet S) (mk : MeasurableSet K)
    {P Q : Space n → Space n} (mp : AEMeasurable P volume) (mq : AEMeasurable Q volume)
    (push : (volume.restrict S).map P=volume.restrict K) (inv : ∀ᵐ x ∂volume.restrict S, Q (P x)=x)
    (r : ℕ → ℝ) (N : ℕ) (b : ℝ) (inc : ∀ i<N, r i≤r (i+1)) (pos : ∀ i<N, 0<r i)
    (ps : ∀ i<N, ∀ x∈S, r i • x ∈ S) (qs : ∀ i<N, ∀ p∈K, r i • p ∈ K)
    (defect : Space n → ENNReal)
    (bound : ∀ᵐ x ∂volume.restrict S, ENNReal.ofReal (2*(1-r 0^2))*capValue P b x + defect x ≤
      ENNReal.ofReal (radialCost P x r N b)+ENNReal.ofReal (radialCost Q (P x) r N b)) :
    ENNReal.ofReal (2*(1-r 0^2)) * capIntegral P S b + (∫⁻ x in S, defect x) ≤
      2 * ∑ i ∈ Finset.range N, ENNReal.ofReal (nodeWeight (r i) (r (i+1))) *
        (ENNReal.ofReal ((r i^n)⁻¹) * capIntegral P S (nodeHeight (r i) (r (i+1)) b)) := by
  obtain ⟨measP,sumP⟩ := integratedCost mp ms b inc pos ps
  obtain ⟨measQ,sumQ⟩ := integratedCost mq mk b inc pos qs
  have h := lintegral_mono_ae bound
  have aem := ((capMeas mp b).mono_measure (Measure.restrict_le_self (s := S))).const_mul (ENNReal.ofReal (2*(1-r 0^2)))
  rw [lintegral_add_left' aem,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left' (measP.mono_measure Measure.restrict_le_self)] at h
  have qmeas := measQ.mono_measure (Measure.restrict_le_self (s := K))
  rw [← push] at qmeas
  rw [← lintegral_map' qmeas (mp.mono_measure Measure.restrict_le_self),push] at h
  simp_rw [capSwap mp mq push inv] at sumQ
  exact h.trans ((add_le_add sumP sumQ).trans_eq (two_mul _).symm)

/-- For the normalized transport in the question, the same finite-mesh
inequality holds on both convex domains, including a boundary basepoint. -/
private theorem normalizedRadialMoments {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω) (ne : Ω.Nonempty)
    (cc : Convex ℝ Ω) (bd : Bornology.IsBounded Ω) (origin : (0:Space n) ∈ closure Ω)
    (ma : globalAlexandrov u Ω) (v : Space n) (sv : ∀ x, u 0+inner ℝ v x ≤ u x) :
    ∃ (K : Set (Space n)) (P : Space n → Space n) (g : Space n → ℝ),
      g = compactDual (closure Ω) (tiltAtZero u v) ∧
      (∀ᵐ x ∂volume.restrict Ω, tiltAtZero u v x+g (P x)=inner ℝ (P x) x) ∧
      (∀ x, u 0+inner ℝ v x ≤ u x) ∧ IsOpen K ∧ Convex ℝ K ∧ (0:Space n) ∈ closure K ∧
      (∀ x, 0 ≤ inner ℝ (P x) x) ∧ P =ᵐ[volume.restrict Ω] gradient (tiltAtZero u v) ∧ (volume.restrict Ω).map P=volume.restrict K ∧
      ∀ (r : ℕ → ℝ) (N : ℕ) (b : ℝ), r N=1 → 0≤r 0 → r 0≤1 →
        (∀ i<N, r i≤r (i+1)) → (∀ i<N, 0<r i ∧ r i≤1) →
        ENNReal.ofReal (2*(1-r 0^2)) * capIntegral P Ω b + (∫⁻ x in Ω, scaledGap (tiltAtZero u v) g P (r 0) b x) ≤
          2 * ∑ i ∈ Finset.range N, ENNReal.ofReal (nodeWeight (r i) (r (i+1))) *
            (ENNReal.ofReal ((r i^n)⁻¹) * capIntegral P Ω (nodeHeight (r i) (r (i+1)) b)) := by
  let f := tiltAtZero u v
  have cf := tiltConvex cv v
  have lf : LipschitzWith (L+‖v‖₊) f := by
    apply LipschitzWith.of_dist_le_mul; intro x y
    have a := lip.dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at a ⊢
    have form : f x-f y=(u x-u y)-inner ℝ v (x-y) := by
      simp only [f,tiltAtZero,inner_sub_right]; ring
    rw [form,NNReal.coe_add,coe_nnnorm,add_mul]
    exact (abs_sub _ _).trans (add_le_add a (abs_real_inner_le_norm _ _))
  have mf := tiltAlexandrov ma v
  obtain ⟨K,g,P,Q,gcanon,ok,ck,kn,canonical,_,gp,mp,mq,push,_,supp,contact,grid⟩ :=
    radialGridOnTransport lf cf op ne cc bd origin mf
  have ko : (0:Space n)∈closure K := by
    rw [canonical,(convexDual f).closure_interior_eq_closure_of_nonempty_interior
      (targetInteriorNonempty op ne mf)]
    apply subset_closure
    refine ⟨0,fun y => ?_⟩
    simp only [f,tiltAtZero,inner_zero_left]; linarith only [sv y]
  have Pgrad : P =ᵐ[volume.restrict Ω] gradient f := by
    exact ae_restrict_of_ae gp
  have positive (x : Space n) : 0 ≤ inner ℝ (P x) x := by
    have h := supp x 0
    simp only [f,tiltAtZero,inner_zero_right,zero_sub,inner_neg_right] at h
    linarith only [sv x,h]
  refine ⟨K,P,g,gcanon,contact,sv,ok,ck,ko,positive,Pgrad,push,?_⟩
  intro r N b one lo hi inc range
  have stay {S : Set (Space n)} (oS : IsOpen S) (cS : Convex ℝ S) (zS : (0:Space n) ∈ closure S)
      (i) (hi : i<N) (x) (hx : x∈S) : r i • x ∈ S := by
    have h := cS.combo_closure_interior_mem_interior zS (oS.interior_eq.symm ▸ hx)
      (sub_nonneg.mpr (range i hi).2) (range i hi).1 (by ring : 1-r i+r i=1)
    simpa [oS.interior_eq] using h
  apply radialMomentGrid op.measurableSet ok.measurableSet mp mq push (grid.mono fun x hx => hx.1)
    r N b inc (fun i hi => (range i hi).1) (stay op cc origin) (stay ok ck ko)
  filter_upwards [grid] with x hx
  have pc : 0≤2*(1-r 0^2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (by linarith : 0≤1+r 0)]
  have nn (F : Space n → Space n) (y) : 0≤radialCost F y r N b := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  obtain ⟨gap,est⟩ := hx.2 r N b one lo hi inc (fun i hi => (range i hi).1)
  by_cases h : inner ℝ (P x) x ≤ b
  · have H := est h
    rw [max_eq_right (sub_nonneg.mpr h)] at H
    rw [scaledGap,if_pos h,capValue,← ENNReal.ofReal_mul pc,← ENNReal.ofReal_add
      (mul_nonneg pc (sub_nonneg.mpr h)) (mul_nonneg (by norm_num) gap),← ENNReal.ofReal_add (nn P x) (nn Q _)]
    exact ENNReal.ofReal_le_ofReal H
  · simp [scaledGap,h,capValue,ENNReal.ofReal_eq_zero.mpr (by linarith : b-inner ℝ (P x) x≤0)]

private noncomputable def realCap (P : Space n → Space n) (S : Set (Space n)) (b : ℝ) : ℝ :=
  ∫ x in S, max 0 (b-inner ℝ (P x) x)

private lemma realCapData {S : Set (Space n)} (finite : volume S≠⊤)
    {P : Space n → Space n} (meas : AEMeasurable P (volume.restrict S))
    (pos : ∀ x, 0 ≤ inner ℝ (P x) x) :
    Continuous (realCap P S) ∧ (∀ b, 0 ≤ realCap P S b) ∧
      ∀ b, capIntegral P S b=ENNReal.ofReal (realCap P S b) := by
  let μ := volume.restrict S
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using finite.lt_top⟩
  let f (b : ℝ) (x : Space n) := max 0 (b-inner ℝ (P x) x)
  have pair : AEMeasurable (fun x => inner ℝ (P x) x) μ :=
    continuous_inner.measurable.comp_aemeasurable (meas.prodMk aemeasurable_id)
  have intg (b : ℝ) : Integrable (f b) μ := by
    apply (integrable_const (max 0 b)).mono' (aemeasurable_const.max (aemeasurable_const.sub pair)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖max 0 (b-inner ℝ (P x) x)‖ ≤ max 0 b
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left (0:ℝ) _)]
      exact max_le_max le_rfl (sub_le_self _ (pos _))
  have lip : LipschitzWith (μ.real univ).toNNReal (realCap P S) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq,Real.dist_eq]
    change |(∫ x, f a x ∂μ)-(∫ x, f b x ∂μ)| ≤ _
    rw [← integral_sub (intg a) (intg b),Real.coe_toNNReal _ measureReal_nonneg]
    apply abs_integral_le_integral_abs.trans
    have bd (x : Space n) : |f a x-f b x| ≤ |a-b| := by
      dsimp [f]
      rcases le_total (inner ℝ (P x) x) a with ha|ha
      · rw [max_eq_right (sub_nonneg.mpr ha)]
        rcases le_total (inner ℝ (P x) x) b with hb|hb
        · rw [max_eq_right (sub_nonneg.mpr hb),sub_sub_sub_cancel_right]
        · rw [max_eq_left (sub_nonpos.mpr hb),sub_zero,abs_of_nonneg (sub_nonneg.mpr ha)]
          linarith [le_abs_self (a-b)]
      · rw [max_eq_left (sub_nonpos.mpr ha),zero_sub,abs_neg,abs_of_nonneg (le_max_left _ _)]
        exact max_le (abs_nonneg _) (by linarith [neg_abs_le (a-b)])
    exact (integral_mono ((intg a).sub (intg b)).abs (integrable_const |a-b|) bd).trans_eq (by simp)
  refine ⟨lip.continuous,fun b => integral_nonneg (fun _ => le_max_left _ _),?_⟩
  intro b
  have v := ofReal_integral_eq_lintegral_ofReal (intg b) (Eventually.of_forall fun x => le_max_left 0 _)
  change _ = ENNReal.ofReal (∫ x, f b x ∂μ)
  rw [v]
  apply lintegral_congr
  intro x
  simp [capValue,f,ENNReal.ofReal_max]

private def realMomentGrid (n : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ (r : ℕ → ℝ) (N : ℕ) (b : ℝ), r N=1 → 0≤r 0 → r 0≤1 →
    (∀ i<N, r i≤r (i+1)) → (∀ i<N, 0<r i ∧ r i≤1) →
      (1-r 0^2)*F b ≤ ∑ i ∈ Finset.range N, nodeWeight (r i) (r (i+1)) *
        ((r i^n)⁻¹ * F (nodeHeight (r i) (r (i+1)) b))

private theorem realTransportGrid {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω) (ne : Ω.Nonempty)
    (cc : Convex ℝ Ω) (bd : Bornology.IsBounded Ω) (origin : (0:Space n) ∈ closure Ω)
    (ma : globalAlexandrov u Ω) (v : Space n) (sv : ∀ x, u 0+inner ℝ v x ≤ u x) :
    ∃ (K : Set (Space n)) (P : Space n → Space n) (g : Space n → ℝ),
      g = compactDual (closure Ω) (tiltAtZero u v) ∧
      (∀ᵐ x ∂volume.restrict Ω, tiltAtZero u v x+g (P x)=inner ℝ (P x) x) ∧
      (∀ x, u 0+inner ℝ v x ≤ u x) ∧ IsOpen K ∧ Convex ℝ K ∧ (0:Space n) ∈ closure K ∧
      P =ᵐ[volume.restrict Ω] gradient (tiltAtZero u v) ∧ (volume.restrict Ω).map P=volume.restrict K ∧
      Continuous (realCap P Ω) ∧ (∀ b, 0 ≤ realCap P Ω b) ∧
      (∀ s b : ℝ, 0<s → s<1 → (∫⁻ x in Ω, scaledGap (tiltAtZero u v) g P s b x) ≠ ⊤) ∧
      realMomentGrid n (realCap P Ω) ∧
      ∀ (r : ℕ → ℝ) (N : ℕ) (b : ℝ), r N=1 → 0≤r 0 → r 0≤1 →
        (∀ i<N, r i≤r (i+1)) → (∀ i<N, 0<r i ∧ r i≤1) →
          (1-r 0^2)*realCap P Ω b+gapMoment (tiltAtZero u v) g P Ω (r 0) b ≤
            ∑ i ∈ Finset.range N, nodeWeight (r i) (r (i+1)) *
              ((r i^n)⁻¹ * realCap P Ω (nodeHeight (r i) (r (i+1)) b)) := by
  obtain ⟨K,P,g,gcanon,contact,_,ok,ck,ko,nn,gp,push,grid⟩ := normalizedRadialMoments lip cv op ne cc bd origin ma v sv
  have mP : AEMeasurable P (volume.restrict Ω) := (show Measurable (gradient (tiltAtZero u v)) from
    (toDual ℝ (Space n)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).aemeasurable.congr gp.symm
  obtain ⟨cont,nonneg,convertCap⟩ := realCapData bd.measure_lt_top.ne mP nn
  refine ⟨K,P,g,gcanon,contact,sv,ok,ck,ko,gp,push,cont,nonneg,?_,?_⟩
  · intro s b ps hs
    let r : ℕ → ℝ := fun i => if i=0 then s else 1
    have H := grid r 1 b (by simp [r]) (by simpa [r] using ps.le) (by simpa [r] using hs.le)
      (by intro i hi; obtain rfl : i=0 := Nat.lt_one_iff.mp hi; simpa [r] using hs.le)
      (by intro i hi; obtain rfl : i=0 := Nat.lt_one_iff.mp hi; simpa [r] using And.intro ps hs.le)
    have finite := ne_top_of_le_ne_top (by
      simp only [Finset.sum_range_one,convertCap]
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))) H
    simpa only [r,if_pos rfl] using ne_top_of_le_ne_top finite le_add_self
  suffices strong : ∀ (r : ℕ → ℝ) (N : ℕ) (b : ℝ), r N=1 → 0≤r 0 → r 0≤1 →
      (∀ i<N, r i≤r (i+1)) → (∀ i<N, 0<r i ∧ r i≤1) →
      (1-r 0^2)*realCap P Ω b+gapMoment (tiltAtZero u v) g P Ω (r 0) b ≤
        ∑ i ∈ Finset.range N, nodeWeight (r i) (r (i+1)) *
          ((r i^n)⁻¹ * realCap P Ω (nodeHeight (r i) (r (i+1)) b)) by
    refine ⟨?_,strong⟩
    intro r N b last lo hi inc pos
    exact (le_add_of_nonneg_right (by unfold gapMoment; positivity)).trans (strong r N b last lo hi inc pos)
  intro r N b last lo hi inc pos
  have H := grid r N b last lo hi inc pos
  let A i := nodeWeight (r i) (r (i+1))*((r i^n)⁻¹*realCap P Ω (nodeHeight (r i) (r (i+1)) b))
  have pw (i) (h : i∈Finset.range N) : 0≤nodeWeight (r i) (r (i+1)) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (inc i (Finset.mem_range.mp h)))) (pos i (Finset.mem_range.mp h)).1.le
  have invp (i) (h : i∈Finset.range N) : 0≤(r i ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg (pos i (Finset.mem_range.mp h)).1.le _)
  have pn (i) (h : i∈Finset.range N) : 0≤A i := mul_nonneg (pw i h) (mul_nonneg (invp i h) (nonneg _))
  have pc : 0 ≤ 2*(1-r 0^2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (by linarith : 0≤1+r 0)]
  have eqR : ENNReal.ofReal (∑ i ∈ Finset.range N,A i) =
      ∑ i ∈ Finset.range N, ENNReal.ofReal (nodeWeight (r i) (r (i+1))) *
        (ENNReal.ofReal ((r i^n)⁻¹)*capIntegral P Ω (nodeHeight (r i) (r (i+1)) b)) := by
    rw [ENNReal.ofReal_sum_of_nonneg pn]
    apply Finset.sum_congr rfl; intro i hi
    dsimp only [A]
    rw [ENNReal.ofReal_mul (pw i hi),ENNReal.ofReal_mul (invp i hi),convertCap]
  rw [← eqR,convertCap,← ENNReal.ofReal_mul pc] at H
  have two : (2:ENNReal)=ENNReal.ofReal 2 := by norm_num
  have rewriteTwo (x : ℝ) : (2:ENNReal)*ENNReal.ofReal x=ENNReal.ofReal (2*x) := by
    rw [two,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  rw [rewriteTwo] at H
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top H
  have val := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ne_top_of_le_ne_top fin le_add_self),
    ENNReal.toReal_ofReal (mul_nonneg pc (nonneg _)),ENNReal.toReal_ofReal
      (mul_nonneg (by norm_num) (Finset.sum_nonneg pn))] at val
  unfold gapMoment
  change _ ≤ ∑ i ∈ Finset.range N,A i
  linarith only [val]

private lemma meshExponentSum (N : ℕ) :
    ∑ i ∈ Finset.range N, ((i:ℝ)-(N:ℝ)) = -((N:ℝ)*(N+1)/2) := by
  have sumID (k : ℕ) : ∑ i ∈ Finset.range k, (i:ℝ) = (k:ℝ)*(k-1)/2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
  rw [Finset.sum_sub_distrib,sumID]; simp; ring

/-- On a sufficiently fine geometric mesh every power strictly above
the critical exponent gives a strict supersolution near unit dilation. -/
private lemma meshSupersolution (n : ℕ) {beta : ℝ} (hbeta : (n:ℝ)/2<beta) :
    ∃ N : ℕ, 0<N ∧ ∀ᶠ q : ℝ in 𝓝[>] 1,
      ((q+1)/2)^beta * (∑ i ∈ Finset.range N, q^((2+2*beta-n)*((i:ℝ)-N))) <
        ∑ i ∈ Finset.range N, q^(2*((i:ℝ)-N)) := by
  have dpos : 0<2*beta-n := by linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (beta/(2*beta-n))
  let N := j+1
  have pN : 0<(N:ℝ) := by dsimp [N]; positivity
  have size : beta<(2*beta-n)*((N:ℝ)+1) := by
    have H := (div_lt_iff₀ dpos).mp hj
    dsimp [N]; push_cast; nlinarith only [H,dpos]
  let series (k q : ℝ) := ∑ i ∈ Finset.range N, q^(k*((i:ℝ)-N))
  have derivS (k : ℝ) : HasDerivAt (series k) (k*(-((N:ℝ)*(N+1)/2))) 1 := by
    have term (i : ℕ) : HasDerivAt (fun q : ℝ => q^(k*((i:ℝ)-N))) (k*((i:ℝ)-N)) 1 := by
      simpa using (Real.hasDerivAt_rpow_const (p := k*((i:ℝ)-N)) (Or.inl one_ne_zero))
    have H := HasDerivAt.fun_sum (u := Finset.range N) (fun i _ => term i)
    rwa [← Finset.mul_sum,meshExponentSum] at H
  have value (k : ℝ) : series k 1=N := by simp [series]
  let weight (q : ℝ) := ((q+1)/2)^beta
  have dw : HasDerivAt weight (beta/2) 1 := by
    have D := ((((hasDerivAt_id (1:ℝ)).add_const 1).div_const 2).rpow_const (p := beta)
      (Or.inl (by norm_num : (id (1:ℝ)+1)/2≠0)))
    convert D using 1 <;> norm_num [weight] <;> ring
  let F (q : ℝ) := series 2 q-weight q*series (2+2*beta-n) q
  have w1 : weight 1=1 := by norm_num [weight]
  have z : F 1=0 := by simp [F,value,w1]
  have D := (derivS 2).sub (dw.mul (derivS (2+2*beta-n)))
  rw [value,w1,one_mul] at D
  have positive : 0 < 2*(-((N:ℝ)*(N+1)/2)) -
      (beta/2*N+(2+2*beta-n)*(-((N:ℝ)*(N+1)/2))) := by
    nlinarith only [mul_pos pN (sub_pos.mpr size)]
  have D' : HasDerivAt F _ 1 := D
  have H := (hasDerivAt_iff_tendsto_slope.mp D').mono_left
    (nhdsWithin_mono (1:ℝ) (show Ioi 1 ⊆ ({1}:Set ℝ)ᶜ from fun x hx => by simpa using ne_of_gt hx))
  refine ⟨N,Nat.succ_pos _,?_⟩
  filter_upwards [H.eventually (lt_mem_nhds positive),self_mem_nhdsWithin] with q h hq
  rw [slope_def_field,z,sub_zero] at h
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hq)).mp h)
private noncomputable def meshRadius (q : ℝ) (N i : ℕ) := q^((i:ℝ)-N)

private lemma meshFacts {q : ℝ} (hq : 1<q) (N : ℕ) :
    let r := meshRadius q N
    r N=1 ∧ (∀ i, 0<r i) ∧ (∀ i, r (i+1)=q*r i) ∧
    (∀ i≤N, r i≤1) ∧ ∀ i<N, nodeHeight (r i) (r (i+1)) 1 < 1 := by
  let r := meshRadius q N
  have p i : 0<r i := Real.rpow_pos_of_pos (by linarith) _
  have atN : r N=1 := by simp [r,meshRadius]
  have step (i : ℕ) : r (i+1)=q*r i := by
    dsimp [r,meshRadius]; push_cast
    rw [show (i:ℝ)+1-N=1+(i-N) by ring,Real.rpow_add (by linarith : 0<q),Real.rpow_one]
  have small i (hi : i≤N) : r i≤1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (sub_nonpos.mpr (by exact_mod_cast hi))
  refine ⟨atN,p,step,small,?_⟩
  intro i hi
  have a := small (i+1) hi
  have b : r i < r (i+1) := by rw [step]; nlinarith only [mul_pos (p i) (sub_pos.mpr hq)]
  change r i * (r (i+1)+r i) * 1 / 2 < 1
  nlinarith only [a,b,p i,mul_pos (by linarith : 0<1-r i) (by linarith [p i] : 0<r (i+1)+r i),small i hi.le]

private lemma meshCostStrict (n : ℕ) {beta : ℝ} (hb : (n:ℝ)/2<beta) :
    ∃ N : ℕ, 0<N ∧ ∀ᶠ q : ℝ in 𝓝[>] 1,
      let r := meshRadius q N
      (∑ i ∈ Finset.range N, nodeWeight (r i) (r (i+1))*
        ((r i^n)⁻¹*(nodeHeight (r i) (r (i+1)) 1)^(1+beta))) < 1-r 0^2 := by
  obtain ⟨N,pN,asym⟩ := meshSupersolution n hb
  refine ⟨N,pN,?_⟩
  filter_upwards [asym,self_mem_nhdsWithin] with q est hq
  change 1<q at hq
  let r := meshRadius q N
  obtain ⟨endR,pos,step,_,_⟩ := meshFacts hq N
  change ∀ i, r (i+1)=q*r i at step
  change r N=1 at endR
  change ∀ i, 0<r i at pos
  have pq : 0<q := by linarith
  let m := (q+1)/2
  have pm : 0<m := by dsimp [m]; linarith
  have exactTerm (i : ℕ) :
      nodeWeight (r i) (r (i+1))*((r i^n)⁻¹*(nodeHeight (r i) (r (i+1)) 1)^(1+beta)) =
      (q^2-1)*m^beta*q^((2+2*beta-n)*((i:ℝ)-N)) := by
    have w : nodeWeight (r i) (r (i+1))=2*(q-1) := by
      dsimp [nodeWeight]; rw [step]; field_simp [(pos i).ne']
    have c : nodeHeight (r i) (r (i+1)) 1=(r i*r i)*m := by
      dsimp [nodeHeight,m]; rw [step]; ring
    have powR : (r i^n)⁻¹ * ((r i*r i)^(1+beta))=r i^(2+2*beta-n) := by
      rw [← Real.rpow_natCast,← Real.rpow_neg (pos i).le,Real.mul_rpow (pos i).le (pos i).le,
        ← Real.rpow_add (pos i),← Real.rpow_add (pos i)]
      congr 1; ring
    have powQ : r i^(2+2*beta-n)=q^((2+2*beta-n)*((i:ℝ)-N)) := by
      dsimp [r,meshRadius]; rw [← Real.rpow_mul pq.le,mul_comm]
    rw [w,c,Real.mul_rpow (mul_nonneg (pos i).le (pos i).le) pm.le,← mul_assoc ((r i^n)⁻¹),
      powR,powQ,Real.rpow_add pm,Real.rpow_one]
    dsimp [m]; ring
  have telesc : (q^2-1)*(∑ i ∈ Finset.range N,q^(2*((i:ℝ)-N)))=1-r 0^2 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i ∈ Finset.range N,(r (i+1)^2-r i^2) := by
        apply Finset.sum_congr rfl; intro i _
        have powQ : q^(2*((i:ℝ)-N))=r i^2 := by
          rw [mul_comm,Real.rpow_mul pq.le]; exact Real.rpow_two _
        rw [powQ,step]; ring
      _ = _ := by rw [Finset.sum_range_sub (fun i => r i^2),endR]; norm_num
  change (∑ i ∈ Finset.range N, nodeWeight (r i) (r (i+1))*((r i^n)⁻¹*(nodeHeight (r i) (r (i+1)) 1)^(1+beta))) < 1-r 0^2
  simp_rw [exactTerm]
  rw [← Finset.mul_sum,← telesc,mul_assoc]
  exact mul_lt_mul_of_pos_left est (by nlinarith only [mul_pos (sub_pos.mpr hq) (by linarith : 0<q+1)])

/-- Comparison with powers on a compact interval yields the sharp exponent,
without differentiating the volume of a moving sublevel set. -/
private theorem momentMonotonicity {F : ℝ → ℝ} (cf : Continuous F) (nn : ∀ b, 0≤F b)
    (grid : realMomentGrid n F) :
    AntitoneOn (fun b => F b/b^(1+(n:ℝ)/2)) (Ioi 0) := by
  have above (beta : ℝ) (hb : (n:ℝ)/2<beta) :
      AntitoneOn (fun b => F b/b^(1+beta)) (Ioi 0) := by
    intro a pa b pb ab
    change 0<a at pa
    change 0<b at pb
    let Z (x : ℝ) := F x/x^(1+beta)
    by_contra! bad
    change Z a<Z b at bad
    have cont : ContinuousOn Z (Icc a b) := by
      apply cf.continuousOn.div
      · apply continuousOn_of_forall_continuousAt
        intro y hy
        exact Real.continuousAt_rpow_const _ _ (Or.inl (pa.trans_le hy.1).ne')
      · intro y hy; exact (Real.rpow_pos_of_pos (pa.trans_le hy.1) _).ne'
    obtain ⟨x,hx,mx⟩ := isCompact_Icc.exists_isMaxOn ⟨a,left_mem_Icc.mpr ab⟩ cont
    have ax : a<x := lt_of_le_of_ne hx.1 (fun eq => by
      have H := mx (right_mem_Icc.mpr ab); rw [← eq] at H; exact bad.not_ge H)
    have px := pa.trans ax
    have positive : 0<F x := by
      have ge : 0≤Z a := div_nonneg (nn _) (Real.rpow_pos_of_pos pa _).le
      have posZ := (ge.trans_lt bad).trans_le (mx (right_mem_Icc.mpr ab))
      exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos px _)).mp posZ
    obtain ⟨N,pN,strict⟩ := meshCostStrict n hb
    have close (i : ℕ) : ∀ᶠ q : ℝ in 𝓝[>] 1,
        a < nodeHeight (meshRadius q N i) (meshRadius q N (i+1)) x := by
      have c (i : ℕ) : ContinuousAt (fun q => meshRadius q N i) 1 :=
        Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
      have h : ContinuousAt (fun q => nodeHeight (meshRadius q N i) (meshRadius q N (i+1)) x) 1 :=
        (((c i).mul ((c (i+1)).add (c i))).mul (continuousAt_const (y := x))).div_const 2
      have lim : Tendsto (fun q => nodeHeight (meshRadius q N i) (meshRadius q N (i+1)) x) (𝓝[>] 1) (𝓝 x) := by
        have h' := h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1)
        convert h' using 1; simp [nodeHeight,meshRadius]; ring_nf
      exact lim.eventually (lt_mem_nhds ax)
    have all := (Filter.eventually_all_finset (Finset.range N)).mpr (fun i _ => close i)
    obtain ⟨q,low,strict,hq⟩ := (all.and (strict.and self_mem_nhdsWithin)).exists
    change 1<q at hq
    let r := meshRadius q N
    obtain ⟨last,pos,step,small,short⟩ := meshFacts hq N
    have inc (i : ℕ) : r i ≤ r (i+1) := by
      change meshRadius q N i ≤ meshRadius q N (i+1)
      rw [step]; nlinarith only [mul_pos (pos i) (sub_pos.mpr hq)]
    have mass := grid r N x last (pos 0).le (small _ (Nat.zero_le _)) (fun i _ => inc i)
      (fun i hi => ⟨pos i,small i hi.le⟩)
    let c i := nodeHeight (r i) (r (i+1)) 1
    have factor (i) : nodeHeight (r i) (r (i+1)) x=c i*x := by dsimp [c,nodeHeight]; ring
    have per (i : ℕ) (hi : i ∈ Finset.range N) :
        F (nodeHeight (r i) (r (i+1)) x) ≤ (c i)^(1+beta)*F x := by
      have cpos : 0<c i := by
        dsimp [c,nodeHeight]; exact div_pos (mul_pos (mul_pos (pos i) (add_pos (pos _) (pos _))) zero_lt_one) (by norm_num)
      have cm : c i*x≤x := by nlinarith only [mul_pos px (sub_pos.mpr (short i (Finset.mem_range.mp hi)))]
      have li := low i hi
      change a<nodeHeight (r i) (r (i+1)) x at li
      rw [factor] at li ⊢
      have le := mx (show c i*x∈Icc a b from ⟨li.le,cm.trans hx.2⟩)
      change F (c i*x)/(c i*x)^(1+beta) ≤ F x/x^(1+beta) at le
      rw [Real.mul_rpow cpos.le px.le,div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos cpos _) (Real.rpow_pos_of_pos px _))
        (Real.rpow_pos_of_pos px _)] at le
      apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos px (1+beta))).mp
      linarith only [le]
    have upper := Finset.sum_le_sum (s := Finset.range N) (fun i hi =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (per i hi) (inv_nonneg.mpr (pow_nonneg (pos i).le n)))
        (show 0≤nodeWeight (r i) (r (i+1)) from div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (inc i))) (pos i).le))
    have allBound := mass.trans upper
    change (∑ i ∈ Finset.range N, nodeWeight (r i) (r (i+1))*((r i^n)⁻¹*(c i)^(1+beta))) < 1-r 0^2 at strict
    have contrast := mul_lt_mul_of_pos_right strict positive
    rw [Finset.sum_mul] at contrast
    apply contrast.not_ge
    exact allBound.trans_eq (Finset.sum_congr rfl (fun _ _ => by ring))
  intro a pa b pb ab
  have loc (x : ℝ) (hx : 0<x) : ContinuousAt (fun z : ℝ => F x/x^(1+z)) ((n:ℝ)/2) := by fun_prop (disch := positivity)
  have ev : ∀ᶠ z : ℝ in 𝓝[>] ((n:ℝ)/2), F b/b^(1+z)≤F a/a^(1+z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact above z hz pa pb ab
  exact le_of_tendsto_of_tendsto ((loc b pb).tendsto.mono_left nhdsWithin_le_nhds)
    ((loc a pa).tendsto.mono_left nhdsWithin_le_nhds)
    ev
private lemma criticalMeshSum (n : ℕ) {q : ℝ} (hq : 1<q) (N : ℕ) :
    let r := meshRadius q N
    (∑ i ∈ Finset.range N, nodeWeight (r i) (r (i+1))*
        ((r i^n)⁻¹*(nodeHeight (r i) (r (i+1)) 1)^(1+(n:ℝ)/2))) =
        (1-r 0^2)*((q+1)/2)^((n:ℝ)/2) := by
  let beta := (n:ℝ)/2
  let r := meshRadius q N
  obtain ⟨endR,pos,step,_,_⟩ := meshFacts hq N
  change ∀ i, r (i+1)=q*r i at step
  change r N=1 at endR
  change ∀ i, 0<r i at pos
  have pq : 0<q := by linarith
  let m := (q+1)/2
  have pm : 0<m := by dsimp [m]; linarith
  have exactTerm (i : ℕ) :
      nodeWeight (r i) (r (i+1))*((r i^n)⁻¹*(nodeHeight (r i) (r (i+1)) 1)^(1+beta)) =
      (q^2-1)*m^beta*q^((2+2*beta-n)*((i:ℝ)-N)) := by
    have w : nodeWeight (r i) (r (i+1))=2*(q-1) := by
      dsimp [nodeWeight]; rw [step]; field_simp [(pos i).ne']
    have c : nodeHeight (r i) (r (i+1)) 1=(r i*r i)*m := by
      dsimp [nodeHeight,m]; rw [step]; ring
    have powR : (r i^n)⁻¹ * ((r i*r i)^(1+beta))=r i^(2+2*beta-n) := by
      rw [← Real.rpow_natCast,← Real.rpow_neg (pos i).le,Real.mul_rpow (pos i).le (pos i).le,
        ← Real.rpow_add (pos i),← Real.rpow_add (pos i)]
      congr 1; ring
    have powQ : r i^(2+2*beta-n)=q^((2+2*beta-n)*((i:ℝ)-N)) := by
      dsimp [r,meshRadius]; rw [← Real.rpow_mul pq.le,mul_comm]
    rw [w,c,Real.mul_rpow (mul_nonneg (pos i).le (pos i).le) pm.le,← mul_assoc ((r i^n)⁻¹),
      powR,powQ,Real.rpow_add pm,Real.rpow_one]
    dsimp [m]; ring
  have telesc : (q^2-1)*(∑ i ∈ Finset.range N,q^(2*((i:ℝ)-N)))=1-r 0^2 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i ∈ Finset.range N,(r (i+1)^2-r i^2) := by
        apply Finset.sum_congr rfl; intro i _
        have powQ : q^(2*((i:ℝ)-N))=r i^2 := by
          rw [mul_comm,Real.rpow_mul pq.le]; exact Real.rpow_two _
        rw [powQ,step]; ring
      _ = _ := by rw [Finset.sum_range_sub (fun i => r i^2),endR]; norm_num
  change (∑ i ∈ Finset.range N, nodeWeight (r i) (r (i+1))*((r i^n)⁻¹*(nodeHeight (r i) (r (i+1)) 1)^(1+beta))) = (1-r 0^2)*m^beta
  simp_rw [exactTerm,show 2+2*beta-n=2 by dsimp [beta]; ring]
  rw [← Finset.mul_sum,← telesc]; ring
private def gapGrid (n : ℕ) (F : ℝ → ℝ) (D : ℝ → ℝ → ℝ) : Prop :=
  ∀ (r : ℕ → ℝ) (N : ℕ) (b : ℝ), r N=1 → 0≤r 0 → r 0≤1 →
    (∀ i<N, r i≤r (i+1)) → (∀ i<N, 0<r i ∧ r i≤1) →
      (1-r 0^2)*F b+D (r 0) b ≤ ∑ i ∈ Finset.range N,
        nodeWeight (r i) (r (i+1))*((r i^n)⁻¹*F (nodeHeight (r i) (r (i+1)) b))

private lemma gapEstimateOnMesh (F : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (n : ℕ)
    (grid : gapGrid n F D) (mono : AntitoneOn (fun b => F b/b^(1+(n:ℝ)/2)) (Ioi 0))
    (b : ℝ) (pb : 0<b) {q : ℝ} (hq : 1<q) (N : ℕ) :
    let s := meshRadius q N 0
    let k := 1+(n:ℝ)/2
    (1-s^2)*F b + D s b ≤
      ((1-s^2)*((q+1)/2)^((n:ℝ)/2))*(b^k*(F (s^2*b)/(s^2*b)^k)) := by
  let r := meshRadius q N
  let s := r 0
  let k := 1+(n:ℝ)/2
  let C := b^k*(F (s^2*b)/(s^2*b)^k)
  obtain ⟨last,pos,step,small,short⟩ := meshFacts hq N
  change ∀ i, r (i+1)=q*r i at step
  change ∀ i, 0<r i at pos
  have inc : Monotone r := monotone_nat_of_le_succ (by
    intro i; rw [step]; nlinarith only [mul_pos (pos i) (sub_pos.mpr hq)])
  have base : 0<s^2*b := mul_pos (sq_pos_of_pos (pos 0)) pb
  have bound := grid r N b last (pos 0).le (small _ (Nat.zero_le _)) (fun i _ => inc (Nat.le_succ i))
    (fun i hi => ⟨pos i,small i hi.le⟩)
  let c i := nodeHeight (r i) (r (i+1)) 1
  have per (i : ℕ) : F (nodeHeight (r i) (r (i+1)) b) ≤ c i^k*C := by
    have fi : s≤r i := inc (Nat.zero_le i)
    have si := inc (Nat.le_succ i)
    have sc : s^2≤c i := by
      dsimp [c,nodeHeight]
      have h := mul_nonneg (sub_nonneg.mpr fi) (add_nonneg (pos i).le (pos 0).le)
      change 0≤(r i-s)*(r i+s) at h
      nlinarith only [h,mul_nonneg (pos i).le (sub_nonneg.mpr si)]
    have pc : 0<c i := (sq_pos_of_pos (pos 0)).trans_le sc
    have h := mono (show s^2*b∈Ioi 0 from base) (show c i*b∈Ioi 0 from mul_pos pc pb) (mul_le_mul_of_nonneg_right sc pb.le)
    change F (c i*b)/(c i*b)^k ≤ F (s^2*b)/(s^2*b)^k at h
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos pc pb) k),Real.mul_rpow pc.le pb.le] at h
    rw [show nodeHeight (r i) (r (i+1)) b=c i*b by dsimp [c,nodeHeight]; ring]
    exact h.trans_eq (by dsimp [C]; ring)
  have cmp := Finset.sum_le_sum (s := Finset.range N) (fun i (_ : i∈Finset.range N) =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (per i) (inv_nonneg.mpr (pow_nonneg (pos i).le n)))
      (show 0≤nodeWeight (r i) (r (i+1)) from div_nonneg
        (mul_nonneg (by norm_num) (sub_nonneg.mpr (inc (Nat.le_succ i)))) (pos i).le))
  apply (bound.trans cmp).trans_eq
  change _ = ((1-s^2)*((q+1)/2)^((n:ℝ)/2))*C
  rw [← criticalMeshSum n hq N,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  change _ = (nodeWeight (r i) (r (i+1))*((r i^n)⁻¹*c i^k))*C
  ring

/-- The integrated Fenchel gap is bounded by the drop of the normalized
moment between two specified scales. No smoothness of the potential is used. -/
private theorem gapDissipation (F : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (n : ℕ)
    (grid : gapGrid n F D) (mono : AntitoneOn (fun b => F b/b^(1+(n:ℝ)/2)) (Ioi 0))
    {s b : ℝ} (ps : 0<s) (small : s<1) (pb : 0<b) :
    let k := 1+(n:ℝ)/2
    D s b ≤ (1-s^2)*b^k*(F (s^2*b)/(s^2*b)^k - F b/b^k) := by
  let k := 1+(n:ℝ)/2
  let C := b^k*(F (s^2*b)/(s^2*b)^k)
  let q (j : ℕ) := s^(-(1/((j:ℝ)+1)))
  have limQ : Tendsto q atTop (𝓝 1) := by
    have ex : Tendsto (fun j : ℕ => -(1/((j:ℝ)+1))) atTop (𝓝 0) := by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have H := (Real.continuousAt_const_rpow (b := (0:ℝ)) ps.ne').tendsto.comp ex
    simpa [q, Function.comp_def] using H
  have near : Tendsto (fun j => ((1-s^2)*((q j+1)/2)^((n:ℝ)/2))*C) atTop (𝓝 ((1-s^2)*C)) := by
    have mid : Tendsto (fun j => (q j+1)/2) atTop (𝓝 1) := by
      convert (limQ.add_const 1).div_const 2 using 1; norm_num
    have expo := mid.rpow_const (p := (n:ℝ)/2) (Or.inl one_ne_zero)
    simpa using (expo.const_mul (1-s^2)).mul_const C
  have H : (1-s^2)*F b+D s b ≤ (1-s^2)*C := by
    apply ge_of_tendsto near
    apply Eventually.of_forall
    intro j
    have hq : 1<q j := Real.one_lt_rpow_of_pos_of_lt_one_of_neg ps small (neg_neg_of_pos (by positivity : 0<1/((j:ℝ)+1)))
    have mesh := gapEstimateOnMesh F D n grid mono b pb hq (j+1)
    have cancel : meshRadius (q j) (j+1) 0=s := by
      dsimp [meshRadius,q]; rw [← Real.rpow_mul ps.le]
      rw [show -(1/((j:ℝ)+1))*((0:ℕ)-((j+1:ℕ):ℝ))=1 by push_cast; field_simp; ring]
      exact Real.rpow_one _
    simpa only [cancel] using mesh
  have pk := (Real.rpow_pos_of_pos pb k).ne'
  change D s b ≤ (1-s^2)*b^k*(F (s^2*b)/(s^2*b)^k-F b/b^k)
  calc
    _ ≤ (1-s^2)*C-(1-s^2)*F b := by linarith only [H]
    _ = _ := by dsimp [C]; field_simp


private theorem monotoneTransportMoment {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω) (ne : Ω.Nonempty)
    (cc : Convex ℝ Ω) (bd : Bornology.IsBounded Ω) (origin : (0:Space n) ∈ closure Ω)
    (ma : globalAlexandrov u Ω) (v : Space n) (sv : ∀ x, u 0+inner ℝ v x ≤ u x) :
    ∃ (K : Set (Space n)) (P : Space n → Space n) (g : Space n → ℝ),
      g = compactDual (closure Ω) (tiltAtZero u v) ∧
      (∀ᵐ x ∂volume.restrict Ω, tiltAtZero u v x+g (P x)=inner ℝ (P x) x) ∧
      (∀ x, u 0+inner ℝ v x ≤ u x) ∧ IsOpen K ∧ Convex ℝ K ∧ (0:Space n) ∈ closure K ∧
      P =ᵐ[volume.restrict Ω] gradient (tiltAtZero u v) ∧ (volume.restrict Ω).map P=volume.restrict K ∧
      (∀ s b : ℝ, 0<s → s<1 → (∫⁻ x in Ω, scaledGap (tiltAtZero u v) g P s b x) ≠ ⊤) ∧
      AntitoneOn (fun b => realCap P Ω b / b^(1+(n:ℝ)/2)) (Ioi 0) ∧
      ∀ s b : ℝ, 0<s → s<1 → 0<b →
        let k := 1+(n:ℝ)/2
        gapMoment (tiltAtZero u v) g P Ω s b ≤
          (1-s^2)*b^k*(realCap P Ω (s^2*b)/(s^2*b)^k-realCap P Ω b/b^k) := by
  obtain ⟨K,P,g,gcanon,contact,_,ok,ck,ko,gp,push,cf,nn,finite,grid,strong⟩ := realTransportGrid lip cv op ne cc bd origin ma v sv
  have mono := momentMonotonicity cf nn grid
  exact ⟨K,P,g,gcanon,contact,sv,ok,ck,ko,gp,push,finite,mono,
    fun _ _ ps hs pb => gapDissipation _ _ n strong mono ps hs pb⟩

private lemma aemeasurableScaledGap {f g : Space n → ℝ} (cf : Continuous f) (cg : Continuous g)
    {P : Space n → Space n} {μ : Measure (Space n)} (mp : AEMeasurable P μ) (s b : ℝ) :
    AEMeasurable (scaledGap f g P s b) μ := by
  let Q := mp.mk P
  have mq : Measurable Q := mp.measurable_mk
  have pair : Measurable (fun x => inner ℝ (Q x) x) := continuous_inner.measurable.comp (mq.prodMk measurable_id)
  have mg : Measurable (scaledGap f g Q s b) := by
    unfold scaledGap
    apply Measurable.ite (measurableSet_le pair measurable_const) _ measurable_const
    apply ENNReal.measurable_ofReal.comp
    have a : Measurable (fun x : Space n => f (s • x)) :=
      cf.measurable.comp (continuous_id.const_smul s).measurable
    have c : Measurable (fun x => g (s • Q x)) :=
      cg.measurable.comp ((continuous_id.const_smul s).measurable.comp mq)
    exact Measurable.const_mul (a.add c |>.sub (pair.const_mul (s^2))) 2
  apply mg.aemeasurable.congr
  filter_upwards [mp.ae_eq_mk] with x hx
  simp only [scaledGap,Q,←hx]

/-- At a flat pair of scales, the contracted graph is again a contact graph. -/
private lemma flatGapContact {f g : Space n → ℝ} {P : Space n → Space n} {Ω : Set (Space n)}
    (op : IsOpen Ω) (ne : Ω.Nonempty) (bd : Bornology.IsBounded Ω) (cc : Convex ℝ Ω)
    (origin : (0:Space n) ∈ closure Ω) (cf : Continuous f)
    (hc : g = compactDual (closure Ω) f) (mp : AEMeasurable P (volume.restrict Ω))
    {s b : ℝ} (ps : 0 ≤ s) (small : s ≤ 1)
    (finite : (∫⁻ x in Ω, scaledGap f g P s b x) ≠ ⊤) (zero : gapMoment f g P Ω s b ≤ 0) :
    ∀ᵐ x ∂volume.restrict Ω, inner ℝ (P x) x ≤ b →
      f (s • x)+g (s • P x) = s^2*inner ℝ (P x) x := by
  subst g
  let g := compactDual (closure Ω) f
  have cg : Continuous g := (compactDual_convex bd.isCompact_closure ne.closure cf.continuousOn).locallyLipschitz.continuous
  have ae := aemeasurableScaledGap cf cg mp s b
  have hz : (∫⁻ x in Ω, scaledGap f g P s b x) = 0 := by
    apply (ENNReal.toReal_eq_zero_iff _).mp _ |>.resolve_right finite
    unfold gapMoment at zero
    exact le_antisymm (by linarith only [zero]) ENNReal.toReal_nonneg
  filter_upwards [(lintegral_eq_zero_iff' ae).mp hz,ae_restrict_mem op.measurableSet] with x hx hΩ le
  have up : 2*(f (s • x)+g (s • P x)-s^2*inner ℝ (P x) x) ≤ 0 := by
    apply ENNReal.ofReal_eq_zero.mp
    simpa [scaledGap,le] using hx
  have inside : s • x ∈ closure Ω := by
    simpa using cc.closure origin (subset_closure hΩ) (sub_nonneg.mpr small) ps
      (by ring : 1-s+s=1)
  have low := (compactDual_le_iff bd.isCompact_closure ne.closure cf.continuousOn (p := s • P x)).mp le_rfl (s • x) inside
  change inner ℝ (s • P x) (s • x)-f (s • x) ≤ g (s • P x) at low
  rw [real_inner_smul_left,real_inner_smul_right] at low
  change f (s • x)+g (s • P x)=s^2*inner ℝ (P x) x
  nlinarith only [up,low]

private lemma contactLineQuadratic {h : ℝ → ℝ} (cont : Continuous h) (a : ℝ)
    (sup : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, h s+(t-s)*s*a ≤ h t) :
    ∀ t ∈ Icc (0:ℝ) 1, h t=h 0+t^2*a/2 := by
  let H (t : ℝ) := h t-t^2*a/2
  have cH : Continuous H := by dsimp [H]; fun_prop
  have dh (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : HasDerivAt H 0 s := by
    apply hasDerivAt_iff_isLittleO.mpr
    rw [Asymptotics.isLittleO_iff]
    intro ε he
    have δ : 0<ε/((abs a)+1) := div_pos he (by positivity)
    filter_upwards [Ioo_mem_nhds hs.1 hs.2,Metric.ball_mem_nhds s δ] with t ht near
    have hab := sup s ⟨hs.1.le,hs.2.le⟩ t ⟨ht.1.le,ht.2.le⟩
    have hba := sup t ⟨ht.1.le,ht.2.le⟩ s ⟨hs.1.le,hs.2.le⟩
    have mag : (abs (t-s)) *((abs a)+1)<ε := (lt_div_iff₀ (by positivity : 0<(abs a)+1)).mp (by
      simpa [Metric.mem_ball,Real.dist_eq] using near)
    have qua : (t-s)^2*a/2 ≤ ε*(abs (t-s)) := by
      calc
        _ ≤ (t-s)^2*((abs a)+1) := by nlinarith only [mul_nonneg (sq_nonneg (t-s)) (show 0≤2*((abs a)+1)-a by linarith [le_abs_self a,abs_nonneg a])]
        _ = ((abs (t-s)) *((abs a)+1))*(abs (t-s)) := by rw [mul_right_comm,←sq, sq_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_right mag.le (abs_nonneg _)
    simp only [smul_zero,sub_zero,Real.norm_eq_abs]
    dsimp [H]
    exact abs_le.mpr ⟨by linarith only [qua,show -(t-s)^2*a/2 ≤ h t-t^2*a/2-(h s-s^2*a/2) by nlinarith only [hab]],
      by linarith only [qua,show h t-t^2*a/2-(h s-s^2*a/2) ≤ (t-s)^2*a/2 by nlinarith only [hba]]⟩
  intro t ht
  rcases ht.1.eq_or_lt with he | hpos
  · simp [←he]
  have sub (y : ℝ) (hy : y∈Ioo (0:ℝ) t) : y∈Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans_le ht.2⟩
  obtain ⟨c,hc,der⟩ := exists_deriv_eq_slope H hpos cH.continuousOn
    (fun y hy => (dh y (sub y hy)).differentiableAt.differentiableWithinAt)
  rw [(dh c (sub c hc)).deriv] at der
  have der := (div_eq_zero_iff.mp der.symm).resolve_right (by linarith)
  dsimp [H] at der
  linarith

private lemma homogeneousFromFlatGap {f g : Space n → ℝ} {P : Space n → Space n} {Ω : Set (Space n)}
    (op : IsOpen Ω) (ne : Ω.Nonempty) (bd : Bornology.IsBounded Ω) (cc : Convex ℝ Ω)
    (origin : (0:Space n) ∈ closure Ω) (cf : Continuous f)
    (hc : g = compactDual (closure Ω) f) (mp : AEMeasurable P (volume.restrict Ω))
    (finite : ∀ s b : ℝ, 0<s → s<1 → (∫⁻ x in Ω, scaledGap f g P s b x)≠⊤)
    (zero : ∀ s b : ℝ, 0<s → s<1 → 0<b → gapMoment f g P Ω s b ≤ 0) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ closure Ω, f (t • x)-f 0=t^2*(f x-f 0) := by
  let I := Ioo (0:ℝ) 1
  have : Nonempty I := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  let seq := TopologicalSpace.denseSeq I
  have cg : Continuous g := hc ▸ (compactDual_convex bd.isCompact_closure ne.closure cf.continuousOn).locallyLipschitz.continuous
  have many : ∀ᵐ x ∂volume.restrict Ω, ∀ i j : ℕ, inner ℝ (P x) x ≤ (j:ℝ)+1 →
      f ((seq i : ℝ) • x)+g ((seq i : ℝ) • P x)=(seq i : ℝ)^2*inner ℝ (P x) x := by
    apply ae_all_iff.mpr; intro i; apply ae_all_iff.mpr; intro j
    exact flatGapContact op ne bd cc origin cf hc mp (seq i).2.1.le (seq i).2.2.le
      (finite _ _ (seq i).2.1 (seq i).2.2) (zero _ _ (seq i).2.1 (seq i).2.2 (by positivity))
  intro t ht
  let L (x : Space n) := f (t • x)-f 0
  let R (x : Space n) := t^2*(f x-f 0)
  have cL : Continuous L := by dsimp [L]; fun_prop
  have cR : Continuous R := by dsimp [R]; fun_prop
  have ae : L =ᵐ[volume.restrict Ω] R := by
    filter_upwards [many,ae_restrict_mem op.measurableSet] with x hx hΩ
    obtain ⟨j,hj⟩ := exists_nat_gt (inner ℝ (P x) x)
    let V (s : ℝ) := f (s • x)+g (s • P x)
    let W (s : ℝ) := s^2*inner ℝ (P x) x
    have cV : Continuous V := by dsimp [V]; fun_prop
    have cW : Continuous W := by dsimp [W]; fun_prop
    have eqopen : EqOn V W I := by
      have eqv : V ∘ Subtype.val (p := fun r => r∈I) = W ∘ Subtype.val :=
        (TopologicalSpace.denseRange_denseSeq I).equalizer (cV.comp continuous_subtype_val)
          (cW.comp continuous_subtype_val) (funext fun i => hx i j (by linarith only [hj]))
      intro r hr; exact congrFun eqv ⟨r,hr⟩
    have closed := eqopen.closure cV cW
    rw [show closure I=Icc (0:ℝ) 1 from closure_Ioo zero_ne_one] at closed
    have supp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
        f (s • x)+(r-s)*s*inner ℝ (P x) x ≤ f (r • x) := by
      have inside : r • x ∈ closure Ω := by
        simpa using cc.closure origin (subset_closure hΩ) (sub_nonneg.mpr hr.2) hr.1 (by ring : 1-r+r=1)
      have v := (compactDual_le_iff bd.isCompact_closure ne.closure cf.continuousOn (p := s • P x)).mp le_rfl (r • x) inside
      change inner ℝ (s • P x) (r • x)-f (r • x) ≤ _ at v
      rw [←hc,real_inner_smul_left,real_inner_smul_right] at v
      have eqv := closed hs
      dsimp [V,W] at eqv
      nlinarith only [v,eqv]
    have quad := contactLineQuadratic (h := fun r => f (r • x)) (by fun_prop) _ supp
    have one := quad 1 ⟨zero_le_one,le_rfl⟩
    have ht' := quad t ht
    simp only [one_smul,zero_smul,one_pow,one_mul] at one ht'
    change f (t • x)-f 0=t^2*(f x-f 0)
    rw [ht',one]; ring
  exact (MeasureTheory.Measure.eqOn_open_of_ae_eq ae op cL.continuousOn cR.continuousOn).closure cL cR

/-- An exactly scale-invariant truncated moment forces two-homogeneity on
the closed source, even if the origin is a boundary point. -/
private theorem transportMomentRigidity {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω) (ne : Ω.Nonempty)
    (cc : Convex ℝ Ω) (bd : Bornology.IsBounded Ω) (origin : (0:Space n) ∈ closure Ω)
    (ma : globalAlexandrov u Ω) :
    ∃ (v : Space n) (P : Space n → Space n),
      (∀ x, u 0+inner ℝ v x ≤ u x) ∧ P =ᵐ[volume.restrict Ω] gradient (tiltAtZero u v) ∧
      AntitoneOn (fun b => realCap P Ω b/b^(1+(n:ℝ)/2)) (Ioi 0) ∧
      ((∀ z w : ℝ, 0<z → 0<w → realCap P Ω z/z^(1+(n:ℝ)/2)=realCap P Ω w/w^(1+(n:ℝ)/2)) →
        ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ closure Ω, tiltAtZero u v (t • x)=t^2*tiltAtZero u v x) := by
  obtain ⟨v,sv⟩ := supportingSlope lip.continuous cv
  obtain ⟨K,P,g,gcanon,_,_,_,_,_,gp,_,finite,mono,gap⟩ :=
    monotoneTransportMoment lip cv op ne cc bd origin ma v sv
  refine ⟨v,P,sv,gp,mono,?_⟩
  intro flat
  let f := tiltAtZero u v
  have cf : Continuous f := (tiltConvex cv v).locallyLipschitz.continuous
  have mp : AEMeasurable P (volume.restrict Ω) := (show Measurable (gradient f) from
    (toDual ℝ (Space n)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).aemeasurable.congr gp.symm
  have collapse (s b : ℝ) (ps : 0<s) (small : s<1) (pb : 0<b) : gapMoment f g P Ω s b ≤ 0 := by
    have H := gap s b ps small pb
    simpa only [flat (s^2*b) b (mul_pos (sq_pos_of_pos ps) pb) pb,sub_self,mul_zero] using H
  have hz : f 0=0 := by simp [f,tiltAtZero]
  simpa only [hz,sub_zero] using homogeneousFromFlatGap op ne bd cc origin cf gcanon mp finite collapse


open Matrix Module
open scoped ContDiff Manifold MatrixOrder
private abbrev Endo (d : ℕ) := Eu d →ₗ[ℝ] Eu d

private lemma localSupportGradient {F : Potential n} {p z : Eu n}
    (hd : DifferentiableAt ℝ F p) {K : Set (Eu n)} (hK : K ∈ nhds p)
    (hs : ∀ q ∈ K, F p+inner ℝ z (q-p) ≤ F q) : gradient F p = z := by
  let L := toDual ℝ (Eu n) z
  have hm : IsMinOn (fun q => F q-L q) K p := by
    intro q hq
    change F p-inner ℝ z p ≤ F q-inner ℝ z q
    have H := hs q hq
    rw [inner_sub_right] at H
    linarith
  have H := (hm.isLocalMin hK).fderiv_eq_zero
  rw [fderiv_fun_sub hd L.differentiableAt,L.hasFDerivAt.fderiv,sub_eq_zero] at H
  apply (toDual ℝ (Eu n)).injective
  rwa [toDual_gradient]

private noncomputable def testQuadratic (A : Endo n) (z p : Eu n) (b : ℝ) (x : Eu n) : ℝ :=
  b + inner ℝ p (x-z) + inner ℝ (A (x-z)) (x-z)/2

private lemma quadraticTestSupport {A : Endo n}
    (hs : ∀ x y, inner ℝ (A x) y = inner ℝ (A y) x) (hpos : ∀ x, 0 ≤ inner ℝ (A x) x)
    (z p : Eu n) (b : ℝ) (x y : Eu n) :
    testQuadratic A z p b x + inner ℝ (p + A (x-z)) (y-x) ≤ testQuadratic A z p b y := by
  have he : y-z = (y-x)+(x-z) := by abel
  simp only [testQuadratic,he,map_add,inner_add_left,inner_add_right,hs (y-x) (x-z)]
  linarith [hpos (y-x)]

private lemma affineSlopeVolume (A : Endo n) (p z : Eu n) (E : Set (Eu n)) :
    volume ((fun x => p+A (x-z)) '' E) = ofReal |A.det| * volume E := by
  have him : (fun x => p + A (x-z)) '' E = (fun y => (p-A z)+y) '' (A '' E) := by
    rw [image_image]
    congr 1
    funext x
    rw [map_sub]
    abel
  rw [him,image_add_left,measure_preimage_add,Measure.addHaar_image_linearMap]

private theorem quadraticInteriorBarrier {C : Set (Eu n)}
    (hG : Continuous G) {m : ENNReal} (hm : ∀ E ⊆ C, MeasurableSet E → m*volume E ≤ volume (slopes G E))
    {A : Endo n}
    (hs : ∀ x y, inner ℝ (A x) y = inner ℝ (A y) x) (hpos : ∀ x, 0 ≤ inner ℝ (A x) x)
    {z p : Eu n} {b r : ℝ} (hr : 0 < r) (h0 : b < G z) (hC : ball z r ⊆ C)
    (hb : ∀ x ∈ sphere z r, G x ≤ testQuadratic A z p b x)
    :
    m ≤ ofReal |A.det| := by
  let q := testQuadratic A z p b
  have hd : Differentiable ℝ q := by
    change Differentiable ℝ (fun x => b+inner ℝ p (x-z)+inner ℝ (A.toContinuousLinearMap (x-z)) (x-z)/2)
    have d : Differentiable ℝ (fun x : Eu n => x-z) := differentiable_id.sub_const z
    have di : Differentiable ℝ (fun x : Eu n => inner ℝ (A.toContinuousLinearMap (x-z)) (x-z)) :=
      (A.toContinuousLinearMap.differentiable.comp d).inner ℝ d
    simp only [div_eq_mul_inv]
    exact ((differentiable_const b).add ((differentiable_const p).inner ℝ d)).add (di.mul (differentiable_const (2:ℝ)⁻¹))
  let E := ball z r ∩ {x | q x < G x}
  have hE : IsOpen E := isOpen_ball.inter (isOpen_lt hd.continuous hG)
  have hvol := hE.measure_pos volume (show E.Nonempty from ⟨z,mem_ball_self hr,by simpa [q,testQuadratic] using h0⟩)
  have hfin : volume E ≠ ⊤ := ((isBounded_ball.subset (show E ⊆ ball z r from inter_subset_left)).measure_lt_top (μ := volume)).ne
  have incl : slopes G E ⊆ (fun x => p+A (x-z)) '' E := by
    rintro a ⟨x,hx,ha⟩
    let F := fun y => q y-inner ℝ a y
    have hF : Continuous F := hd.continuous.sub (continuous_const.inner continuous_id)
    obtain ⟨y,hy,hmin⟩ := (isCompact_closedBall z r).exists_isMinOn ⟨x,ball_subset_closedBall hx.1⟩ hF.continuousOn
    have hxy := hmin (ball_subset_closedBall hx.1)
    change q y-inner ℝ a y ≤ q x-inner ℝ a x at hxy
    have supp := ha y
    rw [inner_sub_right] at supp
    have hyq : q y < G y := by linarith [show q x < G x from hx.2]
    have hin : y ∈ ball z r := by
      by_contra nh
      exact hyq.not_ge (hb y (le_antisymm (mem_closedBall.mp hy) (le_of_not_gt nh)))
    refine ⟨y,⟨hin,hyq⟩,?_⟩
    have eq1 := @uniqueContactSlope n q y (p+A (y-z)) (hd y) (quadraticTestSupport hs hpos z p b y)
    have eq2 : gradient q y = a := localSupportGradient (hd y) (Filter.mem_of_superset (isOpen_ball.mem_nhds hin) ball_subset_closedBall) (by
      intro w hw
      have h := hmin hw
      change q y-inner ℝ a y ≤ q w-inner ℝ a w at h
      rw [inner_sub_right]; linarith)
    exact eq1.symm.trans eq2
  have h := (hm E (inter_subset_left.trans hC) hE.measurableSet).trans (measure_mono (μ := volume) incl)
  rw [affineSlopeVolume] at h
  exact (ENNReal.mul_le_mul_iff_left hvol.ne' hfin).mp h

private theorem interiorUpperTest {C : Set (Eu n)}
    (ho : IsOpen C) (hG : Continuous G) {m : ENNReal}
    (hm : ∀ E ⊆ C, MeasurableSet E → m*volume E ≤ volume (slopes G E))
    {A : Endo n}
    (hs : ∀ x y, inner ℝ (A x) y = inner ℝ (A y) x) (hpos : ∀ x, 0 ≤ inner ℝ (A x) x)
    {z p : Eu n} (hz : z ∈ C)
    (htest : ∀ᶠ x in nhds z, G x ≤ testQuadratic A z p (G z) x) : m ≤ ofReal |A.det| := by
  let B (t : ℝ) := A+t • (LinearMap.id : Endo n)
  have hdet : Continuous (fun t => (B t).det) := by
    let e := Module.finBasis ℝ (Eu n)
    simp only [B,← LinearMap.det_toMatrix e,map_add,map_smul,LinearMap.toMatrix_id]
    exact (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have lim : Tendsto (fun t => ofReal |(B t).det|) (𝓝[>] (0:ℝ)) (nhds (ofReal |A.det|)) := by
    simpa [B,comp_def] using ((continuous_ofReal.comp hdet.abs).tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have eval (x y) : inner ℝ (B t x) y = inner ℝ (A x) y+t*inner ℝ x y := by simp [B,inner_add_left,real_inner_smul_left]
  have hsB (x y) : inner ℝ (B t x) y = inner ℝ (B t y) x := by rw [eval,eval,hs x y,real_inner_comm x y]
  have hpB (x) : 0 ≤ inner ℝ (B t x) x := by rw [eval,real_inner_self_eq_norm_sq]; positivity [hpos x]
  have hall := htest.and (show ∀ᶠ x in nhds z, x ∈ C from ho.mem_nhds hz)
  obtain ⟨s,hs0,hgood⟩ := Metric.mem_nhds_iff.mp hall
  let r := s/2
  have hr : 0 < r := half_pos hs0
  have hrs : r < s := half_lt_self hs0
  apply quadraticInteriorBarrier hG hm hsB hpB hr (b := G z-t*r^2/4) (p := p)
    (by nlinarith [mul_pos ht (sq_pos_of_pos hr)]) (fun x hx => (hgood (ball_subset_ball hrs.le hx)).2)
  · intro x hx
    apply (hgood (mem_ball.mpr ((mem_sphere.mp hx).trans_lt hrs))).1.trans
    have hn : ‖x-z‖ = r := dist_eq_norm x z ▸ mem_sphere.mp hx
    rw [testQuadratic,testQuadratic,eval,real_inner_self_eq_norm_sq,hn]
    nlinarith [mul_pos ht (sq_pos_of_pos hr)]

private lemma resolventContact (hc : ConvexFn G) (z : Eu n) :
    ∃ x : Eu n, ∀ y, G x+inner ℝ (z-x) (y-x) ≤ G y := by
  let F (y : Eu n) := G y+‖y-z‖^2/2
  obtain ⟨p,hp⟩ := globalSupportAt hc z
  let R := 2*‖p‖+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hF : Continuous F := by dsimp [F]; exact hc.locallyLipschitz.continuous.add (((continuous_id.sub continuous_const).norm.pow 2).div_const _)
  obtain ⟨x,_,hm⟩ := (isCompact_closedBall z R).exists_isMinOn ⟨z,mem_closedBall_self hR⟩ hF.continuousOn
  have glob (y : Eu n) : F x ≤ F y := by
    by_cases hy : y ∈ closedBall z R
    · exact hm hy
    apply (hm (mem_closedBall_self hR)).trans
    have far : R < ‖y-z‖ := by simpa [mem_closedBall,dist_eq_norm] using hy
    have bnd' := (abs_le.mp (abs_real_inner_le_norm p (y-z))).1
    dsimp [F]; simp only [sub_self,norm_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,add_zero]
    dsimp [R] at far
    nlinarith only [hp y,bnd',mul_nonneg (norm_nonneg (y-z)) (show 0 ≤ ‖y-z‖-2*‖p‖ by linarith only [far])]
  refine ⟨x,fun y => ?_⟩
  let d := y-x
  have cut {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
      G x+inner ℝ (z-x) d ≤ G y + t*‖d‖^2/2 := by
    have h := hc.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht1) ht.le (show 1-t+t=1 by ring)
    rw [show (1-t) • x+t • y=x+t • d by dsimp [d]; rw [sub_smul,one_smul,smul_sub]; abel] at h
    have min := glob (x+t • d)
    dsimp only [F] at min
    rw [show x+t • d-z=(x-z)+t • d by abel,norm_add_sq_real,real_inner_smul_right,norm_smul,norm_eq_abs,abs_of_pos ht] at min
    rw [show z-x= -(x-z) by abel,inner_neg_left]
    simp only [smul_eq_mul] at h
    apply le_of_mul_le_mul_left (a := t) _ ht
    nlinarith only [min,h]
  have lim : Tendsto (fun t : ℝ => G y+t*‖d‖^2/2) (𝓝[>] 0) (nhds (G y)) := by
    simpa using ((show Continuous (fun t : ℝ => G y+t*‖d‖^2/2) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ nhds 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ nhds 0)] with t ht ht1
  exact cut ht ht1.le

private lemma contactResolvent (hc : ConvexFn G) :
    ∃ J : Eu n → Eu n, LipschitzWith 1 J ∧
      ∀ x p : Eu n, (∀ y, G x+inner ℝ p (y-x) ≤ G y) → J (x+p) = x := by
  choose J hJ using resolventContact hc
  have mono {x y p q : Eu n} (h : ∀ z, G x+inner ℝ p (z-x) ≤ G z) (g : ∀ z, G y+inner ℝ q (z-y) ≤ G z) :
      ‖x-y‖^2 ≤ inner ℝ ((x+p)-(y+q)) (x-y) := by
    have h1 := h y
    rw [← neg_sub x y,inner_neg_right] at h1
    rw [show (x+p)-(y+q)=(x-y)+(p-q) by abel,inner_add_left,real_inner_self_eq_norm_sq,inner_sub_left]
    linarith only [h1,g x]
  have bnd {x y p q : Eu n} (h : ∀ z, G x+inner ℝ p (z-x) ≤ G z) (g : ∀ z, G y+inner ℝ q (z-y) ≤ G z) :
      ‖x-y‖ ≤ ‖(x+p)-(y+q)‖ := by
    have H := (mono h g).trans (real_inner_le_norm _ _)
    by_contra! bad
    exact (not_lt_of_ge H) (by nlinarith only [mul_pos (sub_pos.mpr bad) (lt_of_le_of_lt (norm_nonneg _) bad)])
  refine ⟨J,LipschitzWith.of_dist_le_mul (fun x y => ?_),fun x p hp => ?_⟩
  · simpa [dist_eq_norm] using bnd (hJ x) (hJ y)
  · have h := bnd (hJ (x+p)) hp
    exact sub_eq_zero.mp (by simpa using h)

private lemma lipschitzNullImage {J : Eu n → Eu n} (hJ : LipschitzWith 1 J)
    {s : Set (Eu n)} (h : volume s = 0) : volume (J '' s) = 0 := by
  let μ : Measure (Eu n) := Measure.hausdorffMeasure (Module.finrank ℝ (Eu n))
  have ha := Measure.absolutelyContinuous_isAddHaarMeasure μ (volume : Measure (Eu n))
  have hb := Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure (Eu n)) μ
  apply hb
  have hh := hJ.hausdorffMeasure_image_le (d := (Module.finrank ℝ (Eu n) : ℝ)) (by positivity) s
  change μ (J '' s) ≤ _*μ s at hh
  simpa [ha h] using hh

private theorem aeRegularContact (hc : ConvexFn G) {K : Set (Eu n)} (hK : IsCompact K)
    (hr : slopes G univ ⊆ K) :
    ∀ᵐ x ∂volume, ∃ A : Eu n →L[ℝ] Eu n, ∀ P : Eu n → Eu n,
      (∀ y z, G y+inner ℝ (P y) (z-y) ≤ G z) → HasFDerivAt P A x := by
  obtain ⟨J,hJ,inv⟩ := contactResolvent hc
  let B := {z : Eu n | ¬DifferentiableAt ℝ J z}
  let S := {z : Eu n | DifferentiableAt ℝ J z ∧ (fderiv ℝ J z).det=0}
  have nullB : volume (J '' B) = 0 := lipschitzNullImage hJ (ae_iff.mp hJ.ae_differentiableAt)
  have nullS : volume (J '' S) = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fderiv ℝ J) (fun z hz => hz.1.hasFDerivAt.hasFDerivWithinAt) (fun z hz => hz.2)
  filter_upwards [convexAEDifferentiable hc,compl_mem_ae_iff.mpr nullB,compl_mem_ae_iff.mpr nullS] with x hx nb ns
  obtain ⟨p,hp⟩ := globalSupportAt hc x
  have invx := inv x p hp
  have hd : DifferentiableAt ℝ J (x+p) := by by_contra hn; exact nb ⟨_,hn,invx⟩
  have hn : (fderiv ℝ J (x+p)).det ≠ 0 := fun hh => ns ⟨_,⟨hd,hh⟩,invx⟩
  let e := (fderiv ℝ J (x+p)).toContinuousLinearEquivOfDetNeZero hn
  refine ⟨(e.symm : Eu n →L[ℝ] Eu n)-ContinuousLinearMap.id ℝ _,fun P hP => ?_⟩
  have hp0 : P x = p := (uniqueContactSlope hx (hP x)).symm.trans (uniqueContactSlope hx hp)
  have hcont : ContinuousAt P x := by
    apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun y => hr ⟨y,mem_univ _,hP y⟩)
    intro q _ hq
    obtain ⟨y,hpy,hy⟩ := hq.exists_seq_tendsto
    have supp (z : Eu n) : G x+inner ℝ q (z-x) ≤ G z :=
      le_of_tendsto (Tendsto.add (hc.locallyLipschitz.continuous.continuousAt.tendsto.comp hy)
        (hpy.inner (tendsto_const_nhds.sub hy))) (Eventually.of_forall fun i => hP (y i) z)
    exact (uniqueContactSlope hx supp).symm.trans (uniqueContactSlope hx (hP x))
  have hleft : HasFDerivAt J (e : Eu n →L[ℝ] Eu n) (x+P x) := by
    simpa [hp0,e] using hd.hasFDerivAt
  have hh := HasFDerivAt.of_local_left_inverse (g := fun y => y+P y) (continuousAt_id.add hcont) hleft
    (Eventually.of_forall fun y => inv y _ (hP y))
  have eqv : (fun y => y+P y)-id = P := by funext y; simp
  simpa only [eqv] using hh.sub (hasFDerivAt_id x)

private theorem contactTaylor (hc : ConvexFn G) {P : Eu n → Eu n}
    (hp : ∀ x y, G x+inner ℝ (P x) (y-x) ≤ G y) {x : Eu n} {A : Eu n →L[ℝ] Eu n}
    (hd : HasFDerivAt P A x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in nhds x, |G y-testQuadratic A.toLinearMap x (P x) (G x) y| ≤ ε*‖y-x‖^2 := by
  obtain ⟨r,hr,hnear⟩ := Metric.mem_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hd.isLittleO hε)
  filter_upwards [ball_mem_nhds x hr] with y hy
  let d := y-x
  let l := fun t : ℝ => x+t • d
  let q := fun t : ℝ => G x+t*inner ℝ (P x) d+t^2*(inner ℝ (A d) d/2)
  let f := G ∘ l
  let g := fun t : ℝ => f t-q t
  have hf : LocallyLipschitz f := hc.locallyLipschitz.comp (show ContDiff ℝ 1 l by dsimp [l]; fun_prop).locallyLipschitz
  have hq : ContDiff ℝ 1 q := by dsimp [q]; fun_prop
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_uIcc (a := (0:ℝ)) (b := 1)) hf.locallyLipschitzOn
  obtain ⟨K',hK'⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_uIcc (a := (0:ℝ)) (b := 1)) hq.locallyLipschitz.locallyLipschitzOn
  have fac := hK.absolutelyContinuousOnInterval
  have ac : AbsolutelyContinuousOnInterval g 0 1 := fac.sub hK'.absolutelyContinuousOnInterval
  have bound : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc (0:ℝ) 1 → ‖deriv g t‖ ≤ ε*‖d‖^2 := by
    filter_upwards [fac.ae_differentiableAt] with t ht hmem
    have ht' : t ∈ Ioc (0:ℝ) 1 := by simpa using hmem
    have fd := (ht (by simpa using (show t ∈ Icc (0:ℝ) 1 from ⟨ht'.1.le,ht'.2⟩))).hasDerivAt
    let a := inner ℝ (P (l t)) d
    have mind : IsLocalMin (fun b : ℝ => f b - b*a) t := by
      apply (show IsMinOn (fun b : ℝ => f b-b*a) univ t from ?_).isLocalMin (by simp)
      intro b _
      have h := hp (l t) (l b)
      rw [show l b-l t=(b-t) • d by dsimp [l]; rw [sub_smul]; abel,real_inner_smul_right] at h
      change f t-t*a ≤ f b-b*a
      change f t+(b-t)*a ≤ f b at h
      linarith only [h]
    have da : deriv f t = a := by
      have hh := (fd.sub ((hasDerivAt_id t).mul_const a)).deriv
      change deriv (fun b : ℝ => f b-b*a) t = deriv f t-1*a at hh
      rw [mind.deriv_eq_zero,one_mul] at hh
      exact sub_eq_zero.mp hh.symm
    have qd : HasDerivAt q (inner ℝ (P x) d+t*inner ℝ (A d) d) t := by
      convert ((hasDerivAt_const t (G x)).add ((hasDerivAt_id t).mul_const (inner ℝ (P x) d))).add
        (((hasDerivAt_id t).pow 2).mul_const (inner ℝ (A d) d/2)) using 1 <;> first | rfl | (simp [id]; ring)
    have close : ‖t • d‖ ≤ ‖d‖ := by rw [norm_smul,norm_eq_abs,abs_of_nonneg ht'.1.le]; exact mul_le_of_le_one_left (norm_nonneg _) ht'.2
    have mem : l t ∈ ball x r := by rw [mem_ball,dist_eq_norm]; simpa [l] using close.trans_lt (show ‖d‖<r by simpa [d,mem_ball,dist_eq_norm] using hy)
    have err := hnear mem
    change ‖P (l t)-P x-A (l t-x)‖ ≤ ε*‖l t-x‖ at err
    rw [show l t-x=t • d by simp [l],map_smul] at err
    have eqv : deriv g t = inner ℝ (P (l t)-P x-t • A d) d := by
      rw [show deriv g t=deriv f t-(inner ℝ (P x) d+t*inner ℝ (A d) d) from (fd.sub qd).deriv,da,
        inner_sub_left,inner_sub_left,real_inner_smul_left]; dsimp [a]; ring
    rw [eqv,norm_eq_abs]
    apply (abs_real_inner_le_norm _ _).trans
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (err.trans (mul_le_mul_of_nonneg_left close hε.le)) (norm_nonneg _)
  have H := intervalIntegral.norm_integral_le_of_norm_le_const_ae bound
  rw [ac.integral_deriv_eq_sub] at H
  simpa [g,f,l,q,d,testQuadratic,div_eq_mul_inv] using H

private lemma contactHessianPositive {P : Eu n → Eu n} (hp : ∀ x y, G x+inner ℝ (P x) (y-x) ≤ G y)
    {x : Eu n} {A : Eu n →L[ℝ] Eu n} (hd : HasFDerivAt P A x) (w : Eu n) : 0 ≤ inner ℝ (A w) w := by
  let f := fun t : ℝ => inner ℝ (P (x+t • w)) w
  have hm : Monotone f := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hh
    · rfl
    have h := hp (x+a • w) (x+b • w)
    have g := hp (x+b • w) (x+a • w)
    rw [show x+b • w-(x+a • w)=(b-a) • w by rw [sub_smul]; abel,real_inner_smul_right] at h
    rw [show x+a • w-(x+b • w)=(a-b) • w by rw [sub_smul]; abel,real_inner_smul_right] at g
    apply le_of_mul_le_mul_left (a := b-a) _ (sub_pos.mpr hh)
    dsimp [f]; linarith only [h,g]
  have line : HasDerivAt (fun t : ℝ => x+t • w) w 0 := by simpa using (((hasDerivAt_id (0:ℝ)).smul_const w).const_add x)
  have H : HasDerivAt f (inner ℝ (A w) w) 0 := by
    have Hd : HasFDerivAt P A (x+(0:ℝ) • w) := by simpa using hd
    simpa [f] using (Hd.comp_hasDerivAt 0 line).inner ℝ (hasDerivAt_const (0:ℝ) w)
  exact H.deriv ▸ hm.deriv_nonneg

private lemma coerciveHessian (B : Eu n →L[ℝ] Eu n) (sym : ∀ v w, inner ℝ (B v) w=inner ℝ (B w) v)
    (pos : ∀ w, 0 ≤ inner ℝ (B w) w) (hn : B.det ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ w, k*‖w‖^2 ≤ inner ℝ (B w) w := by
  have strict (w : Eu n) (hw : w ≠ 0) : 0 < inner ℝ (B w) w := by
    by_contra! hh
    have hz := le_antisymm hh (pos w)
    have nul (z : Eu n) : inner ℝ (B w) z = 0 := by
      let f (t : ℝ) := inner ℝ (B (w+t • z)) (w+t • z)
      have min : IsLocalMin f 0 := Eventually.of_forall fun t => by change f 0 ≤ f t; simpa [f,hz] using pos (w+t • z)
      have expr (t : ℝ) : f t = t*(2*inner ℝ (B w) z)+t^2*inner ℝ (B z) z := by
        simp [f,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hz,sym z w]; ring
      have hd : HasDerivAt f (2*inner ℝ (B w) z) 0 := by
        simp_rw [funext expr]
        convert ((hasDerivAt_id (0:ℝ)).mul_const (2*inner ℝ (B w) z)).add
          (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (inner ℝ (B z) z)) using 1 <;> first | rfl | simp [id]
      linarith only [hd.deriv,min.deriv_eq_zero]
    have he : B w=0 := by simpa [inner_self_eq_zero] using nul (B w)
    exact hw ((B.toContinuousLinearEquivOfDetNeZero hn).injective (by simpa using he : B.toContinuousLinearEquivOfDetNeZero hn w=B.toContinuousLinearEquivOfDetNeZero hn 0))
  have normal (w : Eu n) (hw : w ≠ 0) : ‖w‖⁻¹ • w ∈ sphere 0 1 := by simp [mem_sphere,norm_smul,hw]
  by_cases ne : (sphere (0 : Eu n) 1).Nonempty
  · obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0 : Eu n) 1).exists_isMinOn ne (show Continuous (fun v : Eu n => inner ℝ (B v) v) by fun_prop).continuousOn
    refine ⟨_,strict u (fun h => by simp [h] at hu),fun w => ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    have h := hm (normal w hw)
    change inner ℝ (B u) u ≤ inner ℝ (B (‖w‖⁻¹ • w)) (‖w‖⁻¹ • w) at h
    rw [map_smul,real_inner_smul_left,real_inner_smul_right] at h
    field_simp [norm_ne_zero_iff.mpr hw] at h
    nlinarith only [h]
  · refine ⟨1,one_pos,fun w => ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    exact (ne ⟨_,normal w hw⟩).elim

open Filter Real
open scoped MatrixOrder
private lemma positiveLinearFactor (B : Space n →L[ℝ] Space n)
    (sym : ∀ v w, inner ℝ (B v) w=inner ℝ (B w) v)
    (nonneg : ∀ v, 0 ≤ inner ℝ (B v) v) (det : 1≤|B.det|) :
    ∃ S : Space n →ₗ[ℝ] Space n, 1≤|S.det| ∧ ∀ v, ‖S v‖^2=inner ℝ (B v) v := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.toEuclideanLin.symm B.toLinearMap
  have mB : M.toEuclideanLin=B.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  have pos : B.toLinearMap.IsPositive :=
    ⟨fun x y => (sym x y).trans (real_inner_comm _ _),nonneg⟩
  have mpos : M.PosSemidef := Matrix.isPositive_toEuclideanLin_iff.mp (mB ▸ pos)
  obtain ⟨A,self,factor⟩ := CStarAlgebra.nonneg_iff_exists_isSelfAdjoint_and_eq_mul_self.mp mpos.nonneg
  let S := A.toEuclideanLin
  have decomp : B.toLinearMap=S.comp S := by
    rw [←mB,factor]; exact Matrix.toLpLin_mul 2 2 2 A A
  have adj : S.adjoint=S := by
    have h : A.conjTranspose=A := self
    exact (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm.trans (congrArg Matrix.toEuclideanLin h)
  have d : B.det=S.det*S.det := by
    change B.toLinearMap.det=_
    rw [decomp,LinearMap.det_comp]
  rw [d,abs_mul] at det
  refine ⟨S,by by_contra! h; nlinarith only [mul_pos (sub_pos.mpr h) (show 0<1+abs S.det by positivity),det],?_⟩
  intro v
  change ‖S v‖^2=inner ℝ (B.toLinearMap v) v
  rw [decomp,LinearMap.comp_apply]
  simpa only [adj,real_inner_self_eq_norm_sq] using (S.adjoint_inner_left v (S v)).symm

/-- Near almost every source point, the error above its support has a quadratic
lower bound in determinant-normalized coordinates. -/
private lemma aeInteriorEllipsoid {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω) (ma : globalAlexandrov u Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ∃ (p : Space n) (S : Space n →ₗ[ℝ] Space n),
      (∀ y, u x+inner ℝ p (y-x) ≤ u y) ∧ 1 ≤ |S.det| ∧
      ∀ᶠ y in nhds x, ‖S (y-x)‖^2/4 ≤ u y-u x-inner ℝ p (y-x) := by
  choose P hp using globalSupportAt cv
  have hm : ∀ E ⊆ Ω, MeasurableSet E → (1:ENNReal)*volume E ≤ volume (subgradientImage u E) := by
    intro E sub me
    rw [ma _ me,inter_eq_left.mpr sub,one_mul]
  filter_upwards [ae_restrict_of_ae (μ := volume) (aeRegularContact cv (isCompact_closedBall 0 (L:ℝ))
    ((imageSubsetDual u univ).trans (dualBound lip))),ae_restrict_mem op.measurableSet] with x hx hC
  obtain ⟨A,reg⟩ := hx
  let B := (1/2 : ℝ) • (A+A.adjoint)
  have form (v w : Space n) : inner ℝ (B v) w = (inner ℝ (A v) w+inner ℝ (A w) v)/2 := by
    simp [B,real_inner_smul_left,inner_add_left,ContinuousLinearMap.adjoint_inner_left,real_inner_comm v (A w)]; ring
  have sym (v w : Space n) : inner ℝ (B v) w=inner ℝ (B w) v := by rw [form,form]; ring
  have diag (v : Space n) : inner ℝ (B v) v=inner ℝ (A v) v := by rw [form]; ring
  have psd (v : Space n) : 0 ≤ inner ℝ (B v) v := diag v ▸ contactHessianPositive hp (reg P hp) v
  have jet (ε : ℝ) (hε : 0 < ε) : ∀ᶠ y in nhds x, |u y-testQuadratic B.toLinearMap x (P x) (u x) y| ≤ ε*‖y-x‖^2 := by
    simpa only [testQuadratic,ContinuousLinearMap.coe_coe,diag] using contactTaylor cv hp (reg P hp) hε
  let F (t : ℝ) := B+t • ContinuousLinearMap.id ℝ (Space n)
  have quad (t : ℝ) (y w : Space n) : inner ℝ (F t y) w = inner ℝ (B y) w + t*inner ℝ y w := by simp [F,inner_add_left,real_inner_smul_left]
  have sy (t : ℝ) (y w : Space n) : inner ℝ (F t y) w=inner ℝ (F t w) y := by rw [quad,quad,sym,real_inner_comm y w]
  have val (t : ℝ) (y : Space n) : testQuadratic (F t).toLinearMap x (P x) (u x) y =
      testQuadratic B.toLinearMap x (P x) (u x) y+t*‖y-x‖^2/2 := by
    simp only [testQuadratic,ContinuousLinearMap.coe_coe,quad,real_inner_self_eq_norm_sq]; ring
  have cont : Continuous (fun t : ℝ => ofReal |(F t).det|) :=
    continuous_ofReal.comp (ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_id.smul continuous_const))).abs
  have hlim : Tendsto (fun t : ℝ => ofReal |(F t).det|) (nhds 0) (nhds (ofReal |B.det|)) := by
    have zero : F 0 = B := by ext w; simp [F]
    rw [← zero]; exact cont.tendsto 0
  have up : (1:ENNReal) ≤ ofReal |B.det| := by
    apply ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ nhds 0))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine interiorUpperTest op lip.continuous hm (A := (F t).toLinearMap) (p := P x) (sy t) ?_ hC ?_
    · intro w; change 0 ≤ inner ℝ (F t w) w
      rw [quad,real_inner_self_eq_norm_sq]; exact add_nonneg (psd w) (mul_nonneg ht.le (sq_nonneg _))
    · filter_upwards [jet (t/2) (half_pos ht)] with y hy
      rw [val]; linarith only [(abs_le.mp hy).2]

  have det : 1≤|B.det| := by simpa using (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤|B.det|)).mp (by simpa using up)
  have non : B.det≠0 := fun h => by rw [h,abs_zero] at det; linarith
  obtain ⟨k,pk,co⟩ := coerciveHessian B sym psd non
  obtain ⟨S,ds,fac⟩ := positiveLinearFactor B sym psd det
  refine ⟨P x,S,hp x,ds,?_⟩
  filter_upwards [jet (k/4) (by positivity)] with y hy
  rw [fac (y-x)]
  have low := (abs_le.mp hy).1
  dsimp [testQuadratic] at low
  linarith only [low,co (y-x)]


/-- Convexity propagates a local quadratic lower support into a small-height
inclusion for the entire sublevel set. -/
private lemma globalSmallEllipsoid {f : Space n → ℝ} (cv : ConvexOn ℝ univ f) (f0 : f 0=0)
    {S : Space n →ₗ[ℝ] Space n} (det : 1≤|S.det|)
    (localBound : ∀ᶠ x in nhds 0, ‖S x‖^2/4 ≤ f x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<δ → ∀ x, f x≤r^2/4 → ‖S x‖ ≤ r := by
  have non : S.det≠0 := fun z => by rw [z,abs_zero] at det; linarith
  let T := S.toContinuousLinearMap.toContinuousLinearEquivOfDetNeZero non
  have cont : Tendsto T.symm (nhds 0) (nhds 0) := by simpa using T.symm.continuous.tendsto 0
  obtain ⟨δ,pδ,uniform⟩ := Metric.mem_nhds_iff.mp (cont.eventually localBound)
  refine ⟨δ,pδ,?_⟩
  intro r pr small x hx
  by_contra! bad
  let t := r/‖S x‖
  have nx := pr.trans bad
  have pt : 0<t := div_pos pr nx
  have lt1 : t<1 := (div_lt_one nx).mpr bad
  have normed : ‖S (t • x)‖=r := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos pt]
    exact div_mul_cancel₀ r nx.ne'
  have inside : T (t • x) ∈ ball 0 δ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact normed.trans_lt small
  have q := uniform inside
  change ‖S (T.symm (T (t • x)))‖^2/4 ≤ f (T.symm (T (t • x))) at q
  rw [T.symm_apply_apply,normed] at q
  have scale := cv.2 (mem_univ (0:Space n)) (mem_univ x) (sub_nonneg.mpr lt1.le) pt.le
    (by ring : 1-t+t=1)
  simp only [smul_zero,zero_add,f0,smul_eq_mul,mul_zero] at scale
  linarith only [q,scale,mul_le_mul_of_nonneg_left hx pt.le,
    mul_pos (sub_pos.mpr lt1) (show 0<r^2/4 by positivity)]

private lemma smallCapMeasure {f : Space n → ℝ} (cv : ConvexOn ℝ univ f) (f0 : f 0=0)
    (nn : ∀ x, 0≤f x) {S : Space n →ₗ[ℝ] Space n} (det : 1≤|S.det|)
    (localBound : ∀ᶠ x in nhds 0, ‖S x‖^2/4 ≤ f x)
    (P : Space n → Space n) (supp : ∀ x, f x ≤ inner ℝ (P x) x) (Ω : Set (Space n)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<δ →
      (∫⁻ x in Ω, ofReal (r^2/4-inner ℝ (P x) x)) ≤
        ofReal (r^2/4)*ofReal (r^n)*volume (ball (0:Space n) 1) := by
  obtain ⟨δ,pos,sub⟩ := globalSmallEllipsoid cv f0 det localBound
  refine ⟨δ,pos,?_⟩; intro r pr small
  let E := S ⁻¹' closedBall 0 r
  have ms : MeasurableSet E := isClosed_closedBall.measurableSet.preimage S.continuous_of_finiteDimensional.measurable
  have d : S.det≠0 := fun h => by rw [h,abs_zero] at det; linarith
  have vol : volume E ≤ ofReal (r^n)*volume (ball (0:Space n) 1) := by
    rw [show E=S ⁻¹' closedBall 0 r from rfl,volume.addHaar_preimage_linearMap d,
      volume.addHaar_closedBall _ pr.le,finrank_euclideanSpace_fin]
    apply mul_le_of_le_one_left' _
    exact ENNReal.ofReal_le_one.mpr (by rw [abs_inv]; exact inv_le_one_of_one_le₀ det)
  have bound (x : Space n) : ofReal (r^2/4-inner ℝ (P x) x) ≤ E.indicator (fun _ => ofReal (r^2/4)) x := by
    by_cases hx : x∈E
    · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (sub_le_self _ ((nn x).trans (supp x)))
    · rw [indicator_of_notMem hx,le_zero_iff,ENNReal.ofReal_eq_zero]
      by_contra! gap
      exact hx (show ‖S x-0‖ ≤ r by simpa using sub r pr small x ((supp x).trans (by linarith only [gap])))
  calc
    _ ≤ ∫⁻ x, E.indicator (fun _ => ofReal (r^2/4)) x ∂volume.restrict Ω := lintegral_mono bound
    _ ≤ ∫⁻ x, E.indicator (fun _ => ofReal (r^2/4)) x ∂volume := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ofReal (r^2/4)*volume E := by rw [lintegral_indicator ms]; simp
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right vol _


private lemma radialAtSlope {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω) (ne : Ω.Nonempty)
    (cc : Convex ℝ Ω) (bd : Bornology.IsBounded Ω) (origin : (0:Space n) ∈ closure Ω)
    (ma : globalAlexandrov u Ω) {v : Space n} (sv : ∀ x, u 0+inner ℝ v x ≤ u x)
    (P : Space n → Space n) (sel : ∀ x y, tiltAtZero u v x+inner ℝ (P x) (y-x)≤tiltAtZero u v y) :
    AEMeasurable P (volume.restrict Ω) ∧
      AntitoneOn (fun b => realCap P Ω b/b^(1+(n:ℝ)/2)) (Ioi 0) := by
  let f := tiltAtZero u v
  obtain ⟨K,Q,g,_,_,_,_,_,_,grad,_,_,mono,_⟩ := monotoneTransportMoment lip cv op ne cc bd origin ma v sv
  have gp : P =ᵐ[volume.restrict Ω] gradient f :=
    ae_restrict_of_ae ((convexAEDifferentiable (tiltConvex cv v)).mono (fun x h => (uniqueContactSlope h (sel x)).symm))
  have same : P =ᵐ[volume.restrict Ω] Q := gp.trans grad.symm
  have eqn : realCap P Ω=realCap Q Ω := by
    funext b; apply integral_congr_ae
    filter_upwards [same] with x hx; simp [hx]
  refine ⟨?_,eqn ▸ mono⟩
  exact (show Measurable (gradient f) from
    (toDual ℝ (Space n)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).aemeasurable.congr gp.symm

private lemma capBoundAtRegularBase {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω) (ne : Ω.Nonempty)
    (cc : Convex ℝ Ω) (bd : Bornology.IsBounded Ω) (origin : (0:Space n) ∈ closure Ω)
    (ma : globalAlexandrov u Ω) {v : Space n} (sv : ∀ x, u 0+inner ℝ v x ≤ u x)
    (P : Space n → Space n) (sel : ∀ x y, tiltAtZero u v x+inner ℝ (P x) (y-x)≤tiltAtZero u v y)
    {S : Space n →ₗ[ℝ] Space n} (det : 1≤|S.det|)
    (lower : ∀ᶠ x in nhds 0, ‖S x‖^2/4 ≤ tiltAtZero u v x) :
    ∀ b : ℝ, 0<b → realCap P Ω b/b^(1+(n:ℝ)/2) ≤ 2^n*(volume (ball (0:Space n) 1)).toReal := by
  let f := tiltAtZero u v
  have f0 : f 0=0 := by simp [f,tiltAtZero]
  have pos (x) : 0≤f x := by dsimp [f,tiltAtZero]; linarith only [sv x]
  have ub (x) : f x ≤ inner ℝ (P x) x := by
    have h := sel x 0
    change f x+inner ℝ (P x) (0-x) ≤ f 0 at h
    rw [f0,zero_sub,inner_neg_right] at h; linarith
  obtain ⟨meas,mono⟩ := radialAtSlope lip cv op ne cc bd origin ma sv P sel
  obtain ⟨_,nonneg,convertCap⟩ := realCapData bd.measure_lt_top.ne meas (fun x => (pos x).trans (ub x))
  obtain ⟨δ,pδ,cap⟩ := smallCapMeasure (tiltConvex cv v) f0 pos det lower P ub Ω
  intro b pb
  let r := min (δ/2) (Real.sqrt b)
  have pr : 0<r := lt_min (by positivity) (Real.sqrt_pos.mpr pb)
  have short : r<δ := (min_le_left _ _).trans_lt (by linarith only [pδ])
  have size : r^2/4≤b := by
    have rr : r≤Real.sqrt b := min_le_right _ _
    nlinarith only [sq_nonneg r,Real.sq_sqrt pb.le,pow_le_pow_left₀ pr.le rr 2]
  let z := r^2/4
  have pz : 0<z := by dsimp [z]; positivity
  have mass := cap r pr short
  change capIntegral P Ω z ≤ ofReal z*ofReal (r^n)*volume (ball (0:Space n) 1) at mass
  rw [convertCap] at mass
  have fin : volume (ball (0:Space n) 1)≠⊤ := measure_ball_ne_top
  have val := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ofReal_ne_top ofReal_ne_top) fin) mass
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (nonneg z),ENNReal.toReal_ofReal pz.le,
    ENNReal.toReal_ofReal (pow_nonneg pr.le n)] at val
  have fac : z^((n:ℝ)/2)=(r/2)^n := by
    rw [show z=(r/2)^2 by dsimp [z]; ring,←Real.rpow_two,←Real.rpow_mul (by positivity)]
    rw [show 2*((n:ℝ)/2)=n by ring,Real.rpow_natCast]
  refine (mono (show z∈Ioi 0 from pz) (show b∈Ioi 0 from pb) size).trans ?_
  change realCap P Ω z / z^(1+(n:ℝ)/2) ≤ _
  rw [div_le_iff₀ (Real.rpow_pos_of_pos pz _),Real.rpow_add pz,Real.rpow_one,fac,div_pow]
  apply val.trans_eq
  field_simp
  <;> ring

private noncomputable def centeredCap (Ω : Set (Space n)) (P : Space n → Space n)
    (a p : Space n) (b : ℝ) := ∫ x in Ω, max 0 (b-inner ℝ (P x-p) (x-a))

private lemma regularCenteredCap {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω)
    (cc : Convex ℝ Ω) (bd : Bornology.IsBounded Ω) (ma : globalAlexandrov u Ω)
    {a p : Space n} (ha : a ∈ Ω) (sp : ∀ y, u a+inner ℝ p (y-a) ≤ u y)
    (P : Space n → Space n) (sel : ∀ x y, u x+inner ℝ (P x) (y-x)≤u y)
    {S : Space n →ₗ[ℝ] Space n} (det : 1≤|S.det|)
    (jet : ∀ᶠ y in nhds a, ‖S (y-a)‖^2/4 ≤ u y-u a-inner ℝ p (y-a)) :
    ∀ b : ℝ, 0<b → centeredCap Ω P a p b/b^(1+(n:ℝ)/2) ≤ 2^n*(volume (ball (0:Space n) 1)).toReal := by
  let e := Homeomorph.addRight a
  let D := e ⁻¹' Ω
  let G (x : Space n) := u (e x)
  let Q (x : Space n) := P (e x)-p
  have shift (x : Space n) : e x=x+a := rfl
  have preserve : MeasurePreserving e volume volume := measurePreserving_add_right volume a
  have combine (t r : ℝ) (sum : t+r=1) (x y : Space n) :
      e (t • x+r • y)=t • (e x)+r • (e y) := by
    simp only [shift,smul_add]
    rw [show t • x+t • a+(r • y+r • a)=t • x+r • y+(t+r) • a by rw [add_smul]; abel,sum,one_smul]
  have lipG : LipschitzWith L G := by simpa [G,Function.comp_def,shift] using lip.comp (isometry_add_right a).lipschitz
  have cvG : ConvexOn ℝ univ G := by
    refine ⟨convex_univ,fun {x} _ {y} _ {t r} pt pr sum => ?_⟩
    change u (e (t • x+r • y)) ≤ _; rw [combine _ _ sum]
    exact cv.2 (mem_univ _) (mem_univ _) pt pr sum
  have opD : IsOpen D := op.preimage e.continuous
  have ccD : Convex ℝ D := by
    intro x hx y hy t r pt pr sum
    change e (t • x+r • y) ∈ Ω; rw [combine _ _ sum]
    exact cc hx hy pt pr sum
  have zD : (0:Space n)∈D := by change 0+a ∈Ω; simpa using ha
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp bd
  have bdD : Bornology.IsBounded D := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R+‖a‖,fun x hx => ?_⟩
    have h := norm_sub_le (x+a) a
    rw [add_sub_cancel_right] at h; exact h.trans (add_le_add (hR _ hx) le_rfl)
  have maG : globalAlexandrov G D := by
    intro E ms
    have sets : subgradientImage G E=subgradientImage u (e '' E) := by
      ext q
      constructor
      · rintro ⟨x,hx,hs⟩; refine ⟨e x,⟨x,hx,rfl⟩,fun y => ?_⟩
        have h := hs (y-a)
        simpa [G,shift,sub_sub_eq_add_sub,sub_add_eq_sub_sub,add_comm,add_left_comm,add_assoc] using h
      · rintro ⟨_,⟨x,hx,rfl⟩,hs⟩; refine ⟨x,hx,fun y => ?_⟩
        simpa [G,shift] using hs (e y)
    rw [sets,ma _ (e.measurableEmbedding.measurableSet_image.mpr ms),←preserve.measure_preimage_emb e.measurableEmbedding]
    congr 1
    rw [preimage_inter,e.injective.preimage_image]
  have base (x) : G 0+inner ℝ p x ≤ G x := by simpa [G,shift] using sp (x+a)
  have pick (x y) : tiltAtZero G p x+inner ℝ (Q x) (y-x)≤tiltAtZero G p y := by
    have h := sel (x+a) (y+a)
    simp only [add_sub_add_right_eq_sub] at h
    simp only [tiltAtZero,G,Q,shift,inner_sub_left,inner_sub_right p]
    linarith only [h]
  have loc : ∀ᶠ x in nhds 0, ‖S x‖^2/4 ≤ tiltAtZero G p x := by
    have lim : Tendsto e (nhds 0) (nhds a) := by simpa [shift] using e.continuous.tendsto 0
    filter_upwards [lim.eventually jet] with x hx
    simp only [tiltAtZero,G,shift,zero_add,add_sub_cancel_right] at hx ⊢
    linarith only [hx]
  have H := capBoundAtRegularBase lipG cvG opD ⟨_,zD⟩ ccD bdD (subset_closure zD) maG base Q pick det loc
  intro b pb
  have changeVar := preserve.setIntegral_preimage_emb e.measurableEmbedding (fun x => max 0 (b-inner ℝ (P x-p) (x-a))) Ω
  have eqn : realCap Q D b=centeredCap Ω P a p b := by
    simpa only [realCap,centeredCap,Q,D,shift,add_sub_cancel_right] using changeVar
  exact eqn ▸ H b pb

private lemma supportingPairNonneg {u : Space n → ℝ} {a x p q : Space n}
    (ha : ∀ y, u a+inner ℝ p (y-a)≤u y) (hx : ∀ y, u x+inner ℝ q (y-x)≤u y) :
    0 ≤ inner ℝ (q-p) (x-a) := by
  have lo := ha x
  have up := hx a
  rw [show a-x= -(x-a) by abel,inner_neg_right] at up
  rw [inner_sub_left]; linarith only [lo,up]

/-- Uniform estimates at interior regular points persist at the boundary
for a limiting supporting plane. -/
private lemma boundaryCenteredCap {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω)
    (cc : Convex ℝ Ω) (bd : Bornology.IsBounded Ω) (ma : globalAlexandrov u Ω)
    {a : Space n} (ha : a∈closure Ω) (P : Space n → Space n)
    (sel : ∀ x y, u x+inner ℝ (P x) (y-x)≤u y) :
    ∃ p : Space n, (∀ y, u a+inner ℝ p (y-a) ≤ u y) ∧
      ∀ b : ℝ, 0<b → centeredCap Ω P a p b/b^(1+(n:ℝ)/2) ≤ 2^n*(volume (ball (0:Space n) 1)).toReal := by
  let Good := {x : Space n | x∈Ω ∧ ∃ p : Space n, (∀ y, u x+inner ℝ p (y-x) ≤ u y) ∧
    ∀ b : ℝ, 0<b → centeredCap Ω P x p b/b^(1+(n:ℝ)/2) ≤ 2^n*(volume (ball (0:Space n) 1)).toReal}
  have ag : ∀ᵐ x ∂volume.restrict Ω, x∈Good := by
    filter_upwards [aeInteriorEllipsoid lip cv op ma,ae_restrict_mem op.measurableSet] with x h hx
    obtain ⟨p,S,sp,det,jet⟩ := h
    exact ⟨hx,p,sp,regularCenteredCap lip cv op cc bd ma hx sp P sel det jet⟩
  have dense := Measure.dense_of_ae ((ae_restrict_iff' op.measurableSet).mp ag)
  have sub : Ω ⊆ closure Good := by
    intro x hx; apply mem_closure_iff_nhds.mpr; intro U hU
    obtain ⟨y,hy,hyU⟩ := dense.inter_nhds_nonempty (inter_mem hU (op.mem_nhds hx))
    exact ⟨y,hyU.1,hy hyU.2⟩
  obtain ⟨x,hx,limX⟩ := mem_closure_iff_seq_limit.mp (closure_minimal sub isClosed_closure ha)
  choose p sp bounds using fun j => (hx j).2
  have bounded (j : ℕ) : p j∈closedBall 0 (L:ℝ) :=
    dualBound lip (imageSubsetDual u univ ⟨x j,mem_univ _,sp j⟩)
  obtain ⟨v,_,φ,hφ,limP⟩ := (isCompact_closedBall (0:Space n) (L:ℝ)).tendsto_subseq bounded
  have limA := limX.comp hφ.tendsto_atTop
  have support (y : Space n) : u a+inner ℝ v (y-a) ≤ u y :=
    le_of_tendsto ((lip.continuous.continuousAt.tendsto.comp limA).add (limP.inner (tendsto_const_nhds.sub limA)))
      (Eventually.of_forall fun j => sp (φ j) y)
  refine ⟨v,support,?_⟩
  intro b pb
  let μ := volume.restrict Ω
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using bd.measure_lt_top⟩
  let F (a p y : Space n) := max 0 (b-inner ℝ (P y-p) (y-a))
  have gp : P =ᵐ[volume] gradient u := (convexAEDifferentiable cv).mono fun x h => (uniqueContactSlope h (sel x)).symm
  have mp : AEMeasurable P μ := (show Measurable (gradient u) from
    (toDual ℝ (Space n)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).aemeasurable.congr (ae_restrict_of_ae gp.symm)
  have meas (c q : Space n) : AEStronglyMeasurable (F c q) μ := by
    have ip : AEMeasurable (fun y => inner ℝ (P y-q) (y-c)) μ :=
      continuous_inner.measurable.comp_aemeasurable ((mp.sub aemeasurable_const).prodMk (aemeasurable_id.sub aemeasurable_const))
    exact (aemeasurable_const.max (aemeasurable_const.sub ip)).aestronglyMeasurable
  have maj (j : ℕ) (y : Space n) : ‖F (x (φ j)) (p (φ j)) y‖ ≤ b := by
    have nn := supportingPairNonneg (sp (φ j)) (sel y)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le pb.le (sub_le_self _ nn)
  have lim : Tendsto (fun j => centeredCap Ω P (x (φ j)) (p (φ j)) b) atTop (nhds (centeredCap Ω P a v b)) := by
    apply tendsto_integral_of_dominated_convergence (μ := μ) (F := fun j => F (x (φ j)) (p (φ j))) (f := F a v)
      (fun _ => b) (fun j => meas _ _) (integrable_const b) (fun j => Eventually.of_forall (maj j))
    apply Eventually.of_forall; intro y
    exact tendsto_const_nhds.max (tendsto_const_nhds.sub ((tendsto_const_nhds.sub limP).inner (tendsto_const_nhds.sub limA)))
  exact le_of_tendsto (lim.div_const _) (Eventually.of_forall fun i => bounds (φ i) b pb)

private lemma lowerSmallMoment {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω) (ne : Ω.Nonempty)
    (bd : Bornology.IsBounded Ω) {v : Space n} (sv : ∀ x, u 0+inner ℝ v x ≤ u x)
    {P : Space n → Space n} (sel : ∀ x y, tiltAtZero u v x+inner ℝ (P x) (y-x)≤tiltAtZero u v y)
    (mono : AntitoneOn (fun b => realCap P Ω b/b^(1+(n:ℝ)/2)) (Ioi 0)) :
    ∃ c : ℝ, 0<c ∧ ∀ h : ℝ, 0<h → h≤1 → c*h^(1+(n:ℝ)/2) ≤ realCap P Ω h := by
  have supp (x y) : u x+inner ℝ (v+P x) (y-x)≤u y := by
    have H := sel x y
    simp only [tiltAtZero,inner_add_left,inner_sub_right v] at H ⊢; linarith only [H]
  have slope (x) : ‖P x‖≤(L:ℝ)+‖v‖ := by
    have h := dualBound lip (imageSubsetDual u univ ⟨x,mem_univ _,supp x⟩)
    rw [mem_closedBall,dist_zero_right] at h
    exact (show ‖P x‖ ≤ ‖v+P x‖+‖v‖ by simpa using norm_sub_le (v+P x) v).trans (add_le_add h le_rfl)
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp bd
  let B := 1+((L:ℝ)+‖v‖)*max 0 R
  have big : 1≤B := by exact le_add_of_nonneg_right (mul_nonneg (by positivity) (le_max_left 0 R))
  have pb : 0<B := zero_lt_one.trans_le big
  let k := 1+(n:ℝ)/2
  have nonneg (x) : 0 ≤ inner ℝ (P x) x := by
    have h := sel x 0
    simp only [tiltAtZero,inner_zero_right,zero_sub,inner_neg_right] at h
    linarith only [h,sv x]
  have gp : P =ᵐ[volume.restrict Ω] gradient (tiltAtZero u v) := ae_restrict_of_ae
    ((convexAEDifferentiable (tiltConvex cv v)).mono (fun x h => (uniqueContactSlope h (sel x)).symm))
  have mP := (show Measurable (gradient (tiltAtZero u v)) from
    (toDual ℝ (Space n)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).aemeasurable.congr gp.symm
  obtain ⟨_,nn,conv⟩ := realCapData bd.measure_lt_top.ne mP nonneg
  have point (x : Space n) (hx : x∈Ω) : (1:ENNReal) ≤ capValue P B x := by
    have h : inner ℝ (P x) x ≤ ((L:ℝ)+‖v‖)*max 0 R :=
      (real_inner_le_norm _ _).trans (mul_le_mul (slope x) ((hR x hx).trans (le_max_right 0 R)) (norm_nonneg _) (by positivity))
    change 1 ≤ ofReal (B-inner ℝ (P x) x)
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal; dsimp [B]; linarith only [h]
  have lower : volume Ω ≤ capIntegral P Ω B := by
    calc
      _ = ∫⁻ _ in Ω, (1:ENNReal) := by simp
      _ ≤ _ := lintegral_mono_ae (ae_restrict_of_forall_mem op.measurableSet point)
  have pos : 0<realCap P Ω B := ENNReal.ofReal_pos.mp ((op.measure_pos volume ne).trans_le ((conv B) ▸ lower))
  refine ⟨realCap P Ω B/B^k,div_pos pos (Real.rpow_pos_of_pos pb _),?_⟩
  intro h ph small
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ph _)).mp (mono ph pb (small.trans big))

/-- At every boundary base point, after choosing a limiting supporting slope,
the normalized truncated moment has a finite density, and the normalized
primal-dual defect tends to zero along every fixed contraction. -/
private theorem vanishingBoundaryDefect {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal}
    (lip : LipschitzWith L u) (cv : ConvexOn ℝ univ u) (op : IsOpen Ω) (ne : Ω.Nonempty)
    (cc : Convex ℝ Ω) (bd : Bornology.IsBounded Ω) (origin : (0:Space n) ∈ closure Ω) (ma : globalAlexandrov u Ω) :
    ∃ (v : Space n) (P : Space n → Space n) (g : Space n → ℝ) (K : Set (Space n)) (density : ℝ),
      let f := tiltAtZero u v
      let k := 1+(n:ℝ)/2
      (∀ x, u 0+inner ℝ v x ≤ u x) ∧ g=compactDual (closure Ω) f ∧
      (∀ x y, f x+inner ℝ (P x) (y-x) ≤ f y) ∧
      (∀ᵐ x ∂volume.restrict Ω, f x+g (P x)=inner ℝ (P x) x) ∧
      (∀ s b : ℝ, 0<s → s<1 → (∫⁻ x in Ω, scaledGap f g P s b x)≠⊤) ∧
      (volume.restrict Ω).map P=volume.restrict K ∧
      (∃ c : ℝ, 0<c ∧ ∀ h : ℝ, 0<h → h≤1 → c*h^k ≤ realCap P Ω h) ∧
      Tendsto (fun b => realCap P Ω b/b^k) (𝓝[>] 0) (nhds density) ∧
      ∀ s : ℝ, 0<s → s<1 → Tendsto (fun b => gapMoment f g P Ω s b/b^k) (𝓝[>] 0) (nhds 0) := by
  let Q := supportMap cv
  have pick := supportMap_spec cv
  obtain ⟨v,sv,bound⟩ := boundaryCenteredCap lip cv op cc bd ma origin Q pick
  have sv' (x) : u 0+inner ℝ v x ≤ u x := by simpa using sv x
  let f := tiltAtZero u v
  let k := 1+(n:ℝ)/2
  let P (x : Space n) := Q x-v
  have sel (x y) : f x+inner ℝ (P x) (y-x) ≤ f y := by
    have h := pick x y
    change u x+inner ℝ (Q x) (y-x) ≤ u y at h
    simp only [f,tiltAtZero,P,inner_sub_left,inner_sub_right v]; linarith only [h]
  obtain ⟨K,T,g,canon,ct,_,_,_,_,grad,push,finite,mono,gap⟩ := monotoneTransportMoment lip cv op ne cc bd origin ma v sv'
  have gp : P =ᵐ[volume.restrict Ω] gradient f := ae_restrict_of_ae
    ((convexAEDifferentiable (tiltConvex cv v)).mono (fun x h => (uniqueContactSlope h (sel x)).symm))
  have eqmaps := gp.trans grad.symm
  have eqC : realCap P Ω=realCap T Ω := by
    funext b; apply integral_congr_ae; filter_upwards [eqmaps] with x hx; simp [hx]
  have eqL (s b : ℝ) : (∫⁻ x in Ω, scaledGap f g P s b x)=(∫⁻ x in Ω, scaledGap f g T s b x) := by
    apply lintegral_congr_ae; filter_upwards [eqmaps] with x hx; simp [scaledGap,hx]
  have eqD (s b) : gapMoment f g P Ω s b=gapMoment f g T Ω s b := by rw [gapMoment,gapMoment,eqL]
  let R (b : ℝ) := realCap P Ω b/b^k
  have mR : AntitoneOn R (Ioi 0) := by simpa only [R,k,eqC] using mono
  have bounded : BddAbove (R '' Ioi 0) := by
    refine ⟨2^n*(volume (ball (0:Space n) 1)).toReal,?_⟩; rintro _ ⟨b,pb,rfl⟩
    simpa only [centeredCap,R,realCap,P,k,sub_zero] using bound b pb
  have lim := mR.tendsto_nhdsGT bounded
  refine ⟨v,P,g,K,_,sv',canon,sel,?_,fun s b ps hs => (eqL s b) ▸ finite s b ps hs,
    (Measure.map_congr eqmaps).trans push,lowerSmallMoment lip cv op ne bd sv' sel mR,lim,?_⟩
  · filter_upwards [eqmaps,ct] with x hx hit; simpa only [hx] using hit
  intro s ps hs
  have ss := sq_pos_of_pos ps
  have scaled : Tendsto (fun b : ℝ => s^2*b) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have H : Continuous (fun b : ℝ => s^2*b) := by fun_prop
      simpa only [mul_zero] using (H.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ nhds 0)
    · filter_upwards [self_mem_nhdsWithin] with b (pb : 0<b)
      exact mul_pos ss pb
  have drop : Tendsto (fun b => (1-s^2)*(R (s^2*b)-R b)) (𝓝[>] 0) (nhds 0) := by
    simpa using ((lim.comp scaled).sub lim).const_mul (1-s^2)
  apply squeeze_zero' _ _ drop
  · filter_upwards [self_mem_nhdsWithin] with b pb
    exact div_nonneg (by unfold gapMoment; positivity) (Real.rpow_nonneg (le_of_lt pb) _)
  · filter_upwards [self_mem_nhdsWithin] with b (pb : 0<b)
    have H := gap s b ps hs pb
    rw [div_le_iff₀ (Real.rpow_pos_of_pos pb k),eqD]
    dsimp only [R]; rw [eqC]
    change _ ≤ (1-s^2)*b^k*(realCap T Ω (s^2*b)/(s^2*b)^k-realCap T Ω b/b^k) at H
    apply H.trans_eq
    ring
private lemma adjointRealDet (T : Endo n) :
    LinearMap.det (LinearMap.adjoint T) = LinearMap.det T := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose,LinearMap.det_toMatrix]
  simp

private lemma normFromInnerBall {w : Space n} {h r : ℝ} (pr : 0<r) (ph : 0<h)
    (test : ∀ y ∈ ball (0:Space n) r, inner ℝ w y ≤ 2*h) : ‖w‖≤4*h/r := by
  by_cases hw : w=0
  · simp [hw,(by positivity : 0≤4*h/r)]
  let t := (r/2)/‖w‖
  have nw := norm_pos_iff.mpr hw
  have pt : 0<t := div_pos (half_pos pr) nw
  have mul : t*‖w‖=r/2 := div_mul_cancel₀ _ nw.ne'
  have norm : ‖t • w‖=r/2 := by rw [norm_smul,norm_eq_abs,abs_of_pos pt,mul]
  have H := test (t • w) (by rw [mem_ball,dist_zero_right,norm]; linarith)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,←mul_assoc,mul] at H
  apply (le_div_iff₀ pr).mpr; nlinarith only [H]

/-- A lower bound for the truncated moment bounds the distortion of every
linear normalization whose section contains a fixed ball. -/
private lemma sectionJacobianBound {u : Space n → ℝ} {v a : Space n}
    {Ω K : Set (Space n)} {P : Space n → Space n} (bd : Bornology.IsBounded Ω)
    (sv : ∀ x, u 0+inner ℝ v x ≤ u x) (sel : ∀ x y, tiltAtZero u v x+inner ℝ (P x) (y-x) ≤ tiltAtZero u v y)
    (mp : AEMeasurable P (volume.restrict Ω)) (push : (volume.restrict Ω).map P=volume.restrict K)
    {r h c : ℝ} (pr : 0<r) (ph : 0<h) (pc : 0<c)
    (lower : c*h^(1+(n:ℝ)/2) ≤ realCap P Ω h) (A : Space n ≃L[ℝ] Space n)
    (sectionBound : ∀ z ∈ ball (0:Space n) r, u (A.symm z) - u 0-inner ℝ a (A.symm z) ≤ h) :
    |A.symm.toLinearEquiv.toLinearMap.det| / h^((n:ℝ)/2) ≤ (4/r)^n*(volume (ball (0:Space n) 1)).toReal/c := by
  let J := A.symm.toLinearEquiv.toLinearMap
  let D := LinearMap.adjoint J
  let E := (fun p : Space n => D (p+(v-a))) ⁻¹' closedBall 0 (4*h/r)
  have eM : MeasurableSet E := isClosed_closedBall.measurableSet.preimage
    ((D.continuous_of_finiteDimensional.comp (continuous_id.add_const (v-a))).measurable)
  have inE (x : Space n) (cut : inner ℝ (P x) x ≤ h) : P x ∈ E := by
    change ‖D (P x+(v-a))-0‖ ≤ _
    rw [sub_zero]; apply normFromInnerBall pr ph
    intro y hy
    have H := sel x (A.symm y)
    have near := sectionBound y hy
    change inner ℝ (LinearMap.adjoint J (P x+(v-a))) y ≤ _
    rw [LinearMap.adjoint_inner_left,inner_add_left,inner_sub_left]
    dsimp [tiltAtZero] at H
    rw [inner_sub_right] at H
    change inner ℝ (P x) (A.symm y)+(inner ℝ v (A.symm y)-inner ℝ a (A.symm y)) ≤ _
    linarith only [H,near,cut,sv x]
  have nonneg (x) : 0 ≤ inner ℝ (P x) x := by
    have H := sel x 0
    simp only [tiltAtZero,inner_zero_right,zero_sub,inner_neg_right] at H; linarith only [H,sv x]
  obtain ⟨_,nn,conv⟩ := realCapData bd.measure_lt_top.ne mp nonneg
  have hn : J.det≠0 := by simpa only [LinearMap.det_toMatrix] using (A.symm.toLinearEquiv.isUnit_det (Module.finBasis ℝ (Space n)) (Module.finBasis ℝ (Space n))).ne_zero
  let V := volume (ball (0:Space n) 1)
  have vol : volume E=ofReal |J.det⁻¹| *ofReal ((4*h/r)^n)*V := by
    change volume ((fun p : Space n => p+(v-a)) ⁻¹' (D ⁻¹' closedBall 0 (4*h/r)))=_
    rw [(measurePreserving_add_right volume (v-a)).measure_preimage_emb (Homeomorph.addRight (v-a)).measurableEmbedding,
      volume.addHaar_preimage_linearMap (show D.det≠0 by simpa [D,adjointRealDet] using hn),
      show D.det=J.det from adjointRealDet J,volume.addHaar_closedBall _ (by positivity),finrank_euclideanSpace_fin,mul_assoc]
  have bound : capIntegral P Ω h ≤ ofReal h*volume E := by
    have cmp (x : Space n) : capValue P h x ≤ (P ⁻¹' E).indicator (fun _ => ofReal h) x := by
      by_cases cut : inner ℝ (P x) x≤h
      · rw [indicator_of_mem (show x∈P ⁻¹' E from inE x cut)]
        exact ENNReal.ofReal_le_ofReal (sub_le_self _ (nonneg x))
      · rw [capValue,ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_ge cut))]
        exact zero_le
    calc
      _ ≤ ∫⁻ x in Ω, (P ⁻¹' E).indicator (fun _ => ofReal h) x := lintegral_mono cmp
      _ = ofReal h * (volume.restrict Ω) (P ⁻¹' E) := by
        rw [lintegral_indicator₀ (mp.nullMeasurable eM)]; simp
      _ ≤ _ := by
        rw [← Measure.map_apply_of_aemeasurable mp eM,push]
        exact mul_le_mul_right (Measure.restrict_le_self E) _
  rw [conv,vol] at bound
  have fin : V≠⊤ := measure_ball_ne_top
  have realBound := ENNReal.toReal_mono (ENNReal.mul_ne_top ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ofReal_ne_top ofReal_ne_top) fin)) bound
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (nn h),ENNReal.toReal_ofReal ph.le,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)),ENNReal.toReal_ofReal (show 0≤(4*h/r)^n by positivity),abs_inv] at realBound
  have H := lower.trans realBound
  let d := |J.det|
  have pd : 0<d := abs_pos.mpr hn
  let q := h^((n:ℝ)/2)
  have pq : 0<q := Real.rpow_pos_of_pos ph _
  have square : h^n=q^2 := by
    dsimp [q]; rw [← Real.rpow_two,←Real.rpow_mul ph.le,show (n:ℝ)/2*2=n by ring,Real.rpow_natCast]
  rw [Real.rpow_add ph,Real.rpow_one,show 4*h/r=(4/r)*h by ring,mul_pow,square] at H
  change c*(h*q) ≤ h*(d⁻¹*((4/r)^n*q^2)*V.toReal) at H
  have cancel : c*q ≤ d⁻¹*((4/r)^n*q^2)*V.toReal := by
    apply le_of_mul_le_mul_left (a := h) _ ph
    linarith only [H]
  field_simp [pd.ne'] at cancel
  change d/q ≤ (4/r)^n*V.toReal/c
  apply (div_le_div_iff₀ pq pc).mpr
  nlinarith only [cancel]

private lemma approximateRayQuadratic (H : ℝ → ℝ) (a t ε : ℝ) {N : ℕ} (pN : 0<N)
    (sup : ∀ i≤N, ∀ j≤N, H (t*i/N)+(t*j/N-t*i/N)*(t*i/N)*a ≤ H (t*j/N)+ε) :
    |H t-H 0-t^2*a/2| ≤ t^2*|a|/(2*N)+N*ε := by
  let d := t/(N:ℝ)
  let s (i : ℕ) := t*i/N
  let F (i : ℕ) := H (s i)-(s i)^2*a/2
  have nn : (N:ℝ)≠0 := by exact_mod_cast pN.ne'
  have step (i : ℕ) : s (i+1)=s i+d := by dsimp [s,d]; push_cast; ring
  have per (i : ℕ) (hi : i<N) : |F (i+1)-F i| ≤ d^2*|a|/2+ε := by
    have up := sup (i+1) hi i hi.le
    have lo := sup i hi.le (i+1) hi
    change H (s (i+1))+(s i-s (i+1))*s (i+1)*a ≤ H (s i)+ε at up
    change H (s i)+(s (i+1)-s i)*s i*a ≤ H (s (i+1))+ε at lo
    dsimp only [F]; rw [step] at up lo ⊢
    have scale := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr (le_abs_self a))
    apply abs_le.mpr
    constructor <;> nlinarith only [scale,up,lo]
  have sum := (Finset.abs_sum_le_sum_abs (fun i => F (i+1)-F i) (Finset.range N)).trans
    (Finset.sum_le_sum (fun i hi => per i (Finset.mem_range.mp hi)))
  rw [Finset.sum_range_sub] at sum
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
  have last : s N=t := by dsimp [s]; field_simp
  have first : s 0=0 := by simp [s]
  simp only [F,last,first,show (0:ℝ)^2=0 by norm_num,zero_mul,zero_div,sub_zero] at sum
  rw [show H t-H 0-t^2*a/2=H t-t^2*a/2-H 0 by ring]
  refine sum.trans_eq ?_
  dsimp only [d]; field_simp <;> ring

/-- At a contracted graph pair, the Fenchel defect bounds every violation of
the supporting-line inequality along the source segment. -/
private lemma approximateContactOnRay {f g : Space n → ℝ} {P : Space n → Space n}
    {Ω : Set (Space n)} (ne : Ω.Nonempty) (bd : Bornology.IsBounded Ω) (cc : Convex ℝ Ω)
    (origin : (0:Space n) ∈ closure Ω) (cf : Continuous f) (hc : g=compactDual (closure Ω) f)
    {x : Space n} (hx : x ∈ closure Ω) {s t ε : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (gap : f (s • x)+g (s • P x)-s^2*inner ℝ (P x) x ≤ ε) :
    f (s • x)+(t-s)*s*inner ℝ (P x) x ≤ f (t • x)+ε := by
  have inside : t • x∈closure Ω := by
    simpa using cc.closure origin hx (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  have H := (compactDual_le_iff bd.isCompact_closure ne.closure cf.continuousOn (p := s • P x)).mp le_rfl _ inside
  change inner ℝ (s • P x) (t • x)-f (t • x) ≤ _ at H
  rw [←hc,real_inner_smul_left,real_inner_smul_right] at H
  nlinarith only [H,gap]

private lemma deepContactBalls {w : Potential n} (hc : ConvexFn w)
    {R : ℝ} (hR : 0 < R) (hout : {z | w z < 1} ⊆ closedBall 0 R)
    {x p : Eu n} (hx : w x ≤ 1/2) (hp : ∀ y, w x+inner ℝ p (y-x) ≤ w y)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    ball (t • p) (1/(16*R)) ⊆ slopes w {z | w z < 1} := by
  let S := {z | w z < 1}
  have hS : IsOpen S := isOpen_lt hc.locallyLipschitz.continuous continuous_const
  have hxS : x ∈ S := by change w x < 1; linarith
  have hB : closure S ⊆ closedBall 0 R := closure_minimal hout isClosed_closedBall
  have hK : IsCompact (closure S) := (isBounded_closedBall.subset hout).isCompact_closure
  intro q hq
  let F (z : Eu n) := w z-inner ℝ q z
  have hF : Continuous F := hc.locallyLipschitz.continuous.sub (continuous_const.inner continuous_id)
  have hconv : ConvexFn F := hc.sub
    ((toDual ℝ (Eu n) q).toLinearMap.concaveOn convex_univ)
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨x,subset_closure hxS⟩ hF.continuousOn
  have hzs : z ∈ S := by
    by_contra hzout
    have h1 : 1 ≤ w z := le_of_not_gt hzout
    have hnz : ‖z‖ ≤ R := by simpa [mem_closedBall] using hB hz
    have hnx : ‖x‖ ≤ R := by simpa [mem_closedBall] using hout hxS
    have hlen := (norm_sub_le z x).trans (add_le_add hnz hnx)
    rw [mem_ball,dist_eq_norm] at hq
    have he := (real_inner_le_norm (q-t • p) (z-x)).trans
      (mul_le_mul hq.le hlen (norm_nonneg _) (by positivity))
    rw [inner_sub_left,real_inner_smul_left] at he
    have hsmall : 1/(16*R)*(R+R)=1/8 := by field_simp; ring
    rw [hsmall] at he
    have hm := hmin (subset_closure hxS)
    change w z-inner ℝ q z ≤ w x-inner ℝ q x at hm
    rw [inner_sub_right,inner_sub_right] at he
    have hs := hp z
    rw [inner_sub_right] at hs
    nlinarith only [hm,he,mul_le_mul_of_nonneg_left hs ht,h1,hx,
      mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ w z-w x by linarith)]
  have hloc : IsLocalMin F z := hmin.isLocalMin (Filter.mem_of_superset (hS.mem_nhds hzs) subset_closure)
  have hg := IsMinOn.of_isLocalMinOn_of_convexOn (mem_univ z) (isLocalMinOn_univ_iff.mpr hloc) hconv
  refine ⟨z,hzs,fun y => ?_⟩
  have hy := hg (mem_univ y)
  change w z-inner ℝ q z ≤ w y-inner ℝ q y at hy
  rw [inner_sub_right]
  linarith

private theorem sourceBallComparison {Ω : Set (Eu n)} (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) {y a b : Eu n} (hy : y ∈ closure Ω) {θ s R : ℝ}
    (hθ : 0 < θ) (h1 : θ ≤ 1) (hfit : dist ((1-θ) • y+θ • a) b+θ*s ≤ R) :
    ofReal (θ^n)*volume (ball a s ∩ Ω) ≤ volume (closedBall b R ∩ Ω) := by
  let B := ball a s ∩ Ω
  have H : (fun z : Eu n => (1-θ) • y+z) '' (θ • B) ⊆ closedBall b R ∩ Ω := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨?_,?_⟩
    · apply (dist_triangle _ ((1-θ) • y+θ • a) _).trans
      rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,norm_eq_abs,abs_of_pos hθ]
      have hx' : ‖x-a‖ ≤ s := by simpa [mem_ball,dist_eq_norm] using hx.1.le
      linarith [mul_le_mul_of_nonneg_left hx' hθ.le]
    · have H := hc.combo_closure_interior_mem_interior hy (ho.interior_eq.symm ▸ hx.2)
        (sub_nonneg.mpr h1) hθ (show 1-θ+θ=1 by ring)
      simpa [ho.interior_eq] using H
  have hh := measure_mono (μ := volume) H
  rw [image_add_left,measure_preimage_add,Measure.addHaar_smul_of_nonneg _ hθ.le] at hh
  simpa only [B,finrank_euclideanSpace_fin] using hh

/-- A normalized unit-height section carries a definite amount of Alexandrov
mass. This follows by minimizing a small tilt inside that section. -/
private lemma normalizedBallMass {w : Space n → ℝ} (cv : ConvexOn ℝ univ w) (w0 : w 0=0)
    {S : Set (Space n)} {D R : ℝ} (pd : 0<D) (pr : 0<R)
    (outer : {x | w x<1} ⊆ closedBall 0 R)
    (mass : ∀ E : Set (Space n), MeasurableSet E → volume (subgradientImage w E)=ofReal (D^2)*volume (E∩S)) :
    (volume (ball (0:Space n) (1/(16*R)))).toReal ≤ D^2*(volume (ball 0 (R+1)∩S)).toReal := by
  obtain ⟨p,supp⟩ := globalSupportAt cv 0
  have incl := deepContactBalls cv pr outer (x:=0) (p:=p) (by linarith only [w0]) supp
    (t:=0) le_rfl (by norm_num)
  rw [zero_smul] at incl
  have sub : {x | w x<1} ⊆ ball 0 (R+1) := outer.trans (closedBall_subset_ball (by linarith))
  have H := (measure_mono (μ:=volume) incl).trans_eq (mass _ (isOpen_lt cv.locallyLipschitz.continuous continuous_const).measurableSet)
  have bounded : volume (ball (0:Space n) (R+1)∩S)≠⊤ := ne_top_of_le_ne_top measure_ball_ne_top (measure_mono inter_subset_left)
  have H' := ENNReal.toReal_mono (ENNReal.mul_ne_top ofReal_ne_top bounded)
    (H.trans (mul_le_mul_right (measure_mono (inter_subset_inter_left S sub)) _))
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg D)] using H'

/-- The mass in a fixed outer ball yields a quantitative lower bound in any
smaller ball near a point of the closed normalized source. The estimate uses
the actual Jacobian when pulled back to the fixed source. -/
private lemma normalizedWindow {Ω : Set (Space n)} (op : IsOpen Ω) (cc : Convex ℝ Ω)
    (A : Space n ≃L[ℝ] Space n) {z y : Space n} {R ρ θ D M h B : ℝ}
    (ph : 0<h) (pd : 0<D) (pm : 0<M) (pb : 0<B)
    (J : |A.symm.toLinearEquiv.toLinearMap.det|=D*h^((n:ℝ)/2))
    (small : D≤M) (pt : 0<θ) (st : θ≤1) (hy : y∈closure (A '' Ω))
    (fit : dist ((1-θ) • y) z+θ*R ≤ ρ)
    (big : B ≤ D^2*(volume (ball 0 R ∩ A '' Ω)).toReal) :
    (θ^n*B/M)*h^((n:ℝ)/2) ≤ (volume (A ⁻¹' closedBall z ρ ∩ Ω)).toReal := by
  let S := A '' Ω
  let F := closedBall z ρ ∩ S
  let E := ball 0 R ∩ S
  have H := sourceBallComparison (A.toHomeomorph.isOpenMap Ω op)
    (cc.linear_image A.toLinearEquiv.toLinearMap) hy pt st (a:=0) (by simpa using fit)
  have fin : volume F≠⊤ := ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono inter_subset_left)
  have realH := ENNReal.toReal_mono fin H
  change (ofReal (θ^n)*volume E).toReal ≤ (volume F).toReal at realH
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg pt.le _)] at realH
  have eqset : A ⁻¹' closedBall z ρ ∩ Ω = A.symm '' F := by
    ext x
    constructor
    · rintro ⟨h1,h2⟩; exact ⟨A x,⟨h1,⟨_,h2,rfl⟩⟩,A.symm_apply_apply x⟩
    · rintro ⟨y,⟨h1,⟨x,hΩ,rfl⟩⟩,rfl⟩; simpa using And.intro h1 hΩ
  rw [eqset,show volume (A.symm '' F)=ofReal |A.symm.toLinearEquiv.toLinearMap.det| *volume F from
    volume.addHaar_image_linearMap A.symm.toLinearEquiv.toLinearMap F,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),J]
  have cmp : θ^n*B ≤ D^2*(volume F).toReal := calc
    _ ≤ θ^n*(D^2*(volume E).toReal) := mul_le_mul_of_nonneg_left big (pow_nonneg pt.le _)
    _ = D^2*(θ^n*(volume E).toReal) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left realH (sq_nonneg D)
  rw [pow_two] at cmp
  have finB := cmp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small pd.le) (ENNReal.toReal_nonneg (a:=volume F)) : D*D*(volume F).toReal ≤ D*M*(volume F).toReal)
  have cmp' : θ^n*B/M ≤ D*(volume F).toReal := (div_le_iff₀ pm).mpr (by nlinarith only [finB])
  nlinarith only [mul_le_mul_of_nonneg_right cmp' (Real.rpow_nonneg ph.le ((n:ℝ)/2))]

private lemma endpointsOfGap {f g : Space n → ℝ} {P : Space n → Space n} {Ω : Set (Space n)}
    (ne : Ω.Nonempty) (bd : Bornology.IsBounded Ω) (origin : (0:Space n)∈closure Ω)
    (cf : Continuous f) (f0 : f 0=0) (pos : ∀ x, 0≤f x) (canon : g=compactDual (closure Ω) f)
    (ct : ∀ᵐ x ∂volume.restrict Ω, f x+g (P x)=inner ℝ (P x) x)
    {s : ℝ} (hs : s=0 ∨ s=1) (b : ℝ) : (∫⁻ x in Ω, scaledGap f g P s b x)=0 := by
  have g0 : g 0=0 := by
    rw [canon]
    apply le_antisymm
    · apply (compactDual_le_iff bd.isCompact_closure ne.closure cf.continuousOn).mpr; intro x _
      simp [pos x]
    · simpa [f0] using (compactDual_le_iff bd.isCompact_closure ne.closure cf.continuousOn (p := (0:Space n))).mp le_rfl 0 origin
  rw [←lintegral_zero (μ:=volume.restrict Ω)]
  apply lintegral_congr_ae
  filter_upwards [ct] with x hx
  rcases hs with rfl | rfl
  · simp [scaledGap,f0,g0]
  · simp [scaledGap,hx]

private lemma finiteWitness {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (I : Finset ι) (F : ι → X → ENNReal) (meas : ∀ i∈I, AEMeasurable (F i) μ)
    {E : Set X} (mE : MeasurableSet E) {a : ENNReal}
    (small : (∑ i ∈ I, ∫⁻ x, F i x ∂μ) < a*μ E) :
    ∃ x ∈ E, ∀ i∈I, F i x < a := by
  classical
  by_contra! bad
  have point (x : X) : E.indicator (fun _ => a) x ≤ ∑ i ∈ I,F i x := by
    by_cases hx : x∈E
    · obtain ⟨i,hi,out⟩ := bad x hx
      rw [indicator_of_mem hx]; exact out.trans (Finset.single_le_sum (fun j _ => zero_le (a:=F j x)) hi)
    · rw [indicator_of_notMem hx]; exact zero_le
  have H := lintegral_mono (μ:=μ) point
  rw [lintegral_indicator_const mE,lintegral_finsetSum' I meas] at H
  exact small.not_ge H

/-- A positive fraction of the natural scale's mass suffices to sample
one source point with simultaneously small defects at finitely many scales. -/
private lemma sampleGapOnSets {f g : Space n → ℝ} {P : Space n → Space n} {Ω : Set (Space n)}
    (ne : Ω.Nonempty) (bd : Bornology.IsBounded Ω) (origin : (0:Space n)∈closure Ω)
    (cf : Continuous f) (f0 : f 0=0) (nn : ∀ x, 0≤f x) (canon : g=compactDual (closure Ω) f)
    (ct : ∀ᵐ x ∂volume.restrict Ω, f x+g (P x)=inner ℝ (P x) x) (mp : AEMeasurable P (volume.restrict Ω))
    (finite : ∀ s b : ℝ, 0<s → s<1 → (∫⁻ x in Ω, scaledGap f g P s b x)≠⊤)
    (vanish : ∀ s : ℝ, 0<s → s<1 → Tendsto (fun b => gapMoment f g P Ω s b/b^(1+(n:ℝ)/2)) (𝓝[>] 0) (nhds 0))
    (I : Finset ℝ) (si : ∀ s∈I,s∈Icc (0:ℝ) 1)
    {h : ℕ → ℝ} (pos : ∀ j, 0<h j) (lim : Tendsto h atTop (nhds 0))
    {E : ℕ → Set (Space n)} (mE : ∀ j, MeasurableSet (E j))
    {B c ε : ℝ} (pb : 0<B) (pc : 0<c) (pe : 0<ε)
    (mass : ∀ᶠ j in atTop, c*(h j)^((n:ℝ)/2) ≤ ((volume.restrict Ω) (E j)).toReal)
    (cap : ∀ᶠ j in atTop, ∀ x∈E j, inner ℝ (P x) x ≤ B*h j) :
    ∀ᶠ j in atTop, ∃ x ∈ E j, ∀ s ∈ I, f (s • x)+g (s • P x)-s^2*inner ℝ (P x) x ≤ ε*h j := by
  let μ := volume.restrict Ω
  let k := 1+(n:ℝ)/2
  let F (j : ℕ) (s : ℝ) := scaledGap f g P s (B*h j)
  have cg : Continuous g := canon ▸ (compactDual_convex bd.isCompact_closure ne.closure cf.continuousOn).locallyLipschitz.continuous
  have mh (j : ℕ) (s : ℝ) : AEMeasurable (F j s) μ := aemeasurableScaledGap cf cg mp _ _
  have ends (s : ℝ) (hs : s=0 ∨ s=1) (b : ℝ) := endpointsOfGap ne bd origin cf f0 nn canon ct hs b
  have fin (s) (hs : s∈I) (j : ℕ) : (∫⁻ x, F j s x ∂μ)≠⊤ := by
    obtain ⟨lo,up⟩ := si s hs
    rcases lo.eq_or_lt with eq | p
    · rw [show (∫⁻ x, F j s x ∂μ)=0 from ends s (Or.inl eq.symm) _]; simp
    rcases up.eq_or_lt with eq | little
    · rw [show (∫⁻ x, F j s x ∂μ)=0 from ends s (Or.inr eq) _]; simp
    exact finite _ _ p little
  have near : Tendsto (fun j => B*h j) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [mul_zero] using lim.const_mul B,Eventually.of_forall (fun j => mul_pos pb (pos j))⟩
  let A (j : ℕ) (s : ℝ) := (∫⁻ x, F j s x ∂μ).toReal
  have scaled (s : ℝ) (hs : s∈I) : Tendsto (fun j => A j s/(h j)^k) atTop (nhds 0) := by
    have zeroCase (edge : s=0 ∨ s=1) : ∀ j, A j s=0 := fun j => by dsimp [A,F,μ]; rw [ends s edge,ENNReal.toReal_zero]
    obtain ⟨lo,hi⟩ := si s hs
    rcases lo.eq_or_lt with eq | p
    · simp only [zeroCase (Or.inl eq.symm),zero_div]; exact tendsto_const_nhds
    rcases hi.eq_or_lt with eq | small
    · simp only [zeroCase (Or.inr eq),zero_div]; exact tendsto_const_nhds
    have H := ((vanish s p small).comp near).const_mul (2*B^k)
    rw [mul_zero] at H
    apply H.congr (fun j => ?_)
    change (2*B^k)*((A j s/2)/(B*h j)^k)=_
    rw [Real.mul_rpow pb.le (pos j).le]
    field_simp [(Real.rpow_pos_of_pos pb k).ne',(Real.rpow_pos_of_pos (pos j) k).ne']
  have sum : Tendsto (fun j => ∑ s ∈ I,A j s/(h j)^k) atTop (nhds 0) := by
    simpa using tendsto_finsetSum I scaled
  have thresh : 0 < 2*ε*c := by positivity
  filter_upwards [sum.eventually (gt_mem_nhds thresh),mass,cap] with j small mj cut
  have pj := pos j
  have pow := Real.rpow_pos_of_pos pj k
  change (∑ s ∈ I,A j s/(h j)^k) < 2*ε*c at small
  rw [←Finset.sum_div,div_lt_iff₀ pow] at small
  have compare : 2*ε*c*(h j)^k ≤ (2*ε*h j)*(μ (E j)).toReal := by
    have H := mul_le_mul_of_nonneg_left mj (show 0≤2*ε*h j by positivity)
    dsimp only [k]; rw [Real.rpow_add (pos j),Real.rpow_one]
    change _ ≤ (2*ε*h j)*((volume.restrict Ω) (E j)).toReal
    nlinarith only [H]
  have mfin : μ (E j)≠⊤ := ne_top_of_le_ne_top bd.measure_lt_top.ne (by
    change (volume.restrict Ω) (E j) ≤ volume Ω; rw [Measure.restrict_apply (mE j)]; exact measure_mono inter_subset_right)
  have Ffin : (∑ s ∈ I, ∫⁻ x, F j s x ∂μ)≠⊤ := ENNReal.sum_ne_top.mpr (fun s hs => fin _ hs j)
  have cmp : (∑ s ∈ I, ∫⁻ x, F j s x ∂μ) < ofReal (2*ε*h j)*μ (E j) := by
    apply (ENNReal.toReal_lt_toReal Ffin (ENNReal.mul_ne_top ofReal_ne_top mfin)).mp
    rw [ENNReal.toReal_sum (fun s hs => fin _ hs j),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    exact small.trans_le compare
  obtain ⟨x,hx,good⟩ := finiteWitness I (F j) (fun s _ => mh j s) (mE j) cmp
  refine ⟨x,hx,fun s hs => ?_⟩
  have H := good s hs
  change scaledGap f g P s (B*h j) x < _ at H
  rw [scaledGap,if_pos (cut x hx)] at H
  have cmp' := ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤2*ε*h j) |>.mp H.le
  linarith only [cmp']

private noncomputable def rayNodes (t : ℝ) (N : ℕ) : Finset ℝ :=
  (Finset.range (N+1)).image (fun i : ℕ => t*i/N) ∪ (Finset.range (N+1)).image (fun i : ℕ => (i:ℝ)/N)
private lemma rayNodeRange {t : ℝ} (ht : t∈Icc (0:ℝ) 1) {N : ℕ} (pN : 0<N) :
    ∀ s∈rayNodes t N, s∈Icc (0:ℝ) 1 := by
  have pos : (0:ℝ)<N := by exact_mod_cast pN
  have bound (a : ℝ) (ha : a∈Icc (0:ℝ) 1) (i : ℕ) (hi : i<N+1) : a*i/N∈Icc (0:ℝ) 1 := by
    have cmp : (i:ℝ)≤N := by exact_mod_cast Nat.le_of_lt_succ hi
    exact ⟨div_nonneg (mul_nonneg ha.1 (Nat.cast_nonneg _)) pos.le,(div_le_one pos).mpr
      ((mul_le_of_le_one_left (Nat.cast_nonneg _) ha.2).trans cmp)⟩
  intro s hs; rw [rayNodes,Finset.mem_union] at hs
  rcases hs with h | h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h; exact bound t ht i (Finset.mem_range.mp hi)
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    simpa using bound 1 ⟨zero_le_one,le_rfl⟩ i (Finset.mem_range.mp hi)

private lemma sampledQuadraticError {f g : Space n → ℝ} {P : Space n → Space n} {Ω : Set (Space n)}
    (ne : Ω.Nonempty) (bd : Bornology.IsBounded Ω) (cc : Convex ℝ Ω) (origin : (0:Space n)∈closure Ω)
    (cf : Continuous f) (f0 : f 0=0) (canon : g=compactDual (closure Ω) f)
    {x : Space n} (hx : x∈closure Ω) {h B ε t : ℝ} (ph : 0<h) (pe : 0≤ε) (ht : t∈Icc (0:ℝ) 1)
    (nn : 0 ≤ inner ℝ (P x) x) (cap : inner ℝ (P x) x ≤ B*h) {N : ℕ} (pN : 0<N)
    (good : ∀ s∈rayNodes t N, f (s • x)+g (s • P x)-s^2*inner ℝ (P x) x ≤ ε*h) :
    |f (t • x)/h-t^2*(f x/h)| ≤ B/N+2*N*ε := by
  let H (s : ℝ) := f (s • x)/h
  let a := inner ℝ (P x) x/h
  have posN : (0:ℝ)<N := by exact_mod_cast pN
  have pa : 0≤a := div_nonneg nn ph.le
  have ub : a≤B := (div_le_iff₀ ph).mpr cap
  have tt := sq_nonneg t
  have t1 : t^2≤1 := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.2]
  let err (s : ℝ) := s^2*a/(2*N)+N*ε
  have near (r : ℝ) (nodes : ∀ i≤N, r*i/N∈rayNodes t N) :
      |H r-r^2*a/2|≤err r := by
    have quad := approximateRayQuadratic H a r ε pN (fun i hi j hj => by
      have HH := approximateContactOnRay ne bd cc origin cf canon hx (rayNodeRange ht pN _ (nodes j hj)) (good _ (nodes i hi))
      change f _+(r*j/N-r*i/N)*(r*i/N)*inner ℝ (P x) x ≤ f _+ε*h at HH
      dsimp only [H,a]
      rw [←mul_div_assoc,←add_div,div_le_iff₀ ph,add_mul,div_mul_cancel₀ _ ph.ne']
      exact HH)
    have h0 : H 0=0 := by simp [H,f0]
    simpa only [h0,sub_zero,abs_of_nonneg pa] using quad
  have hit (i : ℕ) (hi : i≤N) : i∈Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have et := near t (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hit _ hi)))
  have e1 := near 1 (fun i hi => by
    simp only [one_mul]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hit _ hi)))
  have ee := mul_le_mul_of_nonneg_left (abs_le.mp e1).1 tt
  have ff := mul_le_mul_of_nonneg_left (abs_le.mp e1).2 tt
  have cost : err t+t^2*err 1 ≤ B/N+2*N*ε := by
    dsimp [err]; rw [one_pow,one_mul]
    have p : 0≤(N:ℝ)*ε := mul_nonneg posN.le pe
    have a' : t^2*a ≤ B := (mul_le_of_le_one_left pa t1).trans ub
    have e' := mul_le_of_le_one_left p t1
    have frac := div_le_div_of_nonneg_right a' (show 0≤(2:ℝ)*N by positivity)
    calc
      _ = 2*(t^2*a/(2*N))+((N:ℝ)*ε+t^2*((N:ℝ)*ε)) := by ring
      _ ≤ 2*(B/(2*N))+((N:ℝ)*ε+(N:ℝ)*ε) := by linarith only [frac,e']
      _ = _ := by ring
  have eNorm := abs_le.mp et
  simp only [one_pow,one_mul] at ee ff
  have h1 : H 1=f x/h := by simp [H]
  change |H t-t^2*(f x/h)| ≤ _
  rw [←h1]
  exact (abs_le.mpr ⟨by linarith only [eNorm.1,ff],by linarith only [eNorm.2,ee]⟩).trans cost

/-- On an axial window with nonvanishing rescaled source mass, the scaled
potential becomes quadratic along each contracted ray. -/
private theorem axialScalingError {f g : Space n → ℝ} {P : Space n → Space n} {Ω : Set (Space n)}
    (ne : Ω.Nonempty) (op : IsOpen Ω) (bd : Bornology.IsBounded Ω) (cc : Convex ℝ Ω)
    (origin : (0:Space n)∈closure Ω) (cf : Continuous f) (f0 : f 0=0)
    (nn : ∀ x, 0≤f x) (sel : ∀ x y, f x+inner ℝ (P x) (y-x)≤f y)
    (canon : g=compactDual (closure Ω) f) (ct : ∀ᵐ x ∂volume.restrict Ω, f x+g (P x)=inner ℝ (P x) x)
    (mp : AEMeasurable P (volume.restrict Ω))
    (finite : ∀ s b : ℝ, 0<s → s<1 → (∫⁻ x in Ω, scaledGap f g P s b x)≠⊤)
    (vanish : ∀ s : ℝ, 0<s → s<1 → Tendsto (fun b => gapMoment f g P Ω s b/b^(1+(n:ℝ)/2)) (𝓝[>] 0) (nhds 0))
    {h : ℕ → ℝ} (pos : ∀ j, 0<h j) (lim : Tendsto h atTop (nhds 0))
    (A : ℕ → Space n ≃L[ℝ] Space n) (z : Space n) {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    {d : ℝ} (pd : 0<d) (K : NNReal) (F : ℕ → Space n → ℝ)
    (repr : ∀ j y, F j y=f ((A j).symm y)/h j)
    (lz : ∀ j, LipschitzOnWith K (F j) (ball z d)) (ltz : ∀ j, LipschitzOnWith K (F j) (ball (t • z) d))
    {B : ℝ} (pb : 0<B) (bound : ∀ j y, y∈ball z d → F j ((2:ℝ) • y) ≤ B)
    (window : ∀ ρ : ℝ, 0<ρ → ∃ c : ℝ, 0<c ∧ ∀ᶠ j in atTop,
      c*(h j)^((n:ℝ)/2) ≤ (volume ((A j) ⁻¹' closedBall z ρ ∩ Ω)).toReal) :
    Tendsto (fun j => F j (t • z)-t^2*F j z) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr; intro η pη
  let ρ := min (d/2) (η/(8*((K:ℝ)+1)))
  have pρ : 0<ρ := lt_min (half_pos pd) (by positivity)
  have short : ρ<d := (min_le_left _ _).trans_lt (by linarith only [pd])
  have osc : (K:ℝ)*ρ ≤ η/8 := by
    have hh := (le_div_iff₀ (by positivity : 0<8*((K:ℝ)+1))).mp (min_le_right (d/2) (η/(8*((K:ℝ)+1))))
    nlinarith only [hh,pρ.le]
  obtain ⟨N,large⟩ := exists_nat_gt (4*B/η+1)
  have npos : (0:ℝ)<N := (by positivity : 0<4*B/η+1).trans large
  have pN : 0<N := by exact_mod_cast npos
  have cost : B/(N:ℝ)<η/4 := by
    have cmp : 4*B/η < (N:ℝ) := by linarith only [large]
    have h := (div_lt_iff₀ pη).mp cmp
    apply (div_lt_iff₀ npos).mpr; nlinarith only [h]
  let ε := η/(16*N)
  have pe : 0<ε := div_pos pη (by positivity)
  have ec : 2*N*ε=η/8 := by dsimp [ε]; field_simp <;> ring
  let E (j : ℕ) := (A j) ⁻¹' closedBall z ρ ∩ Ω
  have mE j : MeasurableSet (E j) := (isClosed_closedBall.measurableSet.preimage (A j).continuous.measurable).inter op.measurableSet
  obtain ⟨c,pc,mass⟩ := window ρ pρ
  have mr : ∀ᶠ j in atTop, c*(h j)^((n:ℝ)/2) ≤ ((volume.restrict Ω) (E j)).toReal := by
    filter_upwards [mass] with j hj
    rwa [Measure.restrict_apply (mE j),inter_eq_left.mpr (show E j⊆Ω from inter_subset_right)]
  have cap (j : ℕ) (x : Space n) (hx : x∈E j) : inner ℝ (P x) x ≤ B*h j := by
    have inB : A j x ∈ ball z d := (closedBall_subset_ball short) hx.1
    have H := bound j _ inB
    rw [repr,map_smul,ContinuousLinearEquiv.symm_apply_apply,div_le_iff₀ (pos j)] at H
    have slope := sel x ((2:ℝ) • x)
    rw [show (2:ℝ) • x-x=x by module] at slope
    linarith only [H,slope,nn x]
  have samples := sampleGapOnSets ne bd origin cf f0 nn canon ct mp finite vanish (rayNodes t N)
    (rayNodeRange ht pN) pos lim mE pb pc pe mr (Eventually.of_forall cap)
  filter_upwards [samples] with j hj
  obtain ⟨x,hx,good⟩ := hj
  have nonneg : 0 ≤ inner ℝ (P x) x := by
    have H := sel x 0; rw [zero_sub,inner_neg_right,f0] at H; linarith only [H,nn x]
  have approx := sampledQuadraticError ne bd cc origin cf f0 canon (subset_closure hx.2) (pos j) pe.le ht nonneg (cap j x hx) pN good
  let y := A j x
  have ds : dist y z ≤ ρ := hx.1
  have dt : dist (t • y) (t • z) ≤ ρ := by
    rw [dist_eq_norm,←smul_sub,norm_smul,norm_eq_abs,abs_of_nonneg ht.1,←dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans ds
  have l1 := (lz j).dist_le_mul y (show y∈ball z d from ds.trans_lt short) z (mem_ball_self pd)
  have l2 := (ltz j).dist_le_mul (t • y) (show t • y∈ball (t • z) d from dt.trans_lt short) (t • z) (mem_ball_self pd)
  have h1 := l1.trans ((mul_le_mul_of_nonneg_left ds K.coe_nonneg).trans osc)
  have h2 := l2.trans ((mul_le_mul_of_nonneg_left dt K.coe_nonneg).trans osc)
  rw [Real.dist_eq] at h1 h2
  have ap : |F j (t • y)-t^2*F j y| ≤ B/N+2*N*ε := by simpa [repr,y] using approx
  have t2 : t^2≤1 := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.2]
  have shiftError : |t^2*(F j y-F j z)| ≤ η/8 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) t2).trans h1
  rw [Real.dist_eq,sub_zero,abs_lt]
  rw [ec] at ap
  obtain ⟨lo,up⟩ := abs_le.mp ap
  obtain ⟨l2',u2'⟩ := abs_le.mp h2
  obtain ⟨l3,u3⟩ := abs_le.mp shiftError
  constructor <;> nlinarith only [lo,up,l2',u2',l3,u3,cost,pη]

private noncomputable def lifted (e x : Eu n) : Eu n := x + ‖x‖^2 • e

private lemma liftedInBall {e x : Eu n} (he : ‖e‖ = 1)
    (hx : inner ℝ e x = 0) (hn : x ≠ 0) (hr : ‖x‖ < 1) : lifted e x ∈ ball e 1 := by
  have hi : inner ℝ x e = 0 := by rwa [real_inner_comm]
  have hs : lifted e x - e = x + (‖x‖^2-1) • e := by rw [lifted,sub_smul,one_smul]; abel
  have ht : ‖x‖^2 < 1 := by nlinarith [sq_nonneg ‖x‖,norm_nonneg x]
  have d : ‖lifted e x - e‖^2 = ‖x‖^2 + (‖x‖^2-1)^2 := by
    rw [hs,norm_add_sq_real,real_inner_smul_right,hi,norm_smul,he,norm_eq_abs]
    simp [sq_abs]
  rw [mem_ball,dist_eq_norm]
  nlinarith [mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (sub_pos.mpr ht),
    norm_nonneg (lifted e x - e)]

private def tangentialSections (e : Eu n) (u : Potential n) (α : ℝ) :=
  ∃ c H : ℝ, 0 < c ∧ 0 < H ∧ ∀ h : ℝ, 0 < h → h < H →
    ∃ a : Eu n, ∀ x : Eu n, inner ℝ e x = 0 → ‖x‖ < c * h^(1/(1+α)) →
      u x ≤ u 0 + inner ℝ a x + h

private lemma regularityFromSections {e : Eu n} {u : Potential n} {α : ℝ}
    (hu : Continuous u) (hc : ConvexFn u) (ha : 0 < α)
    (hs : tangentialSections e u α) :
    ∃ p : Eu n, ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
      ∀ x : Eu n, inner ℝ e x = 0 → ‖x‖ < r →
        |u x - u 0 - inner ℝ p x| ≤ C * ‖x‖^(1+α) := by
  obtain ⟨p,hp⟩ := supportingSlope hu hc
  obtain ⟨c,H,hc0,hH,hs⟩ := hs
  let k := 1+α
  have hk : 0 < k := by dsimp [k]; linarith
  have hcoef : 0 < 2/c := div_pos (by norm_num) hc0
  refine ⟨p,2*(2/c)^k,(c/2)*H^(1/k),by positivity,by positivity,?_⟩
  intro x hx hr
  by_cases hzero : x = 0
  · subst x; simp [Real.zero_rpow (show 1+α ≠ 0 by linarith)]
  have hnorm := norm_pos_iff.mpr hzero
  let t := (2/c)*‖x‖
  have ht : 0 < t := mul_pos hcoef hnorm
  have hsm : t < H^(1/k) := by
    dsimp only [t]
    calc
      (2/c) * ‖x‖ < (2/c)*((c/2)*H^(1/k)) := mul_lt_mul_of_pos_left hr hcoef
      _ = H^(1/k) := by field_simp
  have h1 : (H^(1/k))^k = H := by
    rw [← Real.rpow_mul hH.le,one_div_mul_cancel hk.ne',Real.rpow_one]
  have h2 : (t^k)^(1/k) = t := by
    rw [← Real.rpow_mul ht.le,mul_one_div_cancel hk.ne',Real.rpow_one]
  have hh : t^k < H := h1 ▸ Real.rpow_lt_rpow ht.le hsm hk
  obtain ⟨a,hsec⟩ := hs (t^k) (Real.rpow_pos_of_pos ht _) hh
  have hw : ‖x‖ < c*((t^k)^(1/k)) := by
    rw [h2]
    have hct : c*t = 2*‖x‖ := by dsimp [t]; field_simp
    linarith
  have hplus := hsec x hx hw
  have hminus := hsec (-x) (by simp [hx]) (by simpa using hw)
  have hlower := hp (-x)
  rw [inner_neg_right] at hminus hlower
  have hslope := hp x
  rw [abs_of_nonneg (by linarith)]
  change u x - u 0 - inner ℝ p x ≤ 2*(2/c)^k * ‖x‖^k
  have hpow : t^k = (2/c)^k * ‖x‖^k := Real.mul_rpow hcoef.le hnorm.le
  linarith [show u x - u 0 - inner ℝ p x ≤ 2*t^k by linarith]

private lemma rescalingRatio {c h B : ℕ → ℝ} {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (cc : Tendsto c atTop (nhds 0))
    (hh : Tendsto h atTop (nhds 0))
    (hc : ∀ k, 0 < c k) (hhpos : ∀ k, 0 < h k)
    (hb : ∀ k, 0 ≤ B k ∧ B k ≤ (h k)⁻¹) :
    Tendsto (fun k => B k * (c k * (h k)^(1/(1+α)))^2) atTop (nhds 0) := by
  let q := 1/(1+α)
  have hq : 0 < 2*q-1 := by dsimp [q]; rw [mul_one_div]; apply sub_pos.mpr; rw [one_lt_div (by linarith)]; linarith
  have hp : Tendsto (fun k => (h k)^(2*q-1)) atTop (nhds 0) := by
    simpa [comp_def,Real.zero_rpow hq.ne'] using (Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp hh
  have hbound : Tendsto (fun k => (c k)^2 * (h k)^(2*q-1)) atTop (nhds 0) := by
    simpa using (cc.pow 2).mul hp
  apply squeeze_zero (fun k => mul_nonneg (hb k).1 (sq_nonneg _)) _ hbound
  intro k
  calc
    B k * (c k * (h k)^q)^2 ≤ (h k)⁻¹ * (c k * (h k)^q)^2 :=
      mul_le_mul_of_nonneg_right (hb k).2 (sq_nonneg _)
    _ = (c k)^2 * (h k)^(2*q-1) := by
      rw [Real.rpow_sub (hhpos k),Real.rpow_one,mul_comm 2 q,Real.rpow_mul (hhpos k).le,
        Real.rpow_two]
      ring

private def heightSection (u : Potential n) (a : Eu n) (h : ℝ) : Set (Eu n) :=
  {x | u x < u 0 + inner ℝ a x + h}

private lemma sectionOpen (hu : Continuous u) (a : Eu n) (h : ℝ) :
    IsOpen (heightSection u a h) := isOpen_lt hu (by fun_prop)

private lemma sectionInnerSlopes (hc : ConvexFn u)
    {a : Eu n} {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hball : ball 0 r ⊆ heightSection u a h) :
    slopes u (ball 0 (r/2)) ⊆ closedBall a (4*h/r) := by
  rintro p ⟨x,hx,hp⟩
  rw [mem_ball,dist_zero_right] at hx
  rw [mem_closedBall,dist_eq_norm,le_div_iff₀ hr]
  let q := p-a
  by_cases hq : q = 0
  · change ‖q‖*r ≤ _; simp [hq,hh.le]
  have hn := norm_pos_iff.mpr hq
  let v := ((r/2)/‖q‖) • q
  have hv : ‖v‖ = r/2 := by
    dsimp only [v]
    rw [norm_smul,norm_eq_abs,abs_of_pos (div_pos (half_pos hr) hn),div_mul_cancel₀ _ hn.ne']
  have hy := hball (show x+v ∈ ball (0 : Eu n) r by
    rw [mem_ball,dist_zero_right]; have := norm_add_le x v; linarith)
  have hx' := hball (show -x ∈ ball (0 : Eu n) r by
    rw [mem_ball,dist_zero_right,norm_neg]; linarith)
  change u (x+v) < u 0 + inner ℝ a (x+v) + h at hy
  change u (-x) < u 0 + inner ℝ a (-x) + h at hx'
  have hmid := hc.2 (mem_univ x) (mem_univ (-x)) (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_neg,add_neg_cancel,smul_eq_mul] at hmid
  have hs := hp (x+v)
  rw [add_sub_cancel_left] at hs
  rw [inner_add_right] at hy
  rw [inner_neg_right] at hx'
  have hd : inner ℝ q v = (r/2)*‖q‖ := by
    dsimp only [v]
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  change inner ℝ (p-a) v = (r/2)*‖q‖ at hd
  rw [inner_sub_left] at hd
  change ‖q‖*r ≤ 4*h
  linarith

private lemma rescaledSlopes (u : Potential n) (A : Eu n ≃L[ℝ] Eu n)
    {c : ℝ} (hc : 0 < c) (S : Set (Eu n)) :
    slopes (fun x => c * u (A x)) S =
      (c • LinearMap.adjoint A.toLinearEquiv.toLinearMap) '' slopes u (A '' S) := by
  let T := A.toLinearEquiv.toLinearMap
  let U := A.symm.toLinearEquiv.toLinearMap
  have left (q x : Eu n) : inner ℝ (LinearMap.adjoint T q) x = inner ℝ q (A x) :=
    LinearMap.adjoint_inner_left T x q
  have right (q x : Eu n) : inner ℝ (LinearMap.adjoint U q) x = inner ℝ q (A.symm x) :=
    LinearMap.adjoint_inner_left U x q
  ext p
  constructor
  · rintro ⟨x,hx,hp⟩
    let q := c⁻¹ • LinearMap.adjoint U p
    refine ⟨q,⟨A x,⟨x,hx,rfl⟩,fun y => ?_⟩,?_⟩
    · have H := hp (A.symm y)
      simp only [A.apply_symm_apply] at H
      change u (A x) + inner ℝ (c⁻¹ • LinearMap.adjoint U p) (y-A x) ≤ u y
      rw [real_inner_smul_left,right,map_sub,A.symm_apply_apply]
      apply (mul_le_mul_iff_of_pos_left hc).mp
      simpa [mul_add,← mul_assoc,hc.ne'] using H
    · apply ext_inner_right ℝ
      intro y
      change inner ℝ (c • LinearMap.adjoint T q) y = inner ℝ p y
      simp only [real_inner_smul_left,left,q,right,A.symm_apply_apply]
      field_simp
  · rintro ⟨q,⟨_,⟨x,hx,rfl⟩,hq⟩,rfl⟩
    refine ⟨x,hx,fun y => ?_⟩
    change c*u (A x) + inner ℝ (c • LinearMap.adjoint T q) (y-x) ≤ c*u (A y)
    rw [real_inner_smul_left,left,map_sub,← mul_add]
    exact mul_le_mul_of_nonneg_left (hq (A y)) hc.le

private lemma affineAlexandrovMeasure {Ω : Set (Eu n)}
    (he : globalAlexandrov u Ω) (A : Eu n ≃L[ℝ] Eu n) {c : ℝ} (hc : 0 < c)
    {S : Set (Eu n)} (hS : MeasurableSet S) :
    volume (slopes (fun x => c * u (A x)) S) =
      ofReal (c^n * |LinearMap.det A.toLinearEquiv.toLinearMap|^2) *
        volume (S ∩ A ⁻¹' Ω) := by
  have him : MeasurableSet (A '' S) := A.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
  rw [rescaledSlopes u A hc,Measure.addHaar_image_linearMap,
    LinearMap.det_smul,adjointRealDet,he _ him]
  rw [← image_inter_preimage,
    Measure.addHaar_image_continuousLinearEquiv]
  simp only [finrank_euclideanSpace_fin,abs_mul,abs_pow,abs_of_pos hc]
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

private noncomputable def capMass (u : Potential n) (h : ℝ) (a : Eu n) :=
  ∫⁻ x : Eu n, ofReal (u 0 + h + inner ℝ a x - u x)

private lemma capMassLowerSemicontinuous (hu : Continuous u) (h : ℝ) :
    LowerSemicontinuous (capMass u h) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro a
  let f (p x : Eu n) := ofReal (u 0+h+inner ℝ p x-u x)
  have hm (p : Eu n) : Measurable (f p) := by unfold f; fun_prop
  have hl (x : Eu n) : Filter.liminf (fun p => f p x) (nhds a) = f a x := by
    apply Tendsto.liminf_eq
    exact (show Continuous (fun p => f p x) by apply continuous_ofReal.comp; fun_prop).continuousAt
  change (∫⁻ x, f a x) ≤ Filter.liminf (fun p => ∫⁻ x, f p x) (nhds a)
  simpa only [hl] using (lintegral_liminf_le (μ := volume) (u := nhds a) hm)

private lemma capMassFinite (hu : Continuous u) {p : Eu n}
    (hp : p ∈ interior (dualDomain u)) (h : ℝ) : capMass u h p ≠ ⊤ := by
  let f (x : Eu n) := max (u 0+h+inner ℝ p x-u x) 0
  have hF : Continuous f := by dsimp [f]; fun_prop
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (compactTiltSublevel hu hp (u 0+h))
    intro x hx
    by_contra hout
    apply hx
    dsimp [f]
    apply max_eq_right
    have hy : u 0+h < u x-inner ℝ p x := lt_of_not_ge hout
    linarith
  have hn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun x => le_max_right _ _
  have H := (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hn).mpr
    (hF.integrable_of_hasCompactSupport hc)
  simpa [capMass,f,ENNReal.ofReal_max] using H

private lemma capMassMinimizer {Ω : Set (Eu n)} {L : NNReal}
    (hl : LipschitzWith L u) (ho : IsOpen Ω) (hne : Ω.Nonempty) (he : globalAlexandrov u Ω)
    (h : ℝ) : ∃ a ∈ closedBall (0 : Eu n) ((L:ℝ)+1),
      capMass u h a ≠ ⊤ ∧ IsMinOn (capMass u h) (closedBall 0 ((L:ℝ)+1)) a := by
  obtain ⟨p,hp⟩ := targetInteriorNonempty ho hne he
  have hpL := dualBound hl (interior_subset hp)
  have hmem := (closedBall_subset_closedBall (show (L:ℝ) ≤ L+1 by linarith)) hpL
  obtain ⟨a,ha,hmin⟩ := ((capMassLowerSemicontinuous hl.continuous h).lowerSemicontinuousOn _).exists_isMinOn
    ⟨p,hmem⟩ (isCompact_closedBall _ _)
  exact ⟨a,ha,ne_top_of_le_ne_top (capMassFinite hl.continuous hp h) (hmin hmem),hmin⟩

private lemma sectionConvex (hc : ConvexFn u)
    (a : Eu n) (h : ℝ) : Convex ℝ (heightSection u a h) := by
  have H := (hc.sub ((toDual ℝ (Eu n) a).toLinearMap.concaveOn convex_univ)).convex_lt (u 0+h)
  have eqn : heightSection u a h = {x ∈ (univ : Set (Eu n)) | u x-inner ℝ a x < u 0+h} := by
    ext x
    simp only [heightSection,mem_setOf_eq,mem_univ,true_and]
    constructor <;> intro hh <;> linarith
  rw [eqn]
  exact H

private lemma convexFiniteMassBounded {S : Set (Eu n)} (ho : IsOpen S)
    (hc : Convex ℝ S) (h0 : (0 : Eu n) ∈ S) (hfin : volume S ≠ ⊤) : IsBounded S := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  let V := volume (ball (0 : Eu n) (r/2))
  have hV : V ≠ 0 := isOpen_ball.measure_ne_zero volume ⟨0,mem_ball_self (half_pos hr)⟩
  obtain ⟨K,_,hk,hl⟩ := ho.measurableSet.exists_isCompact_sdiff_lt hfin hV
  obtain ⟨C,hC⟩ := hk.isBounded.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2*C+r,fun x hx => ?_⟩
  by_contra! far
  let z := (1/2 : ℝ) • x
  have hz : ‖z‖ = ‖x‖/2 := by simp [z,norm_smul,norm_eq_abs,div_eq_inv_mul]
  have hsub : ball z (r/2) ⊆ S \ K := by
    intro y hy
    rw [mem_ball,dist_eq_norm] at hy
    constructor
    · let w := (2:ℝ) • (y-z)
      have hw : w ∈ S := hball (by
        rw [mem_ball,dist_zero_right]
        dsimp [w]; rw [norm_smul,norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith)
      have H := hc hx hw (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ))
        (by norm_num : (1/2:ℝ)+1/2=1)
      change z + (1/2:ℝ) • ((2:ℝ) • (y-z)) ∈ S at H
      simpa [smul_smul] using H
    · intro hyK
      have D := norm_sub_norm_le z y
      rw [norm_sub_rev z y] at D
      linarith [hC y hyK]
  have HM := measure_mono (μ := volume) hsub
  rw [Measure.addHaar_ball_center] at HM
  exact (not_lt_of_ge HM) hl

private lemma capFiniteSectionBounded (hu : Continuous u)
    (hc : ConvexFn u) {a : Eu n} {h : ℝ} (hh : 0 < h)
    (hf : capMass u h a ≠ ⊤) : IsBounded (heightSection u a h) := by
  let f (x : Eu n) := ofReal (u 0+h+inner ℝ a x-u x)
  let ε := ofReal (h/2)
  have hε : ε ≠ 0 := (ofReal_pos.mpr (half_pos hh)).ne'
  have hs : heightSection u a (h/2) ⊆ {x | ε ≤ f x} := by
    intro x hx
    change u x < u 0 + inner ℝ a x + h/2 at hx
    apply ofReal_le_ofReal
    linarith
  have hm : Measurable f := by unfold f; fun_prop
  have H := (measure_mono (μ := volume) hs).trans
    (meas_ge_le_lintegral_div hm.aemeasurable hε ofReal_ne_top)
  have hb := convexFiniteMassBounded (sectionOpen hu a (h/2)) (sectionConvex hc a (h/2))
    (show (0 : Eu n) ∈ heightSection u a (h/2) by simp [heightSection,hh])
    (ne_top_of_le_ne_top (ENNReal.div_ne_top hf hε) H)
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2*C,fun x hx => ?_⟩
  have hmid := hc.2 (mem_univ x) (mem_univ (0 : Eu n)) (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_zero,add_zero,smul_eq_mul] at hmid
  have hhalf : (1/2:ℝ) • x ∈ heightSection u a (h/2) := by
    change u x < u 0 + inner ℝ a x + h at hx
    change u ((1/2:ℝ) • x) < u 0 + inner ℝ a ((1/2:ℝ) • x) + h/2
    rw [real_inner_smul_right]; linarith
  have H := hC _ hhalf
  rw [norm_smul,norm_eq_abs,abs_of_pos (by norm_num : 0 < (1/2:ℝ))] at H
  linarith

private lemma sectionGrowth (hc : ConvexFn u)
    {a : Eu n} {h R : ℝ} (hR : 0 < R) (hout : heightSection u a h ⊆ ball 0 R)
    (x : Eu n) (hx : R ≤ ‖x‖) :
    (h/R)*‖x‖ ≤ u x-u 0-inner ℝ a x := by
  have hn := hR.trans_le hx
  let t := R/‖x‖
  have ht : 0 < t := div_pos hR hn
  have ht1 : t ≤ 1 := (div_le_one hn).mpr hx
  have htn : t*‖x‖=R := div_mul_cancel₀ _ hn.ne'
  have hnot : t • x ∉ heightSection u a h := by
    intro hmem
    have H := hout hmem
    rw [mem_ball,dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos ht,htn] at H
    exact (lt_irrefl R) H
  have hlow : u 0+inner ℝ a (t • x)+h ≤ u (t • x) := le_of_not_gt hnot
  have hh := hc.2 (mem_univ x) (mem_univ (0 : Eu n)) ht.le (sub_nonneg.mpr ht1)
    (show t+(1-t)=1 by ring)
  simp only [smul_zero,add_zero,smul_eq_mul] at hh
  rw [real_inner_smul_right] at hlow
  have H : h ≤ t*(u x-u 0-inner ℝ a x) := by linarith
  apply (mul_le_mul_iff_of_pos_left ht).mp
  calc
    t*((h/R)*‖x‖) = h := by rw [show t*((h/R)*‖x‖) = (t*‖x‖)*(h/R) by ring,htn]; field_simp
    _ ≤ _ := H

private lemma stableSections (hc : ConvexFn u)
    {a : Eu n} {h R : ℝ} (hh : 0 < h) (hR : 0 < R)
    (hout : heightSection u a h ⊆ ball 0 R) {p : Eu n} (hp : ‖p-a‖ ≤ h/(2*R)) :
    heightSection u p h ⊆ ball 0 (2*R) := by
  intro x hx
  rw [mem_ball,dist_zero_right]
  by_contra! hn
  have hg := sectionGrowth hc hR hout x (by linarith)
  have hi := (real_inner_le_norm (p-a) x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg x))
  rw [inner_sub_left] at hi
  change u x < u 0 + inner ℝ p x + h at hx
  have h2 : h/(2*R) = (h/R)/2 := by ring
  rw [h2] at hi
  have H := mul_le_mul_of_nonneg_left hn (div_nonneg hh.le hR.le)
  have heq : h/R*(2*R) = 2*h := by field_simp
  rw [heq] at H
  linarith

private lemma boundedSectionSlope {L : NNReal} (hl : LipschitzWith L u)
    {a : Eu n} {h : ℝ} (hh : 0 < h) (hb : IsBounded (heightSection u a h)) :
    ‖a‖ ≤ (L:ℝ) := by
  by_contra! far
  have hn : 0 < ‖a‖ := L.coe_nonneg.trans_lt far
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  let t := (|C|+1)/‖a‖
  have ht : 0 < t := div_pos (by positivity) hn
  have htn : t*‖a‖ = |C|+1 := div_mul_cancel₀ _ hn.ne'
  have H := hl.dist_le_mul (t • a) 0
  rw [Real.dist_eq,dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos ht] at H
  have hmem : t • a ∈ heightSection u a h := by
    change u (t • a) < u 0+inner ℝ a (t • a)+h
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    nlinarith [le_abs_self (u (t • a)-u 0),mul_lt_mul_of_pos_right far (mul_pos ht hn)]
  have H' := hC _ hmem
  rw [norm_smul,norm_eq_abs,abs_of_pos ht,htn] at H'
  linarith [le_abs_self C]

private lemma sectionLevelNull (hc : ConvexFn u)
    (hu : Continuous u) (a : Eu n) {h : ℝ} (hh : 0 < h) :
    volume {x | u x = u 0+inner ℝ a x+h} = 0 := by
  apply measure_mono_null _ ((sectionConvex hc a h).addHaar_frontier volume)
  intro x hx
  change u x = _ at hx
  rw [frontier, (sectionOpen hu a h).interior_eq]
  refine ⟨?_,fun hin => (lt_irrefl (u x)) (by simpa [heightSection,← hx] using hin)⟩
  apply closure_mono _ (segment_subset_closure_openSegment (right_mem_segment ℝ (0 : Eu n) x))
  rintro _ ⟨s,t,hs,ht,hst,rfl⟩
  simp only [smul_zero,zero_add]
  change u (t • x) < u 0+inner ℝ a (t • x)+h
  rw [real_inner_smul_right]
  have H := hc.2 (mem_univ (0 : Eu n)) (mem_univ x) hs.le ht.le hst
  simp only [smul_zero,zero_add,smul_eq_mul,hx] at H
  nlinarith [mul_pos hs hh,congrArg (fun z : ℝ => z*u 0) hst,
    congrArg (fun z : ℝ => z*h) hst]

private noncomputable def capHeight (u : Potential n) (h : ℝ) (a x : Eu n) : ℝ :=
  u 0+h+inner ℝ a x-u x

private lemma capDerivOnBall (hc : ConvexFn u)
    (hu : Continuous u) {h : ℝ} (hh : 0 < h) (a v : Eu n) (R : ℝ)
    (hsub : heightSection u a h ⊆ closedBall 0 R) :
    HasDerivAt (fun t : ℝ => ∫ x in closedBall 0 R,
        max (capHeight u h a x+t*inner ℝ v x) 0)
      (∫ x in heightSection u a h, inner ℝ v x) 0 := by
  let D := closedBall (0 : Eu n) R
  let μ := volume.restrict D
  let S := heightSection u a h
  let g := capHeight u h a
  let ℓ (x : Eu n) := inner ℝ v x
  let F (t : ℝ) (x : Eu n) := max (g x + t*ℓ x) 0
  have hS := (sectionOpen hu a h).measurableSet
  have hg : Continuous g := by unfold g capHeight; fun_prop
  have hℓ : Continuous ℓ := continuous_const.inner continuous_id
  have hF (t : ℝ) : Continuous (F t) := by unfold F; fun_prop
  have hbound : Integrable (fun x => |ℓ x|) μ :=
    hℓ.abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hlip (x : Eu n) : LipschitzWith (Real.nnabs |ℓ x|) (fun t => F t x) := by
    have H : LipschitzWith (Real.nnabs |ℓ x|) (fun t : ℝ => g x+t*ℓ x) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simp only [Real.dist_eq,Real.coe_nnabs,abs_abs]
      rw [show g x+s*ℓ x-(g x+t*ℓ x) = (s-t)*ℓ x by ring,abs_mul,mul_comm]
    simpa [F] using H.max (LipschitzWith.const (0:ℝ))
  have hd : ∀ᵐ x ∂μ, HasDerivAt (fun t => F t x) (S.indicator ℓ x) 0 := by
    have hnull : ∀ᵐ x ∂volume, u x ≠ u 0+inner ℝ a x+h := compl_mem_ae_iff.mpr
      (sectionLevelNull hc hu a hh)
    filter_upwards [ae_restrict_of_ae hnull] with x hx
    have hlin : HasDerivAt (fun t : ℝ => g x+t*ℓ x) (ℓ x) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (ℓ x)).const_add (g x)
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs]
      have pos : 0 < g x := by change u x < u 0+inner ℝ a x+h at hs; dsimp [g,capHeight]; linarith
      apply hlin.congr_of_eventuallyEq
      filter_upwards [hlin.continuousAt.eventually (lt_mem_nhds (by simpa using pos :
        0 < g x+0*ℓ x))] with t ht using max_eq_left ht.le
    · rw [indicator_of_notMem hs]
      have neg : g x < 0 := by
        change ¬u x < u 0+inner ℝ a x+h at hs
        dsimp [g,capHeight]; rcases lt_or_eq_of_le (le_of_not_gt hs) with H|H
        · linarith
        · exact (hx H.symm).elim
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [hlin.continuousAt.eventually (gt_mem_nhds (by simpa using neg :
        g x+0*ℓ x < 0))] with t ht using max_eq_right ht.le
  have H := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := F)
    (s := univ) (x₀ := 0) (F' := S.indicator ℓ) (bound := fun x => |ℓ x|)
    Filter.univ_mem (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (hℓ.measurable.indicator hS).aestronglyMeasurable
    (Eventually.of_forall fun x => (hlip x).lipschitzOnWith) hbound hd).2
  change HasDerivAt _ (∫ x in D, S.indicator ℓ x) 0 at H
  rw [integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr hsub] at H
  exact H

private lemma capOnBall (hu : Continuous u) {h : ℝ} {p : Eu n}
    {R : ℝ} (hsub : heightSection u p h ⊆ closedBall 0 R) :
    ofReal (∫ x in closedBall 0 R, max (capHeight u h p x) 0) = capMass u h p := by
  have hc : Continuous (fun x => max (capHeight u h p x) 0) := by unfold capHeight; fun_prop
  rw [ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (Eventually.of_forall (fun _ => le_max_right _ _))]
  simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le]
  apply setLIntegral_eq_of_support_subset
  intro x hx
  apply hsub
  have hx' := ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
  dsimp [capHeight] at hx'
  change u x < u 0+inner ℝ p x+h
  linarith

private theorem centeredSectionsExist {Ω : Set (Eu n)} {L : NNReal}
    (hl : LipschitzWith L u) (hc : ConvexFn u) (ho : IsOpen Ω)
    (hne : Ω.Nonempty) (he : globalAlexandrov u Ω) {h : ℝ} (hh : 0 < h) :
    ∃ a : Eu n, IsBounded (heightSection u a h) ∧ ‖a‖ ≤ (L:ℝ) ∧
      (∫ x in heightSection u a h, x) = 0 := by
  obtain ⟨a,ha,hf,hmin⟩ := capMassMinimizer hl ho hne he h
  have hb := capFiniteSectionBounded hl.continuous hc hh hf
  have hslope := boundedSectionSlope hl hh hb
  refine ⟨a,hb,hslope,?_⟩
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : Eu n)).1 hb
  have hm : (0 : Eu n) ∈ heightSection u a h := by simpa [heightSection] using hh
  have hRp : 0 < R := by simpa using hR hm
  let S := heightSection u a h
  have hS := (sectionOpen hl.continuous a h).measurableSet
  have hD : S ⊆ closedBall 0 (2*R) := hR.trans (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith)))
  have hint : IntegrableOn (fun x : Eu n => x) S volume :=
    (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hD
  apply ext_inner_right ℝ
  intro v
  have hd := capDerivOnBall hc hl.continuous hh a v (2*R) hD
  let V (t : ℝ) := ∫ x in closedBall 0 (2*R), max (capHeight u h a x+t*inner ℝ v x) 0
  have heq (t : ℝ) (ht : ‖t • v‖ ≤ h/(2*R)) : ofReal (V t) = capMass u h (a+t • v) := by
    have H := capOnBall hl.continuous ((stableSections hc hh hRp hR
      (p := a+t • v) (by simpa using ht)).trans ball_subset_closedBall)
    convert H using 4 <;> try rfl
    simp [capHeight,inner_add_left,real_inner_smul_left]; ring
  have hlim : ContinuousAt (fun t : ℝ => ‖t • v‖) 0 := by fun_prop
  have hsmall : ∀ᶠ t : ℝ in nhds 0, ‖t • v‖ < min 1 (h/(2*R)) := hlim.eventually
    (gt_mem_nhds (by simpa using lt_min one_pos (div_pos hh (by positivity : 0 < 2*R))))
  have hloc : IsLocalMin V 0 := by
    filter_upwards [hsmall] with t ht
    have hmem : a+t • v ∈ closedBall 0 ((L:ℝ)+1) := by
      rw [mem_closedBall,dist_zero_right]
      exact (norm_add_le _ _).trans (add_le_add hslope (ht.le.trans (min_le_left _ _)))
    have H := hmin hmem
    change capMass u h a ≤ capMass u h (a+t • v) at H
    have hzero := heq 0 (by simpa using (div_pos hh (by positivity : 0 < 2*R)).le)
    simp only [zero_smul,add_zero] at hzero
    rw [← hzero,← heq t (ht.le.trans (min_le_right _ _))] at H
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => le_max_right _ _)).mp H
  have H := hloc.hasDerivAt_eq_zero hd
  rw [real_inner_comm,← integral_inner hint,inner_zero_left]
  exact H

private theorem centeredSectionInnerBall {Ω : Set (Eu n)} {L : NNReal}
    (hl : LipschitzWith L u) (hc : ConvexFn u) (ho : IsOpen Ω)
    (hne : Ω.Nonempty) (he : globalAlexandrov u Ω) {h : ℝ} (hh : 0 < h) :
    ∃ a : Eu n, IsBounded (heightSection u a h) ∧
      (∫ x in heightSection u a h, x) = 0 ∧ ball 0 (h/(2*(L:ℝ)+1)) ⊆ heightSection u a h := by
  obtain ⟨a,hb,ha,hcen⟩ := centeredSectionsExist hl hc ho hne he hh
  refine ⟨a,hb,hcen,?_⟩
  intro x hx
  rw [mem_ball,dist_zero_right,lt_div_iff₀ (by positivity)] at hx
  have hu := hl.dist_le_mul x 0
  rw [Real.dist_eq,dist_zero_right] at hu
  have hi := (neg_le_abs (inner ℝ a x)).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg x)))
  change u x < u 0+inner ℝ a x+h
  nlinarith [le_abs_self (u x-u 0),norm_nonneg x]

private lemma centeredWidth {S : Set (Eu n)} (ho : IsOpen S) (hb : IsBounded S)
    (hc : Convex ℝ S) (hcen : (∫ y in S, y) = 0) {x : Eu n} (hx : x ∈ S)
    (v : Eu n) (b : ℝ) (hbound : ∀ y ∈ S, -b ≤ inner ℝ v y) :
    (1/2:ℝ)^n * ((b + inner ℝ v x)/2) ≤ b := by
  let T := {y : Eu n | (2:ℝ) • y-x ∈ S}
  let m := fun y : Eu n => b + inner ℝ v y
  have hm : Continuous m := continuous_const.add (continuous_const.inner continuous_id)
  have hT : IsOpen T := ho.preimage (by fun_prop : Continuous (fun y : Eu n => (2:ℝ) • y-x))
  have eqn (y : Eu n) : (1/2:ℝ) • x + (1/2:ℝ) • ((2:ℝ) • y-x) = y := by
    rw [smul_sub,smul_smul]; norm_num
  have hTS : T ⊆ S := by
    intro y hy
    rw [← eqn y]
    exact hc hx hy (by norm_num) (by norm_num) (by norm_num)
  have hSfin := hb.measure_lt_top (μ := volume)
  have hvpos : 0 < volume.real S :=
    ENNReal.toReal_pos (ho.measure_ne_zero volume ⟨x,hx⟩) hSfin.ne
  have hTI : T = (fun z : Eu n => (1/2:ℝ) • x+z) '' ((1/2:ℝ) • S) := by
    ext y
    constructor
    · intro hy; exact ⟨_,⟨_,hy,rfl⟩,eqn y⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      change (2:ℝ) • ((1/2:ℝ) • x+(1/2:ℝ) • w) - x ∈ S
      simpa [smul_add,smul_smul] using hw
  have hvol : volume.real T = (1/2:ℝ)^n * volume.real S := by
    rw [measureReal_def,hTI,image_add_left,measure_preimage_add,
      Measure.addHaar_smul_of_nonneg _ (by norm_num),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    simp [measureReal_def]
  have hi : IntegrableOn (fun y : Eu n => y) S volume :=
    (continuous_id.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hi' : IntegrableOn (fun y => inner ℝ v y) S volume := hi.const_inner v
  have hmi : IntegrableOn m S volume := (integrableOn_const hSfin.ne).add hi'
  have hmean : (∫ y in S, m y) = volume.real S * b := by
    rw [show (∫ y in S, m y) = (∫ _ in S, b) + ∫ y in S, inner ℝ v y from
      integral_add (integrableOn_const hSfin.ne) hi',setIntegral_const,integral_inner hi,hcen,inner_zero_right,add_zero]
    rfl
  have hlo (y : Eu n) (hy : y ∈ T) : (b+inner ℝ v x)/2 ≤ m y := by
    have H := hbound _ hy
    rw [inner_sub_right,real_inner_smul_right] at H
    dsimp [m]; linarith
  have H1 := setIntegral_ge_of_const_le_real hT.measurableSet (measure_ne_top_of_subset hTS hSfin.ne)
    hlo (hmi.mono_set hTS)
  have hm0 : 0 ≤ᵐ[volume.restrict S] m := (ae_restrict_iff' ho.measurableSet).mpr
    (Eventually.of_forall fun y hy => by dsimp [m]; linarith [hbound y hy])
  have H2 := setIntegral_mono_set hmi hm0 (Eventually.of_forall hTS)
  have H := H1.trans H2
  rw [hvol,hmean] at H
  apply (mul_le_mul_iff_of_pos_left hvpos).mp
  calc
    volume.real S * ((1/2:ℝ)^n * ((b+inner ℝ v x)/2)) =
      ((b+inner ℝ v x)/2) * ((1/2:ℝ)^n * volume.real S) := by ring
    _ ≤ _ := H

private lemma centeredReflection {S : Set (Eu n)} (ho : IsOpen S) (hb : IsBounded S)
    (hc : Convex ℝ S) (h0 : (0 : Eu n) ∈ S) (hcen : (∫ y in S, y) = 0) {x : Eu n} (hx : x ∈ S) :
    (-((1/2:ℝ)^(n+1))) • x ∈ S := by
  let k := (1/2:ℝ)^(n+1)
  have hk : 0 < k := by dsimp [k]; positivity
  by_contra h
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc ho h
  let v := (toDual ℝ (Eu n)).symm f
  have hv (z : Eu n) : inner ℝ v z = f z := by
    change (toDual ℝ (Eu n) v) z = f z
    rw [show toDual ℝ (Eu n) v = f from
      (toDual ℝ (Eu n)).apply_symm_apply f]
  let b := -k*f x
  have hwidth (z : Eu n) (hz : z ∈ S) : f z < b := by
    simpa only [map_smul,smul_eq_mul] using hf z hz
  have hbpos : 0 < b := by simpa using hwidth 0 h0
  have H := centeredWidth ho hb hc hcen hx (-v) b (fun z hz => by
    rw [inner_neg_left,hv]; linarith [hwidth z hz])
  rw [inner_neg_left,hv] at H
  have hk' : (1/2:ℝ)^n/2 = k := by simp [k,pow_succ,div_eq_mul_inv]
  have H' : k*(b-f x) ≤ b := by rw [← hk']; linarith
  have hb' : b = -k*f x := rfl
  nlinarith [mul_pos hk hbpos]

private theorem sectionBasis {S : Set (Eu n)} (ho : IsOpen S) (h0 : (0 : Eu n) ∈ S)
    (hb : IsBounded S) :
    ∃ b : Module.Basis (Fin n) ℝ (Eu n),
      (∀ i, b i ∈ closure S) ∧ ∀ x ∈ closure S, ∀ i, |b.repr x i| ≤ 1 := by
  classical
  let e := PiLp.basisFun 2 ℝ (Fin n)
  let K : Set (Fin n → Eu n) := univ.pi (fun _ => closure S)
  have hk : IsCompact K := isCompact_univ_pi (fun _ => hb.isCompact_closure)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  let w (i : Fin n) := (r/2) • e i
  have hw : w ∈ K := by
    apply mem_univ_pi.mpr
    intro i
    apply subset_closure (hball _)
    rw [mem_ball,dist_zero_right]
    simp [w,e,norm_smul,abs_of_pos hr]; linarith
  have hcont : Continuous (fun v : Fin n → Eu n => |e.det v|) := by
    apply Continuous.abs
    change Continuous (fun v : Fin n → Eu n => (e.toMatrix v).det)
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    change Continuous (fun v : Fin n → Eu n => v j i)
    fun_prop
  obtain ⟨v,hv,hmax⟩ := hk.exists_isMaxOn ⟨w,hw⟩ hcont.continuousOn
  have hd : e.det w = (r/2)^n := by
    change e.det.toMultilinearMap (fun i => (r/2) • e i) = _
    rw [MultilinearMap.map_smul_univ]
    simp [Module.Basis.det_self,div_pow]
  have hpos : 0 < |e.det v| := by
    have H := hmax hw
    change |e.det w| ≤ |e.det v| at H
    rw [hd] at H
    exact lt_of_lt_of_le (abs_pos.mpr (pow_ne_zero _ (half_pos hr).ne')) H
  obtain ⟨hli,hspan⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hpos))
  let b := Module.Basis.mk hli hspan.ge
  refine ⟨b,fun i => by simpa [b,Module.Basis.coe_mk] using mem_univ_pi.mp hv i,?_⟩
  intro x hx i
  have hu : Function.update v i x ∈ K := by
    apply mem_univ_pi.mpr
    intro j
    by_cases hij : j=i
    · simpa [hij] using hx
    · simpa [Function.update_of_ne hij] using mem_univ_pi.mp hv j
  have H := hmax hu
  change |e.det (Function.update v i x)| ≤ |e.det v| at H
  have Hc := congrArg (fun f : Eu n →ₗ[ℝ] ℝ => f x)
    (e.det_smul_mk_coord_eq_det_update hli hspan.ge i)
  change e.det v * b.repr x i = e.det (Function.update v i x) at Hc
  rw [← Hc,abs_mul] at H
  exact (mul_le_mul_iff_of_pos_left hpos).mp (by simpa using H)

private theorem normalizeCenteredSection (hn : 0 < n) {S : Set (Eu n)}
    (ho : IsOpen S) (hb : IsBounded S) (hc : Convex ℝ S)
    (h0 : (0 : Eu n) ∈ S) (hcen : (∫ y in S, y) = 0) :
    ∃ A : Eu n ≃L[ℝ] Eu n,
      ball 0 (((1/2:ℝ)^(n+1))/(2*n)) ⊆ A '' S ∧ A '' S ⊆ closedBall 0 (sqrt n) := by
  classical
  obtain ⟨b,hbmem,hcoord⟩ := sectionBasis ho h0 hb
  let A : Eu n ≃L[ℝ] Eu n :=
    (b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).toContinuousLinearEquiv
  let k := (1/2:ℝ)^(n+1)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hA (y : Eu n) (i : Fin n) : A y i = b.repr y i := rfl
  have hhalf (i : Fin n) : (1/2:ℝ) • b i ∈ S := by
    have H := hc.combo_closure_interior_mem_interior (hbmem i) (ho.interior_eq.symm ▸ h0)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
    simpa [ho.interior_eq] using H
  have hline (i : Fin n) (t : ℝ) (ht : |t| ≤ k/2) : t • b i ∈ S := by
    have ht' := abs_le.mp ht
    by_cases hp : 0 ≤ t
    · have H := hc.smul_mem_of_zero_mem h0 (hhalf i) (t := 2*t) ⟨by positivity,by linarith⟩
      rwa [smul_smul,show 2*t*(1/2)=t by ring] at H
    · have H := centeredReflection ho hb hc h0 hcen (hhalf i)
      change (-k) • ((1/2:ℝ) • b i) ∈ S at H
      have hs : 0 ≤ (-2*t)/k := div_nonneg (by linarith) hk.le
      have hs' : (-2*t)/k ≤ 1 := (div_le_one hk).mpr (by linarith)
      have H' := hc.smul_mem_of_zero_mem h0 H ⟨hs,hs'⟩
      rw [smul_smul,smul_smul,show ((-2*t/k)*(-k))*(1/2)=t by field_simp] at H'
      exact H'
  refine ⟨A,?_,?_⟩
  · intro z hz
    rw [mem_ball,dist_zero_right] at hz
    let y := A.symm z
    have hrep (i : Fin n) : b.repr y i = z i := (hA y i).symm.trans (by simp [y])
    have hbound (i : Fin n) : |(n:ℝ) * b.repr y i| ≤ k/2 := by
      rw [abs_mul,abs_of_pos hn',hrep]
      have H : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
      have H' := (lt_div_iff₀ (by positivity : 0 < 2*(n:ℝ))).mp hz
      nlinarith [mul_le_mul_of_nonneg_left H hn'.le]
    have H := hc.sum_mem (t := Finset.univ) (w := fun _ : Fin n => (n:ℝ)⁻¹)
      (fun i _ => inv_nonneg.mpr hn'.le) (by simp [hn'.ne'])
      (fun i _ => hline i _ (hbound i))
    simp only [smul_smul,← mul_assoc,inv_mul_cancel₀ hn'.ne',one_mul,b.sum_repr] at H
    exact ⟨y,H,A.apply_symm_apply z⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i, (A y i)^2 ≤ ∑ _ : Fin n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have H := pow_le_pow_left₀ (abs_nonneg _) (hcoord y (subset_closure hy) i) 2
        simpa [hA,sq_abs] using H
      _ = _ := by simp

private noncomputable def profile (u : Potential n) (a : Eu n) (h : ℝ)
    (A : Eu n ≃L[ℝ] Eu n) (x : Eu n) := h⁻¹ * tiltAtZero u a (A.symm x)

private lemma profileSection (u : Potential n) (a : Eu n) {h : ℝ} (hh : 0 < h)
    (A : Eu n ≃L[ℝ] Eu n) :
    {x | profile u a h A x < 1} = A '' heightSection u a h := by
  ext x
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  change h⁻¹*(u (A.symm x)-inner ℝ a (A.symm x)-u 0) < 1 ↔ _
  rw [← div_eq_inv_mul,div_lt_one hh]
  change _ ↔ u (A.symm x) < u 0 + inner ℝ a (A.symm x) + h
  constructor <;> intro H <;> linarith

private lemma profileConvex (hc : ConvexFn u)
    (a : Eu n) {h : ℝ} (hh : 0 < h) (A : Eu n ≃L[ℝ] Eu n) :
    ConvexFn (profile u a h A) := by
  have H := (tiltConvex hc a).comp_affineMap A.symm.toLinearEquiv.toAffineEquiv.toAffineMap
  exact (H.smul (inv_nonneg.mpr hh.le) : _)

private lemma profileOscillation {w : Potential n} (hc : ConvexFn w)
    (h0 : w 0 = 0) {r : ℝ} (hr : 0 < r) (hin : ball 0 r ⊆ {x | w x < 1}) :
    (∀ x ∈ ball (0 : Eu n) r, |w x| ≤ 1) ∧
    LipschitzOnWith (4/r).toNNReal w (ball 0 (r/2)) := by
  have hw (x : Eu n) (hx : x ∈ ball 0 r) : |w x| ≤ 1 := by
    have H := hc.2 (mem_univ x) (mem_univ (-x)) (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_neg,add_neg_cancel,h0,smul_eq_mul] at H
    have h1 : w x < 1 := hin hx
    have h2 : w (-x) < 1 := hin (by simpa using hx)
    exact abs_le.mpr ⟨by linarith,h1.le⟩
  refine ⟨hw,?_⟩
  have H := (hc.subset (subset_univ _) (convex_ball _ _)).lipschitzOnWith_of_abs_le
    (half_pos hr) hw
  simpa only [show (2:ℝ)*1/(r/2) = 4/r by ring,show r-r/2=r/2 by ring] using H

private theorem normalizedCenteredProfiles (hn : 0 < n) {u : Potential n} {Ω : Set (Eu n)}
    {L : NNReal} (hl : LipschitzWith L u) (hc : ConvexFn u) (ho : IsOpen Ω)
    (hne : Ω.Nonempty) (he : globalAlexandrov u Ω) {h : ℝ} (hh : 0 < h) :
    let r := ((1/2:ℝ)^(n+1))/(2*n)
    ∃ (a : Eu n) (A : Eu n ≃L[ℝ] Eu n),
      let w := profile u a h A
      (∫ y in heightSection u a h, y) = 0 ∧
      ball 0 r ⊆ {x | w x < 1} ∧ {x | w x < 1} ⊆ closedBall 0 (sqrt n) ∧
      (∀ x ∈ ball (0 : Eu n) r, |w x| ≤ 1) ∧ LipschitzOnWith (4/r).toNNReal w (ball 0 (r/2)) ∧
      (∀ e : Eu n, ‖e‖ = 1 → ‖A e‖ ≤ (2*(2*(L:ℝ)+1)*sqrt n)/h) ∧
      ∀ S : Set (Eu n), MeasurableSet S →
        volume (slopes w S) =
          ofReal ((h⁻¹)^n * |LinearMap.det A.symm.toLinearEquiv.toLinearMap|^2) *
          volume (S ∩ A.symm ⁻¹' Ω) := by
  obtain ⟨a,hb,hcen,hsmall⟩ := centeredSectionInnerBall hl hc ho hne he hh
  have h0 : 0 ∈ heightSection u a h := by simpa [heightSection] using hh
  obtain ⟨A,hin,hout⟩ := normalizeCenteredSection hn (sectionOpen hl.continuous a h) hb
    (sectionConvex hc a h) h0 hcen
  have hlinear (e : Eu n) (he : ‖e‖ = 1) :
      ‖A e‖ ≤ (2*(2*(L:ℝ)+1)*sqrt n)/h := by
    let t := (h/(2*(L:ℝ)+1))/2
    have ht : 0 < t := by dsimp [t]; positivity
    have hz : t • e ∈ ball 0 (h/(2*(L:ℝ)+1)) := by
      rw [mem_ball,dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos ht,he,mul_one]
      dsimp [t]; linarith [div_pos hh (show 0 < 2*(L:ℝ)+1 by positivity)]
    have H := hout (mem_image_of_mem A (hsmall hz))
    rw [mem_closedBall,dist_zero_right,map_smul,norm_smul,norm_eq_abs,abs_of_pos ht] at H
    have H' : t * ‖A e‖ ≤ sqrt n := H
    dsimp [t] at H'
    field_simp [show 0 < 2*(L:ℝ)+1 by positivity] at H'
    apply (le_div_iff₀ hh).mpr
    linarith only [H']
  rw [← profileSection u a hh A] at hin hout
  have hr : 0 < ((1/2:ℝ)^(n+1))/(2*n) := by positivity
  have H := profileOscillation (profileConvex hc a hh A) (by simp [profile,tiltAtZero]) hr hin
  exact ⟨a,A,hcen,hin,hout,H.1,H.2,hlinear,fun S hS =>
    affineAlexandrovMeasure (tiltAlexandrov he a) A.symm (inv_pos.mpr hh) hS⟩

private lemma compactProfiles {r : ℝ} (hr : 0 < r)
    (w : ℕ → Potential n) (hc : ∀ k, ConvexFn (w k))
    (h0 : ∀ k, w k 0 = 0) (hin : ∀ k, ball 0 r ⊆ {x | w k x < 1}) :
    ∃ (φ : ℕ → ℕ) (g : Potential n), StrictMono φ ∧
      TendstoUniformlyOn (w ∘ φ) g atTop (closedBall 0 (r/4)) ∧
      ConvexOn ℝ (closedBall 0 (r/4)) g ∧ g 0 = 0 := by
  classical
  let D : Set (Eu n) := closedBall 0 (r/4)
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K := (4/r).toNNReal
  have small : D ⊆ ball 0 (r/2) := closedBall_subset_ball (by linarith)
  have hlip (k : ℕ) : LipschitzWith K (fun z : D => w k z) :=
    ((profileOscillation (hc k) (h0 k) hr (hin k)).2.mono small).to_restrict
  let F (k : ℕ) : BoundedContinuousFunction D ℝ := BoundedContinuousFunction.mkOfCompact ⟨_,(hlip k).continuous⟩
  let A := range F
  have bound (f : BoundedContinuousFunction D ℝ) (z : D) (hf : f ∈ A) : f z ∈ Icc (-1:ℝ) 1 := by
    obtain ⟨k,rfl⟩ := hf
    exact abs_le.mp ((profileOscillation (hc k) (h0 k) hr (hin k)).1 z
      ((ball_subset_ball (by linarith : r/2 ≤ r)) (small z.property)))
  have heq : Equicontinuous (fun f : A => (f.val : D → ℝ)) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (K:ℝ)*t)
      (by simpa [Pi.mul_def] using ((continuous_const.mul continuous_id : Continuous (fun t : ℝ => (K:ℝ)*t)).tendsto 0))
    intro x y f
    obtain ⟨k,hk⟩ := f.property
    change dist (f.val x) (f.val y) ≤ _
    rw [← hk]
    exact (hlip k).dist_le_mul x y
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Icc (-1:ℝ) 1) isCompact_Icc A bound heq
  obtain ⟨G,_,φ,hφ,hl⟩ := hcomp.tendsto_subseq (x := F) (fun k => subset_closure (mem_range_self k))
  let g (x : Eu n) := if h : x ∈ D then G ⟨x,h⟩ else 0
  have hU : TendstoUniformlyOn (w ∘ φ) g atTop D := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hh := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hl
    have hg' : (fun z : D => g z) = (G : D → ℝ) := by funext z; simp [g,z.property]
    change TendstoUniformly (fun k (z : D) => F (φ k) z) (fun z : D => g z) atTop
    rw [hg']
    exact hh
  refine ⟨φ,g,hφ,hU,⟨convex_closedBall _ _,?_⟩,?_⟩
  · intro x hx y hy a b ha hb hab
    have hz := (convex_closedBall (0 : Eu n) (r/4)) hx hy ha hb hab
    apply le_of_tendsto_of_tendsto (hU.tendsto_at hz)
      (((hU.tendsto_at hx).const_mul a).add ((hU.tendsto_at hy).const_mul b))
    exact Eventually.of_forall fun k => (hc (φ k)).2 (mem_univ x) (mem_univ y) ha hb hab
  · have H := hU.tendsto_at (show (0 : Eu n) ∈ D from mem_closedBall_self (by positivity))
    simp only [Function.comp_apply,h0] at H
    exact tendsto_nhds_unique H tendsto_const_nhds

private def hasTangentialDisk (e : Eu n) (u : Potential n) (c q h : ℝ) :=
  ∃ a : Eu n, ∀ x : Eu n, inner ℝ e x = 0 → ‖x‖ < c*h^q →
    u x ≤ u 0+inner ℝ a x+h

private lemma criticalHeights {e : Eu n} {L : NNReal}
    (hl : LipschitzWith L u) {α : ℝ} (hα : 0 < α) (hbad : ¬tangentialSections e u α) :
    let q := 1/(1+α)
    let c := fun k : ℕ => (1:ℝ)/(k+1)
    ∃ h : ℕ → ℝ, Tendsto h atTop (nhds 0) ∧ ∀ k, 0 < h k ∧ h k < 1 ∧
      ¬hasTangentialDisk e u (c k) q (h k) ∧
      ∀ t : ℝ, 2*h k ≤ t → t < 1 → hasTangentialDisk e u (c k) q t := by
  let q := 1/(1+α)
  let c (k : ℕ) := (1:ℝ)/(k+1)
  let B (k : ℕ) := {h : ℝ | 0 < h ∧ h < 1 ∧ ¬hasTangentialDisk e u (c k) q h}
  have hc (k) : 0 < c k := by dsimp [c]; positivity
  have ne (k) : (B k).Nonempty := by
    by_contra h
    apply hbad
    refine ⟨c k,1,hc k,one_pos,fun t ht ht1 => ?_⟩
    by_contra hf
    exact h ⟨t,ht,ht1,hf⟩
  have hb (k) : BddAbove (B k) := ⟨1,fun t ht => ht.2.1.le⟩
  have hup (k) (t : ℝ) (ht : t ∈ B k) : t ≤ (L:ℝ)*c k := by
    by_contra! H
    apply ht.2.2
    refine ⟨0,fun x _ hx => ?_⟩
    have hpow : t^q ≤ 1 := Real.rpow_le_one ht.1.le ht.2.1.le (by dsimp [q]; positivity)
    have hx' := hx.le.trans (mul_le_of_le_one_right (hc k).le hpow)
    have h := hl.dist_le_mul x 0
    rw [Real.dist_eq,dist_zero_right] at h
    rw [inner_zero_left,add_zero]
    linarith [le_abs_self (u x-u 0),mul_le_mul_of_nonneg_left hx' L.coe_nonneg]
  have each (k) : ∃ t ∈ B k, sSup (B k)/2 < t := by
    obtain ⟨t,ht⟩ := ne k
    have hpos : 0 < sSup (B k) := ht.1.trans_le (le_csSup (hb k) ht)
    exact exists_lt_of_lt_csSup (ne k) (by linarith)
  choose h hmem hlarge using each
  refine ⟨h,?_,fun k => ⟨(hmem k).1,(hmem k).2.1,(hmem k).2.2,?_⟩⟩
  · apply squeeze_zero (fun k => (hmem k).1.le) (fun k => hup k _ (hmem k))
    simpa [c] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (L:ℝ)
  · intro t hlow ht1
    by_contra hf
    have hBt : t ∈ B k := ⟨by linarith [(hmem k).1],ht1,hf⟩
    linarith [le_csSup (hb k) hBt,hlarge k]

private theorem criticalProfiles (hn : 0 < n) {e : Eu n} {u : Potential n}
    {Ω : Set (Eu n)} {L : NNReal} (hl : LipschitzWith L u) (hc : ConvexFn u)
    (ho : IsOpen Ω) (hne : Ω.Nonempty) (he : globalAlexandrov u Ω)
    {α : ℝ} (hα : 0 < α) (hbad : ¬tangentialSections e u α) :
    let r := ((1/2:ℝ)^(n+1))/(2*n)
    let c := fun k : ℕ => (1:ℝ)/(k+1)
    ∃ (h : ℕ → ℝ) (a x : ℕ → Eu n) (A : ℕ → Eu n ≃L[ℝ] Eu n)
      (φ : ℕ → ℕ) (g : Potential n),
      Tendsto h atTop (nhds 0) ∧ StrictMono φ ∧
      TendstoUniformlyOn (fun j => profile u (a (φ j)) (h (φ j)) (A (φ j))) g
        atTop (closedBall 0 (r/4)) ∧ ConvexOn ℝ (closedBall 0 (r/4)) g ∧ g 0 = 0 ∧
      ∀ k, 0 < h k ∧ h k < 1 ∧ inner ℝ e (x k) = 0 ∧ ‖x k‖ < c k*(h k)^(1/(1+α)) ∧
        r ≤ ‖A k (x k)‖ ∧
        (∀ t : ℝ, 2*h k ≤ t → t < 1 → hasTangentialDisk e u (c k) (1/(1+α)) t) ∧
        (ball 0 r ⊆ {z | profile u (a k) (h k) (A k) z < 1}) ∧
        ({z | profile u (a k) (h k) (A k) z < 1} ⊆ closedBall 0 (sqrt n)) ∧
        (∀ v : Eu n, ‖v‖ = 1 → ‖A k v‖ ≤ (2*(2*(L:ℝ)+1)*sqrt n)/(h k)) ∧
        ∀ S : Set (Eu n), MeasurableSet S →
          volume (slopes (profile u (a k) (h k) (A k)) S) =
            ofReal (((h k)⁻¹)^n * |LinearMap.det (A k).symm.toLinearEquiv.toLinearMap|^2) *
            volume (S ∩ (A k).symm ⁻¹' Ω) := by
  let r := ((1/2:ℝ)^(n+1))/(2*n)
  obtain ⟨h,hlim,hb⟩ := criticalHeights hl hα hbad
  choose a A hall using fun k => normalizedCenteredProfiles hn hl hc ho hne he (hb k).1
  let w (k : ℕ) := profile u (a k) (h k) (A k)
  have hin (k) : ball 0 r ⊆ {x | w k x < 1} := (hall k).2.1
  have hzero (k) : w k 0 = 0 := by simp [w,profile,tiltAtZero]
  obtain ⟨φ,g,hφ,hU,hconv,hg⟩ := compactProfiles (r := r) (by dsimp [r]; positivity) w
    (fun k => profileConvex hc _ (hb k).1 _) hzero hin
  have bad (k) := (hb k).2.2.1
  simp only [hasTangentialDisk,not_exists,not_forall,Classical.not_imp,not_le] at bad
  choose x hx using fun k => bad k (a k)
  refine ⟨h,a,x,A,φ,g,hlim,hφ,hU,hconv,hg,fun k =>
    ⟨(hb k).1,(hb k).2.1,(hx k).1,(hx k).2.1,?_,(hb k).2.2.2,hin k,(hall k).2.2.1,(hall k).2.2.2.2.2⟩⟩
  by_contra! hlt
  have H := hin k (show A k (x k) ∈ ball 0 r by simpa [r] using hlt)
  change A k (x k) ∈ {y | profile u (a k) (h k) (A k) y < 1} at H
  rw [profileSection u _ (hb k).1, (A k).injective.mem_set_image] at H
  exact (not_lt_of_ge ((hx k).2.2).le) H

private lemma criticalDirectionalGrowth {e x a : Eu n} {u : Potential n}
    {h H c q r : ℝ} (hh : 0 < h) (hH : 0 < H) (hr : 0 < r)
    (hx : inner ℝ e x = 0) (hs : ‖x‖ < c*h^q) (A : Eu n ≃L[ℝ] Eu n)
    (hsize : r ≤ ‖A x‖) (hgood : hasTangentialDisk e u c q (H*h)) :
    let d := ‖A x‖⁻¹ • A x
    ‖d‖ = 1 ∧ ∀ t : ℝ, |t| ≤ r*H^q →
      profile u a h A (t • d) + profile u a h A ((-t) • d) ≤ 2*H := by
  have hn := hr.trans_le hsize
  have hpow := Real.rpow_pos_of_pos hH q
  dsimp only
  refine ⟨?_,?_⟩
  · rw [norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  intro t ht
  let z := (t/‖A x‖) • x
  have hnorm : ‖z‖ < c*(H*h)^q := by
    have hcq : |t| / ‖A x‖ ≤ H^q :=
      (div_le_iff₀ hn).mpr (ht.trans (by nlinarith [mul_le_mul_of_nonneg_right hsize hpow.le]))
    rw [Real.mul_rpow hH.le hh.le]
    change ‖(t/‖A x‖) • x‖ < _
    rw [norm_smul,norm_eq_abs,abs_div,abs_of_pos hn]
    calc
      |t|/‖A x‖*‖x‖ ≤ H^q * ‖x‖ := mul_le_mul_of_nonneg_right hcq (norm_nonneg x)
      _ < H^q * (c*h^q) := mul_lt_mul_of_pos_left hs hpow
      _ = _ := by ring
  have hz : inner ℝ e z = 0 := by simp [z,real_inner_smul_right,hx]
  obtain ⟨b,hb⟩ := hgood
  have plus := hb z hz hnorm
  have minus := hb (-z) (by simp [hz]) (by simpa using hnorm)
  rw [inner_neg_right] at minus
  have hsum : tiltAtZero u a z + tiltAtZero u a (-z) ≤ 2*(H*h) := by
    simp only [tiltAtZero,inner_neg_right]
    linarith
  have hp : A.symm (t • (‖A x‖⁻¹ • A x)) = z := by simp [z,smul_smul,div_eq_mul_inv]
  have hm : A.symm ((-t) • (‖A x‖⁻¹ • A x)) = -z := by rw [neg_smul,map_neg,hp]
  simp only [profile,hp,hm,← div_eq_inv_mul]
  rw [← add_div]
  apply (div_le_iff₀ hh).mpr
  linarith

private theorem asymptoticTangentLine {e : Eu n} (he : ‖e‖ = 1)
    {Ω : Set (Eu n)} (hΩ : ball e 1 ⊆ Ω)
    {A : ℕ → Eu n ≃L[ℝ] Eu n} {x : ℕ → Eu n} {h c : ℕ → ℝ}
    {α r K : ℝ} (hα : 0 < α) (hα' : α < 1) (hr : 0 < r)
    (hh : ∀ k, 0 < h k) (hc : ∀ k, 0 < c k)
    (hhlim : Tendsto h atTop (nhds 0))
    (hclim : Tendsto c atTop (nhds 0))
    (horth : ∀ k, inner ℝ e (x k) = 0) (hx : ∀ k, ‖x k‖ < c k*(h k)^(1/(1+α)))
    (hsize : ∀ k, r ≤ ‖A k (x k)‖) (hA : ∀ k, ‖A k e‖ ≤ K/h k) (t : ℝ) :
    ∃ Y : ℕ → Eu n, (∀ᶠ k in atTop, Y k ∈ closure (A k '' Ω)) ∧
      Tendsto (fun k => ‖Y k - t • (‖A k (x k)‖⁻¹ • A k (x k))‖)
        atTop (nhds 0) := by
  let q := 1/(1+α)
  have hq : 0 < q := by dsimp [q]; positivity
  let z (k : ℕ) := (t/‖A k (x k)‖) • x k
  let Y (k : ℕ) := A k (lifted e (z k))
  have hn (k : ℕ) : 0 < ‖A k (x k)‖ := hr.trans_le (hsize k)
  let M := |t|/r
  have hM : 0 ≤ M := div_nonneg (abs_nonneg t) hr.le
  have hz (k : ℕ) : ‖z k‖ ≤ M*(c k*(h k)^q) := by
    rw [show ‖z k‖ = |t|/‖A k (x k)‖ * ‖x k‖ by
      simp [z,norm_smul,norm_eq_abs]]
    exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hr (hsize k)) (hx k).le
      (norm_nonneg _) hM
  have hpow : Tendsto (fun k => (h k)^q) atTop (nhds 0) := by
    simpa [comp_def,Real.zero_rpow hq.ne'] using
      (Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp hhlim
  have hzero : (0 : Eu n) ∈ closure Ω := by
    apply closure_mono hΩ
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_left,he]
  have hsmall : ∀ᶠ k in atTop, ‖z k‖ < 1 := by
    have hb : Tendsto (fun k => M*(c k*(h k)^q)) atTop (nhds 0) := by
      simpa using (hclim.mul hpow).const_mul M
    filter_upwards [hb.eventually (gt_mem_nhds zero_lt_one)] with k hk
    exact (hz k).trans_lt hk
  refine ⟨Y,?_,?_⟩
  · filter_upwards [hsmall] with k hk
    by_cases H : z k = 0
    · have hh' := mem_closure_image (A k).continuous.continuousAt hzero
      simpa [Y,lifted,H] using hh'
    · exact subset_closure (mem_image_of_mem _ (hΩ (liftedInBall he
        (by simp [z,real_inner_smul_right,horth k]) H hk)))
  have hb := rescalingRatio (B := fun k => (h k)⁻¹) hα hα' hclim hhlim hc hh
    (fun k => ⟨(inv_pos.mpr (hh k)).le,le_rfl⟩)
  have hb' : Tendsto (fun k => (M^2*K)*((h k)⁻¹*(c k*(h k)^q)^2))
      atTop (nhds 0) := by simpa [q] using hb.const_mul (M^2*K)
  apply squeeze_zero (fun _ => norm_nonneg _) _ hb'
  intro k
  have hmap : A k (z k) = t • (‖A k (x k)‖⁻¹ • A k (x k)) := by simp [z,smul_smul,div_eq_mul_inv]
  have hdiff : Y k - t • (‖A k (x k)‖⁻¹ • A k (x k)) = ‖z k‖^2 • A k e := by
    simp [Y,lifted,map_add,← hmap]
  rw [hdiff,norm_smul,norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    ‖z k‖^2 * ‖A k e‖ ≤ (M*(c k*(h k)^q))^2 * (K/h k) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hz k) _) (hA k)
        (norm_nonneg _) (sq_nonneg _)
    _ = _ := by ring

private lemma globalProfileLower {w : Potential n} (hc : ConvexFn w)
    (h0 : w 0 = 0) {r : ℝ} (hr : 0 < r) (hin : ball 0 r ⊆ {x | w x < 1}) (x : Eu n) :
    -(4/r*‖x‖) ≤ w x := by
  obtain ⟨p,hp⟩ := supportingSlope hc.locallyLipschitz.continuous hc
  have hb : ball 0 r ⊆ heightSection w 0 1 := by simpa [heightSection,h0] using hin
  have hP : p ∈ slopes w (ball 0 (r/2)) := by
    refine ⟨0,mem_ball_self (half_pos hr),fun y => ?_⟩
    simpa using hp y
  have H := sectionInnerSlopes hc hr one_pos hb hP
  rw [mem_closedBall,dist_zero_right,mul_one] at H
  have h := hp x
  rw [h0,zero_add] at h
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right H (norm_nonneg _)))
    ((neg_le_of_abs_le (abs_real_inner_le_norm _ _)).trans h)

private lemma profileTubeBound {w : ℕ → Potential n} {d : ℕ → Eu n} {v : Eu n}
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (hd : Tendsto d atTop (nhds v))
    (hv : ‖v‖ = 1) (hunit : ∀ k, ‖d k‖ = 1) (hc : ∀ k, ConvexFn (w k))
    (h0 : ∀ k, w k 0 = 0) (hin : ∀ k, ball 0 r ⊆ {x | w k x < 1})
    (hg : ∀ H : ℝ, 2 ≤ H → ∀ᶠ k in atTop, ∀ s : ℝ, |s| ≤ r*H^q →
      w k (s • d k) + w k ((-s) • d k) ≤ 2*H) (t : ℝ) :
    ∃ B : ℝ, ∀ k, ∀ x ∈ ball (t • v) (r/4), |w k x| ≤ B := by
  obtain ⟨H,hH,hlarge⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop hq).eventually_ge_atTop (|2*t|/r))).exists
  have hH' : |2*t| ≤ r*H^q := by
    simpa [mul_comm] using (div_le_iff₀ hr).mp hlarge
  have hnear : ∀ᶠ k in atTop, dist (t • v) (t • d k) < r/8 := by
    have hl := (tendsto_const_nhds (x := t • v)).dist (hd.const_smul t)
    exact hl.eventually (gt_mem_nhds (by simpa using (show 0 < r/8 by positivity)))
  let K := 4/r
  have hK : 0 ≤ K := div_nonneg (by norm_num) hr.le
  let B := max (2*H+K*|2*t|+1) (K*(|t|+r/4))
  have hev : ∀ᶠ k in atTop, ∀ x ∈ ball (t • v) (r/4), |w k x| ≤ B := by
    filter_upwards [hg H hH,hnear] with k hk hdk
    have hlow := globalProfileLower (hc k) (h0 k) hr (hin k) ((-(2*t)) • d k)
    have hnorm : ‖(-(2*t)) • d k‖ = |2*t| := by simp [norm_smul,hunit]
    rw [hnorm] at hlow
    have hfar := hk (2*t) hH'
    intro x hx
    have hxd : dist x (t • d k) < r/2 := by
      have h := dist_triangle x (t • v) (t • d k)
      change dist x (t • v) < r/4 at hx
      linarith
    let z := (2:ℝ) • (x-t • d k)
    have hz : z ∈ ball 0 r := by
      rw [mem_ball,dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [dist_eq_norm] at hxd; linarith
    have hz' : w k z < 1 := hin k hz
    have hmid := (hc k).2 (mem_univ ((2*t) • d k)) (mem_univ z) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
    have hxeq : (1/2:ℝ) • ((2*t) • d k)+(1/2:ℝ) • z = x := by dsimp [z]; module
    rw [hxeq] at hmid
    have hplus : w k x ≤ 2*H+K*|2*t|+1 := by
      simp only [smul_eq_mul] at hmid
      dsimp [K]
      nlinarith [mul_nonneg hK (abs_nonneg (2*t))]
    have hnormx : ‖x‖ ≤ |t|+r/4 := by
      have h := dist_triangle x (t • v) 0
      simp only [dist_zero_right,norm_smul,norm_eq_abs,hv,mul_one] at h
      change dist x (t • v) < r/4 at hx
      linarith
    have hminus := (neg_le_neg (mul_le_mul_of_nonneg_left hnormx hK)).trans
      (globalProfileLower (hc k) (h0 k) hr (hin k) x)
    exact abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans hminus,hplus.trans (le_max_left _ _)⟩
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hev
  have hearly (k : ℕ) := (isCompact_closedBall (t • v) (r/4)).bddAbove_image
    ((hc k).locallyLipschitz.continuous.abs.continuousOn)
  choose b hb using hearly
  obtain ⟨b₀,hb₀⟩ := ((Finset.range N).finite_toSet.image b).bddAbove
  refine ⟨max B b₀,fun k x hx => ?_⟩
  by_cases hk : N ≤ k
  · exact (hN k hk x hx).trans (le_max_left _ _)
  · exact (hb k (mem_image_of_mem _ (ball_subset_closedBall hx))).trans
      ((hb₀ (mem_image_of_mem b (Finset.mem_range.mpr (lt_of_not_ge hk)))).trans (le_max_right _ _))

open Filter Real
-- regularityFromSections profileTubeBound
private theorem criticalRadialData (hn : 0<n) {e : Space n} (hen : ‖e‖=1)
    {u : Space n → ℝ} {Ω : Set (Space n)} {L : NNReal} (lip : LipschitzWith L u)
    (cv : ConvexOn ℝ univ u) (op : IsOpen Ω) (hb : ball e 1 ⊆ Ω) (ma : globalAlexandrov u Ω)
    {α : ℝ} (pα : 0<α) (sα : α<1) (bad : ¬tangentialSections e u α) :
    ∃ (r : ℝ) (h : ℕ → ℝ) (a d : ℕ → Space n) (A : ℕ → Space n ≃L[ℝ] Space n) (v : Space n),
      let w (k : ℕ) := profile u (a k) (h k) (A k)
      0<r ∧ (∀ k, 0<h k ∧ h k<1) ∧ Tendsto h atTop (nhds 0) ∧
      ‖v‖=1 ∧ Tendsto d atTop (nhds v) ∧ (∀ k, ‖d k‖=1) ∧
      (∀ k, ball 0 r ⊆ {z | w k z<1}) ∧ (∀ k, {z | w k z<1} ⊆ closedBall 0 (sqrt n)) ∧
      (∀ H : ℝ, 2≤H → ∀ᶠ k in atTop, ∀ t : ℝ, |t|≤r*H^(1/(1+α)) →
        w k (t • d k)+w k ((-t) • d k)≤2*H) ∧
      ∀ t : ℝ, ∃ Y : ℕ → Space n, (∀ᶠ k in atTop, Y k ∈ closure (A k '' Ω)) ∧
        Tendsto Y atTop (nhds (t • v)) := by
  let r := ((1/2:ℝ)^(n+1))/(2*n)
  let c (k : ℕ) := (1:ℝ)/(k+1)
  have hr : 0<r := by dsimp [r]; positivity
  obtain ⟨h,a,x,A,_,_,lim,_,_,_,_,hs⟩ :=
    criticalProfiles hn lip cv op ⟨e,hb (mem_ball_self zero_lt_one)⟩ ma pα bad
  let d (k : ℕ) := ‖A k (x k)‖⁻¹ • A k (x k)
  have size (k : ℕ) : r≤‖A k (x k)‖ := (hs k).2.2.2.2.1
  have dn (k : ℕ) : ‖d k‖=1 := by
    have hpos := hr.trans_le (size k); simp [d,norm_smul,hpos.ne']
  obtain ⟨v,hv,φ,step,dir⟩ := (isCompact_sphere (0:Space n) 1).tendsto_subseq
    (x:=d) (fun k => by simp [mem_sphere,dn k])
  have c0 : Tendsto c atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lines := asymptoticTangentLine hen hb pα sα hr (fun k => (hs k).1)
    (fun k => (by dsimp [c]; positivity : 0<c k)) lim c0 (fun k => (hs k).2.2.1)
    (fun k => (hs k).2.2.2.1) size (fun k => (hs k).2.2.2.2.2.2.2.2.1 e hen)
  refine ⟨r,h ∘ φ,a ∘ φ,d ∘ φ,A ∘ φ,v,hr,fun k => ⟨(hs _).1,(hs _).2.1⟩,lim.comp step.tendsto_atTop,
    by simpa [mem_sphere] using hv,dir,fun k => dn _,fun k => (hs _).2.2.2.2.2.2.1,fun k => (hs _).2.2.2.2.2.2.2.1,?_,?_⟩
  · intro H hH
    have near : Tendsto (fun j => H*h (φ j)) atTop (nhds 0) := by simpa using (lim.comp step.tendsto_atTop).const_mul H
    filter_upwards [near.eventually (gt_mem_nhds zero_lt_one)] with k hk
    let j := φ k
    have good := (hs j).2.2.2.2.2.1 (H*h j) (mul_le_mul_of_nonneg_right hH (hs j).1.le) hk
    exact (criticalDirectionalGrowth (hs j).1 (by linarith : 0<H) hr (hs j).2.2.1 (hs j).2.2.2.1 (A j) (size j) good).2
  · intro t
    obtain ⟨Y,hY,close⟩ := lines t
    have dist := close.comp step.tendsto_atTop
    have tend := dir.const_smul t
    refine ⟨Y ∘ φ,step.tendsto_atTop.eventually hY,?_⟩
    apply tendsto_of_tendsto_of_dist tend
    simpa only [dist_eq_norm,Function.comp_def,d,norm_sub_rev (Y _)] using dist

private lemma affineProfileTilt {u : Space n → ℝ} {h r : ℝ} (ph : 0<h) (pr : 0<r)
    (a v : Space n) (A : Space n ≃L[ℝ] Space n) (sv : ∀ x, u 0+inner ℝ v x ≤ u x)
    (inside : ball 0 r ⊆ {z | profile u a h A z<1}) :
    ∃ b : Space n, ‖b‖≤4/r ∧ ∀ z, profile u v h A z=profile u a h A z+inner ℝ b z := by
  let J := A.symm.toLinearEquiv.toLinearMap
  let b := h⁻¹ • LinearMap.adjoint J (a-v)
  have eqn (z : Space n) : profile u v h A z=profile u a h A z+inner ℝ b z := by
    dsimp only [profile,tiltAtZero,b]
    rw [real_inner_smul_left,LinearMap.adjoint_inner_left,inner_sub_left]
    change _ = _+h⁻¹*(inner ℝ a (A.symm z)-inner ℝ v (A.symm z)); ring
  refine ⟨b,?_,eqn⟩
  have bound (z : Space n) (hz : z∈ball 0 r) : inner ℝ (-b) z ≤ 2*(1:ℝ) := by
    have nn : 0≤profile u v h A z := mul_nonneg (inv_nonneg.mpr ph.le) (by
      dsimp [tiltAtZero]; linarith only [sv (A.symm z)])
    rw [eqn] at nn
    have ubd : profile u a h A z < 1 := inside hz
    rw [inner_neg_left]; linarith only [nn,ubd]
  simpa only [norm_neg,mul_one] using normFromInnerBall pr one_pos bound

private lemma profileTubeLipschitz {w : ℕ → Space n → ℝ} {z : Space n} {r : ℝ} (pr : 0<r)
    (cv : ∀ j, ConvexOn ℝ univ (w j)) {B : ℝ} (absB : ∀ j, ∀ y ∈ ball z r, |w j y|≤B) :
    ∃ K : NNReal, ∀ j, LipschitzOnWith K (w j) (ball z (r/2)) := by
  refine ⟨(2*B/(r/2)).toNNReal,fun j => ?_⟩
  have H := ((cv j).subset (subset_univ _) (convex_ball _ _)).lipschitzOnWith_of_abs_le (half_pos pr) (absB j)
  simpa only [show r-r/2=r/2 by ring] using H

private lemma profileNameMass {Ω : Set (Space n)} {u : Space n → ℝ} (ma : globalAlexandrov u Ω)
    (a : Space n) {h : ℝ} (ph : 0<h) (A : Space n ≃L[ℝ] Space n) (E : Set (Space n)) (mE : MeasurableSet E) :
    let D := |A.symm.toLinearEquiv.toLinearMap.det| / h^((n:ℝ)/2)
    volume (subgradientImage (profile u a h A) E)=ofReal (D^2)*volume (E∩A '' Ω) := by
  have H := affineAlexandrovMeasure (tiltAlexandrov ma a) A.symm (inv_pos.mpr ph) mE
  have square : (h^((n:ℝ)/2))^2=h^n := by
    rw [←Real.rpow_two,←Real.rpow_mul ph.le,show (n:ℝ)/2*2=n by ring,Real.rpow_natCast]
  have domain : A '' Ω = A.symm ⁻¹' Ω := by ext x; exact A.toEquiv.image_eq_preimage_symm Ω ▸ Iff.rfl
  dsimp only; rw [domain,div_pow,square]
  change _=_
  convert H using 2 <;> first | rfl | (congr 1; simp [inv_pow,div_eq_inv_mul])

private lemma windowFromProfile {Ω : Set (Space n)} {u : Space n → ℝ} (op : IsOpen Ω) (cc : Convex ℝ Ω)
    (cv : ConvexOn ℝ univ u) (ma : globalAlexandrov u Ω)
    {h : ℕ → ℝ} (ph : ∀ j,0<h j) (a : ℕ → Space n) (A : ℕ → Space n ≃L[ℝ] Space n)
    {R M : ℝ} (pr : 0<R) (pm : 0<M)
    (outer : ∀ j, {z | profile u (a j) (h j) (A j) z<1} ⊆ closedBall 0 R)
    (jac : ∀ j, |(A j).symm.toLinearEquiv.toLinearMap.det|/(h j)^((n:ℝ)/2) ≤ M)
    {z : Space n} {Y : ℕ → Space n} (inS : ∀ᶠ j in atTop, Y j∈closure (A j '' Ω)) (tend : Tendsto Y atTop (nhds z)) :
    ∀ ρ : ℝ, 0<ρ → ∃ c : ℝ, 0<c ∧ ∀ᶠ j in atTop,
      c*(h j)^((n:ℝ)/2) ≤ (volume ((A j) ⁻¹' closedBall z ρ ∩ Ω)).toReal := by
  let B := (volume (ball (0:Space n) (1/(16*R)))).toReal
  have pb : 0<B := ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume ⟨_,mem_ball_self (by positivity)⟩) measure_ball_ne_top
  let D (j : ℕ) := |(A j).symm.toLinearEquiv.toLinearMap.det|/(h j)^((n:ℝ)/2)
  have pq j := Real.rpow_pos_of_pos (ph j) ((n:ℝ)/2)
  have pd (j : ℕ) : 0<D j := by
    apply div_pos _ (pq j)
    apply abs_pos.mpr
    simpa only [LinearMap.det_toMatrix] using ((A j).symm.toLinearEquiv.isUnit_det (Module.finBasis ℝ (Space n)) (Module.finBasis ℝ (Space n))).ne_zero
  have big (j : ℕ) := normalizedBallMass (profileConvex cv (a j) (ph j) (A j))
    (by simp [profile,tiltAtZero]) (pd j) pr (outer j) (profileNameMass ma (a j) (ph j) (A j))
  intro ρ pρ
  let θ := min (1/2:ℝ) (ρ/(2*(‖z‖+R+1)))
  have pt : 0<θ := lt_min (by norm_num) (div_pos pρ (by positivity))
  have st : θ≤1 := (min_le_left _ _).trans (by norm_num)
  have fit : dist ((1-θ) • z) z+θ*(R+1)<ρ := by
    rw [dist_eq_norm,show (1-θ) • z-z= (-θ) • z by module,norm_smul,norm_eq_abs,abs_neg,abs_of_pos pt]
    have small := (le_div_iff₀ (by positivity : 0<2*(‖z‖+R+1))).mp (min_le_right (1/2:ℝ) (ρ/(2*(‖z‖+R+1))))
    change θ*(2*(‖z‖+R+1)) ≤ ρ at small
    nlinarith only [small,pρ]
  have close := ((tend.const_smul (1-θ)).dist (tendsto_const_nhds (x:=z))).add_const (θ*(R+1))
  refine ⟨θ^n*B/M,by positivity,?_⟩
  filter_upwards [inS,close.eventually (gt_mem_nhds fit)] with j hj near
  exact normalizedWindow op cc (A j) (ph j) (pd j) pm pb (div_mul_cancel₀ _ (pq j).ne').symm (jac j)
    pt st hj near.le (big j)

private lemma eventualAxisGrowth {w : ℕ → Space n → ℝ} {d : ℕ → Space n} {v : Space n}
    (dir : Tendsto d atTop (nhds v)) (lip : ∀ t : ℝ, ∃ ρ : ℝ, 0<ρ ∧ ∃ K : NNReal, ∀ j,
      LipschitzOnWith K (w j) (ball (t • v) ρ))
    {r q : ℝ} (growth : ∀ H : ℝ, 2≤H → ∀ᶠ j in atTop, ∀ t : ℝ, |t|≤r*H^q →
      w j (t • d j)+w j ((-t) • d j)≤2*H)
    {H T : ℝ} (lh : 2≤H) (size : |T|≤r*H^q) :
    ∀ᶠ j in atTop, w j (T • v)+w j ((-T) • v) ≤ 2*H+1 := by
  have close (t : ℝ) : Tendsto (fun j => w j (t • v)-w j (t • d j)) atTop (nhds 0) := by
    obtain ⟨ρ,pρ,K,lk⟩ := lip t
    have td := dir.const_smul t
    have dl := (tendsto_const_nhds (x:=t • v)).dist td
    have lim : Tendsto (fun j => (K:ℝ)*dist (t • v) (t • d j)) atTop (nhds 0) := by
      simpa using dl.const_mul (K:ℝ)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) _ lim
    filter_upwards [td.eventually (ball_mem_nhds _ pρ)] with j hj
    simpa only [Real.dist_eq,Real.norm_eq_abs] using
      (lk j).dist_le_mul _ (mem_ball_self pρ) _ hj
  have H := (close T).add (close (-T))
  rw [add_zero] at H
  filter_upwards [H.eventually (gt_mem_nhds zero_lt_one),growth _ lh] with j hj hh
  linarith only [hj,hh T size]

private lemma subquadraticAxisImpossible {w : ℕ → Space n → ℝ} {v : Space n} (normv : ‖v‖=1)
    {r R α : ℝ} (pr : 0<r) (pR : 0<R) (pα : 0<α) (sα : α<1)
    (outer : ∀ j, {x | w j x<1} ⊆ closedBall 0 R)
    (growth : ∀ H : ℝ, 2≤H → ∀ T : ℝ, |T|≤r*H^(1/(1+α)) →
      ∀ᶠ j in atTop, w j (T • v)+w j ((-T) • v)≤2*H+1)
    (homog : ∀ T t : ℝ, t∈Icc (0:ℝ) 1 → Tendsto (fun j =>
      (w j ((t*T) • v)+w j ((-(t*T)) • v))-t^2*(w j (T • v)+w j ((-T) • v))) atTop (nhds 0)) : False := by
  let q := 1/(1+α)
  let X := R+1
  have px : 0<X := by dsimp [X]; positivity
  have p : 0<2*q-1 := by
    have H := (one_lt_div (by positivity : 0<1+α)).mpr (show 1+α<2 by linarith)
    dsimp only [q]; rw [mul_one_div]; linarith only [H]
  obtain ⟨H,lh,large⟩ := ((eventually_ge_atTop (2:ℝ)).and ((tendsto_rpow_atTop p).eventually_gt_atTop (4*X^2/r^2))).exists
  have ph : 0<H := by linarith only [lh]
  let T := r*H^q
  have pt : 0<T := mul_pos pr (Real.rpow_pos_of_pos ph q)
  have lhs : 4*X^2*H < T^2 := by
    have h := (div_lt_iff₀ (sq_pos_of_pos pr)).mp large
    have id : H^(2*q-1)*H=(H^q)^2 := by
      rw [← Real.rpow_two,←Real.rpow_mul ph.le,show q*2=2*q-1+1 by ring,Real.rpow_add ph,Real.rpow_one]
    dsimp [T]; rw [mul_pow,←id]; nlinarith only [mul_lt_mul_of_pos_right h ph]
  have xt : X<T := by
    by_contra! rev
    have sq := pow_le_pow_left₀ pt.le rev 2
    nlinarith only [sq,lhs,mul_nonneg (sq_nonneg X) (show 0≤4*H-1 by linarith only [lh])]
  let t := X/T
  have ht : t∈Icc (0:ℝ) 1 := ⟨(div_pos px pt).le,(div_le_one pt).mpr xt.le⟩
  have short : t^2*(2*H+1)<1 := by
    dsimp [t]; rw [div_pow,div_mul_eq_mul_div,div_lt_one (sq_pos_of_pos pt)]
    nlinarith only [lhs,mul_nonneg (sq_nonneg X) (show 0≤2*H-1 by linarith only [lh])]
  have g := growth H lh T (by simpa only [abs_of_pos pt] using (le_rfl : T≤T))
  have limit := homog T t ht
  have small := limit.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨j,hj,upper⟩ := (small.and g).exists
  have cancel : t*T=X := div_mul_cancel₀ _ pt.ne'
  rw [cancel] at hj
  have bound (z : Space n) (hz : R<‖z‖) : 1≤w j z := by
    by_contra! h
    have mem := outer j (show z∈{x | w j x<1} from h)
    exact hz.not_ge (by simpa [mem_closedBall] using mem)
  have h1 := bound (X • v) (by simp only [norm_smul,norm_eq_abs,abs_of_pos px,normv,mul_one]; dsimp [X]; linarith)
  have h2 := bound ((-X) • v) (by simp only [norm_smul,norm_eq_abs,abs_neg,abs_of_pos px,normv,mul_one]; dsimp [X]; linarith)
  have H' := (mul_le_mul_of_nonneg_left upper (sq_nonneg t)).trans_lt short
  linarith only [h1,h2,hj,H']

/-- From the global Alexandrov equation, a bad tangential scale would generate
a whole limiting tangential line. Its subquadratic growth is incompatible with
the quadratic scaling forced by the transport defect on every axial window. -/
private theorem tangentialFromGlobalMA {n : ℕ} (hn : 0<n) {e : Space n} (hen : ‖e‖=1)
    {Ω : Set (Space n)} {u : Space n → ℝ} {L : NNReal} (op : IsOpen Ω) (cc : Convex ℝ Ω)
    (ballIn : ball e 1 ⊆ Ω) (bd : Bornology.IsBounded Ω) (cv : ConvexOn ℝ univ u)
    (lip : LipschitzWith L u) (ma : globalAlexandrov u Ω) {α : ℝ} (pα : 0<α) (sα : α<1) :
    tangentialSections e u α := by
  by_contra bad
  have ne : Ω.Nonempty := ⟨e,ballIn (mem_ball_self zero_lt_one)⟩
  have origin : (0:Space n)∈closure Ω := by
    apply closure_mono ballIn
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_left,hen]
  obtain ⟨v,P,g,K,den,sv,canon,sel,contact,finite,push,⟨c,pc,lower⟩,_,vanish⟩ :=
    vanishingBoundaryDefect lip cv op ne cc bd origin ma
  let f := tiltAtZero u v
  have cf : Continuous f := (tiltConvex cv v).locallyLipschitz.continuous
  have f0 : f 0=0 := by simp [f,tiltAtZero]
  have posf (x) : 0≤f x := by dsimp [f,tiltAtZero]; linarith only [sv x]
  have gp : P =ᵐ[volume.restrict Ω] gradient f := ae_restrict_of_ae
    ((convexAEDifferentiable (tiltConvex cv v)).mono (fun x h => (uniqueContactSlope h (sel x)).symm))
  have mp : AEMeasurable P (volume.restrict Ω) := (show Measurable (gradient f) from
    (toDual ℝ (Space n)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).aemeasurable.congr gp.symm
  obtain ⟨r,h,a,d,A,axis,pr,pos,lim,normv,dir,dn,inside,outer,growth,line⟩ :=
    criticalRadialData hn hen lip cv op ballIn ma pα sα bad
  let R := sqrt n
  have pR : 0<R := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let w (j : ℕ) := profile u (a j) (h j) (A j)
  let F (j : ℕ) := profile u v (h j) (A j)
  have repr (j y) : F j y=f ((A j).symm y)/h j := by dsimp only [F,profile,f]; rw [div_eq_inv_mul]
  have cw (j) : ConvexOn ℝ univ (w j) := profileConvex cv _ (pos j).1 _
  have cF (j) : ConvexOn ℝ univ (F j) := profileConvex cv _ (pos j).1 _
  have w0 (j) : w j 0=0 := by simp [w,profile,tiltAtZero]
  have tube (t : ℝ) : ∃ B : ℝ, ∀ j, ∀ y∈ball (t • axis) (r/4), |w j y|≤B :=
    profileTubeBound pr (by positivity : 0<1/(1+α)) dir normv dn cw w0 inside growth t
  choose b smallb affine using fun j => affineProfileTilt (pos j).1 pr (a j) v (A j) sv (inside j)
  have tubeF (t : ℝ) : ∃ B : ℝ, ∀ j, ∀ y∈ball (t • axis) (r/4), |F j y|≤B := by
    obtain ⟨C,cb⟩ := tube t
    refine ⟨C+(4/r)*(|t|+r/4),?_⟩
    intro j y hy
    have yn : ‖y‖ ≤ |t|+r/4 := by
      have triangle := dist_triangle y (t • axis) 0
      simp only [dist_zero_right,norm_smul,norm_eq_abs,normv,mul_one] at triangle
      change dist y (t • axis)<r/4 at hy
      linarith only [triangle,hy]
    change |profile u v (h j) (A j) y|≤_
    rw [affine j y]
    exact (abs_add_le _ _).trans (add_le_add (cb j y hy) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (smallb j) yn (norm_nonneg _) (by positivity))))
  have reprPos (j) : 0<h j := (pos j).1
  let M := (4/r)^n*(volume (ball (0:Space n) 1)).toReal/c+1
  have pm : 0<M := by dsimp [M]; positivity
  have jac (j) : |(A j).symm.toLinearEquiv.toLinearMap.det|/(h j)^((n:ℝ)/2) ≤ M := by
    apply (sectionJacobianBound (a := a j) bd sv sel mp push pr (pos j).1 pc (lower _ (pos j).1 (pos j).2.le) (A j) ?_).trans
    · dsimp [M]; linarith
    · intro z hz
      have ins : w j z<1 := inside j hz
      rw [show w j z=(u ((A j).symm z)-inner ℝ (a j) ((A j).symm z)-u 0)/h j by dsimp [w,profile,tiltAtZero]; ring,
        div_lt_one (pos j).1] at ins
      linarith only [ins]
  have axisLimit (T t : ℝ) (ht : t∈Icc (0:ℝ) 1) : Tendsto (fun j =>
      F j (t • (T • axis))-t^2*F j (T • axis)) atTop (nhds 0) := by
    obtain ⟨Y,inS,tend⟩ := line T
    have window := windowFromProfile op cc cv ma reprPos a A pR pm outer jac inS tend
    obtain ⟨B,hB⟩ := tubeF (2*T)
    obtain ⟨B1,c1⟩ := tubeF T
    obtain ⟨B2,c2⟩ := tubeF (t*T)
    obtain ⟨K1,l1⟩ := profileTubeLipschitz (show 0<r/4 by positivity) cF c1
    obtain ⟨K2,l2⟩ := profileTubeLipschitz (show 0<r/4 by positivity) cF c2
    let k := max K1 K2
    have radius : 0<r/4/2 := by positivity
    apply axialScalingError ne op bd cc origin cf f0 posf sel canon contact mp finite vanish reprPos lim A (T • axis) ht
      radius k F repr (fun j => (l1 j).weaken (le_max_left _ _)) ?_ (B := |B|+1) (by positivity) ?_ window
    · simpa only [smul_smul] using (fun j => (l2 j).weaken (le_max_right K1 K2))
    · intro j y hy
      have mem : (2:ℝ) • y ∈ ball ((2*T) • axis) (r/4) := by
        change dist ((2:ℝ) • y) ((2*T) • axis)<r/4
        rw [←smul_smul,dist_eq_norm,←smul_sub,norm_smul,norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),←dist_eq_norm]
        change dist y (T • axis)<r/4/2 at hy; linarith
      exact (le_abs_self _).trans ((hB j _ mem).trans (by linarith only [le_abs_self B]))
  apply subquadraticAxisImpossible normv pr pR pα sα outer ?_ ?_
  · intro H hH T hT
    apply eventualAxisGrowth dir ?_ growth hH hT
    intro t
    obtain ⟨B,hB⟩ := tube t
    obtain ⟨k,lk⟩ := profileTubeLipschitz (show 0<r/4 by positivity) cw hB
    exact ⟨_,by positivity,k,lk⟩
  · intro T t ht
    have ev (j : ℕ) (z : Space n) : F j z+F j (-z)=w j z+w j (-z) := by
      dsimp only [F,w]; rw [affine j z,affine j (-z),inner_neg_right]; ring
    have sums := (axisLimit T t ht).add (axisLimit (-T) t ht)
    rw [add_zero] at sums
    apply sums.congr (fun j => ?_)
    calc
      _ = (F j ((t*T) • axis)+F j (-((t*T) • axis)))-t^2*(F j (T • axis)+F j (-(T • axis))) := by
        simp only [smul_neg,smul_smul,neg_smul,mul_neg]; ring
      _ = _ := by rw [ev,ev]; simp only [neg_smul,w]

end TangentialRegularity

theorem OMA.solution : type_of% @OMA.S_mo_136437.main := by
  intro n e Ω u hn he op cc hb _ bound cv lip ma α pα sα
  obtain ⟨L,lip⟩ := lip
  have bd : Bornology.IsBounded Ω := (Metric.isBounded_iff_subset_ball (0:OMA.S_mo_136437.Space n)).mpr bound
  exact TangentialRegularity.regularityFromSections lip.continuous cv pα
    (TangentialRegularity.tangentialFromGlobalMA (by omega) he op cc hb bd cv lip ma pα sα)
