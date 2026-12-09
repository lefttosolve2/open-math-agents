import OMAStatements.S_mo_471978
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section

namespace MO471978Proof

open scoped Manifold ContDiff
open MeasureTheory Set Filter Topology OMA.S_mo_471978

universe u

/-! ### Section 1: The smooth closed 4-torus `Tor4.{u}` and its flat frame -/

abbrev Euc4 : Type := EuclideanSpace ℝ (Fin 4)

def twoPi : ℝ := 2 * Real.pi

lemma twoPi_pos : 0 < twoPi := by unfold twoPi; positivity

instance : Fact (0 < twoPi) := ⟨twoPi_pos⟩

abbrev Tor4Base : Type := Fin 4 → AddCircle twoPi

structure Tor4 : Type u where
  val : Tor4Base

def torEquiv : Tor4.{u} ≃ Tor4Base where
  toFun p := p.val
  invFun q := ⟨q⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl

instance : TopologicalSpace Tor4.{u} := TopologicalSpace.induced torEquiv inferInstance

lemma isInducing_torEquiv : Topology.IsInducing (torEquiv : Tor4.{u} → Tor4Base) := ⟨rfl⟩

def torHomeo : Tor4.{u} ≃ₜ Tor4Base :=
  { torEquiv with
    continuous_toFun := isInducing_torEquiv.continuous
    continuous_invFun := isInducing_torEquiv.continuous_iff.mpr continuous_id }

instance : T2Space Tor4.{u} := by
  have hc_t2 : T2Space (AddCircle twoPi) := by
    refine ⟨fun x y hxy => ?_⟩
    induction x using QuotientAddGroup.induction_on with | H a =>
    induction y using QuotientAddGroup.induction_on with | H b =>
    let q : ℝ := (a - b) / twoPi
    let m : ℤ := Int.floor q
    have hmk : ∀ s t : ℝ,
        (QuotientAddGroup.mk s : AddCircle twoPi) = QuotientAddGroup.mk t ↔
          ∃ k : ℤ, s - t = (k : ℝ) * twoPi := fun s t => by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨k, hk⟩; rw [zsmul_eq_mul] at hk; exact ⟨-k, by push_cast; linarith⟩
      · rintro ⟨k, hk⟩; exact ⟨-k, by rw [zsmul_eq_mul]; push_cast; linarith⟩
    have hlo : (m : ℝ) < q := lt_of_le_of_ne (Int.floor_le q) fun heq => hxy <|
      (hmk a b).mpr ⟨m, by
        have := (eq_div_iff twoPi_pos.ne').mp heq; linarith⟩
    have hhi : q < (m : ℝ) + 1 := Int.lt_floor_add_one q
    let ε : ℝ := min (q - (m : ℝ)) ((m : ℝ) + 1 - q) * Real.pi
    have hε : 0 < ε := mul_pos (lt_min (by linarith) (by linarith)) Real.pi_pos
    let mkC : ℝ → AddCircle twoPi := QuotientAddGroup.mk
    have hopen : IsOpenMap mkC := QuotientAddGroup.isOpenMap_coe
    refine ⟨mkC '' Ioo (a - ε) (a + ε), mkC '' Ioo (b - ε) (b + ε),
      hopen _ isOpen_Ioo, hopen _ isOpen_Ioo,
      ⟨a, ⟨by linarith, by linarith⟩, rfl⟩, ⟨b, ⟨by linarith, by linarith⟩, rfl⟩,
      Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    obtain ⟨k, hk⟩ := (hmk u v).mp heq.symm
    have hε1 : ε ≤ (q - (m : ℝ)) * Real.pi :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) Real.pi_pos.le
    have hε2 : ε ≤ ((m : ℝ) + 1 - q) * Real.pi :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) Real.pi_pos.le
    have hqab : a - b = q * twoPi := by have := twoPi_pos.ne'; dsimp [q]; field_simp
    have huv : |(u - v) - (a - b)| < 2 * ε := by
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    have hk_gt : (m : ℝ) * twoPi < (k : ℝ) * twoPi := by
      unfold twoPi at hqab hk ⊢; linarith [(abs_lt.mp huv).1, hε1]
    have hk_lt : (k : ℝ) * twoPi < ((m : ℝ) + 1) * twoPi := by
      unfold twoPi at hqab hk ⊢; linarith [(abs_lt.mp huv).2, hε2]
    have hm_lt_k : m < k := by
      exact_mod_cast (mul_lt_mul_iff_left₀ twoPi_pos).mp hk_gt
    have hk_lt_m1 : k < m + 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ twoPi_pos).mp hk_lt
    omega
  exact @Homeomorph.t2Space _ _ _ _ (@Pi.t2Space _ _ _ fun _ => hc_t2) torHomeo.symm
instance : SecondCountableTopology Tor4.{u} := torHomeo.secondCountableTopology
instance : Nonempty Tor4.{u} := ⟨⟨0⟩⟩

def torProj (x : Euc4) : Tor4.{u} :=
  ⟨fun i => QuotientAddGroup.mk (x.ofLp i)⟩

lemma continuous_torProj : Continuous (torProj : Euc4 → Tor4.{u}) := by
  refine isInducing_torEquiv.continuous_iff.mpr (continuous_pi fun i => ?_)
  exact continuous_quotient_mk'.comp ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous)

lemma circle_mk_eq_iff {a b : ℝ} :
    (QuotientAddGroup.mk a : AddCircle twoPi) = QuotientAddGroup.mk b ↔
      ∃ k : ℤ, a - b = (k : ℝ) * twoPi := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; rw [zsmul_eq_mul] at hk; exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨-k, by rw [zsmul_eq_mul]; push_cast; linarith⟩

lemma torProj_eq_iff {x y : Euc4} :
    (torProj x : Tor4.{u}) = torProj y ↔
      ∀ i : Fin 4, ∃ k : ℤ, x.ofLp i - y.ofLp i = (k : ℝ) * twoPi := by
  simp only [torProj, Tor4.mk.injEq, funext_iff]
  exact forall_congr' fun _ => circle_mk_eq_iff

/-- Coordinate reduction of `t : ℝ` into `[c - π, c + π)` modulo `2π`. -/
def modShift (c t : ℝ) : ℝ :=
  c - Real.pi + Int.fract ((t - (c - Real.pi)) / twoPi) * twoPi

lemma modShift_mem_Ico (c t : ℝ) : modShift c t ∈ Ico (c - Real.pi) (c + Real.pi) := by
  have hp : 0 < twoPi := twoPi_pos
  refine ⟨?_, ?_⟩
  · unfold modShift
    have h0 : 0 ≤ Int.fract ((t - (c - Real.pi)) / twoPi) * twoPi :=
      mul_nonneg (Int.fract_nonneg _) hp.le
    linarith
  · unfold modShift
    have h1 : Int.fract ((t - (c - Real.pi)) / twoPi) * twoPi < 1 * twoPi :=
      mul_lt_mul_of_pos_right (Int.fract_lt_one _) hp
    have h2 : twoPi = 2 * Real.pi := rfl
    linarith

lemma modShift_sub_eq_zmul (c t : ℝ) :
    ∃ k : ℤ, modShift c t - t = (k : ℝ) * twoPi := by
  have hp : twoPi ≠ 0 := twoPi_pos.ne'
  refine ⟨-Int.floor ((t - (c - Real.pi)) / twoPi), ?_⟩
  unfold modShift Int.fract
  push_cast
  field_simp
  ring

lemma modShift_eq_of_zmul (c t : ℝ) (k : ℤ) :
    modShift c (t + (k : ℝ) * twoPi) = modShift c t := by
  have hp : twoPi ≠ 0 := twoPi_pos.ne'
  unfold modShift
  have h : (t + (k : ℝ) * twoPi - (c - Real.pi)) / twoPi =
      (t - (c - Real.pi)) / twoPi + (k : ℝ) := by field_simp; ring
  rw [h, Int.fract_add_intCast]

lemma modShift_eq_self {c t : ℝ} (h1 : c - Real.pi ≤ t) (h2 : t < c + Real.pi) :
    modShift c t = t := by
  have hp : 0 < twoPi := twoPi_pos
  unfold modShift
  have h0 : 0 ≤ (t - (c - Real.pi)) / twoPi := div_nonneg (by linarith) hp.le
  have hlt : (t - (c - Real.pi)) / twoPi < 1 :=
    (div_lt_one hp).mpr (by unfold twoPi; linarith)
  rw [Int.fract_eq_iff.mpr ⟨h0, hlt, ⟨0, by simp⟩⟩, div_mul_cancel₀ _ hp.ne']
  ring

lemma continuousAt_modShift {c t : ℝ} (h1 : c - Real.pi < t) (h2 : t < c + Real.pi) :
    ContinuousAt (modShift c) t :=
  continuousAt_id.congr <| Filter.eventually_of_mem (Ioo_mem_nhds h1 h2) fun _ hs =>
    (modShift_eq_self hs.1.le hs.2).symm

/-- Well-defined lift `AddCircle (2π) → ℝ` landing in `[c - π, c + π)`. -/
def circleLift (c : ℝ) : AddCircle twoPi → ℝ :=
  Quotient.lift (modShift c) fun a b hab => by
    have hq : (QuotientAddGroup.mk a : AddCircle twoPi) = QuotientAddGroup.mk b :=
      Quotient.sound hab
    obtain ⟨k, hk⟩ := circle_mk_eq_iff.mp hq
    have hab' : a = b + (k : ℝ) * twoPi := by linarith
    rw [hab', modShift_eq_of_zmul]

def openCube (a : Euc4) : Set Euc4 :=
  {x | ∀ i : Fin 4, |x.ofLp i - a.ofLp i| < Real.pi}

lemma isOpen_openCube (a : Euc4) : IsOpen (openCube a) := by
  classical
  have h : openCube a = ⋂ i : Fin 4,
      {x : Euc4 | |x.ofLp i - a.ofLp i| < Real.pi} := by ext x; simp [openCube]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  exact (((continuous_apply i).comp
    (EuclideanSpace.equiv (Fin 4) ℝ).continuous).sub continuous_const).abs

lemma self_mem_openCube (a : Euc4) : a ∈ openCube a := by
  intro i; simp [Real.pi_pos]

def torLift (a : Euc4) (p : Tor4.{u}) : Euc4 :=
  WithLp.toLp 2 fun i => circleLift (a.ofLp i) (p.val i)

lemma torLift_torProj_of_mem {a x : Euc4} (hx : x ∈ openCube a) :
    torLift a (torProj x) = x := by
  ext i
  have hi := abs_lt.mp (hx i)
  exact modShift_eq_self (by linarith) (by linarith)

lemma torProj_torLift (a : Euc4) (p : Tor4.{u}) : torProj (torLift a p) = p := by
  cases p with | mk q =>
  simp only [torProj, torLift, Tor4.mk.injEq]
  ext i
  induction q i using QuotientAddGroup.induction_on with | H t =>
  change (QuotientAddGroup.mk (modShift (a.ofLp i) t) : AddCircle twoPi) = QuotientAddGroup.mk t
  obtain ⟨k, hk⟩ := modShift_sub_eq_zmul (a.ofLp i) t
  exact circle_mk_eq_iff.mpr ⟨k, hk⟩

instance : CompactSpace Tor4.{u} := by
  refine ⟨?_⟩
  let K : Set Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ) ⁻¹'
    (Set.pi Set.univ fun _ : Fin 4 => Icc (-Real.pi) Real.pi)
  have hK : IsCompact K := (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsurj : (torProj : Euc4 → Tor4.{u}) '' K = Set.univ := by
    ext p; refine ⟨fun _ => trivial, fun _ => ⟨torLift 0 p, fun i _ => ?_, torProj_torLift 0 p⟩⟩
    cases p with | mk q =>
    have hm : circleLift 0 (q i) ∈ Ico (0 - Real.pi) (0 + Real.pi) := by
      induction q i using QuotientAddGroup.induction_on with | H t =>
      exact modShift_mem_Ico 0 t
    change circleLift 0 (q i) ∈ Icc (-Real.pi) Real.pi
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  rw [← hsurj]
  exact hK.image continuous_torProj

lemma isOpen_circle_image {s : Set ℝ} (hs : IsOpen s) :
    IsOpen ((QuotientAddGroup.mk : ℝ → AddCircle twoPi) '' s) :=
  QuotientAddGroup.isOpenMap_coe _ hs

lemma isOpen_torProj_openCube (a : Euc4) : IsOpen ((torProj : Euc4 → Tor4.{u}) '' openCube a) := by
  rw [isInducing_torEquiv.isOpen_iff]
  refine ⟨Set.pi Set.univ fun i =>
    (QuotientAddGroup.mk : ℝ → AddCircle twoPi) '' Ioo (a.ofLp i - Real.pi) (a.ofLp i + Real.pi),
    isOpen_set_pi finite_univ fun _ _ => isOpen_circle_image isOpen_Ioo, ?_⟩
  ext p
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_image, torEquiv]
  constructor
  · intro h
    choose t ht htp using h
    refine ⟨WithLp.toLp 2 t, fun i => abs_lt.mpr ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩, ?_⟩
    cases p; simp only [torProj, Tor4.mk.injEq]; ext i; exact htp i
  · rintro ⟨x, hx, rfl⟩ i
    have hi := abs_lt.mp (hx i)
    exact ⟨x.ofLp i, ⟨by linarith, by linarith⟩, rfl⟩

lemma isOpenMap_torProj : IsOpenMap (torProj : Euc4 → Tor4.{u}) := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let r := min δ Real.pi
  have hr : 0 < r := lt_min hδ Real.pi_pos
  let W : Set Euc4 := {y | ∀ i : Fin 4, |y.ofLp i - x.ofLp i| < r / 3}
  have hWsub : W ⊆ U := fun y hy => hball <| by
    rw [Metric.mem_ball, EuclideanSpace.dist_eq]
    have hdeq : √(∑ i : Fin 4, dist (y.ofLp i) (x.ofLp i) ^ 2) =
        √(∑ i : Fin 4, (y.ofLp i - x.ofLp i) ^ 2) := by
      congr 2; ext i; rw [Real.dist_eq, sq_abs]
    rw [hdeq]
    have hr3 : 0 < r / 3 := by linarith
    have hsum : ∑ i : Fin 4, (y.ofLp i - x.ofLp i) ^ 2 ≤ 4 * (r / 3) ^ 2 := by
      calc ∑ i : Fin 4, (y.ofLp i - x.ofLp i) ^ 2
          ≤ ∑ _i : Fin 4, (r / 3) ^ 2 := Finset.sum_le_sum fun i _ =>
              sq_le_sq.mpr (by rw [abs_of_pos hr3]; exact (hy i).le)
        _ = 4 * (r / 3) ^ 2 := by norm_num
    have hsq : √(∑ i : Fin 4, (y.ofLp i - x.ofLp i) ^ 2) ≤ 2 * r / 3 := by
      calc √(∑ i : Fin 4, (y.ofLp i - x.ofLp i) ^ 2)
          ≤ √((2 * r / 3) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * r / 3 := Real.sqrt_sq (by linarith)
    have hrδ : r ≤ δ := min_le_left δ Real.pi
    linarith [hr]
  exact ⟨torProj '' W, Set.image_mono hWsub, by
    rw [isInducing_torEquiv.isOpen_iff]
    refine ⟨Set.pi Set.univ fun i =>
      (QuotientAddGroup.mk : ℝ → AddCircle twoPi) '' Ioo (x.ofLp i - r / 3) (x.ofLp i + r / 3),
      isOpen_set_pi finite_univ fun _ _ => isOpen_circle_image isOpen_Ioo, ?_⟩
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_image, torEquiv]
    constructor
    · intro h; choose t ht htp using h
      refine ⟨WithLp.toLp 2 t, fun i => abs_lt.mpr ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩, ?_⟩
      cases p; simp only [torProj, Tor4.mk.injEq]; ext i; exact htp i
    · rintro ⟨y, hy, rfl⟩ i
      have hi := abs_lt.mp (hy i)
      exact ⟨y.ofLp i, ⟨by linarith, by linarith⟩, rfl⟩,
    ⟨x, fun _ => by simp; linarith, rfl⟩⟩

def torChart (a : Euc4) : OpenPartialHomeomorph Tor4.{u} Euc4 where
  toFun := torLift a
  invFun := torProj
  source := (torProj : Euc4 → Tor4.{u}) '' openCube a
  target := openCube a
  map_source' := by rintro _ ⟨x, hx, rfl⟩; rwa [torLift_torProj_of_mem hx]
  map_target' := fun x hx => ⟨x, hx, rfl⟩
  left_inv' := fun p _ => torProj_torLift a p
  right_inv' := fun x hx => torLift_torProj_of_mem hx
  open_source := isOpen_torProj_openCube a
  open_target := isOpen_openCube a
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun ⟨p, hp⟩ => ?_
    obtain ⟨x, hx, rfl⟩ := hp
    refine ContinuousAt.comp (g := torLift a) ?_ continuousAt_subtype_val

    have hcomp : ContinuousAt (torLift a ∘ (torProj : Euc4 → Tor4.{u})) x := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.continuousAt.comp ?_
      refine continuousAt_pi.mpr fun i => ?_
      have hi := abs_lt.mp (hx i)
      exact (continuousAt_modShift (by linarith) (by linarith)).comp
        (((continuous_apply i).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).continuousAt)

    rw [ContinuousAt]
    have himg : Filter.map (torProj : Euc4 → Tor4.{u}) (𝓝 x) = 𝓝 (torProj x) :=
      ((isOpenMap_torProj.nhds_le x).antisymm continuous_torProj.continuousAt.tendsto).symm
    rw [← himg, Filter.tendsto_map'_iff]
    exact hcomp.tendsto
  continuousOn_invFun := continuous_torProj.continuousOn

lemma torChart_transition_locally_translation (a b : Euc4) {x : Euc4}
    (hx : x ∈ (torChart.{u} a).symm ⁻¹' (torChart.{u} b).source ∩ (torChart.{u} a).target) :
    ∃ v : Euc4, (∀ i, ∃ k : ℤ, v.ofLp i = (k : ℝ) * twoPi) ∧
      ∀ᶠ y in 𝓝 x, torLift.{u} b (torProj.{u} y) = y + v := by
  let z := torLift.{u} b (torProj.{u} x)
  have hz : z ∈ openCube b := (torChart.{u} b).map_source hx.1
  have hproj : (torProj z : Tor4.{u}) = torProj x := torProj_torLift b (torProj x)
  have hdiff := torProj_eq_iff.mp hproj
  choose k hk using hdiff
  refine ⟨z - x, fun i => ⟨k i, hk i⟩, ?_⟩
  have hcont : ContinuousAt (fun y : Euc4 => y + (z - x)) x :=
    continuousAt_id.add continuousAt_const
  have hmem : ∀ᶠ y in 𝓝 x, y + (z - x) ∈ openCube b :=
    hcont.preimage_mem_nhds ((isOpen_openCube b).mem_nhds (by simp [hz]))
  filter_upwards [hmem] with y hy
  have hpy : (torProj (y + (z - x)) : Tor4.{u}) = torProj y :=
    torProj_eq_iff.mpr fun i => ⟨k i, by
      change y.ofLp i + (z.ofLp i - x.ofLp i) - y.ofLp i = (k i : ℝ) * twoPi
      linarith [hk i]⟩
  exact (congrArg (torLift b) hpy).symm.trans (torLift_torProj_of_mem hy)

def repZero (p : Tor4.{u}) : Euc4 := torLift 0 p

instance : ChartedSpace Euc4 Tor4.{u} where
  atlas := Set.range torChart.{u}
  chartAt p := torChart.{u} (repZero p)
  mem_chart_source p := ⟨repZero p, self_mem_openCube _, torProj_torLift 0 p⟩
  chart_mem_atlas p := ⟨repZero p, rfl⟩

instance : ConnectedSpace Tor4.{u} := by
  have hsurj : Function.Surjective (torProj : Euc4 → Tor4.{u}) :=
    fun p => ⟨torLift 0 p, torProj_torLift 0 p⟩
  exact hsurj.connectedSpace continuous_torProj

instance : IsManifold (𝓡 4) ∞ Tor4.{u} where
  compatible := by
    intro e₁ e₂ he₁ he₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · obtain ⟨a, rfl⟩ := he₁; obtain ⟨b, rfl⟩ := he₂
      intro x hx
      have hx' : x ∈ (torChart.{u} a).symm ⁻¹' (torChart.{u} b).source ∩ (torChart.{u} a).target := by
        simpa [OpenPartialHomeomorph.trans_source, Set.inter_comm] using hx.1
      obtain ⟨v, _, hfv⟩ := torChart_transition_locally_translation.{u} a b hx'
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hfv).contDiffWithinAt
    · obtain ⟨a, rfl⟩ := he₁; obtain ⟨b, rfl⟩ := he₂
      intro x hx
      have hx' : x ∈ (torChart.{u} b).symm ⁻¹' (torChart.{u} a).source ∩ (torChart.{u} b).target := by
        simpa [OpenPartialHomeomorph.trans_target, Set.inter_comm] using hx.1
      obtain ⟨v, _, hfv⟩ := torChart_transition_locally_translation.{u} b a hx'
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hfv).contDiffWithinAt

/-- Canonical flat-torus tangent trivialization `TangentSpace (𝓡 4) p ≃L[ℝ] Euc4`. -/
def torTangentToEuc (p : Tor4.{u}) : TangentSpace (𝓡 4) p →L[ℝ] Euc4 :=
  mfderiv (𝓡 4) (𝓡 4) (chartAt Euc4 p) p

lemma torTangentToEuc_coordVec {e : OpenPartialHomeomorph Tor4.{u} Euc4}
    (he : e ∈ atlas Euc4 Tor4.{u}) {x : Euc4} (hx : x ∈ e.target) (i : Fin 4) :
    torTangentToEuc (e.symm x) (coordVec 4 e x i) = EuclideanSpace.single i (1 : ℝ) := by
  obtain ⟨a, rfl⟩ := he
  let p : Tor4.{u} := torProj.{u} x
  let b : Euc4 := repZero.{u} p
  have hch : chartAt Euc4 p = torChart.{u} b := rfl
  have hy : b ∈ openCube b := self_mem_openCube b
  have hp : torProj.{u} x = torProj.{u} b := (torProj_torLift.{u} 0 p).symm
  have hinv : (mfderiv (𝓡 4) (𝓡 4) (chartAt Euc4 p) p).comp
      (mfderiv (𝓡 4) (𝓡 4) (torChart.{u} a).symm x) = ContinuousLinearMap.id ℝ Euc4 := by
    have hsrc : torProj.{u} x ∈ (torChart.{u} b).source := ⟨b, hy, hp.symm⟩
    obtain ⟨v, _, hfv⟩ := torChart_transition_locally_translation.{u} (a := a) (b := b) ⟨hsrc, hx⟩
    have hcomp : ∀ᶠ z in 𝓝 x, ((chartAt Euc4 p) ∘ (torChart.{u} a).symm) z = z + v := hfv
    have hmem : torChart.{u} a ∈ atlas Euc4 Tor4.{u} := ⟨a, rfl⟩
    have hmd1 : MDifferentiableAt (𝓡 4) (𝓡 4) (torChart.{u} a).symm x :=
      mdifferentiableAt_atlas_symm hmem hx
    have hmd2 : MDifferentiableAt (𝓡 4) (𝓡 4) (chartAt Euc4 p) p :=
      mdifferentiableAt_atlas (chart_mem_atlas Euc4 p) (mem_chart_source Euc4 p)
    have hmc : (mfderiv (𝓡 4) (𝓡 4) (chartAt Euc4 p) ((torChart.{u} a).symm x)).comp
        (mfderiv (𝓡 4) (𝓡 4) (torChart.{u} a).symm x) =
        mfderiv (𝓡 4) (𝓡 4) (chartAt Euc4 p ∘ (torChart.{u} a).symm) x :=
      (mfderiv_comp x hmd2 hmd1).symm
    change (mfderiv (𝓡 4) (𝓡 4) (chartAt Euc4 p) ((torChart.{u} a).symm x)).comp
      (mfderiv (𝓡 4) (𝓡 4) (torChart.{u} a).symm x) = ContinuousLinearMap.id ℝ Euc4
    have hfd : HasFDerivAt (fun z : Euc4 => z + v) (ContinuousLinearMap.id ℝ Euc4) x :=
      (hasFDerivAt_id x).add_const v
    rw [hmc, Filter.EventuallyEq.mfderiv_eq hcomp, mfderiv_eq_fderiv, hfd.fderiv]
  exact DFunLike.congr_fun hinv (EuclideanSpace.single i (1 : ℝ))

lemma torTangentToEuc_injective (p : Tor4.{u}) : Function.Injective (torTangentToEuc p) := by
  intro v w hvw
  have hinv : (mfderiv (𝓡 4) (𝓡 4) (chartAt Euc4 p).symm (chartAt Euc4 p p)).comp
      (mfderiv (𝓡 4) (𝓡 4) (chartAt Euc4 p) p) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) p) := by
    have hsrc : p ∈ (chartAt Euc4 p).source := mem_chart_source Euc4 p
    have hev : ∀ᶠ q in 𝓝 p, ((chartAt Euc4 p).symm ∘ chartAt Euc4 p) q = id q := by
      filter_upwards [(chartAt Euc4 p).open_source.mem_nhds hsrc] with q hq
      exact (chartAt Euc4 p).left_inv hq
    have hmd1 : MDifferentiableAt (𝓡 4) (𝓡 4) (chartAt Euc4 p) p :=
      mdifferentiableAt_atlas (chart_mem_atlas Euc4 p) hsrc
    have hmd2 : MDifferentiableAt (𝓡 4) (𝓡 4) (chartAt Euc4 p).symm (chartAt Euc4 p p) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas Euc4 p) ((chartAt Euc4 p).map_source hsrc)
    rw [← mfderiv_comp p hmd2 hmd1, Filter.EventuallyEq.mfderiv_eq hev, mfderiv_id]
  have hL : ∀ u : TangentSpace (𝓡 4) p,
      mfderiv (𝓡 4) (𝓡 4) (chartAt Euc4 p).symm (chartAt Euc4 p p) (torTangentToEuc p u) = u :=
    fun u => DFunLike.congr_fun hinv u
  exact (hL v).symm.trans ((congrArg
    (mfderiv (𝓡 4) (𝓡 4) (chartAt Euc4 p).symm (chartAt Euc4 p p)) hvw).trans (hL w))

/-- Conformal Riemannian metric `F(x) · g_eucl` on `Tor4.{u}` from a `2π`-periodic scalar `F`. -/
def conformalMetric (F : Euc4 → ℝ) : MetricField 4 Tor4.{u} := fun p =>
  { toFun := fun v =>
      { toFun := fun w => F (repZero p) * @inner ℝ Euc4 _ (torTangentToEuc p v) (torTangentToEuc p w)
        map_add' := fun w₁ w₂ => by rw [map_add, inner_add_right, mul_add]
        map_smul' := fun c w => by simp [inner_smul_right]; ring }
    map_add' := fun v₁ v₂ => by ext w; simp [inner_add_left, mul_add]
    map_smul' := fun c v => by ext w; simp [inner_smul_left]; ring }

def IsPeriodic (F : Euc4 → ℝ) : Prop :=
  ∀ x y : Euc4, (∀ i : Fin 4, ∃ k : ℤ, x.ofLp i - y.ofLp i = (k : ℝ) * twoPi) → F x = F y

lemma IsPeriodic.repZero_torProj {F : Euc4 → ℝ} (hF : IsPeriodic F) (x : Euc4) :
    F (repZero (torProj x : Tor4.{u})) = F x :=
  hF _ _ (torProj_eq_iff.mp (torProj_torLift 0 (torProj x)))

lemma metricCoord_conformal {F : Euc4 → ℝ} (hF : IsPeriodic F)
    {e : OpenPartialHomeomorph Tor4.{u} Euc4} (he : e ∈ atlas Euc4 Tor4.{u})
    {x : Euc4} (hx : x ∈ e.target) (i j : Fin 4) :
    metricCoord 4 (conformalMetric F) e i j x = if i = j then F x else 0 := by
  have he' := he
  obtain ⟨a, rfl⟩ := he
  simp only [metricCoord, conformalMetric, LinearMap.coe_mk, AddHom.coe_mk]
  rw [torTangentToEuc_coordVec he' hx i, torTangentToEuc_coordVec he' hx j]
  change F (repZero (torProj x : Tor4.{u})) *
    @inner ℝ Euc4 _ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = _
  rw [hF.repZero_torProj x, EuclideanSpace.inner_single_right]
  by_cases hij : i = j <;> simp [hij]

/-- Differential 1-form `∑_i A_i(x) dx^i` on `Tor4.{u}` from `2π`-periodic coefficients `A`. -/
def periodicOneForm (A : Fin 4 → Euc4 → ℝ) : DiffForm 4 Tor4.{u} 1 := fun p =>
  AlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) p) ℝ (0 : Fin 1)
    { toFun := fun v => ∑ i : Fin 4, A i (repZero p) * (torTangentToEuc p v).ofLp i
      map_add' := fun v₁ v₂ => by
        simp only [map_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }

lemma formCoord_periodicOneForm {A : Fin 4 → Euc4 → ℝ} (hA : ∀ i, IsPeriodic (A i))
    {e : OpenPartialHomeomorph Tor4.{u} Euc4} (he : e ∈ atlas Euc4 Tor4.{u})
    {x : Euc4} (hx : x ∈ e.target) (I : Fin 1 → Fin 4) :
    formCoord 4 1 (periodicOneForm A) e I x = A (I 0) x := by
  have he' := he
  obtain ⟨a, rfl⟩ := he
  simp only [formCoord, periodicOneForm, AlternatingMap.ofSubsingleton_apply_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [torTangentToEuc_coordVec he' hx (I 0)]
  have hrep : ∀ i, A i (repZero ((torChart.{u} a).symm x)) = A i x :=
    fun i => (hA i).repZero_torProj x
  simp [hrep, PiLp.single_apply]

def flatMetric : MetricField 4 Tor4.{u} := conformalMetric (fun _ => 1)

lemma isSmoothRiemannianMetric_flat : IsSmoothRiemannianMetric 4 (flatMetric : MetricField 4 Tor4.{u}) := by
  have hper : IsPeriodic (fun _ : Euc4 => (1 : ℝ)) := fun _ _ _ => rfl
  refine ⟨fun p v w => ?_, fun p v hv => ?_, fun e he i j => ?_⟩
  · simp only [flatMetric, conformalMetric, LinearMap.coe_mk, AddHom.coe_mk, one_mul,
      real_inner_comm]
  · simp only [flatMetric, conformalMetric, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    refine real_inner_self_pos.mpr fun h0 => hv (torTangentToEuc_injective p ?_)
    rwa [map_zero]
  · refine (contDiffOn_const (c := if i = j then (1 : ℝ) else 0)).congr fun x hx => ?_
    exact metricCoord_conformal hper he hx i j

/-! ### Section 2: Exact 1D radial ODE solution `(confF, rho)` on `(0, ∞)` -/

lemma _root_.ContDiffAt.derivInfty {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ ∞ f r) :
    ContDiffAt ℝ ∞ (deriv f) r := by
  refine contDiffAt_infty.mpr fun k => ?_
  obtain ⟨U, hU_nhds, hU_cd⟩ :=
    hf.contDiffOn (m := ((k + 1 : ℕ) : ℕ∞)) (by exact_mod_cast (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤)) (by simp)
  obtain ⟨V, hVU, hVo, hrV⟩ := mem_nhds_iff.mp hU_nhds
  have hV : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f V := hU_cd.mono hVU
  have hd : ContDiffOn ℝ (k : WithTop ℕ∞) (deriv f) V :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hVo).mp hV).2.2
  exact hd.contDiffAt (hVo.mem_nhds hrV)

def r1 : ℝ := Real.exp (-20)
def r0 : ℝ := Real.exp (-10)

lemma r1_pos : 0 < r1 := Real.exp_pos _
lemma r0_pos : 0 < r0 := Real.exp_pos _
lemma r1_lt_r0 : r1 < r0 := Real.exp_lt_exp.mpr (by norm_num)
lemma r0_lt_one : r0 < 1 := by unfold r0; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
lemma r0_lt_half_pi : r0 < Real.pi / 2 := by linarith [r0_lt_one, Real.pi_gt_three]

def radBump : ContDiffBump (0 : ℝ) where
  rIn := r1
  rOut := r0
  rIn_pos := r1_pos
  rIn_lt_rOut := r1_lt_r0

lemma contDiff_radBump : ContDiff ℝ ∞ (radBump : ℝ → ℝ) :=
  radBump.contDiff (n := (⊤ : ℕ∞))

lemma exists_bump_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc r1 r0, |r * deriv radBump r| ≤ M := by
  have hcont : Continuous (fun r : ℝ => |r * deriv radBump r|) :=
    (continuous_id.mul (contDiff_radBump.continuous_deriv (by simp))).abs
  obtain ⟨r_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr r1_lt_r0.le)
    hcont.continuousOn
  exact ⟨|r_max * deriv radBump r_max|, abs_nonneg _, fun r hr => hmax hr⟩

def bumpM1 : ℝ := Classical.choose exists_bump_bound

lemma bumpM1_nonneg : 0 ≤ bumpM1 := (Classical.choose_spec exists_bump_bound).1

lemma bumpM1_spec {r : ℝ} (hr : r ∈ Icc r1 r0) : |r * deriv radBump r| ≤ bumpM1 :=
  (Classical.choose_spec exists_bump_bound).2 r hr

def eps : ℝ := (4 * (2 + bumpM1))⁻¹

lemma eps_pos : 0 < eps := inv_pos.mpr (by linarith [bumpM1_nonneg])

lemma eps_le_eighth : eps ≤ 1 / 8 := by
  unfold eps
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith [bumpM1_nonneg])

lemma eps_mul_bound : eps * (2 + bumpM1) = 1 / 4 := by
  unfold eps
  have h : (2 + bumpM1) ≠ 0 := by linarith [bumpM1_nonneg]
  field_simp

/-- Log-log oscillation `s(r) = sin(log(-log r))` for `0 < r < 1`. -/
def osc (r : ℝ) : ℝ := Real.sin (Real.log (-Real.log r))

def oscD1 (r : ℝ) : ℝ :=
  -Real.cos (Real.log (-Real.log r)) / (r * (-Real.log r))

def oscD2 (r : ℝ) : ℝ :=
  let L := -Real.log r
  (L * Real.cos (Real.log L) - Real.sin (Real.log L) - Real.cos (Real.log L)) /
    (r ^ 2 * L ^ 2)

lemma neg_log_gt_of_lt_exp {r c : ℝ} (hr : 0 < r) (hc : r < Real.exp (-c)) :
    c < -Real.log r := by
  have := Real.log_lt_log hr hc
  rw [Real.log_exp] at this
  linarith

lemma neg_log_ge_of_le_exp {r c : ℝ} (hr : 0 < r) (hc : r ≤ Real.exp (-c)) :
    c ≤ -Real.log r := by
  have := Real.log_le_log hr hc
  rw [Real.log_exp] at this
  linarith

lemma hasDerivAt_neg_log {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => -Real.log t) (-r⁻¹) r :=
  (Real.hasDerivAt_log hr.ne').neg

lemma hasDerivAt_log_neg_log {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun t => Real.log (-Real.log t)) (-1 / (r * (-Real.log r))) r := by
  have hL : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr1)
  have hlog : Real.log r ≠ 0 := by linarith
  have hrne : r ≠ 0 := hr.ne'
  exact ((Real.hasDerivAt_log hL.ne').comp r (hasDerivAt_neg_log hr)).congr_deriv (by
    change (-Real.log r)⁻¹ * -r⁻¹ = -1 / (r * -Real.log r)
    set Lr := -Real.log r; have hLr : Lr ≠ 0 := hL.ne'; field_simp)

lemma hasDerivAt_osc {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt osc (oscD1 r) r := by
  have hL : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr1)
  exact ((Real.hasDerivAt_sin (Real.log (-Real.log r))).comp r
    (hasDerivAt_log_neg_log hr hr1)).congr_deriv
    (by unfold oscD1; field_simp)

lemma hasDerivAt_oscD1 {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt oscD1 (oscD2 r) r := by
  have hL : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr1)
  have hnum : HasDerivAt (fun t => -Real.cos (Real.log (-Real.log t)))
      (Real.sin (Real.log (-Real.log r)) * (-1 / (r * (-Real.log r)))) r := by
    have hc1 : HasDerivAt (fun t => Real.cos (Real.log (-Real.log t)))
        (-Real.sin (Real.log (-Real.log r)) * (-1 / (r * (-Real.log r)))) r :=
      HasDerivAt.comp (h₂ := Real.cos) (h := fun t => Real.log (-Real.log t)) r
        (Real.hasDerivAt_cos (Real.log (-Real.log r))) (hasDerivAt_log_neg_log hr hr1)
    exact hc1.neg.congr_deriv (by ring)
  have hden : HasDerivAt (fun t => t * (-Real.log t)) ((-Real.log r) - 1) r :=
    ((hasDerivAt_id' r).mul (hasDerivAt_neg_log hr)).congr_deriv
      (by have := hr.ne'; field_simp; ring)
  exact (hnum.div hden (mul_pos hr hL).ne').congr_deriv (by
    unfold oscD2; dsimp only
    set Lr := -Real.log r
    have hLr : Lr ≠ 0 := hL.ne'
    have hrne : r ≠ 0 := hr.ne'
    field_simp; ring)

lemma contDiffOn_osc : ContDiffOn ℝ ∞ osc (Ioo 0 1) := by
  have hlog : ContDiffOn ℝ ∞ (fun t : ℝ => -Real.log t) (Ioo 0 1) :=
    (Real.contDiffOn_log.mono fun t ht => ne_of_gt ht.1).neg
  have hlog2 : ContDiffOn ℝ ∞ (fun t : ℝ => Real.log (-Real.log t)) (Ioo 0 1) :=
    Real.contDiffOn_log.comp hlog fun t ht => (neg_pos.mpr (Real.log_neg ht.1 ht.2)).ne'
  exact Real.contDiff_sin.comp_contDiffOn hlog2

/-- Smooth cutoff oscillation `sig(r) = radBump(r) * osc(r)` on `(0, 1)`, `0` for `r ≥ r0`. -/
def sig (r : ℝ) : ℝ :=
  if r < 1 then radBump r * osc r else 0

lemma sig_eq_mul_of_lt_one {r : ℝ} (hr : r < 1) : sig r = radBump r * osc r := if_pos hr

lemma sig_eq_zero_of_ge_r0 {r : ℝ} (hr : r0 ≤ r) : sig r = 0 := by
  unfold sig
  split_ifs with h
  · have hsupp : radBump r = 0 :=
      radBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le r0_pos hr)]; exact hr)
    rw [hsupp, zero_mul]
  · rfl

lemma sig_eq_osc_of_le_r1 {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ r1) : sig r = osc r := by
  rw [sig_eq_mul_of_lt_one (lt_trans (lt_of_le_of_lt hr1 r1_lt_r0) r0_lt_one)]
  have h1 : radBump r = 1 :=
    radBump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hr1)
  rw [h1, one_mul]

lemma contDiffOn_sig : ContDiffOn ℝ ∞ sig (Ioi 0) := by
  intro r (hr : 0 < r)
  by_cases h1 : r < 1
  · have hcd : ContDiffAt ℝ ∞ (fun t => radBump t * osc t) r :=
      contDiff_radBump.contDiffAt.mul (contDiffOn_osc.contDiffAt (Ioo_mem_nhds hr h1))
    exact (hcd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds h1) fun t ht => if_pos ht)).contDiffWithinAt
  · have hr0 : r0 < r := lt_of_lt_of_le r0_lt_one (le_of_not_gt h1)
    have hcd : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) r := contDiffAt_const
    exact (hcd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hr0) fun t ht =>
        sig_eq_zero_of_ge_r0 ht.le)).contDiffWithinAt

lemma contDiffAt_sig {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ sig r :=
  contDiffOn_sig.contDiffAt (Ioi_mem_nhds hr)

def rho (r : ℝ) : ℝ := 1 + eps * sig r

lemma contDiffOn_rho : ContDiffOn ℝ ∞ rho (Ioi 0) :=
  contDiffOn_const.add (contDiffOn_const.mul contDiffOn_sig)

lemma contDiffAt_rho {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ rho r :=
  contDiffOn_rho.contDiffAt (Ioi_mem_nhds hr)

lemma rho_eq_one_of_ge_r0 {r : ℝ} (hr : r0 ≤ r) : rho r = 1 := by
  simp [rho, sig_eq_zero_of_ge_r0 hr]

lemma deriv_rho_eq_zero_of_ge_r0 {r : ℝ} (hr : r0 ≤ r) : deriv rho r = 0 := by
  have hopen : ∀ t ∈ Ioi r0, deriv rho t = 0 := fun t ht => by
    have hev : rho =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => rho_eq_one_of_ge_r0 hs.le
    rw [hev.deriv_eq, deriv_const]
  rcases lt_or_eq_of_le hr with hlt | rfl
  · exact hopen r hlt
  · have hne : (𝓝[>] r0).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hcont : ContinuousAt (deriv rho) r0 :=
      ((contDiffAt_rho r0_pos).derivInfty).continuousAt
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hopen t ht).symm))

lemma deriv2_rho_eq_zero_of_ge_r0 {r : ℝ} (hr : r0 ≤ r) : deriv (deriv rho) r = 0 := by
  have hopen : ∀ t ∈ Ioi r0, deriv (deriv rho) t = 0 := fun t ht => by
    have hev : deriv rho =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => deriv_rho_eq_zero_of_ge_r0 hs.le
    rw [hev.deriv_eq, deriv_const]
  rcases lt_or_eq_of_le hr with hlt | rfl
  · exact hopen r hlt
  · have hcd1 : ContDiffAt ℝ ∞ (deriv rho) r0 :=
      (contDiffAt_rho r0_pos).derivInfty
    have hcont : ContinuousAt (deriv (deriv rho)) r0 :=
      (hcd1.derivInfty).continuousAt
    have hne : (𝓝[>] r0).NeBot := nhdsWithin_Ioi_neBot rfl.le
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hopen t ht).symm))

lemma deriv_sig_on_le_r1 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ r1) : deriv sig r = oscD1 r := by
  have hopen : ∀ t ∈ Ioo 0 r1, deriv sig t = oscD1 t := fun t ht => by
    have hev : sig =ᶠ[𝓝 t] osc :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => sig_eq_osc_of_le_r1 hs.1 hs.2.le
    rw [hev.deriv_eq, (hasDerivAt_osc ht.1 (lt_trans (lt_trans ht.2 r1_lt_r0) r0_lt_one)).deriv]
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · exact hopen r ⟨hr, hlt⟩
  · have hne : (𝓝[<] r1).NeBot := nhdsWithin_Iio_neBot rfl.le
    have hc1 : ContinuousAt (deriv sig) r1 :=
      ((contDiffAt_sig r1_pos).derivInfty).continuousAt
    have hr1_1 : r1 < 1 := lt_trans r1_lt_r0 r0_lt_one
    have hc2 : ContinuousAt oscD1 r1 :=
      (hasDerivAt_oscD1 r1_pos hr1_1).continuousAt
    have hmem : Ioo 0 r1 ∈ 𝓝[<] r1 := Ioo_mem_nhdsLT r1_pos
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem hmem fun t ht => (hopen t ht).symm))

lemma deriv2_sig_on_le_r1 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ r1) :
    deriv (deriv sig) r = oscD2 r := by
  have hopen : ∀ t ∈ Ioo 0 r1, deriv (deriv sig) t = oscD2 t := fun t ht => by
    have hev : deriv sig =ᶠ[𝓝 t] oscD1 :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => deriv_sig_on_le_r1 hs.1 hs.2.le
    rw [hev.deriv_eq, (hasDerivAt_oscD1 ht.1 (lt_trans (lt_trans ht.2 r1_lt_r0) r0_lt_one)).deriv]
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · exact hopen r ⟨hr, hlt⟩
  · have hne : (𝓝[<] r1).NeBot := nhdsWithin_Iio_neBot rfl.le
    have hc1 : ContinuousAt (deriv (deriv sig)) r1 :=
      (((contDiffAt_sig r1_pos).derivInfty).derivInfty).continuousAt
    have hr1_1 : r1 < 1 := lt_trans r1_lt_r0 r0_lt_one
    have hL : -Real.log r1 ≠ 0 := (neg_pos.mpr (Real.log_neg r1_pos hr1_1)).ne'
    have hcl : ContinuousAt (fun t => -Real.log t) r1 := (hasDerivAt_neg_log r1_pos).continuousAt
    have hcll : ContinuousAt (fun t => Real.log (-Real.log t)) r1 :=
      (hasDerivAt_log_neg_log r1_pos hr1_1).continuousAt
    have hc2 : ContinuousAt oscD2 r1 := by
      refine ContinuousAt.div ?_ ?_ (by positivity)
      · exact ((hcl.mul (Real.continuous_cos.continuousAt.comp hcll)).sub
          (Real.continuous_sin.continuousAt.comp hcll)).sub
          (Real.continuous_cos.continuousAt.comp hcll)
      · exact (continuousAt_id.pow 2).mul (hcl.pow 2)
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT r1_pos) fun t ht => (hopen t ht).symm))

lemma deriv_rho_eq {r : ℝ} (hr : 0 < r) : deriv rho r = eps * deriv sig r := by
  have hd : HasDerivAt rho (0 + eps * deriv sig r) r :=
    (hasDerivAt_const r 1).add (((contDiffAt_sig hr).differentiableAt (by simp)).hasDerivAt.const_mul eps)
  simpa using hd.deriv

lemma deriv2_rho_eq {r : ℝ} (hr : 0 < r) : deriv (deriv rho) r = eps * deriv (deriv sig) r := by
  have hev : deriv rho =ᶠ[𝓝 r] fun t => eps * deriv sig t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht => deriv_rho_eq ht
  have hd : DifferentiableAt ℝ (deriv sig) r :=
    ((contDiffAt_sig hr).derivInfty).differentiableAt (by simp)
  rw [hev.deriv_eq, (hd.hasDerivAt.const_mul eps).deriv]

lemma abs_sig_le_one (r : ℝ) : |sig r| ≤ 1 := by
  unfold sig
  split_ifs with h
  · rw [abs_mul, abs_of_nonneg radBump.nonneg]
    exact mul_le_one₀ radBump.le_one (abs_nonneg _) (Real.abs_sin_le_one _)
  · simp

lemma abs_r_mul_oscD1_le {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    |r * oscD1 r| ≤ 1 / (-Real.log r) := by
  have hL : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr1)
  have heq : r * oscD1 r = -Real.cos (Real.log (-Real.log r)) / (-Real.log r) := by
    unfold oscD1; field_simp
  rw [heq, abs_div, abs_neg, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hL.le

lemma denom_bounds {r : ℝ} (hr : 0 < r) :
    3 / 4 ≤ rho r + r * deriv rho r ∧ rho r + r * deriv rho r ≤ 5 / 4 := by
  suffices h : |eps * (sig r + r * deriv sig r)| ≤ 1 / 4 by
    have heq : rho r + r * deriv rho r = 1 + eps * (sig r + r * deriv sig r) := by
      rw [deriv_rho_eq hr]; unfold rho; ring
    rw [heq]; constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  rw [abs_mul, abs_of_pos eps_pos]
  suffices hs : |sig r + r * deriv sig r| ≤ 2 + bumpM1 by
    calc eps * |sig r + r * deriv sig r|
        ≤ eps * (2 + bumpM1) := mul_le_mul_of_nonneg_left hs eps_pos.le
      _ = 1 / 4 := eps_mul_bound
  by_cases hge : r0 ≤ r
  · have hs0 : sig r = 0 := sig_eq_zero_of_ge_r0 hge
    have hd0 : deriv sig r = 0 := by
      have := deriv_rho_eq_zero_of_ge_r0 hge
      rw [deriv_rho_eq hr, mul_eq_zero] at this
      exact this.resolve_left eps_pos.ne'
    rw [hs0, hd0]; simp; linarith [bumpM1_nonneg]
  · push Not at hge
    have hr_lt1 : r < 1 := lt_trans hge r0_lt_one
    have hL : 10 < -Real.log r := neg_log_gt_of_lt_exp hr hge
    by_cases hle : r ≤ r1
    · rw [deriv_sig_on_le_r1 hr hle]
      have h1 := abs_sig_le_one r
      have h2 : |r * oscD1 r| ≤ 1 :=
        (abs_r_mul_oscD1_le hr hr_lt1).trans (by rw [div_le_one (by linarith)]; linarith)
      linarith [abs_add_le (sig r) (r * oscD1 r), bumpM1_nonneg]
    · push Not at hle
      have hev : sig =ᶠ[𝓝 r] fun t => radBump t * osc t :=
        Filter.eventually_of_mem (Iio_mem_nhds hr_lt1) fun t ht => if_pos ht
      have hprod : HasDerivAt (fun t => radBump t * osc t)
          (deriv radBump r * osc r + radBump r * oscD1 r) r :=
        (contDiff_radBump.contDiffAt.differentiableAt (by simp)).hasDerivAt.mul (hasDerivAt_osc hr hr_lt1)
      rw [hev.deriv_eq, hprod.deriv]
      have hrb : |r * deriv radBump r * osc r| ≤ bumpM1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
          (bumpM1_spec ⟨hle.le, hge.le⟩)
      have hro : |radBump r * (r * oscD1 r)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg radBump.nonneg]
        refine mul_le_one₀ radBump.le_one (abs_nonneg _) ?_
        exact (abs_r_mul_oscD1_le hr hr_lt1).trans (by rw [div_le_one (by linarith)]; linarith)
      have hsplit : sig r + r * (deriv radBump r * osc r + radBump r * oscD1 r) =
          sig r + (r * deriv radBump r * osc r + radBump r * (r * oscD1 r)) := by ring
      rw [hsplit]
      linarith [abs_sig_le_one r, hrb, hro,
        abs_add_le (sig r) (r * deriv radBump r * osc r + radBump r * (r * oscD1 r)),
        abs_add_le (r * deriv radBump r * osc r) (radBump r * (r * oscD1 r))]

/-- Logarithmic derivative `rateH(r) = f'(r) / f(r)` solving the 4D radial divergence ODE. -/
def rateH (r : ℝ) : ℝ :=
  -(r * deriv (deriv rho) r + 5 * deriv rho r) / (rho r + r * deriv rho r)

lemma contDiffOn_rateH : ContDiffOn ℝ ∞ rateH (Ioi 0) := by
  have hd1 : ContDiffOn ℝ ∞ (deriv rho) (Ioi 0) := fun r hr =>
    ((contDiffAt_rho hr).derivInfty).contDiffWithinAt
  have hd2 : ContDiffOn ℝ ∞ (deriv (deriv rho)) (Ioi 0) := fun r hr =>
    (((contDiffAt_rho hr).derivInfty).derivInfty).contDiffWithinAt
  have hnum : ContDiffOn ℝ ∞ (fun r => -(r * deriv (deriv rho) r + 5 * deriv rho r)) (Ioi 0) :=
    ((contDiffOn_id.mul hd2).add (contDiffOn_const.mul hd1)).neg
  have hden : ContDiffOn ℝ ∞ (fun r => rho r + r * deriv rho r) (Ioi 0) :=
    contDiffOn_rho.add (contDiffOn_id.mul hd1)
  exact hnum.div hden fun r (hr : 0 < r) => by linarith [(denom_bounds hr).1]

lemma rateH_eq_zero_of_ge_r0 {r : ℝ} (hr : r0 ≤ r) : rateH r = 0 := by
  simp [rateH, deriv_rho_eq_zero_of_ge_r0 hr, deriv2_rho_eq_zero_of_ge_r0 hr]

/-- Conformal factor `f(r) = exp(-∫_r^{r0} rateH(t) dt)` for `r > 0`, extended by `1` at `r ≤ 0`. -/
def logConfF (r : ℝ) : ℝ :=
  if 0 < r then -∫ t in r..r0, rateH t else 0

def confF (r : ℝ) : ℝ := Real.exp (logConfF r)

lemma confF_pos (r : ℝ) : 0 < confF r := Real.exp_pos _

lemma logConfF_eq_zero_of_ge_r0 {r : ℝ} (hr : r0 ≤ r) : logConfF r = 0 := by
  rw [logConfF, if_pos (lt_of_lt_of_le r0_pos hr), neg_eq_zero, intervalIntegral.integral_symm,
      neg_eq_zero]
  have hcongr : ∫ t in r0..r, rateH t = ∫ _t in r0..r, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hr] at ht; exact rateH_eq_zero_of_ge_r0 ht.1
  simpa using hcongr

lemma confF_eq_one_of_ge_r0 {r : ℝ} (hr : r0 ≤ r) : confF r = 1 := by
  simp [confF, logConfF_eq_zero_of_ge_r0 hr]

lemma hasDerivAt_logConfF {r : ℝ} (hr : 0 < r) : HasDerivAt logConfF (rateH r) r := by
  have hcont : ContinuousOn rateH (Ioi 0) := contDiffOn_rateH.continuousOn
  have h1 : HasDerivAt (fun s => ∫ t in r0..s, rateH t) (rateH r) r := by
    refine intervalIntegral.integral_hasDerivAt_right ?_
      ⟨Ioi 0, Ioi_mem_nhds hr, hcont.aestronglyMeasurable measurableSet_Ioi⟩
      (hcont.continuousAt (Ioi_mem_nhds hr))
    exact (hcont.mono (by
      intro t ht; rw [Set.uIcc] at ht; exact lt_of_lt_of_le (lt_min r0_pos hr) ht.1)).intervalIntegrable
  have hev : logConfF =ᶠ[𝓝 r] fun s => ∫ t in r0..s, rateH t := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs' : 0 < s := hs
    rw [logConfF, if_pos hs', intervalIntegral.integral_symm r0 s, neg_neg]
  exact h1.congr_of_eventuallyEq hev

lemma hasDerivAt_confF {r : ℝ} (hr : 0 < r) :
    HasDerivAt confF (confF r * rateH r) r :=
  (hasDerivAt_logConfF hr).exp

lemma deriv_confF_eq {r : ℝ} (hr : 0 < r) : deriv confF r = confF r * rateH r :=
  (hasDerivAt_confF hr).deriv

lemma deriv2_confF_eq {r : ℝ} (hr : 0 < r) :
    deriv (deriv confF) r = confF r * (rateH r ^ 2 + deriv rateH r) := by
  have hev : deriv confF =ᶠ[𝓝 r] fun t => confF t * rateH t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht => deriv_confF_eq ht
  have hdH : HasDerivAt rateH (deriv rateH r) r :=
    ((contDiffOn_rateH.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hmul : HasDerivAt (fun t => confF t * rateH t) _ r := (hasDerivAt_confF hr).mul hdH
  rw [hev.deriv_eq, hmul.deriv]
  ring

lemma contDiffOn_confF : ContDiffOn ℝ ∞ confF (Ioi 0) := by
  have hlog : ∀ k : ℕ, ContDiffOn ℝ k logConfF (Ioi 0) := by
    intro k; induction k with
    | zero =>
      exact contDiffOn_zero.mpr fun r hr =>
        (hasDerivAt_logConfF hr).continuousAt.continuousWithinAt
    | succ m _ =>
      change ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) logConfF (Ioi 0)
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun r hr => (hasDerivAt_logConfF hr).differentiableAt.differentiableWithinAt,
        fun h => by simp at h,
        (contDiffOn_rateH.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).congr
          fun r hr => (hasDerivAt_logConfF hr).deriv⟩
  exact Real.contDiff_exp.comp_contDiffOn (contDiffOn_infty.mpr hlog)

/-- Exact 4D radial PDE identity `f (ρ'' + 5 ρ' / r) + f' (ρ' + ρ / r) = 0` for all `r > 0`. -/
lemma confF_radial_ode {r : ℝ} (hr : 0 < r) :
    confF r * (deriv (deriv rho) r + 5 * deriv rho r / r) +
      deriv confF r * (deriv rho r + rho r / r) = 0 := by
  rw [deriv_confF_eq hr]
  unfold rateH
  have hden : rho r + r * deriv rho r ≠ 0 := by linarith [(denom_bounds hr).1]
  have hrne : r ≠ 0 := hr.ne'
  have hfac : deriv rho r + rho r / r = (rho r + r * deriv rho r) / r := by field_simp; ring
  rw [hfac]
  have hcf : confF r * (-(r * deriv (deriv rho) r + 5 * deriv rho r) /
        (rho r + r * deriv rho r)) * ((rho r + r * deriv rho r) / r) =
      -(confF r * (r * deriv (deriv rho) r + 5 * deriv rho r) / r) := by
    field_simp
  rw [hcf]
  field_simp
  ring

/-- Remainder kernel `remR(L)` in `rateH(r) = mainTerm(r) + remR(-log r) / r` for `0 < r ≤ r1`. -/
def remR (L : ℝ) : ℝ :=
  let sn := Real.sin (Real.log L)
  let cs := Real.cos (Real.log L)
  let A := 1 + eps * sn
  let D := A - eps * cs / L
  eps * (4 * eps * cs ^ 2 + A * (sn + cs)) / (L ^ 2 * A * D)

lemma rateH_decomp {r : ℝ} (hr : 0 < r) (hr1 : r ≤ r1) :
    let L := -Real.log r
    rateH r = 4 * eps * Real.cos (Real.log L) / (r * L * (1 + eps * Real.sin (Real.log L))) +
      remR L / r := by
  have hL : 20 ≤ -Real.log r := neg_log_ge_of_le_exp hr hr1
  have hLpos : 0 < -Real.log r := by linarith
  have hlog_ne : Real.log r ≠ 0 := by linarith
  have heps : eps ≤ 1 / 8 := eps_le_eighth
  have hA : 0 < 1 + eps * Real.sin (Real.log (-Real.log r)) := by
    have := neg_abs_le (Real.sin (Real.log (-Real.log r)))
    have := Real.abs_sin_le_one (Real.log (-Real.log r))
    nlinarith [eps_pos]
  have hD : 0 < 1 + eps * Real.sin (Real.log (-Real.log r)) -
      eps * Real.cos (Real.log (-Real.log r)) / (-Real.log r) := by
    have hc : |eps * Real.cos (Real.log (-Real.log r))| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos eps_pos]
      exact (mul_le_of_le_one_right eps_pos.le (Real.abs_cos_le_one _)).trans heps
    have h1 : eps * Real.cos (Real.log (-Real.log r)) ≤ 1 / 8 := by
      nlinarith [(abs_le.mp hc).2, eps_pos, heps]
    have hdiv : eps * Real.cos (Real.log (-Real.log r)) / (-Real.log r) ≤ 1 / 8 := by
      rw [div_le_iff₀ hLpos]; linarith
    have hs := Real.abs_sin_le_one (Real.log (-Real.log r))
    have h2 : -(1 / 8 : ℝ) ≤ eps * Real.sin (Real.log (-Real.log r)) := by
      nlinarith [(abs_le.mp hs).1, eps_pos, heps]
    linarith
  dsimp only
  have hA' : 1 + eps * Real.sin (Real.log (-Real.log r)) ≠ 0 := hA.ne'
  have hD' : 1 + eps * Real.sin (Real.log (-Real.log r)) -
      eps * Real.cos (Real.log (-Real.log r)) / (-Real.log r) ≠ 0 := hD.ne'
  have hD'' : 1 + eps * Real.sin (Real.log (-Real.log r)) +
      r * (eps * oscD1 r) ≠ 0 := by
    unfold oscD1; have := hr.ne'
    have : r * (eps * (-Real.cos (Real.log (-Real.log r)) / (r * (-Real.log r)))) =
        -(eps * Real.cos (Real.log (-Real.log r)) / (-Real.log r)) := by field_simp
    linarith [hD]
  have hrne : r ≠ 0 := hr.ne'
  unfold rateH remR
  rw [deriv_rho_eq hr, deriv2_rho_eq hr, deriv_sig_on_le_r1 hr hr1,
      deriv2_sig_on_le_r1 hr hr1]
  unfold rho
  rw [sig_eq_osc_of_le_r1 hr hr1]
  unfold osc oscD1 oscD2
  dsimp only
  set Lr := -Real.log r
  have hLr : Lr ≠ 0 := hLpos.ne'
  set sn := Real.sin (Real.log Lr)
  set cs := Real.cos (Real.log Lr)
  have hdenL : Lr * (1 + eps * sn) - eps * cs ≠ 0 := by
    have : Lr * (1 + eps * sn - eps * cs / Lr) = Lr * (1 + eps * sn) - eps * cs := by
      field_simp
    nlinarith [mul_pos hLpos hD]
  have hden_eq : 1 + eps * sn + r * (eps * (-cs / (r * Lr))) =
      (Lr * (1 + eps * sn) - eps * cs) / Lr := by field_simp; ring
  have hd2_eq : r * (eps * ((Lr * cs - sn - cs) / (r ^ 2 * Lr ^ 2))) +
        5 * (eps * (-cs / (r * Lr))) =
      eps * (-sn - cs - 4 * Lr * cs) / (r * Lr ^ 2) := by field_simp; ring
  rw [hden_eq, hd2_eq]
  field_simp
  ring

lemma abs_remR_le {L : ℝ} (hL : 20 ≤ L) : |remR L| ≤ 1 / L ^ 2 := by
  have hLpos : 0 < L := by linarith
  have heps : eps ≤ 1 / 8 := eps_le_eighth
  set sn := Real.sin (Real.log L)
  set cs := Real.cos (Real.log L)
  have hsn : |sn| ≤ 1 := Real.abs_sin_le_one _
  have hcs : |cs| ≤ 1 := Real.abs_cos_le_one _
  have hA : 7 / 8 ≤ 1 + eps * sn := by
    nlinarith [(abs_le.mp hsn).1, (abs_le.mp hsn).2, eps_pos, heps]
  have hA_hi : 1 + eps * sn ≤ 9 / 8 := by
    nlinarith [(abs_le.mp hsn).1, (abs_le.mp hsn).2, eps_pos, heps]
  have hD : 3 / 4 ≤ 1 + eps * sn - eps * cs / L := by
    have : eps * cs / L ≤ 1 / 8 := by
      rw [div_le_iff₀ hLpos]; nlinarith [(abs_le.mp hcs).2, eps_pos, heps]
    linarith
  have hnum : |eps * (4 * eps * cs ^ 2 + (1 + eps * sn) * (sn + cs))| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos eps_pos]
    have hcs2 : cs ^ 2 ≤ 1 := by nlinarith [hcs, (abs_le.mp hcs).1, (abs_le.mp hcs).2]
    have h1 : |4 * eps * cs ^ 2| ≤ 1 / 2 := by
      have heps0 : 0 ≤ eps := eps_pos.le
      rw [abs_of_nonneg (by positivity)]; nlinarith [heps0, heps, hcs2]
    have h2 : |(1 + eps * sn) * (sn + cs)| ≤ 9 / 4 := by
      rw [abs_mul, abs_of_pos (by linarith)]
      have hsc : |sn + cs| ≤ 2 := by linarith [abs_add_le sn cs]
      nlinarith
    have hsum : |4 * eps * cs ^ 2 + (1 + eps * sn) * (sn + cs)| ≤ 11 / 4 :=
      (abs_add_le _ _).trans (by linarith)
    nlinarith [eps_pos, heps]
  have hden : 1 / 2 * L ^ 2 ≤ L ^ 2 * (1 + eps * sn) * (1 + eps * sn - eps * cs / L) := by
    have hAD : 1 / 2 ≤ (1 + eps * sn) * (1 + eps * sn - eps * cs / L) := by nlinarith
    nlinarith [sq_nonneg L]
  have hden_p : 0 < L ^ 2 * (1 + eps * sn) * (1 + eps * sn - eps * cs / L) := by
    have : 0 < L ^ 2 := sq_pos_of_pos hLpos; nlinarith
  unfold remR
  rw [abs_div, abs_of_pos hden_p, div_le_div_iff₀ hden_p (sq_pos_of_pos hLpos)]
  nlinarith [sq_pos_of_pos hLpos,
    abs_nonneg (eps * (4 * eps * cs ^ 2 + (1 + eps * sn) * (sn + cs)))]

lemma continuousOn_remR : ContinuousOn remR (Ici 20) := by
  intro L (hL : 20 ≤ L)
  have hLpos : 0 < L := by linarith
  have hlog : ContinuousAt Real.log L := Real.continuousAt_log hLpos.ne'
  have hsn : ContinuousAt (fun u => Real.sin (Real.log u)) L :=
    Real.continuous_sin.continuousAt.comp hlog
  have hcs : ContinuousAt (fun u => Real.cos (Real.log u)) L :=
    Real.continuous_cos.continuousAt.comp hlog
  have hA : ContinuousAt (fun u => 1 + eps * Real.sin (Real.log u)) L :=
    continuousAt_const.add (continuousAt_const.mul hsn)
  have hD : ContinuousAt (fun u =>
      1 + eps * Real.sin (Real.log u) - eps * Real.cos (Real.log u) / u) L :=
    hA.sub ((continuousAt_const.mul hcs).div continuousAt_id hLpos.ne')
  have hApos : 0 < 1 + eps * Real.sin (Real.log L) := by
    have := (abs_le.mp (Real.abs_sin_le_one (Real.log L))).1
    nlinarith [eps_pos, eps_le_eighth]
  have hDpos : 0 < 1 + eps * Real.sin (Real.log L) - eps * Real.cos (Real.log L) / L := by
    have hc := (abs_le.mp (Real.abs_cos_le_one (Real.log L))).2
    have hc := Real.abs_cos_le_one (Real.log L)
    have hs := Real.abs_sin_le_one (Real.log L)
    have : eps * Real.cos (Real.log L) / L ≤ 1 / 8 := by
      rw [div_le_iff₀ hLpos]; nlinarith [(abs_le.mp hc).2, eps_pos, eps_le_eighth]
    nlinarith [(abs_le.mp hs).1, eps_pos, eps_le_eighth]
  refine (ContinuousAt.div ?_ ?_ (by positivity)).continuousWithinAt
  · exact continuousAt_const.mul
      ((continuousAt_const.mul (hcs.pow 2)).add (hA.mul (hsn.add hcs)))
  · exact ((continuousAt_id.pow 2).mul hA).mul hD

lemma integral_remR_change_var {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ r1) :
    ∫ t in a..b, remR (-Real.log t) / t = ∫ u in (-Real.log b)..(-Real.log a), remR u := by
  let F : ℝ → ℝ := fun s => -∫ u in (20 : ℝ)..(-Real.log s), remR u
  have hsub : ∀ t ∈ Icc a b, 20 ≤ -Real.log t :=
    fun t ht => neg_log_ge_of_le_exp (lt_of_lt_of_le ha ht.1) (ht.2.trans hb)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (remR (-Real.log t) / t) t := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have hLt : 20 ≤ -Real.log t := hsub t ht
    have hrc : ContinuousOn remR (Ioi 19) := by
      intro u (hu : 19 < u)
      -- use identical smoothness on Ioi 19
      have hupos : 0 < u := by linarith
      have hlog : ContinuousAt Real.log u := Real.continuousAt_log hupos.ne'
      have hsn : ContinuousAt (fun w => Real.sin (Real.log w)) u :=
        Real.continuous_sin.continuousAt.comp hlog
      have hcs : ContinuousAt (fun w => Real.cos (Real.log w)) u :=
        Real.continuous_cos.continuousAt.comp hlog
      have hA : ContinuousAt (fun w => 1 + eps * Real.sin (Real.log w)) u :=
        continuousAt_const.add (continuousAt_const.mul hsn)
      have hD : ContinuousAt (fun w =>
          1 + eps * Real.sin (Real.log w) - eps * Real.cos (Real.log w) / w) u :=
        hA.sub ((continuousAt_const.mul hcs).div continuousAt_id hupos.ne')
      have hAp : 0 < 1 + eps * Real.sin (Real.log u) := by
        nlinarith [(abs_le.mp (Real.abs_sin_le_one (Real.log u))).1, eps_pos, eps_le_eighth]
      have hDp : 0 < 1 + eps * Real.sin (Real.log u) - eps * Real.cos (Real.log u) / u := by
        have : eps * Real.cos (Real.log u) / u ≤ 1 / 8 := by
          rw [div_le_iff₀ hupos]
          nlinarith [(abs_le.mp (Real.abs_cos_le_one (Real.log u))).2, eps_pos, eps_le_eighth]
        nlinarith [(abs_le.mp (Real.abs_sin_le_one (Real.log u))).1, eps_pos, eps_le_eighth]
      have hden_ne : u ^ 2 * (1 + eps * Real.sin (Real.log u)) *
          (1 + eps * Real.sin (Real.log u) - eps * Real.cos (Real.log u) / u) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hupos.ne') (by linarith)) (by linarith)
      exact (ContinuousAt.div
        (continuousAt_const.mul ((continuousAt_const.mul (hcs.pow 2)).add (hA.mul (hsn.add hcs))))
        (((continuousAt_id.pow 2).mul hA).mul hD) hden_ne).continuousWithinAt
    have hftc : HasDerivAt (fun w => ∫ u in (20 : ℝ)..w, remR u) (remR (-Real.log t))
        (-Real.log t) := by
      have hmem19 : -Real.log t ∈ Ioi (19 : ℝ) := by show (19 : ℝ) < -Real.log t; linarith
      refine intervalIntegral.integral_hasDerivAt_right ?_
        ⟨Ioi 19, isOpen_Ioi.mem_nhds hmem19, hrc.aestronglyMeasurable measurableSet_Ioi⟩
        (hrc.continuousAt (isOpen_Ioi.mem_nhds hmem19))
      exact (hrc.mono fun w hw => by
        rw [Set.uIcc_of_le hLt] at hw
        show (19 : ℝ) < w; linarith [hw.1]).intervalIntegrable
    have hc1 : HasDerivAt (fun s => ∫ u in (20 : ℝ)..(-Real.log s), remR u)
        (remR (-Real.log t) * (-(t⁻¹))) t :=
      HasDerivAt.comp (h₂ := fun w => ∫ u in (20 : ℝ)..w, remR u)
        (h := fun s => -Real.log s) t hftc (hasDerivAt_neg_log htpos)
    exact hc1.neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t => remR (-Real.log t) / t) volume a b := by
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [Set.uIcc_of_le hab]
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    exact ((continuousOn_remR.comp
      ((ContinuousOn.log continuousOn_id fun s hs => (lt_of_lt_of_le ha hs.1).ne').neg)
      (fun s hs => hsub s hs)).div
      continuousOn_id (fun s hs => (lt_of_lt_of_le ha hs.1).ne')) t ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hLb : 20 ≤ -Real.log b := hsub b ⟨hab, le_rfl⟩
  have hLa : -Real.log b ≤ -Real.log a := neg_le_neg (Real.log_le_log ha hab)
  have hi1 : IntervalIntegrable remR volume 20 (-Real.log b) :=
    (continuousOn_remR.mono fun u hu => by rw [Set.uIcc_of_le hLb] at hu; exact hu.1).intervalIntegrable
  have hi2 : IntervalIntegrable remR volume (-Real.log b) (-Real.log a) :=
    (continuousOn_remR.mono fun u hu => by rw [Set.uIcc_of_le hLa] at hu; show (20 : ℝ) ≤ u; linarith [hu.1]).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  linarith

lemma abs_integral_remR_le {u1 u2 : ℝ} (hu1 : 20 ≤ u1) (h12 : u1 ≤ u2) :
    |∫ u in u1..u2, remR u| ≤ 1 / u1 := by
  have hi1 : IntervalIntegrable remR volume u1 u2 :=
    (continuousOn_remR.mono fun u hu => by
      rw [Set.uIcc_of_le h12] at hu; show (20 : ℝ) ≤ u; linarith [hu.1]).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u : ℝ => 1 / u ^ 2) volume u1 u2 :=
    (ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) fun u hu => by
      rw [Set.uIcc_of_le h12] at hu
      have hup : 0 < u := by linarith [hu.1]
      exact pow_ne_zero 2 hup.ne').intervalIntegrable
  have hle : |∫ u in u1..u2, remR u| ≤ ∫ u in u1..u2, (1 / u ^ 2 : ℝ) := by
    calc |∫ u in u1..u2, remR u|
        ≤ ∫ u in u1..u2, |remR u| :=
          intervalIntegral.abs_integral_le_integral_abs h12
      _ ≤ ∫ u in u1..u2, (1 / u ^ 2 : ℝ) :=
          intervalIntegral.integral_mono_on h12 hi1.abs hi2 fun u hu =>
            abs_remR_le (by linarith [hu.1])
  have hftc : ∫ u in u1..u2, (1 / u ^ 2 : ℝ) = 1 / u1 - 1 / u2 := by
    have hd : ∀ u ∈ Set.uIcc u1 u2, HasDerivAt (fun w : ℝ => -(1 / w)) (1 / u ^ 2) u := by
      rw [Set.uIcc_of_le h12]
      intro u hu
      have hup : 0 < u := by linarith [hu.1]
      have hinv : HasDerivAt (fun w : ℝ => -w⁻¹) ((u ^ 2)⁻¹) u :=
        (hasDerivAt_inv hup.ne').neg.congr_deriv (by ring)
      simpa only [one_div] using hinv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi2]; ring
  have hu2p : 0 < 1 / u2 := one_div_pos.mpr (by linarith)
  linarith

lemma logConfF_sub_of_le_r1 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ r1) :
    logConfF a - logConfF b =
      4 * Real.log (1 + eps * osc b) - 4 * Real.log (1 + eps * osc a) -
        ∫ u in (-Real.log b)..(-Real.log a), remR u := by
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have hint_all : ∀ x y : ℝ, 0 < x → 0 < y → IntervalIntegrable rateH volume x y :=
    fun x y hx hy => (contDiffOn_rateH.continuousOn.mono fun t ht => by
      rw [Set.uIcc] at ht; exact lt_of_lt_of_le (lt_min hx hy) ht.1).intervalIntegrable
  have hdiff : logConfF a - logConfF b = -∫ t in a..b, rateH t := by
    rw [logConfF, if_pos ha, logConfF, if_pos hbpos]
    have := intervalIntegral.integral_add_adjacent_intervals
      (hint_all a b ha hbpos) (hint_all b r0 hbpos r0_pos)
    linarith
  let mainK : ℝ → ℝ := fun t =>
    4 * eps * Real.cos (Real.log (-Real.log t)) /
      (t * (-Real.log t) * (1 + eps * Real.sin (Real.log (-Real.log t))))
  let G : ℝ → ℝ := fun t => -4 * Real.log (1 + eps * osc t)
  have hG : ∀ t ∈ Set.uIcc a b, HasDerivAt G (mainK t) t := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    have ht1 : t < 1 := lt_trans (lt_of_le_of_lt (ht.2.trans hb) r1_lt_r0) r0_lt_one
    have hLt : 0 < -Real.log t := neg_pos.mpr (Real.log_neg htp ht1)
    have hAp : 0 < 1 + eps * osc t := by
      unfold osc
      nlinarith [(abs_le.mp (Real.abs_sin_le_one (Real.log (-Real.log t)))).1,
        eps_pos, eps_le_eighth]
    have hd1 : HasDerivAt (fun s => 1 + eps * osc s) (eps * oscD1 t) t := by
      simpa using ((hasDerivAt_osc htp ht1).const_mul eps).const_add 1
    exact (((Real.hasDerivAt_log hAp.ne').comp t hd1).const_mul (-4)).congr_deriv (by
      dsimp only [mainK]; unfold osc oscD1
      set Lt := -Real.log t
      have hLt_ne : Lt ≠ 0 := hLt.ne'
      have htne : t ≠ 0 := htp.ne'
      have hAne : 1 + eps * Real.sin (Real.log Lt) ≠ 0 := by
        change 1 + eps * osc t ≠ 0; exact hAp.ne'
      field_simp)
  have hi_rem : IntervalIntegrable (fun t => remR (-Real.log t) / t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_remR.comp
      ((ContinuousOn.log continuousOn_id fun t ht => (lt_of_lt_of_le ha ht.1).ne').neg)
      (fun t ht => neg_log_ge_of_le_exp (lt_of_lt_of_le ha ht.1) (ht.2.trans hb))).div
      continuousOn_id fun t ht => (lt_of_lt_of_le ha ht.1).ne'
  have hcongr : ∫ t in a..b, rateH t =
      ∫ t in a..b, (mainK t + remR (-Real.log t) / t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    exact rateH_decomp (lt_of_lt_of_le ha ht.1) (ht.2.trans hb)
  have hi_main : IntervalIntegrable mainK volume a b := by
    have hsum : IntervalIntegrable (fun t => mainK t + remR (-Real.log t) / t) volume a b :=
      (hint_all a b ha hbpos).congr fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        exact rateH_decomp (lt_of_lt_of_le ha ht.1.le) (ht.2.trans hb)
    simpa using hsum.sub hi_rem
  rw [hdiff, hcongr, intervalIntegral.integral_add hi_main hi_rem,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi_main,
      integral_remR_change_var ha hab hb]
  dsimp only [G]; ring

/-- Global uniform bound `|logConfF r| ≤ logBound` and `ellLambda⁻¹ ≤ confF r ≤ ellLambda`. -/
def logBound : ℝ :=
  8 * Real.log 2 + 1 + ∫ t in r1..r0, |rateH t|

def ellLambda : ℝ := Real.exp logBound + 1

lemma logBound_pos : 0 < logBound := by
  have hnonneg : 0 ≤ ∫ t in r1..r0, |rateH t| :=
    intervalIntegral.integral_nonneg r1_lt_r0.le fun _ _ => abs_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logBound; linarith

lemma one_lt_ellLambda : 1 < ellLambda := by
  unfold ellLambda; linarith [Real.exp_pos logBound]

lemma abs_logConfF_le (r : ℝ) : |logConfF r| ≤ logBound := by
  have htr_nonneg : 0 ≤ ∫ t in r1..r0, |rateH t| :=
    intervalIntegral.integral_nonneg r1_lt_r0.le fun _ _ => abs_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hr : 0 < r
  · by_cases hge : r0 ≤ r
    · rw [logConfF_eq_zero_of_ge_r0 hge, abs_zero]; exact logBound_pos.le
    · push Not at hge
      have habs_tr : ∀ s ∈ Icc r1 r0, |logConfF s| ≤ ∫ t in r1..r0, |rateH t| := fun s hs => by
        have hspos : 0 < s := lt_of_lt_of_le r1_pos hs.1
        rw [logConfF, if_pos hspos, abs_neg]
        have hi : ∀ a b, r1 ≤ a → b ≤ r0 → a ≤ b →
            IntervalIntegrable (fun t => |rateH t|) volume a b := fun a b ha hb hab =>
          (contDiffOn_rateH.continuousOn.abs.mono fun t ht => by
            rw [Set.uIcc_of_le hab] at ht
            exact lt_of_lt_of_le r1_pos (ha.trans ht.1)).intervalIntegrable
        calc |∫ t in s..r0, rateH t|
            ≤ ∫ t in s..r0, |rateH t| := intervalIntegral.abs_integral_le_integral_abs hs.2
          _ ≤ (∫ t in r1..s, |rateH t|) + ∫ t in s..r0, |rateH t| := by
              have hnn : 0 ≤ ∫ t in r1..s, |rateH t| :=
                intervalIntegral.integral_nonneg hs.1 fun _ _ => abs_nonneg _
              linarith
          _ = ∫ t in r1..r0, |rateH t| :=
              intervalIntegral.integral_add_adjacent_intervals
                (hi r1 s le_rfl (hs.2) hs.1) (hi s r0 hs.1 le_rfl hs.2)
      by_cases hle : r ≤ r1
      · have hdec := logConfF_sub_of_le_r1 hr hle le_rfl
        have hlog_bd : ∀ s : ℝ, |Real.log (1 + eps * osc s)| ≤ Real.log 2 := fun s => by
          have hs1 : 1 / 2 ≤ 1 + eps * osc s := by
            unfold osc
            nlinarith [(abs_le.mp (Real.abs_sin_le_one (Real.log (-Real.log s)))).1,
              eps_pos, eps_le_eighth]
          have hs2 : 1 + eps * osc s ≤ 2 := by
            unfold osc
            nlinarith [(abs_le.mp (Real.abs_sin_le_one (Real.log (-Real.log s)))).2,
              eps_pos, eps_le_eighth]
          rw [abs_le]
          refine ⟨?_, Real.log_le_log (by linarith) hs2⟩
          have : -Real.log 2 = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
          rw [this]; exact Real.log_le_log (by norm_num) hs1
        have hLr1 : -Real.log r1 = 20 := by unfold r1; rw [Real.log_exp]; norm_num
        have hrem : |∫ u in (-Real.log r1)..(-Real.log r), remR u| ≤ 1 := by
          refine (abs_integral_remR_le (by linarith)
            (neg_le_neg (Real.log_le_log hr hle))).trans ?_
          rw [hLr1]; norm_num
        have heq : logConfF r = logConfF r1 + (4 * Real.log (1 + eps * osc r1) -
            4 * Real.log (1 + eps * osc r) -
            ∫ u in (-Real.log r1)..(-Real.log r), remR u) := by linarith
        have hr1_bd := habs_tr r1 ⟨le_rfl, r1_lt_r0.le⟩
        have h1 := hlog_bd r
        have h2 := hlog_bd r1
        rw [heq]; unfold logBound
        have ha1 := abs_add_le (logConfF r1)
          (4 * Real.log (1 + eps * osc r1) - 4 * Real.log (1 + eps * osc r) -
            ∫ u in (-Real.log r1)..(-Real.log r), remR u)
        have ha2 := abs_sub (4 * Real.log (1 + eps * osc r1) - 4 * Real.log (1 + eps * osc r))
          (∫ u in (-Real.log r1)..(-Real.log r), remR u)
        have ha3 := abs_sub (4 * Real.log (1 + eps * osc r1)) (4 * Real.log (1 + eps * osc r))
        simp only [abs_mul, show |(4 : ℝ)| = 4 by norm_num] at ha3
        linarith
      · push Not at hle
        exact (habs_tr r ⟨hle.le, hge.le⟩).trans (by unfold logBound; linarith)
  · rw [logConfF, if_neg hr, abs_zero]; exact logBound_pos.le

lemma confF_bounds (r : ℝ) : ellLambda⁻¹ ≤ confF r ∧ confF r ≤ ellLambda := by
  have hb := abs_le.mp (abs_logConfF_le r)
  have hhi : confF r ≤ ellLambda := by
    unfold confF ellLambda
    linarith [Real.exp_le_exp.mpr hb.2]
  have hlo : ellLambda⁻¹ ≤ confF r := by
    have h1 : (Real.exp logBound)⁻¹ ≤ confF r := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr hb.1
    have h2 : ellLambda⁻¹ ≤ (Real.exp logBound)⁻¹ :=
      inv_anti₀ (Real.exp_pos _) (by unfold ellLambda; linarith)
    exact h2.trans h1
  exact ⟨hlo, hhi⟩

/-- Oscillation of `confF(r)` as `r → 0⁺`: `confF` has no limit at `0`. -/
lemma confF_no_limit_at_zero :
    ¬ ∃ c : ℝ, Tendsto confF (𝓝[>] 0) (𝓝 c) := by
  rintro ⟨c, hc⟩
  let rP : ℕ → ℝ := fun m => Real.exp (-Real.exp (2 * (m : ℝ) * Real.pi + Real.pi / 2))
  let rM : ℕ → ℝ := fun m => Real.exp (-Real.exp (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2))
  have hLP : ∀ m : ℕ, -Real.log (rP m) = Real.exp (2 * (m : ℝ) * Real.pi + Real.pi / 2) :=
    fun m => by simp [rP]
  have hLM : ∀ m : ℕ, -Real.log (rM m) = Real.exp (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2) :=
    fun m => by simp [rM]
  have hposP : ∀ m, 0 < rP m := fun _ => Real.exp_pos _
  have hposM : ∀ m, 0 < rM m := fun _ => Real.exp_pos _
  have hM_le_P : ∀ m, rM m ≤ rP m := fun m =>
    Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr (by linarith [Real.pi_pos])))
  have htendP : Tendsto rP atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hposP⟩
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp ?_))
    exact ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_mul_const
      Real.pi_pos).atTop_add tendsto_const_nhds
  have htendM : Tendsto rM atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hposM⟩
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp ?_))
    exact ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_mul_const
      Real.pi_pos).atTop_add tendsto_const_nhds
  have hcpos : 0 < c :=
    lt_of_lt_of_le (inv_pos.mpr (lt_trans zero_lt_one one_lt_ellLambda))
      (ge_of_tendsto hc (Eventually.of_forall fun r => (confF_bounds r).1))
  have hlogP : Tendsto (logConfF ∘ rP) atTop (𝓝 (Real.log c)) := by
    have := (Real.continuousAt_log hcpos.ne').tendsto.comp (hc.comp htendP)
    simpa [Function.comp_def, confF] using this
  have hlogM : Tendsto (logConfF ∘ rM) atTop (𝓝 (Real.log c)) := by
    have := (Real.continuousAt_log hcpos.ne').tendsto.comp (hc.comp htendM)
    simpa [Function.comp_def, confF] using this
  have hzero : Tendsto (fun m => logConfF (rM m) - logConfF (rP m)) atTop (𝓝 0) := by
    simpa using hlogM.sub hlogP
  let gap : ℝ := 4 * (Real.log (1 + eps) - Real.log (1 - eps))
  have hgap : 0 < gap := by
    have h1 : 0 < 1 - eps := by linarith [eps_le_eighth]
    have h2 : Real.log (1 - eps) < Real.log (1 + eps) := Real.log_lt_log h1 (by linarith [eps_pos])
    unfold gap; linarith
  have hoscP : ∀ m : ℕ, osc (rP m) = 1 := fun m => by
    unfold osc; rw [hLP, Real.log_exp]
    have : 2 * (m : ℝ) * Real.pi + Real.pi / 2 = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_nat_mul_two_pi _ m, Real.sin_pi_div_two]
  have hoscM : ∀ m : ℕ, osc (rM m) = -1 := fun m => by
    unfold osc; rw [hLM, Real.log_exp]
    have : 2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2 =
        Real.pi / 2 + Real.pi + (m : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_nat_mul_two_pi _ m, Real.sin_add_pi, Real.sin_pi_div_two]
  have hlarge : ∀ᶠ m : ℕ in atTop, gap / 2 ≤ |logConfF (rM m) - logConfF (rP m)| := by
    have h1 : ∀ᶠ m : ℕ in atTop, max (20 : ℝ) (2 / gap) ≤
        Real.exp (2 * (m : ℝ) * Real.pi + Real.pi / 2) :=
      (Real.tendsto_exp_atTop.comp
        (((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_mul_const
          Real.pi_pos).atTop_add tendsto_const_nhds)).eventually_ge_atTop _
    filter_upwards [h1] with m hm
    have hm20 : 20 ≤ -Real.log (rP m) := by rw [hLP]; exact (le_max_left _ _).trans hm
    have hrP_le : rP m ≤ r1 := by
      unfold r1; rw [← Real.exp_log (hposP m)]; exact Real.exp_le_exp.mpr (by linarith)
    have hdec := logConfF_sub_of_le_r1 (hposM m) (hM_le_P m) hrP_le
    rw [hoscM, hoscP] at hdec
    have hrem : |∫ u in (-Real.log (rP m))..(-Real.log (rM m)), remR u| ≤ gap / 2 := by
      refine (abs_integral_remR_le hm20
        (neg_le_neg (Real.log_le_log (hposM m) (hM_le_P m)))).trans ?_
      have hmg : 2 / gap ≤ -Real.log (rP m) := by rw [hLP]; exact (le_max_right _ _).trans hm
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have := (div_le_iff₀ hgap).mp hmg
      linarith
    have hval : logConfF (rM m) - logConfF (rP m) =
        gap - ∫ u in (-Real.log (rP m))..(-Real.log (rM m)), remR u := by
      rw [hdec]; unfold gap; ring
    rw [hval]
    have hrb2 := (abs_le.mp hrem).2
    rw [le_abs]; left; linarith
  have hzero_abs : Tendsto (fun m => |logConfF (rM m) - logConfF (rP m)|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hzero
  have hlim : gap / 2 ≤ 0 := ge_of_tendsto hzero_abs hlarge
  linarith

/-- Derivative bounds `|rateH r| ≤ C / (r L)` and `|deriv rateH r| ≤ C / (r^2 L)` on `(0, r1]`. -/
lemma rateH_and_deriv_bounds {r : ℝ} (hr : 0 < r) (hr1 : r ≤ r1) :
    let L := -Real.log r
    |rateH r| ≤ 2 / (r * L) ∧ |deriv rateH r| ≤ 40 / (r ^ 2 * L) := by
  have hL : 20 ≤ -Real.log r := neg_log_ge_of_le_exp hr hr1
  have hLpos : 0 < -Real.log r := by linarith
  have hlog_ne : Real.log r ≠ 0 := by linarith
  have hr_lt1 : r < 1 := lt_trans (lt_of_le_of_lt hr1 r1_lt_r0) r0_lt_one
  have heps : eps ≤ 1 / 8 := eps_le_eighth
  -- Express `r * rateH r = phi(-log r)` on `(0, r1]`.
  let phi : ℝ → ℝ := fun u =>
    eps * (4 * u * Real.cos (Real.log u) + Real.sin (Real.log u) + Real.cos (Real.log u)) /
      (u * (u * (1 + eps * Real.sin (Real.log u)) - eps * Real.cos (Real.log u)))
  have hrate_eq : ∀ t ∈ Ioc 0 r1, rateH t = phi (-Real.log t) / t := fun t ht => by
    have hLt : 20 ≤ -Real.log t := neg_log_ge_of_le_exp ht.1 ht.2
    have hLtp : 0 < -Real.log t := by linarith
    have hlogt_ne : Real.log t ≠ 0 := by linarith
    have hDt : 0 < 1 + eps * Real.sin (Real.log (-Real.log t)) -
        eps * Real.cos (Real.log (-Real.log t)) / (-Real.log t) := by
      have : eps * Real.cos (Real.log (-Real.log t)) / (-Real.log t) ≤ 1 / 8 := by
        rw [div_le_iff₀ hLtp]
        nlinarith [(abs_le.mp (Real.abs_cos_le_one (Real.log (-Real.log t)))).2, eps_pos, heps]
      nlinarith [(abs_le.mp (Real.abs_sin_le_one (Real.log (-Real.log t)))).1, eps_pos, heps]
    have hDt2 : (-Real.log t) * (1 + eps * Real.sin (Real.log (-Real.log t))) -
        eps * Real.cos (Real.log (-Real.log t)) ≠ 0 := by
      have : (-Real.log t) * (1 + eps * Real.sin (Real.log (-Real.log t)) -
          eps * Real.cos (Real.log (-Real.log t)) / (-Real.log t)) =
          (-Real.log t) * (1 + eps * Real.sin (Real.log (-Real.log t))) -
          eps * Real.cos (Real.log (-Real.log t)) := by field_simp; ring
      have hmp : 0 < (-Real.log t) * (1 + eps * Real.sin (Real.log (-Real.log t)) - eps * Real.cos (Real.log (-Real.log t)) / (-Real.log t)) := mul_pos hLtp hDt
      linarith
    dsimp only [phi]
    have htne : t ≠ 0 := ht.1.ne'
    have hden_ne : (-Real.log t) * (1 + eps * Real.sin (Real.log (-Real.log t))) -
        eps * Real.cos (Real.log (-Real.log t)) ≠ 0 := hDt2
    have hD'' : 1 + eps * Real.sin (Real.log (-Real.log t)) +
        t * (eps * oscD1 t) ≠ 0 := by
      unfold oscD1
      have : t * (eps * (-Real.cos (Real.log (-Real.log t)) / (t * (-Real.log t)))) =
          -(eps * Real.cos (Real.log (-Real.log t)) / (-Real.log t)) := by field_simp
      linarith [hDt]
    unfold rateH
    rw [deriv_rho_eq ht.1, deriv2_rho_eq ht.1, deriv_sig_on_le_r1 ht.1 ht.2,
        deriv2_sig_on_le_r1 ht.1 ht.2]
    unfold rho
    rw [sig_eq_osc_of_le_r1 ht.1 ht.2]
    unfold osc oscD1 oscD2
    dsimp only
    set Lt := -Real.log t
    have hLt_ne : Lt ≠ 0 := hLtp.ne'
    set sn := Real.sin (Real.log Lt)
    set cs := Real.cos (Real.log Lt)
    have hden_eq : 1 + eps * sn + t * (eps * (-cs / (t * Lt))) =
        (Lt * (1 + eps * sn) - eps * cs) / Lt := by field_simp; ring
    have hd2_eq : t * (eps * ((Lt * cs - sn - cs) / (t ^ 2 * Lt ^ 2))) +
          5 * (eps * (-cs / (t * Lt))) =
        eps * (-sn - cs - 4 * Lt * cs) / (t * Lt ^ 2) := by field_simp; ring
    rw [hden_eq, hd2_eq]
    field_simp
    ring
  have hphi_bd : ∀ u : ℝ, 20 ≤ u → |phi u| ≤ 2 / u := fun u hu => by
    have hup : 0 < u := by linarith
    set s := Real.sin (Real.log u)
    set c := Real.cos (Real.log u)
    have hs := Real.abs_sin_le_one (Real.log u)
    have hc := Real.abs_cos_le_one (Real.log u)
    have hnum : |eps * (4 * u * c + s + c)| ≤ u := by
      rw [abs_mul, abs_of_pos eps_pos]
      have h1 : |4 * u * c| ≤ 4 * u := by
        rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hc
      have h2 : |4 * u * c + s + c| ≤ 4 * u + 2 := by
        linarith [abs_add_le (4 * u * c + s) c, abs_add_le (4 * u * c) s]
      nlinarith [eps_pos, heps]
    have hden : 1 / 2 * u ≤ u * (1 + eps * s) - eps * c := by
      have h1 : 7 / 8 ≤ 1 + eps * s := by nlinarith [(abs_le.mp hs).1, eps_pos, heps]
      have h2 : eps * c ≤ 1 / 8 := by nlinarith [(abs_le.mp hc).2, eps_pos, heps]
      nlinarith
    dsimp only [phi]
    rw [abs_div, abs_of_pos (mul_pos hup (by linarith))]
    rw [div_le_div_iff₀ (mul_pos hup (by linarith)) hup]
    nlinarith [sq_nonneg u]
  have h1 : |rateH r| ≤ 2 / (r * (-Real.log r)) := by
    rw [hrate_eq r ⟨hr, hr1⟩, abs_div, abs_of_pos hr]
    calc |phi (-Real.log r)| / r
        ≤ (2 / (-Real.log r)) / r := div_le_div_of_nonneg_right (hphi_bd _ hL) hr.le
      _ = 2 / (r * (-Real.log r)) := by rw [div_div, mul_comm]
  -- Compute exact derivative of `phi` and bound `|deriv phi u| ≤ 20 / u` for `u ≥ 20`.
  let phiNum : ℝ → ℝ := fun u =>
    eps * (4 * u * Real.cos (Real.log u) + Real.sin (Real.log u) + Real.cos (Real.log u))
  let phiDen : ℝ → ℝ := fun u =>
    u * (u * (1 + eps * Real.sin (Real.log u)) - eps * Real.cos (Real.log u))
  let phiNum' : ℝ → ℝ := fun u =>
    eps * (4 * Real.cos (Real.log u) - 4 * Real.sin (Real.log u) +
      (Real.cos (Real.log u) - Real.sin (Real.log u)) / u)
  let phiDen' : ℝ → ℝ := fun u =>
    2 * u * (1 + eps * Real.sin (Real.log u)) + u * eps * Real.cos (Real.log u) -
      eps * Real.cos (Real.log u) + eps * Real.sin (Real.log u)
  have hphi_deriv : ∀ u : ℝ, 19 < u →
      HasDerivAt phi ((phiNum' u * phiDen u - phiNum u * phiDen' u) / phiDen u ^ 2) u := by
    intro u hu
    have hup : 0 < u := by linarith
    have hs := Real.abs_sin_le_one (Real.log u)
    have hc := Real.abs_cos_le_one (Real.log u)
    have hden_pos : 0 < phiDen u := by
      have h1 : 7 / 8 ≤ 1 + eps * Real.sin (Real.log u) := by
        nlinarith [(abs_le.mp hs).1, eps_pos, heps]
      have h2 : eps * Real.cos (Real.log u) ≤ 1 / 8 := by
        nlinarith [(abs_le.mp hc).2, eps_pos, heps]
      exact mul_pos hup (by nlinarith)
    have hd_sin : HasDerivAt (fun w => Real.sin (Real.log w)) (Real.cos (Real.log u) / u) u :=
      ((Real.hasDerivAt_sin (Real.log u)).comp u (Real.hasDerivAt_log hup.ne')).congr_deriv
        (by ring)
    have hd_cos : HasDerivAt (fun w => Real.cos (Real.log w)) (-Real.sin (Real.log u) / u) u :=
      ((Real.hasDerivAt_cos (Real.log u)).comp u (Real.hasDerivAt_log hup.ne')).congr_deriv
        (by ring)
    have hdn : HasDerivAt phiNum (phiNum' u) u := by
      have h1 : HasDerivAt (fun w => 4 * w * Real.cos (Real.log w))
          (4 * Real.cos (Real.log u) - 4 * Real.sin (Real.log u)) u :=
        (((hasDerivAt_id' u).const_mul 4).mul hd_cos).congr_deriv (by have := hup.ne'; field_simp; ring)
      exact (((h1.add hd_sin).add hd_cos).const_mul eps).congr_deriv
        (by dsimp only [phiNum']; field_simp; ring)
    have hdd : HasDerivAt phiDen (phiDen' u) u := by
      have h1 : HasDerivAt (fun w => w * (1 + eps * Real.sin (Real.log w)) -
            eps * Real.cos (Real.log w))
          (1 * (1 + eps * Real.sin (Real.log u)) + u * (eps * (Real.cos (Real.log u) / u)) -
            eps * (-Real.sin (Real.log u) / u)) u :=
        ((hasDerivAt_id' u).mul ((hd_sin.const_mul eps).const_add 1)).sub
          (hd_cos.const_mul eps)
      exact ((hasDerivAt_id' u).mul h1).congr_deriv
        (by dsimp only [phiDen']; have := hup.ne'; field_simp; ring)
    exact hdn.div hdd hden_pos.ne'
  have hphi'_bd : ∀ u : ℝ, 20 ≤ u →
      |(phiNum' u * phiDen u - phiNum u * phiDen' u) / phiDen u ^ 2| ≤ 30 / u := by
    intro u hu
    have hup : 0 < u := by linarith
    have hs := Real.abs_sin_le_one (Real.log u)
    have hc := Real.abs_cos_le_one (Real.log u)
    have hden_lo : 1 / 2 * u ^ 2 ≤ phiDen u := by
      dsimp only [phiDen]
      have : 1 / 2 * u ≤ u * (1 + eps * Real.sin (Real.log u)) - eps * Real.cos (Real.log u) := by
        have h1 : 7 / 8 ≤ 1 + eps * Real.sin (Real.log u) := by
          nlinarith [(abs_le.mp hs).1, eps_pos, heps]
        have h2 : eps * Real.cos (Real.log u) ≤ 1 / 8 := by
          nlinarith [(abs_le.mp hc).2, eps_pos, heps]
        nlinarith
      nlinarith
    have hden_hi : |phiDen u| ≤ 2 * u ^ 2 := by
      rw [abs_of_pos (by nlinarith [sq_pos_of_pos hup])]
      dsimp only [phiDen]
      have : u * (1 + eps * Real.sin (Real.log u)) - eps * Real.cos (Real.log u) ≤ 2 * u := by
        have h1 : 1 + eps * Real.sin (Real.log u) ≤ 9 / 8 := by
          nlinarith [(abs_le.mp hs).2, eps_pos, heps]
        have h2 : -(1 / 8 : ℝ) ≤ eps * Real.cos (Real.log u) := by
          nlinarith [(abs_le.mp hc).1, eps_pos, heps]
        nlinarith
      nlinarith
    have hn_hi : |phiNum u| ≤ u := by
      dsimp only [phiNum]; rw [abs_mul, abs_of_pos eps_pos]
      have h1 : |4 * u * Real.cos (Real.log u)| ≤ 4 * u := by
        rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hc
      have h2 : |4 * u * Real.cos (Real.log u) + Real.sin (Real.log u) +
          Real.cos (Real.log u)| ≤ 4 * u + 2 := by
        linarith [abs_add_le (4 * u * Real.cos (Real.log u) + Real.sin (Real.log u))
          (Real.cos (Real.log u)),
          abs_add_le (4 * u * Real.cos (Real.log u)) (Real.sin (Real.log u))]
      nlinarith [eps_pos, heps]
    have hn'_hi : |phiNum' u| ≤ 2 := by
      dsimp only [phiNum']; rw [abs_mul, abs_of_pos eps_pos]
      have hdiv : |(Real.cos (Real.log u) - Real.sin (Real.log u)) / u| ≤ 1 := by
        rw [abs_div, abs_of_pos hup, div_le_one hup]
        linarith [abs_sub (Real.cos (Real.log u)) (Real.sin (Real.log u))]
      have hsum : |4 * Real.cos (Real.log u) - 4 * Real.sin (Real.log u) +
          (Real.cos (Real.log u) - Real.sin (Real.log u)) / u| ≤ 9 := by
        have h4 : |4 * Real.cos (Real.log u) - 4 * Real.sin (Real.log u)| ≤ 8 := by
          have := abs_sub (4 * Real.cos (Real.log u)) (4 * Real.sin (Real.log u))
          simp only [abs_mul, show |(4 : ℝ)| = 4 by norm_num] at this; linarith
        linarith [abs_add_le (4 * Real.cos (Real.log u) - 4 * Real.sin (Real.log u))
          ((Real.cos (Real.log u) - Real.sin (Real.log u)) / u)]
      nlinarith [eps_pos, heps]
    have hd'_hi : |phiDen' u| ≤ 3 * u := by
      dsimp only [phiDen']
      have hes1 : -(1 / 8 : ℝ) ≤ eps * Real.sin (Real.log u) := by
        nlinarith [(abs_le.mp hs).1, eps_pos, heps]
      have hes2 : eps * Real.sin (Real.log u) ≤ 1 / 8 := by
        nlinarith [(abs_le.mp hs).2, eps_pos, heps]
      have hec1 : -(1 / 8 : ℝ) ≤ eps * Real.cos (Real.log u) := by
        nlinarith [(abs_le.mp hc).1, eps_pos, heps]
      have hec2 : eps * Real.cos (Real.log u) ≤ 1 / 8 := by
        nlinarith [(abs_le.mp hc).2, eps_pos, heps]
      have h1 : 2 * u * (1 + eps * Real.sin (Real.log u)) + u * eps * Real.cos (Real.log u) -
          eps * Real.cos (Real.log u) + eps * Real.sin (Real.log u) ≤ 3 * u := by
        have : u * (eps * Real.cos (Real.log u)) ≤ u * (1 / 8) :=
          mul_le_mul_of_nonneg_left hec2 hup.le
        have : u * (eps * Real.sin (Real.log u)) ≤ u * (1 / 8) :=
          mul_le_mul_of_nonneg_left hes2 hup.le
        linarith
      have h2 : -3 * u ≤ 2 * u * (1 + eps * Real.sin (Real.log u)) +
          u * eps * Real.cos (Real.log u) -
          eps * Real.cos (Real.log u) + eps * Real.sin (Real.log u) := by
        have : u * (-(1 / 8 : ℝ)) ≤ u * (eps * Real.cos (Real.log u)) :=
          mul_le_mul_of_nonneg_left hec1 hup.le
        have : u * (-(1 / 8 : ℝ)) ≤ u * (eps * Real.sin (Real.log u)) :=
          mul_le_mul_of_nonneg_left hes1 hup.le
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have htop : |phiNum' u * phiDen u - phiNum u * phiDen' u| ≤ 7 * u ^ 3 := by
      have ha : |phiNum' u * phiDen u| ≤ 4 * u ^ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg (phiDen u)]
      have hb : |phiNum u * phiDen' u| ≤ 3 * u ^ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg (phiDen' u)]
      have : 7 * u ^ 2 ≤ 7 * u ^ 3 := by nlinarith [sq_nonneg u]
      linarith [abs_sub (phiNum' u * phiDen u) (phiNum u * phiDen' u)]
    have hu4 : 0 < u ^ 4 := pow_pos hup 4
    have hbot : 1 / 4 * u ^ 4 ≤ phiDen u ^ 2 := by
      have : (1 / 2 * u ^ 2) ^ 2 ≤ phiDen u ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden_lo 2
      linarith
    have hpd2 : 0 < phiDen u ^ 2 := by linarith
    rw [abs_div, abs_of_pos hpd2, div_le_div_iff₀ hpd2 hup]
    have : |phiNum' u * phiDen u - phiNum u * phiDen' u| * u ≤ 7 * u ^ 4 := by
      calc |phiNum' u * phiDen u - phiNum u * phiDen' u| * u
          ≤ (7 * u ^ 3) * u := mul_le_mul_of_nonneg_right htop hup.le
        _ = 7 * u ^ 4 := by ring
    linarith
  have hd_formula : ∀ t ∈ Ioo 0 r1, deriv rateH t =
      (-((phiNum' (-Real.log t) * phiDen (-Real.log t) -
          phiNum (-Real.log t) * phiDen' (-Real.log t)) / phiDen (-Real.log t) ^ 2) -
        phi (-Real.log t)) / t ^ 2 := fun t ht => by
    have hLt : 20 ≤ -Real.log t := neg_log_ge_of_le_exp ht.1 ht.2.le
    have hev : rateH =ᶠ[𝓝 t] fun s => phi (-Real.log s) / s :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hrate_eq s ⟨hs.1, hs.2.le⟩
    set dphi : ℝ := (phiNum' (-Real.log t) * phiDen (-Real.log t) -
        phiNum (-Real.log t) * phiDen' (-Real.log t)) / phiDen (-Real.log t) ^ 2
    have hc1 : HasDerivAt (fun s => phi (-Real.log s)) (dphi * -t⁻¹) t :=
      HasDerivAt.comp (h₂ := phi) (h := fun s => -Real.log s) t
        (hphi_deriv (-Real.log t) (by linarith)) (hasDerivAt_neg_log ht.1)
    have hdp : HasDerivAt (fun s => phi (-Real.log s) / s)
        ((dphi * -t⁻¹ * t - phi (-Real.log t) * 1) / t ^ 2) t :=
      hc1.div (hasDerivAt_id' t) ht.1.ne'
    rw [hev.deriv_eq, hdp.deriv]
    have htne : t ≠ 0 := ht.1.ne'
    field_simp
  have hd_le_open : ∀ t ∈ Ioo 0 r1, |deriv rateH t| ≤ 40 / (t ^ 2 * (-Real.log t)) := by
    intro t ht
    have hLt : 20 ≤ -Real.log t := neg_log_ge_of_le_exp ht.1 ht.2.le
    have hLtp : 0 < -Real.log t := by linarith
    have hlogt_ne : Real.log t ≠ 0 := by linarith
    rw [hd_formula t ht, abs_div, abs_of_pos (sq_pos_of_pos ht.1)]
    have hb1 := hphi'_bd (-Real.log t) hLt
    have hb2 := hphi_bd (-Real.log t) hLt
    have hsum : |-((phiNum' (-Real.log t) * phiDen (-Real.log t) -
          phiNum (-Real.log t) * phiDen' (-Real.log t)) / phiDen (-Real.log t) ^ 2) -
        phi (-Real.log t)| ≤ 40 / (-Real.log t) := by
      have hsub := abs_sub
        (-((phiNum' (-Real.log t) * phiDen (-Real.log t) -
          phiNum (-Real.log t) * phiDen' (-Real.log t)) / phiDen (-Real.log t) ^ 2))
        (phi (-Real.log t))
      rw [abs_neg] at hsub
      have : 30 / (-Real.log t) + 2 / (-Real.log t) ≤ 40 / (-Real.log t) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hLtp.le
      linarith
    calc _ ≤ (40 / (-Real.log t)) / t ^ 2 :=
          div_le_div_of_nonneg_right hsum (sq_nonneg t)
      _ = 40 / (t ^ 2 * (-Real.log t)) := by rw [div_div, mul_comm]
  refine ⟨h1, ?_⟩
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · exact hd_le_open r ⟨hr, hlt⟩
  · have hne : (𝓝[<] r1).NeBot := nhdsWithin_Iio_neBot rfl.le
    have hc1 : ContinuousAt (deriv rateH) r1 :=
      ((contDiffOn_rateH.contDiffAt (Ioi_mem_nhds r1_pos)).derivInfty).continuousAt
    have hLr1 : 0 < -Real.log r1 := by linarith
    have hc2 : ContinuousAt (fun t => 40 / (t ^ 2 * (-Real.log t))) r1 :=
      continuousAt_const.div ((continuousAt_id.pow 2).mul (hasDerivAt_neg_log r1_pos).continuousAt)
        (by positivity)
    exact le_of_tendsto_of_tendsto
      (hc1.abs.tendsto.mono_left nhdsWithin_le_nhds)
      (hc2.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT r1_pos) fun t ht => hd_le_open t ht)

def confDerivConst : ℝ := 50 * ellLambda

lemma confF_deriv_bounds {r : ℝ} (hr : 0 < r) (hr1 : r ≤ r1) :
    |deriv confF r| ≤ confDerivConst / (r * (-Real.log r)) ∧
      |deriv (deriv confF) r| ≤ confDerivConst / (r ^ 2 * (-Real.log r)) := by
  have hL : 20 ≤ -Real.log r := neg_log_ge_of_le_exp hr hr1
  have hLpos : 0 < -Real.log r := by linarith
  have hlog_ne : Real.log r ≠ 0 := by linarith
  obtain ⟨hb1, hb2⟩ := rateH_and_deriv_bounds hr hr1
  have hf : confF r ≤ ellLambda := (confF_bounds r).2
  have hfpos : 0 < confF r := confF_pos r
  have hlam : 0 < ellLambda := lt_trans zero_lt_one one_lt_ellLambda
  refine ⟨?_, ?_⟩
  · rw [deriv_confF_eq hr, abs_mul, abs_of_pos hfpos]
    calc confF r * |rateH r|
        ≤ ellLambda * (2 / (r * (-Real.log r))) :=
          mul_le_mul hf hb1 (abs_nonneg _) hlam.le
      _ ≤ confDerivConst / (r * (-Real.log r)) := by
          unfold confDerivConst
          rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
          linarith
  · rw [deriv2_confF_eq hr, abs_mul, abs_of_pos hfpos]
    have hsq : rateH r ^ 2 ≤ 4 / (r ^ 2 * (-Real.log r)) := by
      have h0 : |rateH r| ^ 2 ≤ (2 / (r * (-Real.log r))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb1 2
      rw [sq_abs] at h0
      refine h0.trans ?_
      have heq : (2 / (r * (-Real.log r))) ^ 2 = 4 / (r ^ 2 * (-Real.log r) ^ 2) := by ring
      rw [heq]
      have hr2p : 0 < r ^ 2 := sq_pos_of_pos hr
      have hmul : r ^ 2 * (-Real.log r) ≤ r ^ 2 * (-Real.log r) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hr2p.le
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hr2p hLpos) hmul
    have hsum : |rateH r ^ 2 + deriv rateH r| ≤ 50 / (r ^ 2 * (-Real.log r)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _)]
      calc rateH r ^ 2 + |deriv rateH r|
          ≤ 4 / (r ^ 2 * (-Real.log r)) + 40 / (r ^ 2 * (-Real.log r)) := add_le_add hsq hb2
        _ ≤ 50 / (r ^ 2 * (-Real.log r)) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    calc confF r * |rateH r ^ 2 + deriv rateH r|
        ≤ ellLambda * (50 / (r ^ 2 * (-Real.log r))) :=
          mul_le_mul hf hsum (abs_nonneg _) hlam.le
      _ = confDerivConst / (r ^ 2 * (-Real.log r)) := by unfold confDerivConst; ring

/-! ### Section 3: 4D critical singular integrability and Fubini IBP across `2π ℤ^4` -/

lemma volume_ball_euc4_le {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball (0 : Euc4) R) ≤ ENNReal.ofReal (16 * R ^ 4) := by
  let e : Euc4 ≃ᵐ (Fin 4 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 4)
  let box : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ => Icc (-R) R
  have hsub : Metric.ball (0 : Euc4) R ⊆ e ⁻¹' box := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    intro i _
    have hi : |x.ofLp i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    exact abs_le.mp (hi.trans hx.le)
  calc volume (Metric.ball (0 : Euc4) R)
      ≤ volume (e ⁻¹' box) := measure_mono hsub
    _ = volume box := hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet
    _ = ∏ _i : Fin 4, ENNReal.ofReal (R - (-R)) := by
        rw [volume_pi_pi]; simp only [Real.volume_Icc]
    _ = ENNReal.ofReal (16 * R ^ 4) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by linarith)]
        congr 1; ring

lemma integrableOn_inv_r4_log2 :
    IntegrableOn (fun x : Euc4 => (‖x‖ ^ 4 * (-Real.log ‖x‖) ^ 2)⁻¹)
      (Metric.ball (0 : Euc4) r1) volume := by
  let g : Euc4 → ℝ := fun x => (‖x‖ ^ 4 * (-Real.log ‖x‖) ^ 2)⁻¹
  have hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : Euc4) r1)) := by
    have hc : ContinuousOn g (Metric.ball (0 : Euc4) r1 \ {0}) := by
      intro x ⟨hx, hne⟩
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hne
      have hx1 : ‖x‖ < 1 := lt_trans (by simpa using hx) (lt_trans r1_lt_r0 r0_lt_one)
      have hLp : 0 < -Real.log ‖x‖ := neg_pos.mpr (Real.log_neg hxp hx1)
      have hx1 : ‖x‖ < 1 := lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hx) (lt_trans r1_lt_r0 r0_lt_one)
      have hLne : -Real.log ‖x‖ ≠ 0 := (neg_pos.mpr (Real.log_neg hxp hx1)).ne'
      exact (ContinuousAt.inv₀ ((continuous_norm.continuousAt.pow 4).mul
        (((Real.continuousAt_log hxp.ne').comp continuous_norm.continuousAt).neg.pow 2))
        (mul_ne_zero (pow_ne_zero 4 hxp.ne') (pow_ne_zero 2 hLne))).continuousWithinAt
    have hopen : IsOpen (Metric.ball (0 : Euc4) r1 \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hae : volume.restrict (Metric.ball (0 : Euc4) r1 \ {0}) =
        volume.restrict (Metric.ball (0 : Euc4) r1) :=
      Measure.restrict_congr_set (by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc4))] with x hx
        exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩)
    rw [← hae]
    exact hc.aestronglyMeasurable hopen.measurableSet
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_def]
  let S' : ℕ → Set Euc4 := fun k =>
    {x : Euc4 | Real.exp (-((k + 21 : ℕ) : ℝ)) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp (-((k + 20 : ℕ) : ℝ))}
  have hS'_meas : ∀ k, MeasurableSet (S' k) := fun k =>
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hcover' : Metric.ball (0 : Euc4) r1 \ {0} ⊆ ⋃ k : ℕ, S' k := by
    intro x ⟨hx, hne⟩
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hxlt : ‖x‖ < r1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hL : 20 < -Real.log ‖x‖ := neg_log_gt_of_lt_exp hxp hxlt
    let k : ℕ := Nat.floor (-Real.log ‖x‖ - 20)
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · have hklt : -Real.log ‖x‖ - 20 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← Real.exp_log hxp]; refine Real.exp_le_exp.mpr ?_; push_cast; linarith
    · have hkle : (k : ℝ) ≤ -Real.log ‖x‖ - 20 := Nat.floor_le (by linarith)
      rw [← Real.exp_log hxp]; refine Real.exp_le_exp.mpr ?_; push_cast; linarith
  have hshell : ∀ k : ℕ, ∫⁻ x in S' k, ‖g x‖ₑ ∂volume ≤
      ENNReal.ofReal (16 * Real.exp 8 / ((k + 1 : ℕ) : ℝ) ^ 2) := fun k => by
    have hbd : ∀ x ∈ S' k, ‖g x‖ₑ ≤
        ENNReal.ofReal (Real.exp (4 * ((k + 21 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      intro x ⟨hlo, hhi⟩
      have hxp : 0 < ‖x‖ := lt_of_lt_of_le (Real.exp_pos _) hlo
      have hL : ((k + 20 : ℕ) : ℝ) ≤ -Real.log ‖x‖ := neg_log_ge_of_le_exp hxp hhi
      have hL1 : ((k + 1 : ℕ) : ℝ) ≤ -Real.log ‖x‖ := by
        have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 20 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left (by norm_num) k
        linarith
      have hgx_nn : 0 ≤ g x := by dsimp only [g]; positivity
      rw [Real.enorm_eq_ofReal hgx_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [g]
      have hr4 : Real.exp (-4 * ((k + 21 : ℕ) : ℝ)) ≤ ‖x‖ ^ 4 := by
        have h1 : Real.exp (-((k + 21 : ℕ) : ℝ)) ^ 4 ≤ ‖x‖ ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hlo 4
        rwa [← Real.exp_nat_mul, show (4 : ℕ) * -((k + 21 : ℕ) : ℝ) = -4 * ((k + 21 : ℕ) : ℝ) by
          push_cast; ring] at h1
      have hL2 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (-Real.log ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hL1 2
      have hLp' : 0 < -Real.log ‖x‖ := lt_of_lt_of_le (by positivity) hL1
      have hxp4L : 0 < ‖x‖ ^ 4 * (-Real.log ‖x‖) ^ 2 :=
        mul_pos (pow_pos hxp 4) (sq_pos_of_pos hLp')
      rw [inv_eq_one_div, div_le_div_iff₀ hxp4L (by positivity)]
      have hmul : Real.exp (-4 * ((k + 21 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
          ‖x‖ ^ 4 * (-Real.log ‖x‖) ^ 2 :=
        mul_le_mul hr4 hL2 (by positivity) (by positivity)
      calc 1 * ((k + 1 : ℕ) : ℝ) ^ 2
          = Real.exp (4 * ((k + 21 : ℕ) : ℝ)) *
              (Real.exp (-4 * ((k + 21 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (4 * ((k + 21 : ℕ) : ℝ)) * (‖x‖ ^ 4 * (-Real.log ‖x‖) ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    have hvol : volume (S' k) ≤
        ENNReal.ofReal (16 * Real.exp (-((k + 19 : ℕ) : ℝ)) ^ 4) := by
      refine (measure_mono fun x hx => ?_).trans (volume_ball_euc4_le (Real.exp_pos _).le)
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hx.2 (Real.exp_lt_exp.mpr (by push_cast; linarith))
    calc ∫⁻ x in S' k, ‖g x‖ₑ ∂volume
        ≤ ∫⁻ _x in S' k,
            ENNReal.ofReal (Real.exp (4 * ((k + 21 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2) ∂volume :=
          setLIntegral_mono' (hS'_meas k) hbd
      _ = ENNReal.ofReal (Real.exp (4 * ((k + 21 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2) *
            volume (S' k) := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (Real.exp (4 * ((k + 21 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2) *
            ENNReal.ofReal (16 * Real.exp (-((k + 19 : ℕ) : ℝ)) ^ 4) :=
          by gcongr
      _ = ENNReal.ofReal (16 * Real.exp 8 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.exp_nat_mul]
          have hexp : Real.exp (4 * ((k + 21 : ℕ) : ℝ)) *
              Real.exp ((4 : ℕ) * -((k + 19 : ℕ) : ℝ)) = Real.exp 8 := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          calc Real.exp (4 * ((k + 21 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2 *
                (16 * Real.exp ((4 : ℕ) * -((k + 19 : ℕ) : ℝ)))
              = 16 * (Real.exp (4 * ((k + 21 : ℕ) : ℝ)) *
                  Real.exp ((4 : ℕ) * -((k + 19 : ℕ) : ℝ))) / ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
            _ = 16 * Real.exp 8 / ((k + 1 : ℕ) : ℝ) ^ 2 := by rw [hexp]
  have hsum_fin : (∑' k : ℕ, ENNReal.ofReal (16 * Real.exp 8 / ((k + 1 : ℕ) : ℝ) ^ 2)) < ⊤ := by
    have hs : Summable (fun k : ℕ => 16 * Real.exp 8 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have h0 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
      simpa [div_eq_mul_inv] using h0.mul_left (16 * Real.exp 8)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  have hae : volume.restrict (Metric.ball (0 : Euc4) r1) =
      volume.restrict (Metric.ball (0 : Euc4) r1 \ {0}) :=
    Measure.restrict_congr_set (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc4))] with x hx
      exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩)
  calc ∫⁻ x in Metric.ball (0 : Euc4) r1, ‖g x‖ₑ ∂volume
      = ∫⁻ x in Metric.ball (0 : Euc4) r1 \ {0}, ‖g x‖ₑ ∂volume := by rw [hae]
    _ ≤ ∫⁻ x in ⋃ k : ℕ, S' k, ‖g x‖ₑ ∂volume := lintegral_mono_set hcover'
    _ ≤ ∑' k : ℕ, ∫⁻ x in S' k, ‖g x‖ₑ ∂volume := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (16 * Real.exp 8 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        ENNReal.tsum_le_tsum hshell
    _ < ⊤ := hsum_fin

lemma memLp_two_of_inv_r2_log {g : Euc4 → ℝ} {p : Euc4} {C : ℝ} (_hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball p r1)))
    (hbd : ∀ x ∈ Metric.ball p r1, x ≠ p → |g x| ≤ C / (‖x - p‖ ^ 2 * (-Real.log ‖x - p‖))) :
    MemLp g (ENNReal.ofReal 2) (volume.restrict (Metric.ball p r1)) := by
  have h2 : ENNReal.ofReal 2 = (2 : ENNReal) := by norm_num
  rw [h2, memLp_two_iff_integrable_sq hmeas]
  have hint0 : IntegrableOn (fun x : Euc4 => C ^ 2 * (‖x - p‖ ^ 4 * (-Real.log ‖x - p‖) ^ 2)⁻¹)
      (Metric.ball p r1) volume := by
    have hshift : IntegrableOn (fun y : Euc4 => C ^ 2 * (‖y‖ ^ 4 * (-Real.log ‖y‖) ^ 2)⁻¹)
        (Metric.ball (0 : Euc4) r1) volume := integrableOn_inv_r4_log2.const_mul (C ^ 2)
    have hmp : MeasurePreserving (fun x : Euc4 => x - p) volume volume :=
      measurePreserving_sub_right volume p
    have hpre : (fun x : Euc4 => x - p) ⁻¹' Metric.ball (0 : Euc4) r1 = Metric.ball p r1 := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    have h1 : Integrable ((Metric.ball (0 : Euc4) r1).indicator
        (fun y : Euc4 => C ^ 2 * (‖y‖ ^ 4 * (-Real.log ‖y‖) ^ 2)⁻¹)) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hshift
    have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.subRight p).measurableEmbedding).mpr h1
    rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet, ← hpre]
    exact h2
  refine hint0.mono' (hmeas.pow 2) ?_
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton p)] with x hne hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := pow_le_pow_left₀ (abs_nonneg _) (hbd x hx hne) 2
  rw [sq_abs] at h
  refine h.trans (le_of_eq ?_); ring

lemma integrableOn_of_memLp_two_ball {g : Euc4 → ℝ} {p : Euc4}
    (hg : MemLp g (ENNReal.ofReal 2) (volume.restrict (Metric.ball p r1))) :
    IntegrableOn g (Metric.ball p r1) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball p r1)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      have hmp := measurePreserving_sub_right volume p
      have hpre : (fun x : Euc4 => x - p) ⁻¹' Metric.ball (0 : Euc4) r1 = Metric.ball p r1 := by
        ext x; simp [Metric.mem_ball, dist_eq_norm]
      rw [← hpre, hmp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
      exact lt_of_le_of_lt (volume_ball_euc4_le r1_pos.le) ENNReal.ofReal_lt_top⟩
  exact hg.integrable (by norm_num)

/-- The discrete period lattice `2π ℤ^4 ⊆ Euc4`. -/
lemma isClosed_range_intCast : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hlo : (Int.floor x : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) fun h => hx ⟨Int.floor x, h⟩
  have hhi : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
  refine Filter.mem_of_superset (Ioo_mem_nhds hlo hhi) ?_
  rintro y ⟨hy1, hy2⟩ ⟨k, rfl⟩
  have h1 : Int.floor x < k := by exact_mod_cast hy1
  have h2 : k < Int.floor x + 1 := by exact_mod_cast hy2
  omega

def periodLattice : Set Euc4 :=
  {x | ∀ i : Fin 4, ∃ k : ℤ, x.ofLp i = (k : ℝ) * twoPi}

/-- Line-by-line Fubini integration by parts across `periodLattice`: since the projection of
`periodLattice` to the 3 transverse coordinates is countable (hence 3D Lebesgue measure `0`),
almost every coordinate line completely misses `periodLattice`! -/
lemma ibp_across_lattice {U : Set Euc4} (hU : IsOpen U) {F G : Euc4 → ℝ} (i : Fin 4)
    (hF_loc : LocallyIntegrableOn F U volume) (hG_loc : LocallyIntegrableOn G U volume)
    (hF_cont : ContinuousOn F (U \ periodLattice))
    (hG_cont : ContinuousOn G (U \ periodLattice))
    (hFG : ∀ x ∈ U \ periodLattice,
      HasDerivAt (fun t : ℝ => F (WithLp.toLp 2 (Function.update x.ofLp i t))) (G x) (x.ofLp i))
    {φ : Euc4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ U) :
    ∫ x in U, F x * partialDeriv 4 φ i x = -∫ x in U, G x * φ x := by
  have hK : IsCompact (tsupport φ) := hφ_supp
  have hpd_cont : Continuous (partialDeriv 4 φ i) := by
    unfold partialDeriv
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpd_supp : ∀ x, x ∉ tsupport φ → partialDeriv 4 φ i x = 0 := fun x hx => by
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx)
        fun y hy => image_eq_zero_of_notMem_tsupport hy
    unfold partialDeriv; rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]; simp
  let h1 : Euc4 → ℝ := U.indicator fun x => F x * partialDeriv 4 φ i x
  let h2 : Euc4 → ℝ := U.indicator fun x => G x * φ x
  have hint1 : Integrable h1 volume := by
    have hiK : IntegrableOn (fun x => F x * partialDeriv 4 φ i x) (tsupport φ) volume := by
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hpd_cont.continuousOn
      have hFi : IntegrableOn F (tsupport φ) volume := (hF_loc.mono_set hφ_sub).integrableOn_isCompact hK
      refine (hFi.norm.const_mul (max C 0)).mono'
        (hFi.aestronglyMeasurable.mul hpd_cont.aestronglyMeasurable.restrict) ?_
      rw [ae_restrict_iff' (isClosed_tsupport φ).measurableSet]
      exact Eventually.of_forall fun x hx => by
        rw [norm_mul, mul_comm (max C 0)]
        exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp ?_
    · intro x hx
      by_contra hnot
      apply hx
      simp only [h1, Set.indicator_apply_eq_zero]
      intro _; rw [hpd_supp x hnot, mul_zero]
    · exact hiK.congr_fun (fun x hx =>
        (Set.indicator_of_mem (hφ_sub hx) (fun z => F z * partialDeriv 4 φ i z)).symm)
        (isClosed_tsupport φ).measurableSet
  have hint2 : Integrable h2 volume := by
    have hiK : IntegrableOn (fun x => G x * φ x) (tsupport φ) volume := by
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
      have hGi : IntegrableOn G (tsupport φ) volume := (hG_loc.mono_set hφ_sub).integrableOn_isCompact hK
      refine (hGi.norm.const_mul (max C 0)).mono'
        (hGi.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable.restrict) ?_
      rw [ae_restrict_iff' (isClosed_tsupport φ).measurableSet]
      exact Eventually.of_forall fun x hx => by
        rw [norm_mul, mul_comm (max C 0)]
        exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp ?_
    · intro x hx
      by_contra hnot
      apply hx
      simp only [h2, Set.indicator_apply_eq_zero]
      intro _; rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · exact hiK.congr_fun (fun x hx =>
        (Set.indicator_of_mem (hφ_sub hx) (fun z => G z * φ z)).symm)
        (isClosed_tsupport φ).measurableSet
  have hsum_eq : (∫ x in U, F x * partialDeriv 4 φ i x) + (∫ x in U, G x * φ x) =
      ∫ x : Euc4, (h1 x + h2 x) := by
    rw [← integral_indicator hU.measurableSet, ← integral_indicator hU.measurableSet,
        ← integral_add hint1 hint2]
  suffices h0 : ∫ x : Euc4, (h1 x + h2 x) = 0 by linarith
  -- Decompose `Euc4 ≃ᵐ ℝ × (Fin 3 → ℝ)` along coordinate `i` via `piFinSuccAbove`.
  let splitE : ℝ × (Fin 3 → ℝ) ≃ᵐ Euc4 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))
  have hmp : MeasurePreserving splitE (volume.prod volume) volume :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) i).symm).trans
      (PiLp.volume_preserving_toLp (Fin 4))
  have hint_prod : Integrable (fun p : ℝ × (Fin 3 → ℝ) => h1 (splitE p) + h2 (splitE p))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb splitE.measurableEmbedding).mpr (hint1.add hint2)
  rw [← hmp.integral_comp splitE.measurableEmbedding, MeasureTheory.integral_prod_symm _ hint_prod]
  let badY : Set (Fin 3 → ℝ) := {y | ∀ j : Fin 3, ∃ k : ℤ, y j = (k : ℝ) * twoPi}
  have hbad_cnt : badY.Countable := by
    let f : (Fin 3 → ℤ) → (Fin 3 → ℝ) := fun k j => (k j : ℝ) * twoPi
    refine (Set.countable_range f).mono fun y hy => ?_
    choose k hk using hy
    exact ⟨k, funext fun j => (hk j).symm⟩
  have hbad_null : volume badY = 0 := hbad_cnt.measure_zero volume
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euc4)).mp hK.isBounded
  let R1 : ℝ := max R 0 + 1
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hbad_null] with y (hy : y ∉ badY)
  change (∫ t : ℝ, (h1 (splitE (t, y)) + h2 (splitE (t, y)))) = 0
  have hno_lat : ∀ t : ℝ, splitE (t, y) ∉ periodLattice := fun t hlat => hy fun j => by
    obtain ⟨k, hk⟩ := hlat (i.succAbove j)
    refine ⟨k, ?_⟩
    simpa [splitE, Fin.insertNth_apply_succAbove] using hk
  let line : ℝ → Euc4 := fun t => splitE (t, y)
  classical
  let Φ : ℝ → ℝ := fun t => if line t ∈ U then F (line t) * φ (line t) else 0
  have hderiv_line : ∀ t : ℝ, HasDerivAt Φ (h1 (line t) + h2 (line t)) t := fun t => by
    by_cases hmem : line t ∈ tsupport φ
    · have hxu : line t ∈ U := hφ_sub hmem
      have hxnot : line t ∉ periodLattice := hno_lat t
      have hupd : ∀ s : ℝ, WithLp.toLp 2 (Function.update (line t).ofLp i s) = line s := by
        intro s; ext m
        rcases eq_or_ne m i with rfl | hne
        · simp [line, splitE]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simp [line, splitE, hne]
      have hdF : HasDerivAt (fun s => F (line s)) (G (line t)) t := by
        have h0 := hFG (line t) ⟨hxu, hxnot⟩
        have hti : (line t).ofLp i = t := by simp [line, splitE]
        rw [hti] at h0
        simpa only [hupd] using h0
      have hdline : HasDerivAt line (EuclideanSpace.single i (1 : ℝ)) t := by
        have hlin : ∀ s : ℝ, line s = line t + (s - t) • EuclideanSpace.single i (1 : ℝ) := by
          intro s; ext m
          rcases eq_or_ne m i with rfl | hne
          · simp [line, splitE]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            simp [line, splitE, hne]
        have hd0 : HasDerivAt (fun s : ℝ => line t + (s - t) • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) t := by
          simpa using (((hasDerivAt_id t).sub_const t).smul_const
            (EuclideanSpace.single i (1 : ℝ))).const_add (line t)
        exact hd0.congr_of_eventuallyEq (Eventually.of_forall fun s => hlin s)
      have hdφ : HasDerivAt (fun s => φ (line s)) (partialDeriv 4 φ i (line t)) t := by
        exact (hφ.differentiable (by simp) (line t)).hasFDerivAt.comp_hasDerivAt t hdline
      have hprod := hdF.mul hdφ
      have hev : Φ =ᶠ[𝓝 t] fun s => F (line s) * φ (line s) := by
        have hcl : Continuous line :=
          (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
            (continuous_pi fun m => by
              rcases eq_or_ne m i with rfl | hne
              · simpa [Fin.insertNth_apply_same] using continuous_id'
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
                simpa [Fin.insertNth_apply_succAbove] using continuous_const)
        filter_upwards [hcl.continuousAt.preimage_mem_nhds (hU.mem_nhds hxu)] with s hs
        exact if_pos hs
      have hval : F (line t) * partialDeriv 4 φ i (line t) + G (line t) * φ (line t) =
          h1 (line t) + h2 (line t) := by simp [h1, h2, hxu]
      rw [← hval, add_comm]
      exact hprod.congr_of_eventuallyEq hev
    · have hcl : Continuous line :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
          (continuous_pi fun m => by
            rcases eq_or_ne m i with rfl | hne
            · simpa [Fin.insertNth_apply_same] using continuous_id'
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
              simpa [Fin.insertNth_apply_succAbove] using continuous_const)
      have hev : Φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hcl.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport φ).isOpen_compl.mem_nhds hmem)] with s hs
        dsimp only [Φ]
        split_ifs with hsu
        · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero]
        · rfl
      have hval : h1 (line t) + h2 (line t) = 0 := by
        by_cases hxu : line t ∈ U
        · simp [h1, h2, Set.indicator_of_mem hxu, hpd_supp _ hmem,
            image_eq_zero_of_notMem_tsupport hmem]
        · simp [h1, h2, Set.indicator_of_notMem hxu]
      rw [hval]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hvan : ∀ t : ℝ, R1 ≤ |t| → h1 (line t) + h2 (line t) = 0 ∧ Φ t = 0 := fun t ht => by
    have hnot : line t ∉ tsupport φ := fun hm => by
      have hb : ‖line t‖ ≤ R := by simpa using hR hm
      have hi : |t| ≤ ‖line t‖ := by
        have := PiLp.norm_apply_le (line t) i
        simpa [line, splitE] using this
      have : R < R1 := by unfold R1; linarith [le_max_left R 0]
      linarith
    refine ⟨?_, ?_⟩
    · by_cases hxu : line t ∈ U
      · simp [h1, h2, Set.indicator_of_mem hxu, hpd_supp _ hnot,
          image_eq_zero_of_notMem_tsupport hnot]
      · simp [h1, h2, Set.indicator_of_notMem hxu]
    · dsimp only [Φ]; split_ifs
      · rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      · rfl
  have hcont_rhs : Continuous (fun t : ℝ => h1 (line t) + h2 (line t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hcl : Continuous line :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
        (continuous_pi fun m => by
          rcases eq_or_ne m i with rfl | hne
          · simpa [Fin.insertNth_apply_same] using continuous_id'
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            simpa [Fin.insertNth_apply_succAbove] using continuous_const)
    by_cases hmem : line t ∈ tsupport φ
    · have hxu : line t ∈ U := hφ_sub hmem
      have hxu' : line t ∈ U \ periodLattice := ⟨hxu, hno_lat t⟩
      have hopen' : IsOpen (U \ periodLattice) := by
        refine isOpen_iff_forall_mem_open.mpr fun z ⟨hzu, hzl⟩ => ?_
        -- `periodLattice` is closed!
        have hcl_lat : IsClosed periodLattice := by
          have : periodLattice = ⋂ m : Fin 4,
              {w : Euc4 | ∃ k : ℤ, w.ofLp m = (k : ℝ) * twoPi} := by
            ext w; simp [periodLattice]
          rw [this]
          refine isClosed_iInter fun m => ?_
          have hcm : Continuous (fun w : Euc4 => w.ofLp m / twoPi) :=
            (((continuous_apply m).comp
              (EuclideanSpace.equiv (Fin 4) ℝ).continuous).div_const twoPi)
          have heq : {w : Euc4 | ∃ k : ℤ, w.ofLp m = (k : ℝ) * twoPi} =
              (fun w : Euc4 => w.ofLp m / twoPi) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
            ext w; simp only [Set.mem_preimage, Set.mem_range]; exact ⟨fun ⟨k, hk⟩ => ⟨k, (eq_div_iff twoPi_pos.ne').mpr hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, ((eq_div_iff twoPi_pos.ne').mp hk).symm⟩⟩
          rw [heq]
          exact isClosed_range_intCast.preimage hcm
        exact ⟨U \ periodLattice, Subset.rfl, hU.sdiff hcl_lat, hzu, hzl⟩
      have hc1 : ContinuousAt (fun s => F (line s) * partialDeriv 4 φ i (line s) +
          G (line s) * φ (line s)) t :=
        (((hF_cont.continuousAt (hopen'.mem_nhds hxu')).comp hcl.continuousAt).mul
          (hpd_cont.continuousAt.comp hcl.continuousAt)).add
        (((hG_cont.continuousAt (hopen'.mem_nhds hxu')).comp hcl.continuousAt).mul
          (hφ.continuous.continuousAt.comp hcl.continuousAt))
      exact hc1.congr (Filter.eventually_of_mem
        (hcl.continuousAt.preimage_mem_nhds (hU.mem_nhds hxu)) fun s hs => by
          have hls : line s ∈ U := hs
          simp only [h1, h2, Set.indicator_of_mem hls])
    · exact continuousAt_const.congr (Filter.eventually_of_mem
        (hcl.continuousAt.preimage_mem_nhds ((isClosed_tsupport φ).isOpen_compl.mem_nhds hmem))
        fun s hs => by
          change (0 : ℝ) = h1 (line s) + h2 (line s)
          have hs' : line s ∉ tsupport φ := hs
          by_cases hxu : line s ∈ U
          · simp only [h1, h2, Set.indicator_of_mem hxu, hpd_supp _ hs',
              image_eq_zero_of_notMem_tsupport hs', mul_zero, add_zero]
          · simp only [h1, h2, Set.indicator_of_notMem hxu, add_zero])
  have hR1pos : 0 < R1 := by unfold R1; linarith [le_max_right R 0]
  have heq_int : (∫ t : ℝ, (h1 (line t) + h2 (line t))) =
      ∫ t in (-R1)..R1, (h1 (line t) + h2 (line t)) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    refine (hvan t ?_).1
    by_contra hlt; apply ht; exact abs_le.mp (le_of_not_ge hlt)
  rw [heq_int, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv_line t) (hcont_rhs.intervalIntegrable _ _),
    (hvan R1 (by rw [abs_of_pos hR1pos])).2,
    (hvan (-R1) (by rw [abs_neg, abs_of_pos hR1pos])).2, sub_self]

lemma isClosed_periodLattice : IsClosed periodLattice := by
  have h : periodLattice = ⋂ m : Fin 4, {w : Euc4 | ∃ k : ℤ, w.ofLp m = (k : ℝ) * twoPi} := by
    ext w; simp [periodLattice]
  rw [h]
  refine isClosed_iInter fun m => ?_
  have hcm : Continuous (fun w : Euc4 => w.ofLp m / twoPi) :=
    ((continuous_apply m).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).div_const twoPi
  have heq : {w : Euc4 | ∃ k : ℤ, w.ofLp m = (k : ℝ) * twoPi} =
      (fun w : Euc4 => w.ofLp m / twoPi) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext w; simp only [Set.mem_preimage, Set.mem_range]; exact ⟨fun ⟨k, hk⟩ => ⟨k, (eq_div_iff twoPi_pos.ne').mpr hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, ((eq_div_iff twoPi_pos.ne').mp hk).symm⟩⟩
  rw [heq]
  exact isClosed_range_intCast.preimage hcm

/-! ### Section 4: Periodic counterexample metric `counterMetric` and 1-form `counterForm` -/

/-- Periodic reduction `fold0 : Euc4 → Euc4` into `[-π, π)^4`. -/
def fold0 (x : Euc4) : Euc4 :=
  WithLp.toLp 2 fun i => modShift 0 (x.ofLp i)

lemma isPeriodic_comp_fold0 {H : Euc4 → ℝ} : IsPeriodic (fun x => H (fold0 x)) := by
  intro x y hxy
  have hfeq : fold0 x = fold0 y := by
    ext i
    obtain ⟨k, hk⟩ := hxy i
    have : x.ofLp i = y.ofLp i + (k : ℝ) * twoPi := by linarith
    change modShift 0 (x.ofLp i) = modShift 0 (y.ofLp i)
    rw [this, modShift_eq_of_zmul]
  dsimp only; rw [hfeq]

def latPt (k : Fin 4 → ℤ) : Euc4 :=
  WithLp.toLp 2 fun i => (k i : ℝ) * twoPi

lemma fold0_eq_sub_latPt {k : Fin 4 → ℤ} {x : Euc4}
    (hx : x ∈ Metric.ball (latPt k) Real.pi) : fold0 x = x - latPt k := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  ext i
  have hi : |x.ofLp i - (k i : ℝ) * twoPi| < Real.pi :=
    lt_of_le_of_lt (PiLp.norm_apply_le (x - latPt k) i) hx
  have h1 := abs_lt.mp hi
  have heq : x.ofLp i = (x.ofLp i - (k i : ℝ) * twoPi) + (k i : ℝ) * twoPi := by ring
  change modShift 0 (x.ofLp i) = x.ofLp i - (k i : ℝ) * twoPi
  conv_lhs => rw [heq, modShift_eq_of_zmul 0 (x.ofLp i - (k i : ℝ) * twoPi) (k i)]
  exact modShift_eq_self (c := 0) (t := x.ofLp i - (k i : ℝ) * twoPi)
    (by linarith [h1.1]) (by linarith [h1.2])

lemma fold0_eq_zero_iff {x : Euc4} : fold0 x = 0 ↔ x ∈ periodLattice := by
  constructor
  · intro h i
    have hi : modShift 0 (x.ofLp i) = 0 := by simpa [fold0] using congrArg (fun z : Euc4 => z.ofLp i) h
    obtain ⟨k, hk⟩ := modShift_sub_eq_zmul 0 (x.ofLp i)
    exact ⟨-k, by push_cast; linarith⟩
  · intro h; ext i
    obtain ⟨k, hk⟩ := h i
    change modShift 0 (x.ofLp i) = 0
    have : x.ofLp i = 0 + (k : ℝ) * twoPi := by linarith
    rw [this, modShift_eq_of_zmul, modShift_eq_self (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

lemma local_fold0_dichotomy (x : Euc4) :
    (∃ k : Fin 4 → ℤ, x ∈ Metric.ball (latPt k) (Real.pi / 2) ∧
      ∀ᶠ y in 𝓝 x, fold0 y = y - latPt k) ∨
    (∀ᶠ y in 𝓝 x, r0 < ‖fold0 y‖) := by
  let z := fold0 x
  have hz_diff : ∀ i : Fin 4, ∃ k : ℤ, x.ofLp i - z.ofLp i = (k : ℝ) * twoPi := fun i => by
    obtain ⟨k, hk⟩ := modShift_sub_eq_zmul 0 (x.ofLp i)
    exact ⟨-k, by change x.ofLp i - modShift 0 (x.ofLp i) = _; push_cast; linarith⟩
  choose k hk using hz_diff
  have hxz : x - latPt k = z := by ext i; change x.ofLp i - (k i : ℝ) * twoPi = z.ofLp i; linarith [hk i]
  by_cases hsmall : ‖z‖ < Real.pi / 2
  · left
    have hmem : x ∈ Metric.ball (latPt k) (Real.pi / 2) := by
      rwa [Metric.mem_ball, dist_eq_norm, hxz]
    refine ⟨k, hmem, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi) hmem)] with y hy
    exact fold0_eq_sub_latPt hy
  · right
    push Not at hsmall
    -- Find a coordinate `i` with `|z i| ≥ π / 4 > r0`.
    have hex : ∃ i : Fin 4, Real.pi / 4 ≤ |z.ofLp i| := by
      by_contra hall; push Not at hall
      have hsq : ‖z‖ ^ 2 < 4 * (Real.pi / 4) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc ∑ i : Fin 4, ‖z.ofLp i‖ ^ 2
            < ∑ _i : Fin 4, (Real.pi / 4) ^ 2 := Finset.sum_lt_sum_of_nonempty
                Finset.univ_nonempty fun i _ =>
                  sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]; exact hall i)
          _ = 4 * (Real.pi / 4) ^ 2 := by norm_num
      have : ‖z‖ ^ 2 ≥ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsmall 2
      linarith
    obtain ⟨i, hi⟩ := hex
    have hmem_Ico := modShift_mem_Ico 0 (x.ofLp i)
    have hmem_Ico' : z.ofLp i ∈ Ico (-Real.pi) Real.pi := ⟨by show -Real.pi ≤ modShift 0 (x.ofLp i); linarith [hmem_Ico.1], by show modShift 0 (x.ofLp i) < Real.pi; linarith [hmem_Ico.2]⟩
    clear hmem_Ico; rename' hmem_Ico' => hmem_Ico
    let δ : ℝ := Real.pi / 8
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    have hyi : |y.ofLp i - x.ofLp i| < δ :=
      lt_of_le_of_lt (PiLp.norm_apply_le (y - x) i) (by simpa [dist_eq_norm] using hy)
    have hlo : Real.pi / 8 ≤ |(fold0 y).ofLp i| := by
      let t := y.ofLp i - (k i : ℝ) * twoPi
      have hty : y.ofLp i = t + (k i : ℝ) * twoPi := by ring
      have htz : |t - z.ofLp i| < δ := by
        have : t - z.ofLp i = y.ofLp i - x.ofLp i := by linarith [hk i]
        rwa [this]
      change Real.pi / 8 ≤ |modShift 0 (y.ofLp i)|
      rw [hty, modShift_eq_of_zmul]
      by_cases hwrap : t < -Real.pi
      · have h1 : -Real.pi ≤ t + twoPi := by
          unfold twoPi δ at *; linarith [hmem_Ico.1, (abs_lt.mp htz).1, Real.pi_pos]
        have h2 : t + twoPi < Real.pi := by unfold twoPi; linarith
        have heq : modShift 0 t = t + twoPi := by
          have hm1 : modShift 0 (t + ((1 : ℤ) : ℝ) * twoPi) = modShift 0 t :=
            modShift_eq_of_zmul 0 t 1
          simp only [Int.cast_one, one_mul] at hm1
          rw [← hm1]; exact modShift_eq_self (c := 0) (by linarith) (by linarith)
        rw [heq, abs_of_nonneg (by unfold twoPi δ at *; linarith [hmem_Ico.1, (abs_lt.mp htz).1])]
        unfold twoPi δ at *; linarith [hmem_Ico.1, (abs_lt.mp htz).1]
      · by_cases hwrap2 : Real.pi ≤ t
        · have h1 : -Real.pi ≤ t - twoPi := by unfold twoPi; linarith
          have h2 : t - twoPi < Real.pi := by
            unfold twoPi δ at *; linarith [hmem_Ico.2, (abs_lt.mp htz).2]
          have heq : modShift 0 t = t - twoPi := by
            have hm1 : modShift 0 (t + ((-1 : ℤ) : ℝ) * twoPi) = modShift 0 t :=
              modShift_eq_of_zmul 0 t (-1)
            have hsub : t + ((-1 : ℤ) : ℝ) * twoPi = t - twoPi := by simp [sub_eq_add_neg]
            rw [hsub] at hm1
            rw [← hm1]; exact modShift_eq_self (c := 0) (by linarith) (by linarith)
          rw [heq, abs_of_nonpos (by unfold twoPi δ at *; linarith [hmem_Ico.2, (abs_lt.mp htz).2])]
          unfold twoPi δ at *; linarith [hmem_Ico.2, (abs_lt.mp htz).2]
        · rw [modShift_eq_self (c := 0) (by linarith) (by linarith)]
          have hab : |z.ofLp i| - |t| ≤ |z.ofLp i - t| :=
            abs_sub_abs_le_abs_sub (z.ofLp i) t
          have hsc : |z.ofLp i - t| = |t - z.ofLp i| := abs_sub_comm (z.ofLp i) t
          have htz' : |t - z.ofLp i| < Real.pi / 8 := htz
          linarith [hi, hab, hsc, htz']
    have hgt : r0 < Real.pi / 8 := by
      have : r0 < 1 / 4 := by
        unfold r0
        have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
        have : (4 : ℝ) < Real.exp 10 := by
          have h2 : (4 : ℝ) < Real.exp 2 := by
            have := pow_lt_pow_left₀ he2 (by norm_num) (show 2 ≠ 0 by norm_num)
            rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
          exact lt_trans h2 (Real.exp_lt_exp.mpr (by norm_num))
        rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) this
      linarith [Real.pi_gt_three]
    exact lt_of_lt_of_le hgt (hlo.trans (PiLp.norm_apply_le (fold0 y) i))

/-- Radial base functions `F0`, `F0_d1`, `F0_d2` and `A0`, `A0_d1` on `Euc4`. -/
def F0 (z : Euc4) : ℝ := confF ‖z‖

def F0_d1 (i : Fin 4) (z : Euc4) : ℝ :=
  if z = 0 then 0 else deriv confF ‖z‖ * (z.ofLp i / ‖z‖)

def F0_d2 (i j : Fin 4) (z : Euc4) : ℝ :=
  if z = 0 then 0
  else deriv (deriv confF) ‖z‖ * (z.ofLp i * z.ofLp j / ‖z‖ ^ 2) +
    (deriv confF ‖z‖ / ‖z‖) * ((if i = j then 1 else 0) - z.ofLp i * z.ofLp j / ‖z‖ ^ 2)

def A0 (i : Fin 4) (z : Euc4) : ℝ :=
  if z = 0 then (if i = 0 then 1 else 0)
  else (if i = 0 then rho ‖z‖ else 0) + z.ofLp 0 * z.ofLp i * (deriv rho ‖z‖ / ‖z‖)

def A0_d1 (i j : Fin 4) (z : Euc4) : ℝ :=
  if z = 0 then 0
  else (if i = 0 then deriv rho ‖z‖ * (z.ofLp j / ‖z‖) else 0) +
    ((if j = 0 then 1 else 0) * z.ofLp i + z.ofLp 0 * (if j = i then 1 else 0)) *
      (deriv rho ‖z‖ / ‖z‖) +
    z.ofLp 0 * z.ofLp i * z.ofLp j *
      ((‖z‖ * deriv (deriv rho) ‖z‖ - deriv rho ‖z‖) / ‖z‖ ^ 3)

/-- Periodic extensions to `Euc4`. -/
def Fper (x : Euc4) : ℝ := F0 (fold0 x)
def Fper_d1 (i : Fin 4) (x : Euc4) : ℝ := F0_d1 i (fold0 x)
def Fper_d2 (i j : Fin 4) (x : Euc4) : ℝ := F0_d2 i j (fold0 x)
def Aper (i : Fin 4) (x : Euc4) : ℝ := A0 i (fold0 x)
def Aper_d1 (i j : Fin 4) (x : Euc4) : ℝ := A0_d1 i j (fold0 x)

lemma hasDerivAt_norm_coord {z : Euc4} (hz : z ≠ 0) (j : Fin 4) :
    HasDerivAt (fun t : ℝ => ‖WithLp.toLp 2 (Function.update z.ofLp j t)‖)
      (z.ofLp j / ‖z‖) (z.ofLp j) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let line : ℝ → Euc4 := fun t => WithLp.toLp 2 (Function.update z.ofLp j t)
  have hsq : ∀ t : ℝ, ‖line t‖ = √(∑ m : Fin 4, (line t).ofLp m ^ 2) := fun t => by
    simp [EuclideanSpace.norm_eq]
  have hd_sum : HasDerivAt (fun t : ℝ => ∑ m : Fin 4, (line t).ofLp m ^ 2)
      (2 * z.ofLp j) (z.ofLp j) := by
    have hterm : ∀ m : Fin 4, HasDerivAt (fun t : ℝ => (line t).ofLp m ^ 2)
        (if m = j then 2 * z.ofLp j else 0) (z.ofLp j) := fun m => by
      by_cases hmj : m = j
      · subst hmj
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z.ofLp m) (z.ofLp m) := by
          simpa using hasDerivAt_pow 2 (z.ofLp m)
        simpa [line] using hp
      · simpa [line, hmj] using hasDerivAt_const (z.ofLp j) (z.ofLp m ^ 2)
    exact (HasDerivAt.sum (fun m (_ : m ∈ Finset.univ) => hterm m)).congr_deriv (by simp)
  have hsum_eq : ∑ m : Fin 4, (line (z.ofLp j)).ofLp m ^ 2 = ‖z‖ ^ 2 := by
    have hlz : line (z.ofLp j) = z := by ext m; simp [line]
    rw [hlz, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp
  have hrt := hd_sum.sqrt (by rw [hsum_eq]; positivity)
  have heq_fn : (fun t => ‖line t‖) = fun t => √(∑ m : Fin 4, (line t).ofLp m ^ 2) :=
    funext hsq
  rw [heq_fn]
  exact hrt.congr_deriv (by rw [hsum_eq, Real.sqrt_sq hzp.le]; have := hzp.ne'; field_simp)

lemma hasDerivAt_F0 {z : Euc4} (hz : z ≠ 0) (i : Fin 4) :
    HasDerivAt (fun t => F0 (WithLp.toLp 2 (Function.update z.ofLp i t)))
      (F0_d1 i z) (z.ofLp i) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hupd : WithLp.toLp 2 (Function.update z.ofLp i (z.ofLp i)) = z := by ext m; simp
  have hf : HasDerivAt confF (deriv confF ‖z‖) ‖z‖ :=
    (hasDerivAt_confF hzp).congr_deriv (deriv_confF_eq hzp).symm
  have hc : HasDerivAt (fun t => confF ‖WithLp.toLp 2 (Function.update z.ofLp i t)‖)
      (deriv confF ‖z‖ * (z.ofLp i / ‖z‖)) (z.ofLp i) :=
    HasDerivAt.comp (h₂ := confF)
      (h := fun t => ‖WithLp.toLp 2 (Function.update z.ofLp i t)‖)
      (z.ofLp i) (by rwa [hupd]) (hasDerivAt_norm_coord hz i)
  have hcl : Continuous (fun t : ℝ => WithLp.toLp 2 (Function.update z.ofLp i t)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.update i continuous_id)
  exact hc.congr_deriv (by simp [F0_d1, hz])

lemma hasDerivAt_F0_d1 {z : Euc4} (hz : z ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun t => F0_d1 i (WithLp.toLp 2 (Function.update z.ofLp j t)))
      (F0_d2 i j z) (z.ofLp j) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let line : ℝ → Euc4 := fun t => WithLp.toLp 2 (Function.update z.ofLp j t)
  have hlz : line (z.ofLp j) = z := by ext m; simp [line]
  have hcl : Continuous line :=
(PiLp.continuous_toLp 2 _).comp (continuous_const.update j continuous_id)
  have hev : (fun t => F0_d1 i (line t)) =ᶠ[𝓝 (z.ofLp j)]
      fun t => deriv confF ‖line t‖ * ((line t).ofLp i / ‖line t‖) := by
    filter_upwards [hcl.continuousAt.preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds (by rwa [hlz]))] with t ht
    exact if_neg ht
  have hdn : HasDerivAt (fun t => ‖line t‖) (z.ofLp j / ‖z‖) (z.ofLp j) :=
    hasDerivAt_norm_coord hz j
  have hdf1 : HasDerivAt (deriv confF) (deriv (deriv confF) ‖z‖) ‖z‖ :=
    (((contDiffOn_confF.contDiffAt (Ioi_mem_nhds hzp)).derivInfty).differentiableAt (by simp)).hasDerivAt
  have hd_left : HasDerivAt (fun t => deriv confF ‖line t‖)
      (deriv (deriv confF) ‖z‖ * (z.ofLp j / ‖z‖)) (z.ofLp j) := by
    exact HasDerivAt.comp (h₂ := deriv confF) (h := fun t => ‖line t‖) (z.ofLp j) (by rwa [hlz]) hdn
  have hd_ci : HasDerivAt (fun t => (line t).ofLp i) (if i = j then 1 else 0) (z.ofLp j) := by
    by_cases hij : i = j
    · subst hij
      have hfn : (fun t : ℝ => (line t).ofLp i) = fun t => t := by ext t; simp [line]
      rw [hfn]; simp only [↓reduceIte]; exact hasDerivAt_id' (z.ofLp i)
    · have hfn : (fun t : ℝ => (line t).ofLp i) = fun _ => z.ofLp i := by ext t; simp [line, hij]
      rw [hfn]; simpa [hij] using hasDerivAt_const (z.ofLp j) (z.ofLp i)
  have hd_right := hd_ci.div hdn (by rw [hlz]; exact hzp.ne')
  have hprod := (hd_left.mul hd_right).congr_of_eventuallyEq hev
  exact hprod.congr_deriv (by simp only [Pi.div_apply, F0_d2, if_neg hz, hlz]; have := hzp.ne'; field_simp)

lemma hasDerivAt_A0 {z : Euc4} (hz : z ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun t => A0 i (WithLp.toLp 2 (Function.update z.ofLp j t)))
      (A0_d1 i j z) (z.ofLp j) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let line : ℝ → Euc4 := fun t => WithLp.toLp 2 (Function.update z.ofLp j t)
  have hlz : line (z.ofLp j) = z := by ext m; simp [line]
  have hcl : Continuous line :=
(PiLp.continuous_toLp 2 _).comp (continuous_const.update j continuous_id)
  have hev : (fun t => A0 i (line t)) =ᶠ[𝓝 (z.ofLp j)] fun t =>
      (if i = 0 then rho ‖line t‖ else 0) +
        ((line t).ofLp 0 * (line t).ofLp i) * (deriv rho ‖line t‖ / ‖line t‖) := by
    filter_upwards [hcl.continuousAt.preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds (by rwa [hlz]))] with t ht
    have ht' : line t ≠ 0 := ht; simp only [A0, if_neg ht']
  have hdn : HasDerivAt (fun t => ‖line t‖) (z.ofLp j / ‖z‖) (z.ofLp j) :=
    hasDerivAt_norm_coord hz j
  have hdr : HasDerivAt rho (deriv rho ‖z‖) ‖z‖ :=
    ((contDiffAt_rho hzp).differentiableAt (by simp)).hasDerivAt
  have hdr2 : HasDerivAt (deriv rho) (deriv (deriv rho) ‖z‖) ‖z‖ :=
    (((contDiffAt_rho hzp).derivInfty).differentiableAt (by simp)).hasDerivAt
  have hdt1 : HasDerivAt (fun t => if i = 0 then rho ‖line t‖ else 0)
      (if i = 0 then deriv rho ‖z‖ * (z.ofLp j / ‖z‖) else 0) (z.ofLp j) := by
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]; exact HasDerivAt.comp (h₂ := rho) (h := fun t => ‖line t‖) (z.ofLp j) (by rwa [hlz]) hdn
    · simpa [hi] using hasDerivAt_const (z.ofLp j) (0 : ℝ)
  have hdc : ∀ m : Fin 4, HasDerivAt (fun t => (line t).ofLp m)
      (if j = m then 1 else 0) (z.ofLp j) := fun m => by
    by_cases hjm : j = m
    · subst hjm
      have hfn : (fun t : ℝ => (line t).ofLp j) = fun t => t := by ext t; simp [line]
      rw [hfn]; simp only [↓reduceIte]; exact hasDerivAt_id' (z.ofLp j)
    · have hfn : (fun t : ℝ => (line t).ofLp m) = fun _ => z.ofLp m := by
        ext t; simp [line, Ne.symm hjm]
      rw [hfn]; simpa [hjm] using hasDerivAt_const (z.ofLp j) (z.ofLp m)
  have hdp := (hdc 0).mul (hdc i)
  have hdq := (show HasDerivAt (fun t => deriv rho ‖line t‖)
      (deriv (deriv rho) ‖z‖ * (z.ofLp j / ‖z‖)) (z.ofLp j) by
        exact HasDerivAt.comp (h₂ := deriv rho) (h := fun t => ‖line t‖) (z.ofLp j) (by rwa [hlz]) hdn).div hdn (by rw [hlz]; exact hzp.ne')
  have htot := (hdt1.add (hdp.mul hdq)).congr_of_eventuallyEq hev
  exact htot.congr_deriv (by simp only [Pi.div_apply, Pi.mul_apply, A0_d1, if_neg hz, hlz]; have := hzp.ne'; field_simp; ring)

/-- Symmetry `∂_j A0_i = ∂_i A0_j` (pointwise closedness of `α` on `ℝ^4 \ {0}`). -/
lemma A0_d1_symm {z : Euc4} (hz : z ≠ 0) (i j : Fin 4) :
    A0_d1 i j z = A0_d1 j i z := by
  simp only [A0_d1, if_neg hz]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact absurd (hi.trans hj.symm) hij
    · subst hi; simp only [hj, hij, ↓reduceIte]; ring
    · subst hj; simp only [hi, hji, ↓reduceIte]; ring
    · simp only [hi, hj, hij, hji, ↓reduceIte]; ring

/-- Pointwise divergence identity `∑_i ∂_i (F0 · A0_i) = 0` on `ℝ^4 \ {0}`! -/
lemma div_F0_A0_eq_zero {z : Euc4} (hz : z ≠ 0) :
    ∑ i : Fin 4, (F0_d1 i z * A0 i z + F0 z * A0_d1 i i z) = 0 := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsum_sq : ∑ i : Fin 4, z.ofLp i ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp
  have h1 : ∑ i : Fin 4, F0_d1 i z * A0 i z =
      z.ofLp 0 * deriv confF ‖z‖ * (deriv rho ‖z‖ + rho ‖z‖ / ‖z‖) := by
    have hterm : ∀ i : Fin 4, F0_d1 i z * A0 i z =
        (if i = 0 then z.ofLp 0 * deriv confF ‖z‖ * (rho ‖z‖ / ‖z‖) else 0) +
          (z.ofLp 0 * deriv confF ‖z‖ * deriv rho ‖z‖ / ‖z‖ ^ 2) * z.ofLp i ^ 2 := fun i => by
      simp only [F0_d1, A0, if_neg hz]
      by_cases hi : i = 0
      · subst hi; simp; have := hzp.ne'; field_simp
      · simp [hi]; have := hzp.ne'; field_simp
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sq]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp; ring
  have h2 : ∑ i : Fin 4, A0_d1 i i z =
      z.ofLp 0 * (deriv (deriv rho) ‖z‖ + 5 * deriv rho ‖z‖ / ‖z‖) := by
    have hterm : ∀ i : Fin 4, A0_d1 i i z =
        (if i = 0 then 2 * z.ofLp 0 * (deriv rho ‖z‖ / ‖z‖) else 0) +
          z.ofLp 0 * (deriv rho ‖z‖ / ‖z‖) +
          (z.ofLp 0 * (‖z‖ * deriv (deriv rho) ‖z‖ - deriv rho ‖z‖) / ‖z‖ ^ 3) *
            z.ofLp i ^ 2 := fun i => by
      simp only [A0_d1, if_neg hz, ↓reduceIte]
      by_cases hi : i = 0
      · subst hi; simp; ring
      · simp [hi]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sq]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp; ring
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  unfold F0
  have hode := confF_radial_ode hzp
  linear_combination z.ofLp 0 * hode

/-- Transfer continuity & partial derivatives from radial base functions to periodic lifts! -/
lemma periodic_lift_smooth_transfer {H : Euc4 → ℝ} {c : ℝ}
    (hconst : ∀ z : Euc4, r0 ≤ ‖z‖ → H z = c) (hcont : ContinuousOn H ({0}ᶜ)) :
    ContinuousOn (fun x => H (fold0 x)) (periodLatticeᶜ) := by
  intro x (hx : x ∉ periodLattice)
  rcases local_fold0_dichotomy x with ⟨k, _, hfv⟩ | hfar
  · have hne : x - latPt k ≠ 0 := by
      intro h0; apply hx; rw [← fold0_eq_zero_iff, mem_of_mem_nhds hfv, h0]
    have hc : ContinuousAt (fun y => H (y - latPt k)) x :=
      ContinuousAt.comp (g := H) (f := fun y => y - latPt k)
        (hcont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hne))
        (continuousAt_id.sub continuousAt_const)
    exact (hc.congr (by filter_upwards [hfv] with y hy; rw [hy])).continuousWithinAt
  · exact ((continuousAt_const (y := c)).congr (by
      filter_upwards [hfar] with y hy; exact (hconst _ hy.le).symm)).continuousWithinAt

lemma periodic_lift_hasDerivAt {H H' : Euc4 → ℝ} {c : ℝ} (j : Fin 4)
    (hconst : ∀ z : Euc4, r0 ≤ ‖z‖ → H z = c)
    (hconst' : ∀ z : Euc4, r0 ≤ ‖z‖ → H' z = 0)
    (hd : ∀ z : Euc4, z ≠ 0 →
      HasDerivAt (fun t => H (WithLp.toLp 2 (Function.update z.ofLp j t))) (H' z) (z.ofLp j))
    {x : Euc4} (hx : x ∉ periodLattice) :
    HasDerivAt (fun t => H (fold0 (WithLp.toLp 2 (Function.update x.ofLp j t))))
      (H' (fold0 x)) (x.ofLp j) := by
  let line : ℝ → Euc4 := fun t => WithLp.toLp 2 (Function.update x.ofLp j t)
  have hlx : line (x.ofLp j) = x := by ext m; simp [line]
  have hcl : Continuous line :=
(PiLp.continuous_toLp 2 _).comp (continuous_const.update j continuous_id)
  rcases local_fold0_dichotomy x with ⟨k, _, hfv⟩ | hfar
  · have hfx : fold0 x = x - latPt k := hfv.self_of_nhds
    have hne : x - latPt k ≠ 0 := fun h0 => hx (fold0_eq_zero_iff.mp (hfx.trans h0))
    have hupd : ∀ t : ℝ, line t - latPt k =
        WithLp.toLp 2 (Function.update (x - latPt k).ofLp j (t - (latPt k).ofLp j)) := by
      intro t; ext m
      by_cases h : m = j
      · subst h; simp [line]
      · simp [line, h]
    have hd0 := (hd (x - latPt k) hne).comp (x.ofLp j)
      ((hasDerivAt_id (x.ofLp j)).sub_const ((latPt k).ofLp j))
    rw [mul_one] at hd0
    have hev : (fun t => H (fold0 (line t))) =ᶠ[𝓝 (x.ofLp j)]
        fun t => H (WithLp.toLp 2 (Function.update (x - latPt k).ofLp j
          (t - (latPt k).ofLp j))) := by
      filter_upwards [hcl.continuousAt.preimage_mem_nhds (by rwa [hlx])] with t ht
      rw [ht, hupd]
    rw [hfx]
    exact hd0.congr_of_eventuallyEq hev
  · have hfx : r0 < ‖fold0 x‖ := hfar.self_of_nhds
    rw [hconst' _ hfx.le]
    exact (hasDerivAt_const (x.ofLp j) c).congr_of_eventuallyEq (by
      filter_upwards [hcl.continuousAt.preimage_mem_nhds (by rwa [hlx])] with t ht
      have ht' : r0 < ‖fold0 (line t)‖ := ht; exact hconst (fold0 (line t)) ht'.le)

lemma continuousOn_F0 : ContinuousOn F0 ({0}ᶜ) := fun z (hz : z ≠ 0) =>
  ((contDiffOn_confF.continuousOn.continuousAt
    (Ioi_mem_nhds (norm_pos_iff.mpr hz))).comp continuous_norm.continuousAt).continuousWithinAt

lemma continuousOn_F0_d1 (i : Fin 4) : ContinuousOn (F0_d1 i) ({0}ᶜ) := by
  intro z (hz : z ≠ 0)
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcd : ContinuousAt (deriv confF) ‖z‖ :=
    ((contDiffOn_confF.contDiffAt (Ioi_mem_nhds hzp)).derivInfty).continuousAt
  have hci : ContinuousAt (fun w : Euc4 => w.ofLp i) z :=
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).continuousAt
  have hc : ContinuousAt (fun w : Euc4 => deriv confF ‖w‖ * (w.ofLp i / ‖w‖)) z :=
    (hcd.comp continuous_norm.continuousAt).mul (hci.div continuous_norm.continuousAt hzp.ne')
  exact (hc.congr (Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hz)
    fun w hw => (if_neg hw).symm)).continuousWithinAt

lemma continuousOn_F0_d2 (i j : Fin 4) : ContinuousOn (F0_d2 i j) ({0}ᶜ) := by
  intro z (hz : z ≠ 0)
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcd1 : ContinuousAt (deriv confF) ‖z‖ :=
    ((contDiffOn_confF.contDiffAt (Ioi_mem_nhds hzp)).derivInfty).continuousAt
  have hcd2 : ContinuousAt (deriv (deriv confF)) ‖z‖ :=
    (((contDiffOn_confF.contDiffAt (Ioi_mem_nhds hzp)).derivInfty).derivInfty).continuousAt
  have hcc : ∀ m : Fin 4, ContinuousAt (fun w : Euc4 => w.ofLp m) z := fun m =>
    ((continuous_apply m).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).continuousAt
  have hcn : ContinuousAt (fun w : Euc4 => ‖w‖) z := continuous_norm.continuousAt
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hzp.ne'
  have hc : ContinuousAt (fun w : Euc4 =>
      deriv (deriv confF) ‖w‖ * (w.ofLp i * w.ofLp j / ‖w‖ ^ 2) +
        deriv confF ‖w‖ / ‖w‖ *
          ((if i = j then 1 else 0) - w.ofLp i * w.ofLp j / ‖w‖ ^ 2)) z :=
    ((ContinuousAt.comp (g := deriv (deriv confF)) hcd2 hcn).mul
      (((hcc i).mul (hcc j)).div (hcn.pow 2) hz2)).add
    (((ContinuousAt.comp (g := deriv confF) hcd1 hcn).div hcn hzp.ne').mul
      (continuousAt_const.sub (((hcc i).mul (hcc j)).div (hcn.pow 2) hz2)))
  exact (hc.congr (Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hz)
    fun w hw => (if_neg hw).symm)).continuousWithinAt

lemma continuousOn_A0 (i : Fin 4) : ContinuousOn (A0 i) ({0}ᶜ) := by
  intro z (hz : z ≠ 0)
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcr : ContinuousAt rho ‖z‖ := (contDiffAt_rho hzp).continuousAt
  have hcr1 : ContinuousAt (deriv rho) ‖z‖ :=
    ((contDiffAt_rho hzp).derivInfty).continuousAt
  have hcc : ∀ m : Fin 4, ContinuousAt (fun w : Euc4 => w.ofLp m) z := fun m =>
    ((continuous_apply m).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).continuousAt
  have hcn : ContinuousAt (fun w : Euc4 => ‖w‖) z := continuous_norm.continuousAt
  have ht1 : ContinuousAt (fun w : Euc4 => if i = 0 then rho ‖w‖ else 0) z := by
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]; exact ContinuousAt.comp (g := rho) hcr hcn
    · simpa [hi] using continuousAt_const
  have hc := ht1.add (((hcc 0).mul (hcc i)).mul ((hcr1.comp hcn).div hcn hzp.ne'))
  exact (hc.congr (Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hz)
    fun w hw => (if_neg hw).symm)).continuousWithinAt

lemma continuousOn_A0_d1 (i j : Fin 4) : ContinuousOn (A0_d1 i j) ({0}ᶜ) := by
  intro z (hz : z ≠ 0)
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcr1 : ContinuousAt (deriv rho) ‖z‖ :=
    ((contDiffAt_rho hzp).derivInfty).continuousAt
  have hcr2 : ContinuousAt (deriv (deriv rho)) ‖z‖ :=
    (((contDiffAt_rho hzp).derivInfty).derivInfty).continuousAt
  have hcc : ∀ m : Fin 4, ContinuousAt (fun w : Euc4 => w.ofLp m) z := fun m =>
    ((continuous_apply m).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).continuousAt
  have hcn : ContinuousAt (fun w : Euc4 => ‖w‖) z := continuous_norm.continuousAt
  have ht1 : ContinuousAt (fun w : Euc4 =>
      if i = 0 then deriv rho ‖w‖ * (w.ofLp j / ‖w‖) else 0) z := by
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]; exact (ContinuousAt.comp (g := deriv rho) hcr1 hcn).mul ((hcc j).div hcn hzp.ne')
    · simpa [hi] using continuousAt_const
  have ht2 : ContinuousAt (fun w : Euc4 =>
      ((if j = 0 then 1 else 0) * w.ofLp i + w.ofLp 0 * (if j = i then 1 else 0)) *
        (deriv rho ‖w‖ / ‖w‖)) z :=
    (((continuousAt_const.mul (hcc i)).add ((hcc 0).mul continuousAt_const))).mul
      ((hcr1.comp hcn).div hcn hzp.ne')
  have ht3 : ContinuousAt (fun w : Euc4 =>
      w.ofLp 0 * w.ofLp i * w.ofLp j *
        ((‖w‖ * deriv (deriv rho) ‖w‖ - deriv rho ‖w‖) / ‖w‖ ^ 3)) z :=
    (((hcc 0).mul (hcc i)).mul (hcc j)).mul
      (((hcn.mul (hcr2.comp hcn)).sub (hcr1.comp hcn)).div (hcn.pow 3) (by positivity))
  exact (((ht1.add ht2).add ht3).congr
    (Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hz)
      fun w (hw : w ≠ 0) => (if_neg hw).symm)).continuousWithinAt

lemma F0_of_ge_r0 {z : Euc4} (hz : r0 ≤ ‖z‖) : F0 z = 1 := confF_eq_one_of_ge_r0 hz
lemma F0_d1_of_ge_r0 (i : Fin 4) {z : Euc4} (hz : r0 ≤ ‖z‖) : F0_d1 i z = 0 := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz; linarith [r0_pos]
  simp [F0_d1, hne, deriv_confF_eq (lt_of_lt_of_le r0_pos hz), rateH_eq_zero_of_ge_r0 hz]
lemma F0_d2_of_ge_r0 (i j : Fin 4) {z : Euc4} (hz : r0 ≤ ‖z‖) : F0_d2 i j z = 0 := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz; linarith [r0_pos]
  have hzp : 0 < ‖z‖ := lt_of_lt_of_le r0_pos hz
  have hdH : deriv rateH ‖z‖ = 0 := by
    have hopen : ∀ t ∈ Ioi r0, deriv rateH t = 0 := fun t ht => by
      have hev : rateH =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => rateH_eq_zero_of_ge_r0 hs.le
      rw [hev.deriv_eq, deriv_const]
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact hopen ‖z‖ hlt
    · rw [← heq]
      have hne' : (𝓝[>] r0).NeBot := nhdsWithin_Ioi_neBot rfl.le
      have hc : ContinuousAt (deriv rateH) r0 :=
        ((contDiffOn_rateH.contDiffAt (Ioi_mem_nhds r0_pos)).derivInfty).continuousAt
      exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hopen t ht).symm))
  simp [F0_d2, hne, deriv_confF_eq hzp, deriv2_confF_eq hzp, rateH_eq_zero_of_ge_r0 hz, hdH]

lemma A0_of_ge_r0 (i : Fin 4) {z : Euc4} (hz : r0 ≤ ‖z‖) :
    A0 i z = if i = 0 then 1 else 0 := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz; linarith [r0_pos]
  simp [A0, hne, rho_eq_one_of_ge_r0 hz, deriv_rho_eq_zero_of_ge_r0 hz]

lemma A0_d1_of_ge_r0 (i j : Fin 4) {z : Euc4} (hz : r0 ≤ ‖z‖) : A0_d1 i j z = 0 := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz; linarith [r0_pos]
  simp [A0_d1, hne, deriv_rho_eq_zero_of_ge_r0 hz, deriv2_rho_eq_zero_of_ge_r0 hz]

/-- General criterion for `MemLp 2` on every bounded set and `LocallyIntegrableOn` for periodic
lifts `x ↦ H (fold0 x)` satisfying `|H z| ≤ C / (‖z‖^2 (-log ‖z‖))` on `0 < ‖z‖ < r1`! -/
lemma memLp_two_periodic_lift {H : Euc4 → ℝ}
    (hcont : ContinuousOn (fun x => H (fold0 x)) (periodLatticeᶜ))
    (hbd_sing : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Euc4, 0 < ‖z‖ → ‖z‖ < r1 →
      |H z| ≤ C / (‖z‖ ^ 2 * (-Real.log ‖z‖)))
    (hcont_ann : ContinuousOn H {z : Euc4 | r1 ≤ ‖z‖ ∧ ‖z‖ ≤ 8 * Real.pi}) :
    (∀ K : Set Euc4, IsCompact K →
      MemLp (fun x => H (fold0 x)) (ENNReal.ofReal 2) (volume.restrict K)) ∧
    LocallyIntegrable (fun x => H (fold0 x)) volume := by
  obtain ⟨C, hC, hsing⟩ := hbd_sing
  have hK_ann : IsCompact {z : Euc4 | r1 ≤ ‖z‖ ∧ ‖z‖ ≤ 8 * Real.pi} :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc4) (8 * Real.pi))
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2)
  obtain ⟨M, hM⟩ := hK_ann.exists_bound_of_continuousOn hcont_ann
  have hfold_norm : ∀ x : Euc4, ‖fold0 x‖ ≤ 8 * Real.pi := fun x => by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 4, ‖(fold0 x).ofLp i‖ ^ 2 ≤ 4 * Real.pi ^ 2 := by
      refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin 4 => Real.pi ^ 2)
        fun i _ => ?_).trans (by simp)
      have hm := modShift_mem_Ico 0 (x.ofLp i)
      have hm1 : -Real.pi ≤ (fold0 x).ofLp i := by
        change -Real.pi ≤ modShift 0 (x.ofLp i); linarith [hm.1]
      have hm2 : (fold0 x).ofLp i < Real.pi := by
        change modShift 0 (x.ofLp i) < Real.pi; linarith [hm.2]
      rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos Real.pi_pos]
      exact abs_le.mpr ⟨hm1, hm2.le⟩
    calc √(∑ i : Fin 4, ‖(fold0 x).ofLp i‖ ^ 2)
        ≤ √((8 * Real.pi) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
      _ = 8 * Real.pi := Real.sqrt_sq (by positivity)
  have hmeas_all : AEStronglyMeasurable (fun x => H (fold0 x)) volume := by
    have hlat_cnt : periodLattice.Countable := by
      refine (Set.countable_range latPt).mono fun x hx => ?_
      choose k hk using hx
      exact ⟨k, by ext i; exact (hk i).symm⟩
    have hae : volume.restrict (periodLatticeᶜ) = volume :=
      Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (hlat_cnt.measure_zero volume))
    rw [← hae]
    exact hcont.aestronglyMeasurable isClosed_periodLattice.isOpen_compl.measurableSet
  have hmain : ∀ K : Set Euc4, IsCompact K →
      MemLp (fun x => H (fold0 x)) (ENNReal.ofReal 2) (volume.restrict K) := fun K hK => by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euc4)).mp hK.isBounded
    let N : ℕ := Nat.ceil (|R| / twoPi) + 2
    let idxSet : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)
    -- Split `K` into `K \ ⋃_{k ∈ idxSet} ball (latPt k) r1` (where `r1 ≤ ‖fold0 x‖`, bounded by `M`)
    -- plus the finite union of balls `ball (latPt k) r1`!
    let Uballs : Set Euc4 := ⋃ k ∈ idxSet, Metric.ball (latPt k) r1
    have hfar_bd : ∀ x ∈ K \ Uballs, |H (fold0 x)| ≤ max M 0 := fun x ⟨hxK, hxnot⟩ => by
      have hr1_le : r1 ≤ ‖fold0 x‖ := by
        by_contra hlt; push Not at hlt
        have hz_diff : ∀ i : Fin 4, ∃ k : ℤ, x.ofLp i - (fold0 x).ofLp i = (k : ℝ) * twoPi :=
          fun i => by
            obtain ⟨k, hk⟩ := modShift_sub_eq_zmul 0 (x.ofLp i)
            exact ⟨-k, by change x.ofLp i - modShift 0 (x.ofLp i) = _; push_cast; linarith⟩
        choose k hk using hz_diff
        have hkm : k ∈ idxSet := by
          simp only [idxSet, Fintype.mem_piFinset, Finset.mem_Icc]
          intro i
          have hxi : |x.ofLp i| ≤ |R| :=
            (PiLp.norm_apply_le x i).trans ((by simpa using hR hxK : ‖x‖ ≤ R).trans (le_abs_self R))
          have hzi : |(fold0 x).ofLp i| ≤ r1 := (PiLp.norm_apply_le (fold0 x) i).trans hlt.le
          have hki : |(k i : ℝ)| * twoPi ≤ |R| + r1 := by
            rw [← abs_of_pos twoPi_pos, ← abs_mul, ← hk i]
            linarith [abs_sub (x.ofLp i) ((fold0 x).ofLp i)]
          have hkN : |(k i : ℝ)| ≤ (N : ℝ) := by
            rw [← le_div_iff₀ twoPi_pos] at hki
            have h1 : r1 / twoPi ≤ 1 := (div_le_one twoPi_pos).mpr
              (by linarith [r1_lt_r0, r0_lt_half_pi, Real.pi_pos, show twoPi = 2 * Real.pi from rfl])
            have h2 : |R| / twoPi ≤ (Nat.ceil (|R| / twoPi) : ℝ) := Nat.le_ceil _
            rw [add_div] at hki
            dsimp only [N]; push_cast; linarith
          rw [← Int.cast_abs] at hkN
          have hkZ : |k i| ≤ (N : ℤ) := by exact_mod_cast hkN
          exact abs_le.mp hkZ
        apply hxnot
        refine Set.mem_iUnion₂.mpr ⟨k, hkm, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have : x - latPt k = fold0 x := by ext i; have hki := hk i; simp only [PiLp.sub_apply, latPt]; linarith
        rwa [this]
      exact (hM (fold0 x) ⟨hr1_le, hfold_norm x⟩).trans (le_max_left _ _)
    have hball_lp : ∀ k : Fin 4 → ℤ,
        MemLp (fun x => H (fold0 x)) (ENNReal.ofReal 2)
          (volume.restrict (Metric.ball (latPt k) r1)) := fun k => by
      refine memLp_two_of_inv_r2_log hC hmeas_all.restrict fun x hx hne => ?_
      have hsub : x ∈ Metric.ball (latPt k) Real.pi :=
        Metric.ball_subset_ball (by linarith [r1_lt_r0, r0_lt_half_pi, Real.pi_pos]) hx
      rw [fold0_eq_sub_latPt hsub]
      exact hsing (x - latPt k) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    have h2 : ENNReal.ofReal 2 = (2 : ENNReal) := by norm_num
    rw [h2, memLp_two_iff_integrable_sq hmeas_all.restrict]
    have hKfin : volume K < ⊤ := hK.measure_lt_top
    have hint_far : IntegrableOn (fun x => H (fold0 x) ^ 2) (K \ Uballs) volume := by
      have hfin : volume (K \ Uballs) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hKfin
      refine IntegrableOn.of_bound hfin (hmeas_all.pow 2).restrict (max M 0 ^ 2) ?_
      have hmeas_diff : MeasurableSet (K \ Uballs) :=
        hK.isClosed.measurableSet.diff
          (idxSet.measurableSet_biUnion fun _ _ => Metric.isOpen_ball.measurableSet)
      rw [ae_restrict_iff' hmeas_diff]
      exact Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfar_bd x hx) 2
    have hint_balls : IntegrableOn (fun x => H (fold0 x) ^ 2) Uballs volume := by
      have hfin_u : ∀ S : Finset (Fin 4 → ℤ),
          IntegrableOn (fun x => H (fold0 x) ^ 2)
            (⋃ k ∈ S, Metric.ball (latPt k) r1) volume := fun S => by
        classical
        refine Finset.induction_on S (by simp) fun a S' _ ih => ?_
        rw [Finset.set_biUnion_insert]
        have hlp := hball_lp a
        rw [h2, memLp_two_iff_integrable_sq hmeas_all.restrict] at hlp
        exact IntegrableOn.union hlp ih
      exact hfin_u idxSet
    exact (hint_far.union hint_balls).mono_set fun x hx => by
      by_cases h : x ∈ Uballs
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
  refine ⟨hmain, fun x => ?_⟩
  have hlp := hmain (Metric.closedBall x 1) (isCompact_closedBall x 1)
  have hfin : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x 1).measure_lt_top⟩
  exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
    hlp.integrable (by norm_num)⟩

lemma Fper_memLp_and_loc :
    (∀ K, IsCompact K → MemLp Fper (ENNReal.ofReal 2) (volume.restrict K)) ∧
    LocallyIntegrable Fper volume := by
  refine memLp_two_periodic_lift
    (periodic_lift_smooth_transfer (fun _ hz => F0_of_ge_r0 hz) continuousOn_F0)
    ⟨ellLambda, (lt_trans zero_lt_one one_lt_ellLambda).le, fun z hzp hzr1 => ?_⟩
    (continuousOn_F0.mono fun z hz => fun h0 => by rw [Set.mem_singleton_iff] at h0; subst h0; have h01 : r1 ≤ ‖(0 : Euc4)‖ := hz.1; rw [norm_zero] at h01; linarith [r1_pos])
  have hL : 20 ≤ -Real.log ‖z‖ := neg_log_ge_of_le_exp hzp hzr1.le
  have hprod : ‖z‖ ^ 2 * (-Real.log ‖z‖) ≤ 1 := by
    have h1 : ‖z‖ * (-Real.log ‖z‖) ≤ 1 := by
      rw [← Real.exp_log hzp]
      have : -Real.log ‖z‖ ≤ Real.exp (-Real.log ‖z‖) := by
        linarith [Real.add_one_le_exp (-Real.log ‖z‖)]
      rw [Real.log_exp]
      calc Real.exp (Real.log ‖z‖) * (-Real.log ‖z‖)
          ≤ Real.exp (Real.log ‖z‖) * Real.exp (-Real.log ‖z‖) :=
            mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hz1 : ‖z‖ ≤ 1 := by linarith [r1_lt_r0, r0_lt_one]
    calc ‖z‖ ^ 2 * (-Real.log ‖z‖) = ‖z‖ * (‖z‖ * (-Real.log ‖z‖)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hz1 h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  unfold F0
  rw [abs_of_pos (confF_pos _)]
  calc confF ‖z‖ ≤ ellLambda := (confF_bounds _).2
    _ = ellLambda / 1 := (div_one _).symm
    _ ≤ ellLambda / (‖z‖ ^ 2 * (-Real.log ‖z‖)) :=
        div_le_div_of_nonneg_left (by linarith [one_lt_ellLambda]) (by positivity) hprod

lemma Fper_d1_memLp_and_loc (i : Fin 4) :
    (∀ K, IsCompact K → MemLp (Fper_d1 i) (ENNReal.ofReal 2) (volume.restrict K)) ∧
    LocallyIntegrable (Fper_d1 i) volume := by
  refine memLp_two_periodic_lift
    (periodic_lift_smooth_transfer (fun _ hz => F0_d1_of_ge_r0 i hz) (continuousOn_F0_d1 i))
    ⟨confDerivConst, by unfold confDerivConst; linarith [one_lt_ellLambda], fun z hzp hzr1 => ?_⟩
    ((continuousOn_F0_d1 i).mono fun z hz h0 => by rw [Set.mem_singleton_iff] at h0; subst h0; have h01 : r1 ≤ ‖(0 : Euc4)‖ := hz.1; rw [norm_zero] at h01; linarith [r1_pos])
  have hne : z ≠ 0 := norm_pos_iff.mp hzp
  have hL : 20 ≤ -Real.log ‖z‖ := neg_log_ge_of_le_exp hzp hzr1.le
  have hz1 : ‖z‖ ≤ 1 := by linarith [r1_lt_r0, r0_lt_one]
  simp only [F0_d1, if_neg hne, abs_mul, abs_div, abs_of_pos hzp]
  have hrat : |z.ofLp i| / ‖z‖ ≤ 1 := (div_le_one hzp).mpr (PiLp.norm_apply_le z i)
  calc |deriv confF ‖z‖| * (|z.ofLp i| / ‖z‖)
      ≤ |deriv confF ‖z‖| := mul_le_of_le_one_right (abs_nonneg _) hrat
    _ ≤ confDerivConst / (‖z‖ * (-Real.log ‖z‖)) := (confF_deriv_bounds hzp hzr1.le).1
    _ ≤ confDerivConst / (‖z‖ ^ 2 * (-Real.log ‖z‖)) :=
        div_le_div_of_nonneg_left (by unfold confDerivConst; linarith [one_lt_ellLambda])
          (by positivity) (by
            have : ‖z‖ ≤ 1 := le_trans hzr1.le (le_trans r1_lt_r0.le r0_lt_one.le)
            have : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith
            exact mul_le_mul_of_nonneg_right this (by linarith))

lemma Fper_d2_memLp_and_loc (i j : Fin 4) :
    (∀ K, IsCompact K → MemLp (Fper_d2 i j) (ENNReal.ofReal 2) (volume.restrict K)) ∧
    LocallyIntegrable (Fper_d2 i j) volume := by
  have hCnn : 0 ≤ 3 * confDerivConst := by unfold confDerivConst; linarith [one_lt_ellLambda]
  refine memLp_two_periodic_lift
    (periodic_lift_smooth_transfer (fun _ hz => F0_d2_of_ge_r0 i j hz) (continuousOn_F0_d2 i j))
    ⟨3 * confDerivConst, hCnn, fun z hzp hzr1 => ?_⟩
    ((continuousOn_F0_d2 i j).mono fun z hz h0 => by rw [Set.mem_singleton_iff] at h0; subst h0; have h01 : r1 ≤ ‖(0 : Euc4)‖ := hz.1; rw [norm_zero] at h01; linarith [r1_pos])
  have hne : z ≠ 0 := norm_pos_iff.mp hzp
  have hL : 0 < -Real.log ‖z‖ := lt_of_lt_of_le (by norm_num) (neg_log_ge_of_le_exp hzp hzr1.le)
  obtain ⟨hb1, hb2⟩ := confF_deriv_bounds hzp hzr1.le
  have hrij : |z.ofLp i * z.ofLp j / ‖z‖ ^ 2| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hzp), div_le_one (sq_pos_of_pos hzp), sq]
    exact mul_le_mul (PiLp.norm_apply_le z i) (PiLp.norm_apply_le z j) (abs_nonneg _) hzp.le
  have hdel : |(if i = j then (1 : ℝ) else 0) - z.ofLp i * z.ofLp j / ‖z‖ ^ 2| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    have : |if i = j then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    linarith
  simp only [F0_d2, if_neg hne]
  refine (abs_add_le _ _).trans ?_
  have ht1 : |deriv (deriv confF) ‖z‖ * (z.ofLp i * z.ofLp j / ‖z‖ ^ 2)| ≤
      confDerivConst / (‖z‖ ^ 2 * (-Real.log ‖z‖)) := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hrij).trans hb2
  have ht2 : |deriv confF ‖z‖ / ‖z‖ *
      ((if i = j then (1 : ℝ) else 0) - z.ofLp i * z.ofLp j / ‖z‖ ^ 2)| ≤
      2 * confDerivConst / (‖z‖ ^ 2 * (-Real.log ‖z‖)) := by
    rw [abs_mul, abs_div, abs_of_pos hzp]
    calc |deriv confF ‖z‖| / ‖z‖ * _
        ≤ (confDerivConst / (‖z‖ * (-Real.log ‖z‖)) / ‖z‖) * 2 :=
          mul_le_mul (div_le_div_of_nonneg_right hb1 hzp.le) hdel (abs_nonneg _)
            (div_nonneg (div_nonneg (by linarith) (by positivity)) hzp.le)
      _ = 2 * confDerivConst / (‖z‖ ^ 2 * (-Real.log ‖z‖)) := by ring
  calc _ ≤ confDerivConst / (‖z‖ ^ 2 * (-Real.log ‖z‖)) +
        2 * confDerivConst / (‖z‖ ^ 2 * (-Real.log ‖z‖)) := add_le_add ht1 ht2
    _ = 3 * confDerivConst / (‖z‖ ^ 2 * (-Real.log ‖z‖)) := by ring

lemma abs_Aper_le_two (i : Fin 4) (x : Euc4) : |Aper i x| ≤ 2 := by
  unfold Aper A0
  set z := fold0 x
  by_cases hz : z = 0
  · simp only [hz, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [if_neg hz]
    have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h1 : |rho ‖z‖ - 1| + |‖z‖ * deriv rho ‖z‖| ≤ 3 / 4 := by
      -- Simpler direct bound on `|rho|` and `|r * deriv rho|`!
      have hs : |eps * sig ‖z‖| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos eps_pos]
        exact (mul_le_of_le_one_right eps_pos.le (abs_sig_le_one ‖z‖)).trans eps_le_eighth
      have hdb := denom_bounds hzp
      have hrr : |‖z‖ * deriv rho ‖z‖| ≤ 1 / 2 := by
        have heq : ‖z‖ * deriv rho ‖z‖ = (rho ‖z‖ + ‖z‖ * deriv rho ‖z‖) - 1 - eps * sig ‖z‖ := by
          unfold rho; ring
        rw [heq]
        exact abs_le.mpr ⟨by linarith [hdb.1, (abs_le.mp hs).2],
          by linarith [hdb.2, (abs_le.mp hs).1]⟩
      have hrm1 : rho ‖z‖ - 1 = eps * sig ‖z‖ := by unfold rho; ring
      rw [hrm1]; linarith
    have hrho : |if i = 0 then rho ‖z‖ else 0| ≤ 5 / 4 := by
      split_ifs
      · have hs : |eps * sig ‖z‖| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos eps_pos]
          exact (mul_le_of_le_one_right eps_pos.le (abs_sig_le_one ‖z‖)).trans eps_le_eighth
        unfold rho; exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
      · norm_num
    have hterm2 : |z.ofLp 0 * z.ofLp i * (deriv rho ‖z‖ / ‖z‖)| ≤ 3 / 4 := by
      have heq : z.ofLp 0 * z.ofLp i * (deriv rho ‖z‖ / ‖z‖) =
          (z.ofLp 0 * z.ofLp i / ‖z‖ ^ 2) * (‖z‖ * deriv rho ‖z‖) := by
        have := hzp.ne'; field_simp
      have hrat : |z.ofLp 0 * z.ofLp i / ‖z‖ ^ 2| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hzp), div_le_one (sq_pos_of_pos hzp), sq]
        exact mul_le_mul (PiLp.norm_apply_le z 0) (PiLp.norm_apply_le z i) (abs_nonneg _) hzp.le
      rw [heq, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hrat).trans ?_
      have hnn1 : 0 ≤ |rho ‖z‖ - 1| := abs_nonneg _
      linarith
    have htri := abs_add_le (if i = 0 then rho ‖z‖ else 0)
      (z.ofLp 0 * z.ofLp i * (deriv rho ‖z‖ / ‖z‖))
    linarith [htri, hrho, hterm2]

lemma Aper_d1_loc (i j : Fin 4) : LocallyIntegrable (Aper_d1 i j) volume := by
  refine (memLp_two_periodic_lift
    (periodic_lift_smooth_transfer (fun _ hz => A0_d1_of_ge_r0 i j hz) (continuousOn_A0_d1 i j))
    ⟨10, by norm_num, fun z hzp hzr1 => ?_⟩
    ((continuousOn_A0_d1 i j).mono fun z hz h0 => by rw [Set.mem_singleton_iff] at h0; subst h0; have h01 : r1 ≤ ‖(0 : Euc4)‖ := hz.1; rw [norm_zero] at h01; linarith [r1_pos])).2
  have hne : z ≠ 0 := norm_pos_iff.mp hzp
  have hL : 20 ≤ -Real.log ‖z‖ := neg_log_ge_of_le_exp hzp hzr1.le
  have hLp : 0 < -Real.log ‖z‖ := by linarith
  have hz1 : ‖z‖ < 1 := lt_trans hzr1 (lt_trans r1_lt_r0 r0_lt_one)
  have hdr1 : |deriv rho ‖z‖| ≤ 1 / (‖z‖ * (-Real.log ‖z‖)) := by
    rw [deriv_rho_eq hzp, deriv_sig_on_le_r1 hzp hzr1.le, abs_mul, abs_of_pos eps_pos]
    unfold oscD1
    rw [abs_div, abs_neg, abs_of_pos (mul_pos hzp hLp)]
    calc eps * (|Real.cos (Real.log (-Real.log ‖z‖))| / (‖z‖ * (-Real.log ‖z‖)))
        ≤ 1 * (1 / (‖z‖ * (-Real.log ‖z‖))) :=
          mul_le_mul (by linarith [eps_le_eighth])
            (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity))
            (by positivity) zero_le_one
      _ = 1 / (‖z‖ * (-Real.log ‖z‖)) := one_mul _
  have hdr2 : |deriv (deriv rho) ‖z‖| ≤ 2 / (‖z‖ ^ 2 * (-Real.log ‖z‖)) := by
    rw [deriv2_rho_eq hzp, deriv2_sig_on_le_r1 hzp hzr1.le, abs_mul, abs_of_pos eps_pos]
    unfold oscD2; dsimp only
    have hzd : 0 < ‖z‖ ^ 2 * (-Real.log ‖z‖) ^ 2 := mul_pos (sq_pos_of_pos hzp) (sq_pos_of_pos (by linarith))
    rw [abs_div, abs_of_pos hzd]
    have htop : |(-Real.log ‖z‖) * Real.cos (Real.log (-Real.log ‖z‖)) -
        Real.sin (Real.log (-Real.log ‖z‖)) -
        Real.cos (Real.log (-Real.log ‖z‖))| ≤ 2 * (-Real.log ‖z‖) := by
      have h1 : |(-Real.log ‖z‖) * Real.cos (Real.log (-Real.log ‖z‖))| ≤ -Real.log ‖z‖ := by
        rw [abs_mul, abs_of_pos hLp]
        exact mul_le_of_le_one_right hLp.le (Real.abs_cos_le_one _)
      linarith [abs_sub ((-Real.log ‖z‖) * Real.cos (Real.log (-Real.log ‖z‖)) -
          Real.sin (Real.log (-Real.log ‖z‖))) (Real.cos (Real.log (-Real.log ‖z‖))),
        abs_sub ((-Real.log ‖z‖) * Real.cos (Real.log (-Real.log ‖z‖)))
          (Real.sin (Real.log (-Real.log ‖z‖))),
        Real.abs_sin_le_one (Real.log (-Real.log ‖z‖)),
        Real.abs_cos_le_one (Real.log (-Real.log ‖z‖))]
    refine le_trans (mul_le_mul (by linarith [eps_le_eighth])
      (div_le_div_of_nonneg_right htop hzd.le) (div_nonneg (abs_nonneg _) hzd.le) zero_le_one) ?_
    have : 1 * ((2 * (-Real.log ‖z‖)) / (‖z‖ ^ 2 * (-Real.log ‖z‖) ^ 2)) =
        2 / (‖z‖ ^ 2 * (-Real.log ‖z‖)) := by
      set Lz := -Real.log ‖z‖
      have hLz : Lz ≠ 0 := by linarith
      have hzne : ‖z‖ ≠ 0 := hzp.ne'
      rw [one_mul, sq Lz]
      field_simp
    linarith
  have hc_le : ∀ m : Fin 4, |z.ofLp m| ≤ ‖z‖ := fun m => PiLp.norm_apply_le z m
  simp only [A0_d1, if_neg hne]
  have ht1 : |if i = 0 then deriv rho ‖z‖ * (z.ofLp j / ‖z‖) else 0| ≤
      1 / (‖z‖ * (-Real.log ‖z‖)) := by
    split_ifs
    · rw [abs_mul, abs_div, abs_of_pos hzp]
      exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hzp).mpr (hc_le j))).trans hdr1
    · rw [abs_zero]; positivity
  have ht2 : |((if j = 0 then (1 : ℝ) else 0) * z.ofLp i +
      z.ofLp 0 * (if j = i then 1 else 0)) * (deriv rho ‖z‖ / ‖z‖)| ≤
      2 / (‖z‖ * (-Real.log ‖z‖)) := by
    rw [abs_mul, abs_div, abs_of_pos hzp]
    have hfac : |(if j = 0 then (1 : ℝ) else 0) * z.ofLp i +
        z.ofLp 0 * (if j = i then 1 else 0)| ≤ 2 * ‖z‖ := by
      refine (abs_add_le _ _).trans ?_
      have ha : |(if j = 0 then (1 : ℝ) else 0) * z.ofLp i| ≤ ‖z‖ := by
        split_ifs <;> simp [hc_le i, hzp.le]
      have hb : |z.ofLp 0 * (if j = i then (1 : ℝ) else 0)| ≤ ‖z‖ := by
        split_ifs <;> simp [hc_le 0, hzp.le]
      linarith
    calc _ ≤ (2 * ‖z‖) * (1 / (‖z‖ * (-Real.log ‖z‖)) / ‖z‖) :=
          mul_le_mul hfac (div_le_div_of_nonneg_right hdr1 hzp.le) (by positivity) (by positivity)
      _ = 2 / (‖z‖ * (-Real.log ‖z‖)) := by field_simp
  have ht3 : |z.ofLp 0 * z.ofLp i * z.ofLp j *
      ((‖z‖ * deriv (deriv rho) ‖z‖ - deriv rho ‖z‖) / ‖z‖ ^ 3)| ≤
      3 / (‖z‖ * (-Real.log ‖z‖)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hzp 3)]
    have hprod3 : |z.ofLp 0| * |z.ofLp i| * |z.ofLp j| ≤ ‖z‖ ^ 3 := by
      calc |z.ofLp 0| * |z.ofLp i| * |z.ofLp j|
          ≤ ‖z‖ * ‖z‖ * ‖z‖ := mul_le_mul (mul_le_mul (hc_le 0) (hc_le i) (abs_nonneg _) hzp.le)
              (hc_le j) (abs_nonneg _) (by positivity)
        _ = ‖z‖ ^ 3 := by ring
    have hnum : |‖z‖ * deriv (deriv rho) ‖z‖ - deriv rho ‖z‖| ≤ 3 / (‖z‖ * (-Real.log ‖z‖)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hzp]
      have h2' : ‖z‖ * |deriv (deriv rho) ‖z‖| ≤ 2 / (‖z‖ * (-Real.log ‖z‖)) := by
        calc ‖z‖ * |deriv (deriv rho) ‖z‖|
            ≤ ‖z‖ * (2 / (‖z‖ ^ 2 * (-Real.log ‖z‖))) := mul_le_mul_of_nonneg_left hdr2 hzp.le
          _ = 2 / (‖z‖ * (-Real.log ‖z‖)) := by field_simp
      calc _ ≤ 2 / (‖z‖ * (-Real.log ‖z‖)) + 1 / (‖z‖ * (-Real.log ‖z‖)) := add_le_add h2' hdr1
        _ = 3 / (‖z‖ * (-Real.log ‖z‖)) := by ring
    calc _ ≤ ‖z‖ ^ 3 * (3 / (‖z‖ * (-Real.log ‖z‖)) / ‖z‖ ^ 3) :=
          mul_le_mul hprod3 (div_le_div_of_nonneg_right hnum (by positivity))
            (by positivity) (by positivity)
      _ = 3 / (‖z‖ * (-Real.log ‖z‖)) := by field_simp
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  calc |if i = 0 then deriv rho ‖z‖ * (z.ofLp j / ‖z‖) else 0| +
        |((if j = 0 then 1 else 0) * z.ofLp i + z.ofLp 0 * if j = i then 1 else 0) *
          (deriv rho ‖z‖ / ‖z‖)| +
        |z.ofLp 0 * z.ofLp i * z.ofLp j *
          ((‖z‖ * deriv (deriv rho) ‖z‖ - deriv rho ‖z‖) / ‖z‖ ^ 3)|
      ≤ 1 / (‖z‖ * (-Real.log ‖z‖)) + 2 / (‖z‖ * (-Real.log ‖z‖)) +
        3 / (‖z‖ * (-Real.log ‖z‖)) :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ = 6 / (‖z‖ * (-Real.log ‖z‖)) := by ring
    _ ≤ 10 / (‖z‖ ^ 2 * (-Real.log ‖z‖)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hzp, mul_pos hzp hLp]

/-- The bundled counterexample metric `g` and 1-form `α` on `Tor4.{u}`! -/
def counterMetric : MetricField 4 Tor4.{u} := conformalMetric Fper

def counterForm : DiffForm 4 Tor4.{u} 1 := periodicOneForm Aper

lemma isPeriodic_Fper : IsPeriodic Fper := isPeriodic_comp_fold0
lemma isPeriodic_Aper (i : Fin 4) : IsPeriodic (Aper i) := isPeriodic_comp_fold0

lemma isSymmMetric_counter : IsSymmMetric 4 (counterMetric : MetricField 4 Tor4.{u}) :=
  fun p v w => by
    simp only [counterMetric, conformalMetric, LinearMap.coe_mk, AddHom.coe_mk, real_inner_comm]

lemma inSobolevChart_zero (U : Set Euc4) :
    ∀ (m : ℕ) (r : ℝ), InSobolevChart 4 m r U (fun _ => 0) := fun _ r β _ =>
  ⟨fun _ => 0,
    ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun φ _ _ _ => by simp⟩,
    fun V _ _ _ => by simp⟩

lemma inSobolevChart_two_Fper {U : Set Euc4} (hU : IsOpen U) :
    InSobolevChart 4 2 ((4 : ℝ) / 2) U Fper := by
  have hr : (4 : ℝ) / 2 = 2 := by norm_num
  rw [hr]
  have hFc : ContinuousOn Fper (U \ periodLattice) :=
    (periodic_lift_smooth_transfer (fun _ hz => F0_of_ge_r0 hz) continuousOn_F0).mono
      fun _ hx => hx.2
  have hF1c : ∀ i, ContinuousOn (Fper_d1 i) (U \ periodLattice) := fun i =>
    (periodic_lift_smooth_transfer (fun _ hz => F0_d1_of_ge_r0 i hz) (continuousOn_F0_d1 i)).mono
      fun _ hx => hx.2
  have hF2c : ∀ i j, ContinuousOn (Fper_d2 i j) (U \ periodLattice) := fun i j =>
    (periodic_lift_smooth_transfer (fun _ hz => F0_d2_of_ge_r0 i j hz)
      (continuousOn_F0_d2 i j)).mono fun _ hx => hx.2
  have hibp1 : ∀ (i : Fin 4) (ψ : Euc4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∫ x in U, Fper x * partialDeriv 4 ψ i x = -∫ x in U, Fper_d1 i x * ψ x :=
    fun i ψ hψ hs hsub => ibp_across_lattice hU i
      (Fper_memLp_and_loc.2.locallyIntegrableOn U)
      ((Fper_d1_memLp_and_loc i).2.locallyIntegrableOn U)
      hFc (hF1c i)
      (fun x hx => periodic_lift_hasDerivAt i (fun _ hz => F0_of_ge_r0 hz)
        (fun _ hz => F0_d1_of_ge_r0 i hz) (fun _ hz => hasDerivAt_F0 hz i) hx.2)
      hψ hs hsub
  have hibp2 : ∀ (i j : Fin 4) (ψ : Euc4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      ∫ x in U, Fper_d1 i x * partialDeriv 4 ψ j x = -∫ x in U, Fper_d2 i j x * ψ x :=
    fun i j ψ hψ hs hsub => ibp_across_lattice hU j
      ((Fper_d1_memLp_and_loc i).2.locallyIntegrableOn U)
      ((Fper_d2_memLp_and_loc i j).2.locallyIntegrableOn U)
      (hF1c i) (hF2c i j)
      (fun x hx => periodic_lift_hasDerivAt j (fun _ hz => F0_d1_of_ge_r0 i hz)
        (fun _ hz => F0_d2_of_ge_r0 i j hz) (fun _ hz => hasDerivAt_F0_d1 hz i j) hx.2)
      hψ hs hsub
  intro β hβ
  rcases β with _ | ⟨i, _ | ⟨j, _ | ⟨l, β⟩⟩⟩
  · refine ⟨Fper, ⟨Fper_memLp_and_loc.2.locallyIntegrableOn U,
      Fper_memLp_and_loc.2.locallyIntegrableOn U, fun φ _ _ _ => by simp [iterPartial]⟩,
      fun V _ hK _ => (Fper_memLp_and_loc.1 (closure V) hK).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)⟩
  · refine ⟨Fper_d1 i, ⟨Fper_memLp_and_loc.2.locallyIntegrableOn U,
      (Fper_d1_memLp_and_loc i).2.locallyIntegrableOn U,
      fun φ hφ hs hsub => by simpa [iterPartial] using hibp1 i φ hφ hs hsub⟩,
      fun V _ hK _ => ((Fper_d1_memLp_and_loc i).1 (closure V) hK).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)⟩
  · refine ⟨Fper_d2 j i, ⟨Fper_memLp_and_loc.2.locallyIntegrableOn U,
      (Fper_d2_memLp_and_loc j i).2.locallyIntegrableOn U,
      fun φ hφ hs hsub => ?_⟩,
      fun V _ hK _ => ((Fper_d2_memLp_and_loc j i).1 (closure V) hK).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)⟩
    have hpd_cd : ContDiff ℝ ∞ (partialDeriv 4 φ i) :=
      (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hpd_sub : tsupport (partialDeriv 4 φ i) ⊆ tsupport φ :=
      closure_minimal (fun x hx => by
        by_contra hnot; apply hx
        have hev' : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
            fun y hy => image_eq_zero_of_notMem_tsupport hy
        unfold partialDeriv
        rw [hev'.fderiv_eq, fderiv_const_apply (0 : ℝ)]
        rfl) (isClosed_tsupport φ)
    have hpd_supp : HasCompactSupport (partialDeriv 4 φ i) :=
      IsCompact.of_isClosed_subset hs (isClosed_tsupport _) hpd_sub
    change ∫ x in U, Fper x * partialDeriv 4 (partialDeriv 4 φ i) j x =
      (-1 : ℝ) ^ 2 * ∫ x in U, Fper_d2 j i x * φ x
    rw [hibp1 j (partialDeriv 4 φ i) hpd_cd hpd_supp (hpd_sub.trans hsub),
        hibp2 j i φ hφ hs hsub]
    ring
  · simp at hβ

private lemma locIntOn_congr_open {U : Set Euc4} (hU : IsOpen U) {f g : Euc4 → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hfg : EqOn f g U) :
    LocallyIntegrableOn g U volume := by
  intro x hx
  obtain ⟨t, ht, hit⟩ := hf x hx
  have ht_nhds : t ∈ 𝓝 x := by
    rw [mem_nhdsWithin] at ht
    obtain ⟨v, hv_open, hxv, hsub⟩ := ht
    exact Filter.mem_of_superset ((hv_open.inter hU).mem_nhds ⟨hxv, hx⟩) hsub
  let u : Set Euc4 := interior t ∩ U
  have hu_open : IsOpen u := isOpen_interior.inter hU
  have hxu : u ∈ 𝓝[U] x :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ht_nhds)))
      self_mem_nhdsWithin
  exact ⟨u, hxu, (hit.mono_set (Set.inter_subset_left.trans interior_subset)).congr_fun
    (fun y hy => hfg hy.2) hu_open.measurableSet⟩

lemma inMetricSobolev_counter :
    InMetricSobolev 4 2 ((4 : ℝ) / 2) (counterMetric : MetricField 4 Tor4.{u}) := by
  intro e he i j
  have heq : EqOn (if i = j then Fper else fun _ => 0) (metricCoord 4 counterMetric e i j)
      e.target := fun x hx => by
    unfold counterMetric; rw [metricCoord_conformal isPeriodic_Fper he hx i j]
    by_cases hij : i = j <;> simp [hij]
  have hbase : InSobolevChart 4 2 ((4 : ℝ) / 2) e.target (if i = j then Fper else fun _ => 0) := by
    by_cases hij : i = j
    · simpa [hij] using inSobolevChart_two_Fper e.open_target
    · simpa [hij] using inSobolevChart_zero e.target 2 ((4 : ℝ) / 2)
  intro β hβ
  obtain ⟨w, ⟨hfl, hwl, hibp⟩, hlp⟩ := hbase β hβ
  refine ⟨w, ⟨locIntOn_congr_open e.open_target hfl heq,
    hwl, fun φ hφ hs hsub => ?_⟩, hlp⟩
  rw [← hibp φ hφ hs hsub]
  exact setIntegral_congr_fun e.open_target.measurableSet fun x hx => by rw [heq hx]

lemma inMetricLinfty_counter : InMetricLinfty 4 (counterMetric : MetricField 4 Tor4.{u}) := by
  intro e he i j V hVo _ hV
  have hmeas : AEStronglyMeasurable (if i = j then Fper else fun _ : Euc4 => 0)
      (volume.restrict V) := by
    by_cases hij : i = j
    · simpa [hij] using Fper_memLp_and_loc.2.aestronglyMeasurable.restrict
    · simp [hij, aestronglyMeasurable_const]
  have hcongr : (if i = j then Fper else fun _ : Euc4 => 0) =ᵐ[volume.restrict V]
      metricCoord 4 counterMetric e i j := by
    filter_upwards [ae_restrict_mem hVo.measurableSet] with x hx
    unfold counterMetric; rw [metricCoord_conformal isPeriodic_Fper he (hV (subset_closure hx)) i j]
    by_cases hij : i = j <;> simp [hij]
  refine (memLp_top_of_bound hmeas ellLambda (Eventually.of_forall fun x => ?_)).ae_eq hcongr
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, Real.norm_eq_abs, Fper, F0, abs_of_pos (confF_pos _)]
    exact (confF_bounds _).2
  · simp only [hij, ↓reduceIte, norm_zero]
    linarith [one_lt_ellLambda]

lemma isUniformlyEquiv_counter :
    IsUniformlyEquivMetric 4 (flatMetric : MetricField 4 Tor4.{u}) counterMetric ellLambda := by
  intro e _
  filter_upwards with x v
  simp only [flatMetric, counterMetric, conformalMetric, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  have hnn : 0 ≤ @inner ℝ Euc4 _ (torTangentToEuc (e.symm x) v) (torTangentToEuc (e.symm x) v) :=
    real_inner_self_nonneg
  have hb := confF_bounds ‖fold0 (repZero (e.symm x))‖
  exact ⟨mul_le_mul_of_nonneg_right hb.1 hnn, mul_le_mul_of_nonneg_right hb.2 hnn⟩

lemma isNonContinuousMetric_counter :
    IsNonContinuousMetric 4 (counterMetric : MetricField 4 Tor4.{u}) := by
  rintro ⟨h, _, hcont, hae⟩
  let e0 : OpenPartialHomeomorph Tor4.{u} Euc4 := torChart.{u} 0
  have he0 : e0 ∈ atlas Euc4 Tor4.{u} := ⟨0, rfl⟩
  have hce : ContinuousOn (metricCoord 4 h e0 0 0) (openCube 0) := hcont e0 he0 0 0
  have hae0 := hae e0 he0 0 0
  let B : Set Euc4 := Metric.ball (0 : Euc4) 1 \ {0}
  have hBopen : IsOpen B := Metric.isOpen_ball.sdiff isClosed_singleton
  have hBsub : B ⊆ openCube 0 := fun x ⟨hx, _⟩ i => by
    rw [Metric.mem_ball, dist_zero_right] at hx
    simp only [PiLp.zero_apply, sub_zero]
    exact lt_of_le_of_lt (PiLp.norm_apply_le x i) (lt_trans hx (by linarith [Real.pi_gt_three]))
  have haeB : (fun x : Euc4 => confF ‖x‖) =ᵐ[volume.restrict B] metricCoord 4 h e0 0 0 := by
    have h1 : metricCoord 4 counterMetric e0 0 0 =ᵐ[volume.restrict B] metricCoord 4 h e0 0 0 :=
      ae_restrict_of_ae_restrict_of_subset hBsub hae0
    change ∀ᵐ x ∂volume.restrict B, metricCoord 4 counterMetric e0 0 0 x = metricCoord 4 h e0 0 0 x at h1
    change ∀ᵐ x ∂volume.restrict B, confF ‖x‖ = metricCoord 4 h e0 0 0 x
    rw [ae_restrict_iff' hBopen.measurableSet] at h1 ⊢
    filter_upwards [h1] with x hxeq hx
    replace hxeq := hxeq hx
    have hmc := metricCoord_conformal isPeriodic_Fper he0 (hBsub hx) 0 0
    simp only [↓reduceIte, Fper, F0] at hmc
    have hball : x ∈ Metric.ball (latPt 0) Real.pi := by
      have hlat0 : latPt 0 = 0 := by ext i; simp [latPt]
      rw [hlat0]
      exact Metric.ball_subset_ball (by linarith [Real.pi_gt_three]) hx.1
    rw [fold0_eq_sub_latPt hball, show latPt 0 = 0 by ext i; simp [latPt], sub_zero] at hmc
    exact hmc.symm.trans hxeq
  have hcf : ContinuousOn (fun x : Euc4 => confF ‖x‖) B :=
    continuousOn_F0.mono fun _ hx => hx.2
  have heqB : EqOn (fun x : Euc4 => confF ‖x‖) (metricCoord 4 h e0 0 0) B :=
    Measure.eqOn_open_of_ae_eq haeB hBopen hcf (hce.mono hBsub)
  refine confF_no_limit_at_zero ⟨metricCoord 4 h e0 0 0 0, ?_⟩
  let ray : ℝ → Euc4 := fun r => r • EuclideanSpace.single 0 (1 : ℝ)
  have hray_cont : Continuous ray := continuous_id.smul continuous_const
  have hray0 : ray 0 = 0 := zero_smul _ _
  have hlim0 : Tendsto (metricCoord 4 h e0 0 0 ∘ ray) (𝓝[>] 0)
      (𝓝 (metricCoord 4 h e0 0 0 0)) := by
    have hc0 : ContinuousAt (metricCoord 4 h e0 0 0) 0 :=
      hce.continuousAt ((isOpen_openCube 0).mem_nhds (self_mem_openCube 0))
    have ht : Tendsto ray (𝓝[>] 0) (𝓝 0) := by
      rw [← hray0]; exact hray_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hc0.tendsto.comp ht
  refine hlim0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hnorm : ‖ray r‖ = r := by
    simp [ray, norm_smul, abs_of_pos hr.1]
  have hmem : ray r ∈ B := ⟨by simp [Metric.mem_ball, hnorm, hr.2],
    fun h0 => by rw [h0, norm_zero] at hnorm; linarith [hr.1]⟩
  simpa [Function.comp_def, hnorm] using (heqB hmem).symm

lemma aEStronglyMeasurable_Aper (i : Fin 4) : AEStronglyMeasurable (Aper i) volume := by
  have hc : ContinuousOn (Aper i) (periodLatticeᶜ) :=
    periodic_lift_smooth_transfer (fun _ hz => A0_of_ge_r0 i hz) (continuousOn_A0 i)
  have hcnt : periodLattice.Countable :=
    (Set.countable_range latPt).mono fun x hx => by
      choose k hk using hx; exact ⟨k, by ext m; exact (hk m).symm⟩
  have hae : volume.restrict (periodLatticeᶜ) = volume :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (hcnt.measure_zero volume))
  rw [← hae]
  exact hc.aestronglyMeasurable isClosed_periodLattice.isOpen_compl.measurableSet

lemma locallyIntegrable_Aper (i : Fin 4) : LocallyIntegrable (Aper i) volume := fun x =>
  ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
    IntegrableOn.of_bound (isCompact_closedBall x 1).measure_lt_top
      (aEStronglyMeasurable_Aper i).restrict 2
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_Aper_le_two i y)⟩

lemma inFormSobolev_L2_counter :
    InFormSobolev 4 1 0 2 (counterForm : DiffForm 4 Tor4.{u} 1) := by
  intro e he I β hβ
  have hnil : β = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hβ)
  subst hnil
  let i := I 0
  have heq : EqOn (Aper i) (formCoord 4 1 counterForm e I) e.target :=
    fun x hx => (formCoord_periodicOneForm isPeriodic_Aper he hx I).symm
  refine ⟨Aper i,
    ⟨locIntOn_congr_open e.open_target
       ((locallyIntegrable_Aper i).locallyIntegrableOn e.target) heq,
     (locallyIntegrable_Aper i).locallyIntegrableOn e.target,
     fun φ _ _ _ => by
       simp only [List.length_nil, pow_zero, one_mul, iterPartial]
       exact setIntegral_congr_fun e.open_target.measurableSet fun x hx => by rw [heq hx]⟩,
    fun V _ hK _ => ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict V) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) hK.measure_lt_top⟩
  exact MemLp.of_bound (aEStronglyMeasurable_Aper i).restrict 2
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_Aper_le_two i x)

lemma isWeaklyCoclosed_counter :
    IsWeaklyCoclosed 4 (counterMetric : MetricField 4 Tor4.{u}) 1 counterForm := by
  intro e he η _ hη
  let φ : Euc4 → ℝ := η Fin.elim0
  have hφ := hη Fin.elim0
  have hdens : EqOn
      (formInnerDensity 4 1 counterMetric e (formCoord 4 1 counterForm e) (extDerivCoord 4 0 η))
      (fun x => ∑ i : Fin 4, (Fper x * Aper i x) * partialDeriv 4 φ i x) e.target := by
    intro x hx
    unfold formInnerDensity
    have hG : (fun i j : Fin 4 => metricCoord 4 counterMetric e i j x) =
        Matrix.diagonal (fun _ : Fin 4 => Fper x) := by
      ext i j
      unfold counterMetric; rw [metricCoord_conformal isPeriodic_Fper he hx i j, Matrix.diagonal_apply]
    rw [hG]
    have hpos : 0 < Fper x := confF_pos _
    have hdet : (Matrix.diagonal fun _ : Fin 4 => Fper x).det = Fper x ^ 4 := by
      simp [Matrix.det_diagonal]
    have hsqrt : √(Fper x ^ 4) = Fper x ^ 2 := by
      have : Fper x ^ 4 = (Fper x ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (sq_nonneg _)]
    have hinv : (Matrix.diagonal fun _ : Fin 4 => Fper x)⁻¹ =
        Matrix.diagonal (fun _ : Fin 4 => (Fper x)⁻¹) :=
      Matrix.inv_eq_left_inv (by
        rw [Matrix.diagonal_mul_diagonal]
        have hfn : (fun _ : Fin 4 => (Fper x)⁻¹ * Fper x) = fun _ => (1 : ℝ) := by
          ext _; exact inv_mul_cancel₀ hpos.ne'
        rw [hfn, Matrix.diagonal_one])
    dsimp only
    rw [hdet, hsqrt, hinv]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.prod_singleton]
    have hsum : (∑ I : Fin 1 → Fin 4, ∑ J : Fin 1 → Fin 4,
        Matrix.diagonal (fun _ : Fin 4 => (Fper x)⁻¹) (I 0) (J 0) *
          formCoord 4 1 counterForm e I x * extDerivCoord 4 0 η J x) =
        ∑ i : Fin 4, (Fper x)⁻¹ * Aper i x * partialDeriv 4 φ i x := by
      let eq1 : (Fin 1 → Fin 4) ≃ Fin 4 := Equiv.funUnique (Fin 1) (Fin 4)
      rw [← Equiv.sum_comp eq1.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp eq1.symm]
      rw [Finset.sum_eq_single i (fun j _ hji => by
        have hij : i ≠ j := Ne.symm hji
        simp [eq1, hij]) (by simp)]
      have hfc := formCoord_periodicOneForm isPeriodic_Aper he hx (eq1.symm i)
      have hed : extDerivCoord 4 0 η (eq1.symm i) x = partialDeriv 4 φ i x := by
        unfold extDerivCoord
        rw [Finset.sum_eq_single (0 : Fin 1)
          (fun a _ ha => absurd (Subsingleton.elim a 0) ha) (by simp)]
        simp only [Fin.val_zero, pow_zero, one_mul]
        have hfn : eq1.symm i ∘ (0 : Fin 1).succAbove = Fin.elim0 := by ext a; exact Fin.elim0 a
        rw [hfn]; rfl
      unfold counterForm; rw [hfc, hed]; simp [eq1]
    rw [hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [setIntegral_congr_fun e.open_target.measurableSet hdens]
  let Gdiv : Fin 4 → Euc4 → ℝ := fun i x => Fper_d1 i x * Aper i x + Fper x * Aper_d1 i i x
  have hFA_loc : ∀ i, LocallyIntegrableOn (fun x => Fper x * Aper i x) e.target volume := by
    intro i x _
    refine ⟨Metric.closedBall x 1,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x zero_lt_one), ?_⟩
    refine IntegrableOn.of_bound (isCompact_closedBall x 1).measure_lt_top
      (Fper_memLp_and_loc.2.aestronglyMeasurable.mul (aEStronglyMeasurable_Aper i)).restrict
      (2 * ellLambda) (Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < Fper y from confF_pos _), mul_comm 2]
        exact mul_le_mul (confF_bounds _).2 (abs_Aper_le_two i y) (abs_nonneg _)
          (by linarith [one_lt_ellLambda]))
  have hGdiv_loc : ∀ i, LocallyIntegrableOn (Gdiv i) e.target volume := fun i => by
    have h1 : LocallyIntegrable (fun x => Fper_d1 i x * Aper i x) volume := fun x => by
      obtain ⟨s, hs, hi⟩ := (Fper_d1_memLp_and_loc i).2 x
      refine ⟨s, hs, (hi.norm.const_mul 2).mono'
        (hi.aestronglyMeasurable.mul (aEStronglyMeasurable_Aper i).restrict)
        (Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_eq_abs (Aper i y), mul_comm 2]
          exact mul_le_mul_of_nonneg_left (abs_Aper_le_two i y) (norm_nonneg _))⟩
    have h2 : LocallyIntegrable (fun x => Fper x * Aper_d1 i i x) volume := fun x => by
      obtain ⟨s, hs, hi⟩ := Aper_d1_loc i i x
      refine ⟨s, hs, (hi.norm.const_mul ellLambda).mono'
        (Fper_memLp_and_loc.2.aestronglyMeasurable.restrict.mul hi.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_eq_abs (Fper y), abs_of_pos (show 0 < Fper y from confF_pos _)]
          exact mul_le_mul_of_nonneg_right (confF_bounds _).2 (norm_nonneg _))⟩
    exact (h1.add h2).locallyIntegrableOn e.target
  have hint_term : ∀ i : Fin 4,
      IntegrableOn (fun x => (Fper x * Aper i x) * partialDeriv 4 φ i x) e.target volume := by
    intro i
    have hpd_c : Continuous (partialDeriv 4 φ i) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨C, hC⟩ := hφ.2.1.exists_bound_of_continuousOn hpd_c.continuousOn
    have hiK : IntegrableOn (fun x => (Fper x * Aper i x) * partialDeriv 4 φ i x)
        (tsupport φ) volume := by
      have hFi := ((hFA_loc i).mono_set hφ.2.2).integrableOn_isCompact hφ.2.1
      refine (hFi.norm.const_mul (max C 0)).mono'
        (hFi.aestronglyMeasurable.mul hpd_c.aestronglyMeasurable.restrict) ?_
      rw [ae_restrict_iff' (isClosed_tsupport φ).measurableSet]
      exact Eventually.of_forall fun x hx => by
        rw [norm_mul, mul_comm (max C 0)]
        exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
    refine ((integrableOn_iff_integrable_of_support_subset ?_).mp hiK).integrableOn
    intro x hx; by_contra hnot; apply hx
    have hev : φ =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
        fun y hy => image_eq_zero_of_notMem_tsupport hy
    have hev' : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hev
    unfold partialDeriv; dsimp only; rw [hev'.fderiv_eq, fderiv_const_apply (0 : ℝ)]; simp
  have hint_gterm : ∀ i : Fin 4,
      IntegrableOn (fun x => Gdiv i x * φ x) e.target volume := fun i => by
    obtain ⟨C, hC⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
    have hGi := ((hGdiv_loc i).mono_set hφ.2.2).integrableOn_isCompact hφ.2.1
    have hiK : IntegrableOn (fun x => Gdiv i x * φ x) (tsupport φ) volume := by
      refine (hGi.norm.const_mul (max C 0)).mono'
        (hGi.aestronglyMeasurable.mul hφ.1.continuous.aestronglyMeasurable.restrict) ?_
      rw [ae_restrict_iff' (isClosed_tsupport φ).measurableSet]
      exact Eventually.of_forall fun x hx => by
        rw [norm_mul, mul_comm (max C 0)]
        exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
    refine ((integrableOn_iff_integrable_of_support_subset ?_).mp hiK).integrableOn
    intro x hx; by_contra hnot; apply hx
    dsimp only; rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  rw [integral_finsetSum Finset.univ fun i _ => hint_term i]
  have hibp : ∀ i : Fin 4,
      ∫ x in e.target, (Fper x * Aper i x) * partialDeriv 4 φ i x =
        -∫ x in e.target, Gdiv i x * φ x := fun i =>
    ibp_across_lattice e.open_target i (hFA_loc i) (hGdiv_loc i)
      (((periodic_lift_smooth_transfer (fun _ hz => F0_of_ge_r0 hz) continuousOn_F0).mul
        (periodic_lift_smooth_transfer (fun _ hz => A0_of_ge_r0 i hz) (continuousOn_A0 i))).mono
        fun _ hx => hx.2)
      ((((periodic_lift_smooth_transfer (fun _ hz => F0_d1_of_ge_r0 i hz)
          (continuousOn_F0_d1 i)).mul
        (periodic_lift_smooth_transfer (fun _ hz => A0_of_ge_r0 i hz) (continuousOn_A0 i))).add
        ((periodic_lift_smooth_transfer (fun _ hz => F0_of_ge_r0 hz) continuousOn_F0).mul
          (periodic_lift_smooth_transfer (fun _ hz => A0_d1_of_ge_r0 i i hz)
            (continuousOn_A0_d1 i i)))).mono fun _ hx => hx.2)
      (fun x hx => by
        have hd1 := periodic_lift_hasDerivAt i (fun _ hz => F0_of_ge_r0 hz)
          (fun _ hz => F0_d1_of_ge_r0 i hz) (fun _ hz => hasDerivAt_F0 hz i) hx.2
        have hd2 := periodic_lift_hasDerivAt i (fun _ hz => A0_of_ge_r0 i hz)
          (fun _ hz => A0_d1_of_ge_r0 i i hz) (fun _ hz => hasDerivAt_A0 hz i i) hx.2
        have hux : WithLp.toLp 2 (Function.update x.ofLp i (x.ofLp i)) = x := by
          ext m; by_cases h : m = i <;> simp [h]
        exact (hd1.mul hd2).congr_deriv (by dsimp only [Gdiv, Fper, Fper_d1, Aper, Aper_d1]; rw [hux]))
      hφ.1 hφ.2.1 hφ.2.2
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, neg_eq_zero,
    ← integral_finsetSum Finset.univ fun i _ => hint_gterm i]
  have hlat_cnt : periodLattice.Countable :=
    (Set.countable_range latPt).mono fun x hx => by
      choose k hk using hx; exact ⟨k, by ext m; exact (hk m).symm⟩
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [compl_mem_ae_iff.mpr (hlat_cnt.measure_zero volume)] with x hx _
  rw [← Finset.sum_mul]
  have hne : fold0 x ≠ 0 := fun h0 => hx (fold0_eq_zero_iff.mp h0)
  have hdiv : ∑ i : Fin 4, Gdiv i x = 0 := div_F0_A0_eq_zero hne
  rw [hdiv, zero_mul]

lemma hasWeaklyCoclosedExtDeriv_counter :
    HasWeaklyCoclosedExtDeriv 4 1 (counterMetric : MetricField 4 Tor4.{u}) counterForm := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro e he
    refine ⟨fun I => locIntOn_congr_open e.open_target
        ((locallyIntegrable_Aper (I 0)).locallyIntegrableOn e.target)
        (fun y hy => (formCoord_periodicOneForm isPeriodic_Aper he hy I).symm),
      fun _ => locallyIntegrableOn_const 0,
      fun J φ hφ hs hsub => ?_⟩
    have hlhs : ∫ x in e.target, formCoord 4 2 (fun _ : Tor4.{u} => 0) e J x * φ x = 0 := by
      simp [formCoord]
    rw [hlhs, Fin.sum_univ_two]
    have hibp : ∀ i j : Fin 4,
        ∫ x in e.target, Aper i x * partialDeriv 4 φ j x =
          -∫ x in e.target, Aper_d1 i j x * φ x := fun i j =>
      ibp_across_lattice e.open_target j
        ((locallyIntegrable_Aper i).locallyIntegrableOn e.target)
        ((Aper_d1_loc i j).locallyIntegrableOn e.target)
        ((periodic_lift_smooth_transfer (fun _ hz => A0_of_ge_r0 i hz)
          (continuousOn_A0 i)).mono fun _ hx => hx.2)
        ((periodic_lift_smooth_transfer (fun _ hz => A0_d1_of_ge_r0 i j hz)
          (continuousOn_A0_d1 i j)).mono fun _ hx => hx.2)
        (fun x hx => periodic_lift_hasDerivAt j (fun _ hz => A0_of_ge_r0 i hz)
          (fun _ hz => A0_d1_of_ge_r0 i j hz) (fun _ hz => hasDerivAt_A0 hz i j) hx.2)
        hφ hs hsub
    have h0 : ∫ x in e.target,
        formCoord 4 1 counterForm e (J ∘ (0 : Fin 2).succAbove) x *
          partialDeriv 4 φ (J 0) x =
        -∫ x in e.target, Aper_d1 (J 1) (J 0) x * φ x := by
      rw [setIntegral_congr_fun e.open_target.measurableSet fun x hx => by
        unfold counterForm; rw [formCoord_periodicOneForm isPeriodic_Aper he hx]]
      exact hibp (J 1) (J 0)
    have h1 : ∫ x in e.target,
        formCoord 4 1 counterForm e (J ∘ (1 : Fin 2).succAbove) x *
          partialDeriv 4 φ (J 1) x =
        -∫ x in e.target, Aper_d1 (J 0) (J 1) x * φ x := by
      rw [setIntegral_congr_fun e.open_target.measurableSet fun x hx => by
        unfold counterForm; rw [formCoord_periodicOneForm isPeriodic_Aper he hx]]
      exact hibp (J 0) (J 1)
    have hsymm : ∫ x in e.target, Aper_d1 (J 1) (J 0) x * φ x =
        ∫ x in e.target, Aper_d1 (J 0) (J 1) x * φ x := by
      have hlat_cnt : periodLattice.Countable :=
        (Set.countable_range latPt).mono fun x hx => by
          choose k hk using hx; exact ⟨k, by ext m; exact (hk m).symm⟩
      refine setIntegral_congr_ae e.open_target.measurableSet ?_
      filter_upwards [compl_mem_ae_iff.mpr (hlat_cnt.measure_zero volume)] with x hx _
      have hne : fold0 x ≠ 0 := fun hz => hx (fold0_eq_zero_iff.mp hz)
      simp only [Aper_d1, A0_d1_symm hne (J 1) (J 0)]
    rw [h0, h1, hsymm]; simp
  · intro e _ η _ _
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
    simp [formInnerDensity, formCoord]

/-! ### Section 5: Failure of `W^{1, 5}` (and of `W^{1, p}` for all `p > 4`) for `counterForm` -/

/-- Lower bound `-A0_d1 0 0 x ≥ eps / (16 * a * exp(2kπ))` on the scaled box
`[a, 2a] × [0, a/10]^3` for `a = exp(-exp(2kπ))` and large `k : ℕ`! -/
lemma neg_A0_d1_lower_on_scaled_box {k : ℕ} (hk : 1 ≤ k) {x : Euc4}
    (hx0 : Real.exp (-Real.exp (2 * (k : ℝ) * Real.pi)) ≤ x.ofLp 0 ∧
      x.ofLp 0 ≤ 2 * Real.exp (-Real.exp (2 * (k : ℝ) * Real.pi)))
    (hxj : ∀ j : Fin 4, j ≠ 0 →
      0 ≤ x.ofLp j ∧ x.ofLp j ≤ Real.exp (-Real.exp (2 * (k : ℝ) * Real.pi)) / 10) :
    let a := Real.exp (-Real.exp (2 * (k : ℝ) * Real.pi))
    ‖x‖ < r1 ∧ x ≠ 0 ∧
      eps / (16 * a * Real.exp (2 * (k : ℝ) * Real.pi)) ≤ -A0_d1 0 0 x := by
  set E := Real.exp (2 * (k : ℝ) * Real.pi)
  set a := Real.exp (-E)
  have hapos : 0 < a := Real.exp_pos _
  have hE_ge : 50 ≤ E := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2pi : (6 : ℝ) ≤ 2 * (k : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have h64 : (64 : ℝ) < Real.exp 6 := by
      have : (2 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
    linarith [Real.exp_le_exp.mpr h2pi]
  have hnorm_lo : a ≤ ‖x‖ := hx0.1.trans ((le_abs_self _).trans (PiLp.norm_apply_le x 0))
  have hnorm_sq : ‖x‖ ^ 2 ≤ (403 / 100) * a ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [Fin.sum_univ_four]
    have h0 : ‖x.ofLp 0‖ ^ 2 ≤ 4 * a ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hapos hx0.1)]; nlinarith [hx0.2]
    have hj : ∀ j : Fin 4, j ≠ 0 → ‖x.ofLp j‖ ^ 2 ≤ (1 / 100) * a ^ 2 := fun j hne => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hxj j hne).1]
      have := pow_le_pow_left₀ (hxj j hne).1 (hxj j hne).2 2; linarith
    linarith [hj 1 (by simp), hj 2 (by simp), hj 3 (by simp)]
  have hnorm_hi : ‖x‖ ≤ 3 * a := by
    nlinarith [sq_nonneg ‖x‖, hnorm_lo, hapos, hnorm_sq]
  have hne : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm_lo; linarith
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le hapos hnorm_lo
  have hlt_r1 : ‖x‖ < r1 := by
    calc ‖x‖ ≤ 3 * a := hnorm_hi
      _ < Real.exp 2 * Real.exp (-E) := mul_lt_mul_of_pos_right (by
          have he1 : (2 : ℝ) < Real.exp 1 := by
            linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
          have : (4 : ℝ) < Real.exp 2 := by
            have := pow_lt_pow_left₀ he1 (by norm_num) (show 2 ≠ 0 by norm_num)
            rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
          linarith) hapos
      _ = Real.exp (2 - E) := (Real.exp_add 2 (-E)).symm
      _ < r1 := by unfold r1; exact Real.exp_lt_exp.mpr (by linarith)
  set L := -Real.log ‖x‖
  have hL_hi : L ≤ E := by
    have := Real.log_le_log hapos hnorm_lo
    rw [Real.log_exp] at this; linarith
  have hL_lo : E - 2 ≤ L := by
    have h3 : Real.log 3 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      have : (4 : ℝ) < Real.exp 2 := by
        have := pow_lt_pow_left₀ he1 (by norm_num) (show 2 ≠ 0 by norm_num)
        rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
      linarith
    have := Real.log_le_log hxp hnorm_hi
    rw [Real.log_mul (by norm_num) hapos.ne', Real.log_exp] at this
    linarith
  have hL_ge : 48 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  -- Angle bound: `|log L - 2kπ| ≤ π / 3`, hence `cos(log L) ≥ 1 / 2`!
  have hcos : 1 / 2 ≤ Real.cos (Real.log L) := by
    have hhi : Real.log L ≤ 2 * (k : ℝ) * Real.pi := by
      calc Real.log L ≤ Real.log E := Real.log_le_log hLp hL_hi
        _ = 2 * (k : ℝ) * Real.pi := Real.log_exp _
    have hlo : 2 * (k : ℝ) * Real.pi - Real.pi / 3 ≤ Real.log L := by
      have h1 : E * Real.exp (-Real.pi / 3) ≤ L := by
        have hexp : Real.exp (-Real.pi / 3) ≤ 1 - 1 / 2 := by
          have : -Real.pi / 3 ≤ -1 := by linarith [Real.pi_gt_three]
          calc Real.exp (-Real.pi / 3) ≤ Real.exp (-1) := Real.exp_le_exp.mpr this
            _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
            _ ≤ 2⁻¹ := inv_anti₀ (by norm_num)
                (by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)])
            _ = 1 - 1 / 2 := by norm_num
        nlinarith
      calc 2 * (k : ℝ) * Real.pi - Real.pi / 3
          = Real.log (E * Real.exp (-Real.pi / 3)) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp]; ring
        _ ≤ Real.log L := Real.log_le_log (by positivity) h1
    let θ : ℝ := Real.log L - 2 * (k : ℝ) * Real.pi
    have hcos_eq : Real.cos (Real.log L) = Real.cos θ := by
      have : Real.log L = θ + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ]; ring
      rw [this, Real.cos_add_nat_mul_two_pi _ k]
    rw [hcos_eq, ← Real.cos_neg, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp only [θ]; linarith)
      (by linarith [Real.pi_pos]) (by dsimp only [θ]; linarith)
  -- Ratio bound: `(9 / 10) * ‖x‖ ≤ x_0 ≤ ‖x‖`!
  have hu_hi : x.ofLp 0 / ‖x‖ ≤ 1 :=
    (div_le_one hxp).mpr ((le_abs_self _).trans (PiLp.norm_apply_le x 0))
  have hu_lo : 9 / 10 ≤ x.ofLp 0 / ‖x‖ := by
    rw [le_div_iff₀ hxp]
    have hsq : (81 / 100) * ‖x‖ ^ 2 ≤ x.ofLp 0 ^ 2 := by
      have hs : ‖x‖ ^ 2 ≤ x.ofLp 0 ^ 2 + (3 / 100) * a ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Fin.sum_univ_four]
        have h0 : ‖x.ofLp 0‖ ^ 2 = x.ofLp 0 ^ 2 := sq_abs _
        have hj : ∀ j : Fin 4, j ≠ 0 → ‖x.ofLp j‖ ^ 2 ≤ (1 / 100) * a ^ 2 := fun j hne' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hxj j hne').1]
          have := pow_le_pow_left₀ (hxj j hne').1 (hxj j hne').2 2; linarith
        linarith [hj 1 (by simp), hj 2 (by simp), hj 3 (by simp)]
      have ha2 : a ^ 2 ≤ x.ofLp 0 ^ 2 := by nlinarith [hx0.1, hapos]
      nlinarith
    have h0p : 0 < x.ofLp 0 := lt_of_lt_of_le hapos hx0.1
    nlinarith [sq_nonneg (x.ofLp 0 - 9 / 10 * ‖x‖)]
  -- Exact algebraic expansion of `-A0_d1 0 0 x` on `0 < ‖x‖ ≤ r1`!
  set u := x.ofLp 0 / ‖x‖
  have hformula : -A0_d1 0 0 x =
      eps / (‖x‖ * L) * (u * ((3 - 2 * u ^ 2) * Real.cos (Real.log L) +
        u ^ 2 * (Real.sin (Real.log L) + Real.cos (Real.log L)) / L)) := by
    simp only [A0_d1, if_neg hne, ↓reduceIte, deriv_rho_eq hxp, deriv2_rho_eq hxp,
      deriv_sig_on_le_r1 hxp hlt_r1.le, deriv2_sig_on_le_r1 hxp hlt_r1.le]
    unfold oscD1 oscD2
    have hlogx : Real.log ‖x‖ ≠ 0 := by linarith
    have hxne : ‖x‖ ≠ 0 := hxp.ne'
    dsimp only [u, L]
    field_simp; ring
  have hbracket : 1 / 3 ≤ u * ((3 - 2 * u ^ 2) * Real.cos (Real.log L) +
      u ^ 2 * (Real.sin (Real.log L) + Real.cos (Real.log L)) / L) := by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have h32 : 1 ≤ 3 - 2 * u ^ 2 := by nlinarith
    have hmain : 1 / 2 ≤ (3 - 2 * u ^ 2) * Real.cos (Real.log L) := by nlinarith
    have herr : |u ^ 2 * (Real.sin (Real.log L) + Real.cos (Real.log L)) / L| ≤ 1 / 10 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos hLp]
      have hsc : |Real.sin (Real.log L) + Real.cos (Real.log L)| ≤ 2 :=
        by linarith [abs_add_le (Real.sin (Real.log L)) (Real.cos (Real.log L)), Real.abs_sin_le_one (Real.log L), Real.abs_cos_le_one (Real.log L)]
      rw [div_le_iff₀ hLp]
      nlinarith [abs_nonneg (Real.sin (Real.log L) + Real.cos (Real.log L))]
    nlinarith [(abs_le.mp herr).1]
  refine ⟨hlt_r1, hne, ?_⟩
  rw [hformula]
  calc eps / (16 * a * E)
      ≤ eps / (3 * a * E) * (1 / 3) := by
          have : eps / (3 * a * E) * (1 / 3) = eps / (9 * a * E) := by ring
          rw [this]
          exact div_le_div_of_nonneg_left eps_pos.le (by positivity) (by nlinarith [mul_pos hapos (show 0 < E by linarith)])
    _ ≤ eps / (‖x‖ * L) * (1 / 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          exact div_le_div_of_nonneg_left eps_pos.le (by positivity)
            (mul_le_mul hnorm_hi hL_hi hLp.le (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left hbracket (div_nonneg eps_pos.le (mul_nonneg hxp.le hLp.le))

/-- Auxiliary non-negative 1D `C^∞` bump supported in `[a, b]` with positive integral. -/
lemma exists_pos_smooth_bump_1d (a b : ℝ) (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 ≤ ψ t) ∧ (∀ t, ψ t ≤ 1) ∧
      tsupport ψ ⊆ Ioo a b ∧ 0 < ∫ t : ℝ, ψ t := by
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let B : ContDiffBump c := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hcd : ContDiff ℝ ∞ (B : ℝ → ℝ) := B.contDiff (n := (⊤ : ℕ∞))
  have hsub : tsupport (B : ℝ → ℝ) ⊆ Ioo a b := by
    rw [B.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    have h1 := (abs_le.mp ht).1
    have h2 := (abs_le.mp ht).2
    have hc_def : c = (a + b) / 2 := rfl
    have hδ_def : δ = (b - a) / 4 := rfl
    exact ⟨by linarith, by linarith⟩
  have hint : Integrable (B : ℝ → ℝ) volume :=
    hcd.continuous.integrable_of_hasCompactSupport B.hasCompactSupport
  have hpos : 0 < ∫ t : ℝ, (B : ℝ → ℝ) t := by
    have h1 : ∫ t in Icc (c - δ / 2) (c + δ / 2), (1 : ℝ) ≤
        ∫ t in Icc (c - δ / 2) (c + δ / 2), (B : ℝ → ℝ) t :=
      setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc
        fun t ht => (B.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          have ht1 : c - δ / 2 ≤ t := ht.1
          have ht2 : t ≤ c + δ / 2 := ht.2
          have hrIn : B.rIn = δ / 2 := rfl
          rw [hrIn]
          exact ⟨by linarith, by linarith⟩)).ge
    have h2 : ∫ t in Icc (c - δ / 2) (c + δ / 2), (B : ℝ → ℝ) t ≤ ∫ t : ℝ, (B : ℝ → ℝ) t :=
      setIntegral_le_integral hint (Eventually.of_forall fun _ => B.nonneg)
    have h3 : (0 : ℝ) < ∫ t in Icc (c - δ / 2) (c + δ / 2), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ c + δ / 2 - (c - δ / 2))]
      linarith
    linarith
  exact ⟨B, hcd, fun _ => B.nonneg, fun _ => B.le_one, hsub, hpos⟩

/-- `counterForm` does NOT belong to `W^{1, 5}(Tor4.{u}, Ω^1)`! -/
theorem not_inFormSobolev_W1_five :
    ¬ InFormSobolev 4 1 1 5 (counterForm : DiffForm 4 Tor4.{u} 1) := by
  intro hsob
  let e0 : OpenPartialHomeomorph Tor4.{u} Euc4 := torChart.{u} 0
  have he0 : e0 ∈ atlas Euc4 Tor4.{u} := ⟨0, rfl⟩
  let I0 : Fin 1 → Fin 4 := fun _ => 0
  obtain ⟨w, ⟨_, hw_loc, hibp⟩, hw_lp⟩ := hsob e0 he0 I0 [0] (by simp)
  let V : Set Euc4 := Metric.ball (0 : Euc4) 1
  have hVsub : closure V ⊆ openCube 0 := by
    rw [closure_ball (0 : Euc4) one_ne_zero]
    intro x hx i
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simp only [PiLp.zero_apply, sub_zero]
    exact lt_of_le_of_lt ((PiLp.norm_apply_le x i).trans hx) (by linarith [Real.pi_gt_three])
  have hVcl : closure V = Metric.closedBall (0 : Euc4) 1 := closure_ball 0 one_ne_zero
  have hwV : MemLp w (ENNReal.ofReal 5) (volume.restrict V) :=
    hw_lp V Metric.isOpen_ball (hVcl.symm ▸ isCompact_closedBall (0 : Euc4) 1) hVsub
  obtain ⟨ψ0, hψ0_cd, hψ0_nn, hψ0_le, hψ0_sub, hψ0_pos⟩ :=
    exists_pos_smooth_bump_1d 1 2 (by norm_num)
  obtain ⟨η0, hη0_cd, hη0_nn, hη0_le, hη0_sub, hη0_pos⟩ :=
    exists_pos_smooth_bump_1d 0 (1 / 10) (by norm_num)
  let I_prod : ℝ := (∫ t, ψ0 t) * (∫ t, η0 t) ^ 3
  have hI_pos : 0 < I_prod := mul_pos hψ0_pos (pow_pos hη0_pos 3)
  let C_norm : ℝ := (eLpNorm w (ENNReal.ofReal 5) (volume.restrict V)).toReal
  have hC_nn : 0 ≤ C_norm := ENNReal.toReal_nonneg
  -- Test against scaled bumps `φ_k(x) = ψ0(x_0 / a_k) * ∏_{j ≠ 0} η0(x_j / a_k)` as `k → ∞`!
  have hbound_k : ∀ k : ℕ, 1 ≤ k →
      eps * I_prod / 16 ≤
        C_norm * Real.exp (2 * (k : ℝ) * Real.pi) *
          Real.exp (-(1 / 5) * Real.exp (2 * (k : ℝ) * Real.pi)) := by
    intro k hk
    set E := Real.exp (2 * (k : ℝ) * Real.pi)
    set a := Real.exp (-E)
    have hapos : 0 < a := Real.exp_pos _
    let φ : Euc4 → ℝ := fun x =>
      ψ0 (x.ofLp 0 / a) * η0 (x.ofLp 1 / a) * η0 (x.ofLp 2 / a) * η0 (x.ofLp 3 / a)
    have hcoord : ∀ m : Fin 4, ContDiff ℝ ∞ (fun x : Euc4 => x.ofLp m / a) := fun m =>
      (((EuclideanSpace.proj m : Euc4 →L[ℝ] ℝ).contDiff).div_const a)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      (((hψ0_cd.comp (hcoord 0)).mul (hη0_cd.comp (hcoord 1))).mul
        (hη0_cd.comp (hcoord 2))).mul (hη0_cd.comp (hcoord 3))
    let box : Set Euc4 :=
      {x | a ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 2 * a ∧
        ∀ j : Fin 4, j ≠ 0 → 0 ≤ x.ofLp j ∧ x.ofLp j ≤ a / 10}
    have hbox_closed : IsClosed box := by
      have hcc : ∀ m : Fin 4, Continuous (fun x : Euc4 => x.ofLp m) := fun m =>
        (continuous_apply m).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous
      have hbeq : box = {x | a ≤ x.ofLp 0} ∩ ({x | x.ofLp 0 ≤ 2 * a} ∩
          ⋂ j : Fin 4, ⋂ (_ : j ≠ 0), {x | 0 ≤ x.ofLp j} ∩ {x | x.ofLp j ≤ a / 10}) := by
        ext x; simp [box]
      rw [hbeq]
      exact (isClosed_le continuous_const (hcc 0)).inter
        ((isClosed_le (hcc 0) continuous_const).inter
          (isClosed_iInter fun j => isClosed_iInter fun _ =>
            (isClosed_le continuous_const (hcc j)).inter (isClosed_le (hcc j) continuous_const)))
    have hbox_sub_r1 : box ⊆ Metric.ball (0 : Euc4) r1 := fun x hx => by
      have := (neg_A0_d1_lower_on_scaled_box hk ⟨hx.1, hx.2.1⟩ hx.2.2).1
      rwa [Metric.mem_ball, dist_zero_right]
    have hbox_compact : IsCompact box :=
      IsCompact.of_isClosed_subset (isCompact_closedBall 0 r1) hbox_closed
        (hbox_sub_r1.trans Metric.ball_subset_closedBall)
    have htsupp_box : tsupport φ ⊆ box := by
      refine closure_minimal (fun x hx => ?_) hbox_closed
      rw [Function.mem_support] at hx
      have h0 : x.ofLp 0 / a ∈ Ioo 1 2 :=
        hψ0_sub (subset_tsupport _ fun h => hx (by dsimp only [φ]; rw [h]; ring))
      have hj : ∀ j : Fin 4, j ≠ 0 → x.ofLp j / a ∈ Ioo 0 (1 / 10) := fun j hne => by
        fin_cases j
        · exact absurd rfl hne
        · exact hη0_sub (subset_tsupport _ fun h => hx (by
            change η0 (x.ofLp 1 / a) = 0 at h; dsimp only [φ]; rw [h]; ring))
        · exact hη0_sub (subset_tsupport _ fun h => hx (by
            change η0 (x.ofLp 2 / a) = 0 at h; dsimp only [φ]; rw [h]; ring))
        · exact hη0_sub (subset_tsupport _ fun h => hx (by
            change η0 (x.ofLp 3 / a) = 0 at h; dsimp only [φ]; rw [h]; ring))
      refine ⟨?_, ?_, fun j hne => ⟨?_, ?_⟩⟩
      · have := (lt_div_iff₀ hapos).mp h0.1; linarith
      · have := (div_lt_iff₀ hapos).mp h0.2; linarith
      · have := (lt_div_iff₀ hapos).mp (hj j hne).1; linarith
      · have := (div_lt_iff₀ hapos).mp (hj j hne).2; linarith
    have hφ_supp : HasCompactSupport φ :=
      IsCompact.of_isClosed_subset hbox_compact (isClosed_tsupport φ) htsupp_box
    have hbox_V : box ⊆ V :=
      hbox_sub_r1.trans (Metric.ball_subset_ball (lt_trans r1_lt_r0 r0_lt_one).le)
    have htsupp_U : tsupport φ ⊆ openCube 0 :=
      (htsupp_box.trans hbox_V).trans (subset_closure.trans hVsub)
    -- Step A: relate `∫ w * φ` to `∫ (-Aper_d1 0 0) * φ` via `hibp` and `ibp_across_lattice`!
    have hwk := hibp φ hφ_cd hφ_supp htsupp_U
    simp only [iterPartial, List.length_singleton, pow_one, neg_one_mul] at hwk
    have hcls : ∫ x in openCube 0, Aper 0 x * partialDeriv 4 φ 0 x =
        -∫ x in openCube 0, Aper_d1 0 0 x * φ x :=
      ibp_across_lattice (isOpen_openCube 0) 0
        ((locallyIntegrable_Aper 0).locallyIntegrableOn _)
        ((Aper_d1_loc 0 0).locallyIntegrableOn _)
        ((periodic_lift_smooth_transfer (fun _ hz => A0_of_ge_r0 0 hz)
          (continuousOn_A0 0)).mono fun _ hx => hx.2)
        ((periodic_lift_smooth_transfer (fun _ hz => A0_d1_of_ge_r0 0 0 hz)
          (continuousOn_A0_d1 0 0)).mono fun _ hx => hx.2)
        (fun x hx => periodic_lift_hasDerivAt 0 (fun _ hz => A0_of_ge_r0 0 hz)
          (fun _ hz => A0_d1_of_ge_r0 0 0 hz) (fun _ hz => hasDerivAt_A0 hz 0 0) hx.2)
        hφ_cd hφ_supp htsupp_U
    have hlhs_eq : ∫ x in openCube 0, formCoord 4 1 counterForm e0 I0 x * partialDeriv 4 φ 0 x =
        ∫ x in openCube 0, Aper 0 x * partialDeriv 4 φ 0 x :=
      setIntegral_congr_fun (isOpen_openCube 0).measurableSet fun x hx => by
        unfold counterForm; rw [formCoord_periodicOneForm isPeriodic_Aper he0 hx I0]
    have hw_eq : ∫ x in V, (-w x) * φ x = ∫ x in box, (-A0_d1 0 0 x) * φ x := by
      have h1 : ∫ x in openCube 0, w x * φ x = ∫ x in openCube 0, Aper_d1 0 0 x * φ x := by
        have hwk' : ∫ x in openCube 0, formCoord 4 1 counterForm e0 I0 x * partialDeriv 4 φ 0 x =
            -(∫ x in openCube 0, w x * φ x) := hwk
        linarith [hwk', hcls, hlhs_eq]
      have hV_eq : ∫ x in openCube 0, w x * φ x = ∫ x in V, w x * φ x :=
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (isOpen_openCube 0).nullMeasurableSet
          (subset_closure.trans hVsub) (Eventually.of_forall fun x ⟨_, hnotV⟩ => by
            rw [image_eq_zero_of_notMem_tsupport (fun hm => hnotV (hbox_V (htsupp_box hm))),
                mul_zero])
      have hB_eq : ∫ x in openCube 0, Aper_d1 0 0 x * φ x = ∫ x in box, Aper_d1 0 0 x * φ x :=
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (isOpen_openCube 0).nullMeasurableSet
          (hbox_V.trans (subset_closure.trans hVsub))
          (Eventually.of_forall fun x ⟨_, hnotB⟩ => by
            rw [image_eq_zero_of_notMem_tsupport (fun hm => hnotB (htsupp_box hm)), mul_zero])
      have hneg1 : ∫ x in V, (-w x) * φ x = -∫ x in V, w x * φ x := by
        simp_rw [neg_mul]; exact integral_neg _
      have hneg2 : ∫ x in box, (-A0_d1 0 0 x) * φ x = -∫ x in box, Aper_d1 0 0 x * φ x := by
        simp_rw [neg_mul]; rw [integral_neg]; congr 1
        refine setIntegral_congr_fun hbox_closed.measurableSet fun x hx => ?_
        unfold Aper_d1
        have hball : x ∈ Metric.ball (latPt 0) Real.pi := by
          rw [show latPt 0 = 0 by ext m; simp [latPt]]
          exact Metric.ball_subset_ball (by linarith [r1_lt_r0, r0_lt_half_pi, Real.pi_pos])
            (hbox_sub_r1 hx)
        rw [fold0_eq_sub_latPt hball, show latPt 0 = 0 by ext m; simp [latPt], sub_zero]
      rw [hneg1, hneg2, ← hV_eq, h1, hB_eq]
    -- Step B: compute `∫ x : Euc4, φ x = a^4 * I_prod` and lower-bound `∫_box (-A0_d1 0 0) * φ`!
    have hφ_nn : ∀ x, 0 ≤ φ x := fun x =>
      mul_nonneg (mul_nonneg (mul_nonneg (hψ0_nn _) (hη0_nn _)) (hη0_nn _)) (hη0_nn _)
    have hφ_le1 : ∀ x, φ x ≤ 1 := fun x =>
      mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hψ0_le _) (hη0_nn _) (hη0_le _))
        (hη0_nn _) (hη0_le _)) (hη0_nn _) (hη0_le _)
    have hint_φ : Integrable φ volume := hφ_cd.continuous.integrable_of_hasCompactSupport hφ_supp
    have hint_φ_val : ∫ x : Euc4, φ x = a ^ 4 * I_prod := by
      let em : Euc4 ≃ᵐ (Fin 4 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm
      have hmp : MeasurePreserving em volume volume := PiLp.volume_preserving_ofLp (Fin 4)
      have hpi : ∫ x : Euc4, φ x =
          ∫ y : Fin 4 → ℝ, ψ0 (y 0 / a) * η0 (y 1 / a) * η0 (y 2 / a) * η0 (y 3 / a) := by
        rw [← hmp.integral_comp em.measurableEmbedding]; rfl
      have h1d : ∀ f : ℝ → ℝ, ∫ t : ℝ, f (t / a) = a * ∫ s : ℝ, f s := fun f => by
        rw [Measure.integral_comp_div f a]
        simp [abs_of_pos hapos]
      have hprod_fin : ∀ (m : ℕ) (g : Fin m → ℝ → ℝ),
          ∫ y : Fin m → ℝ, ∏ j : Fin m, g j (y j) = ∏ j : Fin m, ∫ t : ℝ, g j t := by
        intro m; induction m with
        | zero => intro _; simp [Measure.real, volume_pi]
        | succ m ih =>
          intro g
          let se := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
          have hse : MeasurePreserving se (volume.prod volume) volume :=
            (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
          rw [← hse.integral_comp se.measurableEmbedding]
          have hfn : (fun p : ℝ × (Fin m → ℝ) => ∏ j : Fin (m + 1), g j (se p j)) =
              fun p => g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
            ext ⟨t, z⟩; rw [Fin.prod_univ_succ]; simp [se]
          rw [hfn, integral_prod_mul (g 0) (fun z : Fin m → ℝ => ∏ j : Fin m, g j.succ (z j)),
            ih, Fin.prod_univ_succ]
      have hprod_fintype : ∀ g : Fin 4 → ℝ → ℝ,
          ∫ y : Fin 4 → ℝ, ∏ m : Fin 4, g m (y m) = ∏ m : Fin 4, ∫ t : ℝ, g m t :=
        hprod_fin 4
      let g : Fin 4 → ℝ → ℝ :=
        ![fun t => ψ0 (t / a), fun t => η0 (t / a), fun t => η0 (t / a), fun t => η0 (t / a)]
      have heq_g : ∀ y : Fin 4 → ℝ,
          ψ0 (y 0 / a) * η0 (y 1 / a) * η0 (y 2 / a) * η0 (y 3 / a) =
            ∏ m : Fin 4, g m (y m) := fun y => by
        rw [Fin.prod_univ_four]; simp [g, mul_assoc]
      simp_rw [hpi, heq_g, hprod_fintype g, Fin.prod_univ_four]
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1d]
      dsimp only [I_prod]; ring
    have hlo_int : eps * I_prod / 16 * (a ^ 3 / E) ≤ ∫ x in box, (-A0_d1 0 0 x) * φ x := by
      have hint_rhs : IntegrableOn (fun x => (-A0_d1 0 0 x) * φ x) box volume := by
        have hGi := (Aper_d1_loc 0 0).integrableOn_isCompact hbox_compact
        have h1 : IntegrableOn (fun x => (-Aper_d1 0 0 x) * φ x) box volume := by
          refine (hGi.norm.const_mul 1).mono'
            (hGi.neg.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable.restrict) ?_
          rw [ae_restrict_iff' hbox_closed.measurableSet]
          exact Eventually.of_forall fun x _ => by
            rw [norm_mul, norm_neg, Real.norm_eq_abs (φ x), abs_of_nonneg (hφ_nn x), one_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (hφ_le1 x)
        refine h1.congr_fun (fun x hx => ?_) hbox_closed.measurableSet
        have hball : x ∈ Metric.ball (latPt 0) Real.pi := by
          rw [show latPt 0 = 0 by ext m; simp [latPt]]
          exact Metric.ball_subset_ball (by linarith [r1_lt_r0, r0_lt_half_pi, Real.pi_pos])
            (hbox_sub_r1 hx)
        simp only [Aper_d1, fold0_eq_sub_latPt hball,
          show latPt 0 = 0 by ext m; simp [latPt], sub_zero]
      have hmono : ∫ x in box, (eps / (16 * a * E)) * φ x ≤
          ∫ x in box, (-A0_d1 0 0 x) * φ x :=
        setIntegral_mono_on (hint_φ.integrableOn.const_mul _) hint_rhs hbox_closed.measurableSet
          fun x hx => mul_le_mul_of_nonneg_right
            (neg_A0_d1_lower_on_scaled_box hk ⟨hx.1, hx.2.1⟩ hx.2.2).2.2 (hφ_nn x)
      have hbox_φ : ∫ x in box, φ x = ∫ x : Euc4, φ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          image_eq_zero_of_notMem_tsupport fun hm => hx (htsupp_box hm)
      rw [integral_const_mul, hbox_φ, hint_φ_val] at hmono
      refine le_trans (le_of_eq ?_) hmono
      field_simp
    -- Step C: Hölder upper bound `∫_V ‖w‖ * ‖φ‖ ≤ ‖w‖_{L^5(V)} * ‖φ‖_{L^{5/4}(V)} ≤ C_norm * a^{16/5}`!
    have hvol_box : volume box ≤ ENNReal.ofReal (a ^ 4) := by
      let em : Euc4 ≃ᵐ (Fin 4 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm
      have hmp : MeasurePreserving em volume volume := PiLp.volume_preserving_ofLp (Fin 4)
      let pbox : Set (Fin 4 → ℝ) := Set.pi Set.univ
        ![Icc a (2 * a), Icc 0 (a / 10), Icc 0 (a / 10), Icc 0 (a / 10)]
      have hsub : box ⊆ em ⁻¹' pbox := fun x hx m _ => by
        fin_cases m
        · exact ⟨hx.1, hx.2.1⟩
        · exact hx.2.2 1 (by simp)
        · exact hx.2.2 2 (by simp)
        · exact hx.2.2 3 (by simp)
      have hpm : MeasurableSet pbox := MeasurableSet.univ_pi fun m => by
        fin_cases m <;> exact measurableSet_Icc
      calc volume box ≤ volume (em ⁻¹' pbox) := measure_mono hsub
        _ = volume pbox := hmp.measure_preimage hpm.nullMeasurableSet
        _ = ∏ m : Fin 4, volume (![Icc a (2 * a), Icc 0 (a / 10),
              Icc 0 (a / 10), Icc 0 (a / 10)] m) := Measure.pi_pi _ _
        _ = ENNReal.ofReal (a ^ 4 / 1000) := by
            rw [Fin.prod_univ_four]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Real.volume_Icc, show 2 * a - a = a by ring, sub_zero]
            rw [← ENNReal.ofReal_mul hapos.le,
                ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (a ^ 4) := ENNReal.ofReal_le_ofReal (by nlinarith [pow_pos hapos 4])
    have hφ_lp : MemLp φ (ENNReal.ofReal (5 / 4)) (volume.restrict V) := by
      have hfin : IsFiniteMeasure (volume.restrict V) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono (subset_closure.trans hVcl.subset))
            (isCompact_closedBall (0 : Euc4) 1).measure_lt_top⟩
      exact MemLp.of_bound hφ_cd.continuous.aestronglyMeasurable.restrict 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn x)]; exact hφ_le1 x)
    have hφ_norm : (eLpNorm φ (ENNReal.ofReal (5 / 4)) (volume.restrict V)).toReal ≤
        a ^ ((16 : ℝ) / 5) := by
      have hp0 : ENNReal.ofReal (5 / 4) ≠ 0 := by norm_num
      have hpt : ENNReal.ofReal (5 / 4) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
      simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 / 4), one_div]
      have hle_lint : ∫⁻ x in V, ‖φ x‖ₑ ^ ((5 : ℝ) / 4) ∂volume ≤ ENNReal.ofReal (a ^ 4) := by
        have hrest : ∫⁻ x in V, ‖φ x‖ₑ ^ ((5 : ℝ) / 4) ∂volume =
            ∫⁻ x in box, ‖φ x‖ₑ ^ ((5 : ℝ) / 4) ∂volume := by
          have hunion : V = box ∪ (V \ box) := (Set.union_sdiff_cancel hbox_V).symm
          have hdisj : Disjoint box (V \ box) := disjoint_sdiff_self_right
          have hm_diff : MeasurableSet (V \ box) :=
            Metric.isOpen_ball.measurableSet.diff hbox_closed.measurableSet
          conv_lhs => rw [hunion]
          rw [lintegral_union hm_diff hdisj]
          have hz : ∫⁻ x in V \ box, ‖φ x‖ₑ ^ ((5 : ℝ) / 4) ∂volume = 0 := by
            have : ∫⁻ x in V \ box, ‖φ x‖ₑ ^ ((5 : ℝ) / 4) ∂volume =
                ∫⁻ _x in V \ box, (0 : ENNReal) ∂volume :=
              setLIntegral_congr_fun hm_diff fun x ⟨_, hnotB⟩ => by
                rw [image_eq_zero_of_notMem_tsupport (fun hm => hnotB (htsupp_box hm))]
                simp
            simpa using this
          rw [hz, add_zero]
        calc ∫⁻ x in V, ‖φ x‖ₑ ^ ((5 : ℝ) / 4) ∂volume
            = ∫⁻ x in box, ‖φ x‖ₑ ^ ((5 : ℝ) / 4) ∂volume := hrest
          _ ≤ ∫⁻ _x in box, (1 : ENNReal) ∂volume :=
              setLIntegral_mono' hbox_closed.measurableSet fun x _ => by
                have h1 : ‖φ x‖ₑ ≤ 1 := by
                  rw [Real.enorm_eq_ofReal (hφ_nn x)]
                  simpa using ENNReal.ofReal_le_ofReal (hφ_le1 x)
                exact (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (by simp)
          _ = volume box := by simp
          _ ≤ ENNReal.ofReal (a ^ 4) := hvol_box
      have hrpow : (∫⁻ x in V, ‖φ x‖ₑ ^ ((5 : ℝ) / 4) ∂volume) ^ ((4 : ℝ) / 5) ≤
          ENNReal.ofReal ((a ^ 4) ^ ((4 : ℝ) / 5)) := by
        have hrr := ENNReal.ofReal_rpow_of_nonneg (x := a ^ 4) (p := (4 : ℝ) / 5)
          (pow_nonneg hapos.le 4) (by norm_num)
        rw [← hrr]
        exact ENNReal.rpow_le_rpow hle_lint (by norm_num)
      have hexp45 : ((5 : ℝ) / 4)⁻¹ = (4 : ℝ) / 5 := by norm_num
      rw [hexp45]
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrpow
      rw [ENNReal.toReal_ofReal (by positivity)] at hto
      refine hto.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast a 4, ← Real.rpow_mul hapos.le]
      congr 1; norm_num
    have hholder : ∫ x in V, (-w x) * φ x ≤ C_norm * a ^ ((16 : ℝ) / 5) := by
      calc ∫ x in V, (-w x) * φ x
          ≤ ‖∫ x in V, (-w x) * φ x‖ := le_abs_self _
        _ ≤ ∫ x in V, ‖(-w x) * φ x‖ := norm_integral_le_integral_norm _
        _ = ∫ x in V, ‖w x‖ * ‖φ x‖ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp only; rw [norm_mul, norm_neg]
        _ ≤ C_norm * (eLpNorm φ (ENNReal.ofReal (5 / 4)) (volume.restrict V)).toReal := by
              have hpq' : Real.HolderConjugate 5 (5 / 4) :=
                Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
              have hle_e := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict V) hpq'
                hwV.aestronglyMeasurable.enorm hφ_lp.aestronglyMeasurable.enorm
              have he1' : (∫⁻ x in V, ‖w x‖ₑ ^ (5 : ℝ) ∂volume) ^ (1 / (5 : ℝ)) =
                  eLpNorm w (ENNReal.ofReal 5) (volume.restrict V) := by
                rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top,
                  ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5)]
              have he2' : (∫⁻ x in V, ‖φ x‖ₑ ^ ((5 : ℝ) / 4) ∂volume) ^ (1 / ((5 : ℝ) / 4)) =
                  eLpNorm φ (ENNReal.ofReal (5 / 4)) (volume.restrict V) := by
                rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top,
                  ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 / 4)]
              rw [he1', he2'] at hle_e
              have hfin_r : eLpNorm w (ENNReal.ofReal 5) (volume.restrict V) *
                  eLpNorm φ (ENNReal.ofReal (5 / 4)) (volume.restrict V) ≠ ⊤ :=
                ENNReal.mul_ne_top hwV.2.ne hφ_lp.2.ne
              rw [integral_eq_lintegral_of_nonneg_ae
                (Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (hwV.aestronglyMeasurable.norm.mul hφ_lp.aestronglyMeasurable.norm)]
              have hconv : ∫⁻ x in V, ENNReal.ofReal (‖w x‖ * ‖φ x‖) ∂volume =
                  ∫⁻ x in V, ‖w x‖ₑ * ‖φ x‖ₑ ∂volume :=
                lintegral_congr fun x => by
                  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
              rw [hconv]
              have hto := ENNReal.toReal_mono hfin_r hle_e
              rw [ENNReal.toReal_mul] at hto
              exact hto
        _ ≤ C_norm * a ^ ((16 : ℝ) / 5) := mul_le_mul_of_nonneg_left hφ_norm hC_nn
    have hcomb : eps * I_prod / 16 * (a ^ 3 / E) ≤ C_norm * a ^ ((16 : ℝ) / 5) := by
      linarith [hlo_int, hw_eq, hholder]
    have hEp : 0 < E := Real.exp_pos _
    have ha_ratio : a ^ ((16 : ℝ) / 5) * (E / a ^ 3) = E * Real.exp (-(1 / 5) * E) := by
      have ha3 : a ^ ((16 : ℝ) / 5) / a ^ 3 = a ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast a 3, ← Real.rpow_sub hapos]; congr 1; norm_num
      have har : a ^ ((1 : ℝ) / 5) = Real.exp (-(1 / 5) * E) := by
        dsimp only [a]; rw [← Real.exp_mul]; congr 1; ring
      calc a ^ ((16 : ℝ) / 5) * (E / a ^ 3)
          = E * (a ^ ((16 : ℝ) / 5) / a ^ 3) := by ring
        _ = E * Real.exp (-(1 / 5) * E) := by rw [ha3, har]
    calc eps * I_prod / 16
        = (eps * I_prod / 16 * (a ^ 3 / E)) * (E / a ^ 3) := by
            field_simp
      _ ≤ (C_norm * a ^ ((16 : ℝ) / 5)) * (E / a ^ 3) :=
            mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = C_norm * E * Real.exp (-(1 / 5) * E) := by
            rw [mul_assoc, ha_ratio]; ring
  -- Take `k` large: `E * exp(-(1/5) * E) ≤ 25 / E → 0` since `(1/5 * E)^2 / 2 ≤ exp(1/5 * E)`!
  have hdecay : ∀ E : ℝ, 0 < E → E * Real.exp (-(1 / 5) * E) ≤ 50 / E := fun E hEp => by
    rw [show -(1 / 5) * E = -(E / 5) by ring, Real.exp_neg]
    have hsq : (E / 5) ^ 2 / 2 ≤ Real.exp (E / 5) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ E / 5) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hEp]
    nlinarith [sq_nonneg E]
  have htend0 : Tendsto (fun k : ℕ =>
      C_norm * (50 / Real.exp (2 * (k : ℝ) * Real.pi))) atTop (𝓝 0) := by
    have hE : Tendsto (fun k : ℕ => Real.exp (2 * (k : ℝ) * Real.pi)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_mul_const Real.pi_pos)
    simpa using ((tendsto_const_nhds (x := (50 : ℝ))).div_atTop hE).const_mul C_norm
  have hle0 : eps * I_prod / 16 ≤ 0 := by
    refine ge_of_tendsto htend0 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    refine (hbound_k k hk).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdecay _ (Real.exp_pos _)) hC_nn
  have hpos_lhs : 0 < eps * I_prod / 16 := div_pos (mul_pos eps_pos hI_pos) (by norm_num)
  linarith

/-- Main universe-polymorphic disproof of `OMA.S_mo_471978.main`. -/
theorem disproof : ¬ (type_of% @OMA.S_mo_471978.main.{u}) := by
  intro hmain
  have hres := hmain 4 (by norm_num) Tor4.{u}
    flatMetric counterMetric ellLambda
    isSmoothRiemannianMetric_flat
    isSymmMetric_counter
    inMetricSobolev_counter
    inMetricLinfty_counter
    isNonContinuousMetric_counter
    one_lt_ellLambda
    isUniformlyEquiv_counter
    1 le_rfl counterForm
    inFormSobolev_L2_counter
    isWeaklyCoclosed_counter
    hasWeaklyCoclosedExtDeriv_counter
  exact not_inFormSobolev_W1_five (hres.1 5 (by norm_num))

end MO471978Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471978.main) := MO471978Proof.disproof
