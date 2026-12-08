import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology BigOperators


namespace YMZeroWitness

private def L1 : ProperLorentz :=
  ⟨1, by
    refine ⟨?_, ?_, ?_⟩
    · change LinearMap.det (LinearMap.id : Spacetime →ₗ[ℝ] Spacetime) = 1
      exact LinearMap.det_id
    · intro x
      rfl
    · intro x
      rfl⟩

private def Lmul (g h : ProperLorentz) : ProperLorentz :=
  ⟨g.1 * h.1, by
    refine ⟨?_, ?_, ?_⟩
    · change LinearMap.det (g.1.val.toLinearMap.comp h.1.val.toLinearMap) = 1
      rw [LinearMap.det_comp, g.2.1, h.2.1, mul_one]
    · intro x
      change minkowskiSquare (g.1.val (h.1.val x)) = _
      rw [g.2.2.1, h.2.2.1]
    · intro x
      change g.1.val (h.1.val x) ∈ forwardCone ↔ x ∈ forwardCone
      exact (g.2.2.2 _).trans (h.2.2.2 _)⟩

private theorem shift_growth (b : Spacetime) :
    (fun x : Spacetime => x - b).HasTemperateGrowth := by
  exact (ContinuousLinearMap.id ℝ Spacetime).hasTemperateGrowth.sub (by fun_prop)

private theorem shift_isometry (b : Spacetime) : Isometry (fun x : Spacetime => x - b) :=
  Isometry.of_dist_eq fun x y => dist_sub_right x y b

private def pullTest (s : PoincareCoordinates) (f : YangMills.TestFunction) :
    YangMills.TestFunction :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (shift_growth s.2) (shift_isometry s.2).antilipschitz
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime s.1.val⁻¹) f)

private def Hzero : HilbertSpace where
  carrier := PUnit
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance

private def Lzero : FieldLabels where
  carrier := PUnit
  addCommGroup := inferInstance
  module := inferInstance

private instance : Subsingleton Hzero.carrier := by
  change Subsingleton PUnit
  infer_instance

private def translationsZero : TranslationAction Hzero where
  operator _ := 0
  identity := Subsingleton.elim _ _
  add _ _ := Subsingleton.elim _ _
  unitary _ x := congrArg norm (Subsingleton.elim _ x)
  stronglyContinuous _ := continuous_const

private def momentumZero : EnergyMomentumMeasure Hzero where
  projection _ := 0
  empty := rfl
  univ := Subsingleton.elim _ _
  intersection _ _ := Subsingleton.elim _ _
  selfAdjoint _ := Subsingleton.elim _ _
  countablyAdditive _ _ _ _ := by
    simp
  diagonal _ := 0
  finite _ := inferInstance
  diagonalIdentity _ _ := by simp

private def actionZero : PoincareAction Hzero Lzero where
  Symmetry := PoincareCoordinates
  one := ⟨(L1, 0)⟩
  mul := ⟨fun g h => (Lmul g.1 h.1, g.1.val.val h.2 + g.2)⟩
  topology := inferInstance
  onStates _ := 0
  onLabels _ := LinearEquiv.refl ℂ _
  onTests := pullTest
  pureTranslation x := (L1, x)
  identity := Subsingleton.elim _ _
  composition _ _ := Subsingleton.elim _ _
  unitary _ x := congrArg norm (Subsingleton.elim _ x)
  stronglyContinuous _ := continuous_const
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates _ _ := ⟨rfl, rfl⟩
  translationCoordinates _ := ⟨rfl, rfl⟩
  pullback _ _ _ := rfl
  translationZero := rfl
  translationAdd x y := by
    change (L1, x + y) = (Lmul L1 L1, L1.val.val y + x)
    have h : L1 = Lmul L1 L1 := Subtype.ext (by simp [L1, Lmul])
    exact Prod.ext h (by change x + y = y + x; exact add_comm _ _)

private def theoryZero : WightmanTheory Hzero Lzero where
  fields := ⟨⊤, 0, 0⟩
  adjointLabel := 0
  translations := translationsZero
  energyMomentum := momentumZero
  poincare := actionZero
  translationCompatibility _ := rfl

private def hierarchyZero {g : GaugeGroup} (C : WilsonFamily g) : Hierarchy C where
  H := Hzero
  labels := Lzero
  theory := theoryZero
  Field _ := ℂ
  fieldAdd _ := inferInstance
  fieldSpace _ := inferInstance
  fieldFinite _ := inferInstance
  toLabel _ := 0
  project _ := ⟨0, 0⟩
  Character := PUnit
  characterMetric := inferInstance
  characterSets := inferInstance
  characterBorel := inferInstance
  characterCompact := inferInstance
  phaseMeasure := 0
  selected := PUnit.unit
  correlation {n} _ _ _ := if n = 0 then 1 else 0
  continuation {_} _ _ _ := 0
  Channel _ := Unit
  finiteChannels _ := inferInstance
  actor _ _ := 0
  coefficient {_} {_} _ _ _ _ _ := 0
  centeredTrace := 0

end YMZeroWitness

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open Matrix
open MeasureTheory Set Filter Metric Bornology
open scoped InnerProductSpace Topology BigOperators Matrix.Norms.L2Operator


namespace YMZeroWitness

/- Ambient compactness argument adapted from @JingyuanZhao's proof of R1.H2.R2.H1. -/
private instance unitaryGroupCompact (n : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := by
  let m := n + 1
  let M : Type := Matrix (Fin m) (Fin m) ℂ
  have hEq : (Matrix.unitaryGroup (Fin m) ℂ : Set M) = {A : M | A * star A = 1} :=
    Set.ext fun A => Matrix.mem_unitaryGroup_iff
  have hClosed : IsClosed {A : M | A * star A = 1} :=
    IsClosed.preimage (Continuous.mul continuous_id continuous_star) isClosed_singleton
  have hBounded : IsBounded {A : M | A * star A = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : M)]
    refine ⟨1, fun A hA => ?_⟩
    have hm : A ∈ Matrix.unitaryGroup (Fin m) ℂ := Matrix.mem_unitaryGroup_iff.mpr hA
    have h1 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hm
    have hnorm : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary ⟨h1, hA⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, hnorm]
  have hCompact : IsCompact {A : M | A * star A = 1} :=
    Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  rw [← hEq] at hCompact
  exact isCompact_iff_compactSpace.mp hCompact

private instance subgroupCompact (g : GaugeGroup) : CompactSpace g.image :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact g.imageClosed)

private instance subgroupSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have hA : Topology.IsEmbedding ((↑) : g.image → UnitaryRepresentation g.n) :=
    Topology.IsEmbedding.subtypeVal
  have hB : Topology.IsEmbedding
      ((↑) : UnitaryRepresentation g.n → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    Topology.IsEmbedding.subtypeVal
  have : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ)
    infer_instance
  exact (hB.comp hA).secondCountableTopology

private theorem plaquette_continuous (g : GaugeGroup) (l : ℕ+) (x : Site l) (i j : Axis) :
    Continuous (fun U : Configuration g l => plaquette U x i j) := by
  unfold plaquette
  fun_prop

private theorem energy_continuous (g : GaugeGroup) (l : ℕ+) :
    Continuous (wilsonEnergy (g := g) (l := l)) := by
  unfold wilsonEnergy
  apply continuous_finsetSum
  intro p _
  refine continuous_const.sub (Continuous.div_const ?_ _)
  apply Complex.continuous_re.comp
  unfold Matrix.trace
  apply continuous_finsetSum
  intro i _
  have hP := plaquette_continuous g l p.1 p.2.val.1 p.2.val.2
  have hval : Continuous (fun u : g.image => (u.1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_apply i).comp (continuous_apply i)).comp (hval.comp hP)

private theorem wilsonLaw_univ (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    wilsonLaw g l β haar univ = 1 := by
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let density := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  have : IsProbabilityMeasure prior := by dsimp [prior]; infer_instance
  have hcont : Continuous density :=
    Real.continuous_exp.comp (continuous_const.mul (energy_continuous g l))
  have hint : Integrable density prior :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < ∫ V, density V ∂prior := integral_exp_pos hint
  change (prior.withDensity fun U => ENNReal.ofReal
    (density U / ∫ V, density V ∂prior)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
    (Eventually.of_forall fun U => div_nonneg (Real.exp_nonneg _) hZ.le)]
  simp only [div_eq_mul_inv, integral_mul_const, mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one]

private instance : Subsingleton (Points 0) := ⟨fun _ _ =>
  PiLp.ext fun i => Fin.elim0 i⟩

private theorem volume_points_zero : (volume : Measure (Points 0)) = Measure.dirac 0 := by
  have : IsEmpty (Fin (Module.finrank ℝ (Points 0))) := by
    rw [Module.finrank_zero_of_subsingleton]
    infer_instance
  let b := stdOrthonormalBasis ℝ (Points 0)
  rw [← b.measurePreserving_repr_symm.map_eq, volume_euclideanSpace_eq_dirac,
    Measure.map_dirac' b.repr.symm.continuous.measurable, map_zero]

private theorem smear_zero_arity {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (v : Fin 0 → C.Token) (t : WilsonFamily.SeparatedTest 0) :
    C.smear N p v t = t 0 := by
  let : IsProbabilityMeasure C.haar := C.probability
  unfold WilsonFamily.smear
  have hmoment (x : Fin 0 → Site (C.period p * C.denominator N)) :
      C.finiteMoment N p v x = 1 := by
    simp [WilsonFamily.finiteMoment, integral_const, measureReal_def, wilsonLaw_univ]
  have hpoint (x : Fin 0 → Site (C.period p * C.denominator N)) :
      (WithLp.toLp 2 fun i => C.place N p (x i)) = (0 : Points 0) :=
    Subsingleton.elim _ _
  simp [hmoment, hpoint]

private theorem suitable_eventually {g : GaugeGroup} (C : WilsonFamily g)
    {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∀ᶠ p : ℕ in atTop, C.suitable p t := by
  have hcompact : IsCompact (tsupport t) := t.hasCompactSupport
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Points n) |>.mp hcompact.isBounded
  obtain ⟨l, hl⟩ := exists_nat_gt (2 * R)
  have hperiod (p : ℕ) : p + 1 ≤ (C.period p).val := by
    induction p with
    | zero => exact (C.period 0).pos
    | succ p ih =>
      have hp : (C.period p).val < (C.period (p + 1)).val := C.periodStrict (Nat.lt_succ_self p)
      omega
  filter_upwards [eventually_ge_atTop l] with p hp
  intro x hx i a
  have hnorm : ‖x‖ ≤ R := by simpa using hR hx
  have hcoord : |x i a| ≤ R := by
    change ‖x i a‖ ≤ R
    exact ((PiLp.norm_apply_le (x i) a).trans (PiLp.norm_apply_le x i)).trans hnorm
  have hlarge : R < ((C.period p).val : ℝ) / 2 := by
    have h : (l : ℝ) ≤ ((C.period p).val : ℝ) := by exact_mod_cast (le_trans hp ((Nat.le_succ p).trans (hperiod p)))
    linarith
  exact abs_lt.mp (hcoord.trans_lt hlarge)

end YMZeroWitness
namespace YMZeroWitness

private def zeroInsertions {g : GaugeGroup} (C : WilsonFamily g) : WilsonFamily g :=
  { C with insertion := fun _ _ _ _ _ => 0 }

private theorem zeroInsertions_regular {g : GaugeGroup} (C : WilsonFamily g)
    (hC : WilsonRegularity C) : WilsonRegularity (zeroInsertions C) := by
  refine ⟨hC.running, ?_, ?_, ?_⟩
  · intro N p v x
    exact continuous_const
  · intro N p v x t U
    rfl
  · intro v
    exact ⟨∅, fun _ _ _ _ _ _ => rfl⟩

private theorem smear_succ_arity {g : GaugeGroup} (C : WilsonFamily g)
    (N p n : ℕ) (v : Fin (n + 1) → (zeroInsertions C).Token)
    (t : WilsonFamily.SeparatedTest (n + 1)) :
    (zeroInsertions C).smear N p v t = 0 := by
  have hmoment (x : Fin (n + 1) → Site ((zeroInsertions C).period p *
      (zeroInsertions C).denominator N)) :
      (zeroInsertions C).finiteMoment N p v x = 0 := by
    simp [WilsonFamily.finiteMoment, zeroInsertions, Finset.prod_const]
    exact MeasureTheory.integral_zero _ _
  simp [WilsonFamily.smear, hmoment]

private theorem zeroWitness_converges {g : GaugeGroup} (C : WilsonFamily g) :
    (zeroInsertions C).Converges id (fun v =>
      (hierarchyZero (zeroInsertions C)).correlation none
        ((hierarchyZero (zeroInsertions C)).project ∘ v)) := by
  intro n v t
  refine ⟨suitable_eventually (zeroInsertions C) t, ?_⟩
  cases n with
  | zero =>
      refine ⟨fun _ => t 0, ?_, ?_⟩
      · intro p _
        simpa only [smear_zero_arity] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => t 0) atTop (𝓝 (t 0)))
      · change Tendsto (fun _ : ℕ => t 0) atTop (𝓝 (∫ x : Points 0, t x * 1))
        rw [volume_points_zero]
        simp
  | succ n =>
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro p _
        simpa only [smear_succ_arity] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
      · change Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (∫ x : Points (n + 1), t x * 0))
        simp

end YMZeroWitness

/-- The registered Wilson-convergence step can be witnessed by zero
insertions. No reconstruction or short-distance axiom is used at this step. -/
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H1 := by
  intro g _ _ h
  obtain ⟨C, hC⟩ := h
  exact ⟨YMZeroWitness.zeroInsertions C, YMZeroWitness.zeroInsertions_regular C hC,
    id, strictMono_id, YMZeroWitness.hierarchyZero _, YMZeroWitness.zeroWitness_converges C⟩
