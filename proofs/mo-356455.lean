import OMAStatements.S_mo_356455
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.MetricSpace.CauSeqFilter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A reversible continuous-time random walk on each copy of the integers has forward
rate `(n + 8)^4` and backward rate `(n + 8)⁻⁴`. The metric gives one pair on
each copy distance `(n + 8)⁻¹`. Laplace integration gives a geometric series for
the forward-only walk. The backward jumps contribute a small error, while the
Poisson variance gives a fixed separation of the pair's time-one expectations.
-/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace OMA.S_mo_356455

noncomputable section

private structure State where
  component : ℕ
  position : ℤ
  deriving DecidableEq

local instance : Countable State :=
  Function.Injective.countable (f := fun x : State => (x.1, x.2)) (by
    intro x y h
    cases x
    cases y
    cases h
    rfl)

local instance : MeasurableSpace State := ⊤
local instance : DiscreteMeasurableSpace State := ⟨fun _ => trivial⟩
private def scale (n : ℕ) : ℕ := n + 8
private def width (n : ℕ) : ℕ := scale n ^ 3
private def rate (n : ℕ) : ℕ := scale n ^ 4
private def left (n : ℕ) : State := ⟨n, -(width n : ℤ)⟩
private def right (n : ℕ) : State := ⟨n, width n⟩
private def gap (n : ℕ) : ℝ := (scale n : ℝ)⁻¹
private def key (x : State) : State := if x = right x.1 then left x.1 else x
private def flag (x : State) : ℝ := if x = right x.1 then gap x.1 else 0
private def clockDist (x y : State) : ℝ :=
  (if key x = key y then 0 else 1) + dist (flag x) (flag y)

private lemma width_pos (n : ℕ) : 0 < width n := by unfold width scale; positivity
private lemma gap_pos (n : ℕ) : 0 < gap n := by unfold gap scale; positivity
private lemma gap_le_one (n : ℕ) : gap n ≤ 1 := by
  unfold gap scale
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n + 8 by omega))

private lemma left_ne_right (n : ℕ) : left n ≠ right n := by
  have h : (0 : ℤ) < width n := by exact_mod_cast width_pos n
  intro e
  have := congrArg State.position e
  change -(width n : ℤ) = width n at this
  omega

private lemma key_fst (x : State) : (key x).1 = x.1 := by
  unfold key
  split <;> rfl

private lemma key_eq (x y : State) (h : key x = key y) :
    x = y ∨ (x = left x.1 ∧ y = right x.1) ∨ (x = right x.1 ∧ y = left x.1) := by
  have hn : x.1 = y.1 := by simpa only [key_fst] using congrArg State.component h
  by_cases hx : x = right x.1 <;> by_cases hy : y = right y.1
  · exact Or.inl (hx.trans (by simpa only [hn] using hy.symm))
  · exact Or.inr (Or.inr ⟨hx, by simpa only [key, if_pos hx, if_neg hy] using h.symm⟩)
  · have he : x = left y.1 := by simpa only [key, if_neg hx, if_pos hy] using h
    exact Or.inr (Or.inl ⟨he.trans (congrArg left hn.symm), hn.symm ▸ hy⟩)
  · exact Or.inl (by simpa only [key, if_neg hx, if_neg hy] using h)

private lemma clockDist_pair (n : ℕ) : clockDist (left n) (right n) = gap n := by
  have hl : left n ≠ right (left n).1 := left_ne_right n
  have hr : right n = right (right n).1 := rfl
  simp only [clockDist, key, flag, if_neg hl, if_pos hr, Real.dist_eq]
  change (if left n = left n then 0 else 1) + |0 - gap n| = gap n
  simp [(gap_pos n).le]

private lemma clockDist_comm (x y : State) : clockDist x y = clockDist y x := by
  simp [clockDist, eq_comm, dist_comm]

private lemma clockDist_triangle (x y z : State) :
    clockDist x z ≤ clockDist x y + clockDist y z := by
  have h : (if key x = key z then (0 : ℝ) else 1) ≤
      (if key x = key y then 0 else 1) + (if key y = key z then 0 else 1) := by
    by_cases hxy : key x = key y <;> by_cases hyz : key y = key z
    · simp [hxy, hyz]
    · simp [hxy, hyz]
    · simp [hyz]
    · split <;> norm_num
  unfold clockDist
  linarith [dist_triangle (flag x) (flag y) (flag z)]

private lemma clockDist_lower (x y : State) (hxy : x ≠ y) :
    gap x.1 ≤ clockDist x y := by
  by_cases hk : key x = key y
  · rcases key_eq x y hk with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (hxy h).elim
    · rw [hy, show clockDist x (right x.1) = _ from congrArg
        (fun z => clockDist z (right x.1)) hx, clockDist_pair]
    · rw [hy, show clockDist x (left x.1) = _ from congrArg
        (fun z => clockDist z (left x.1)) hx, clockDist_comm, clockDist_pair]
  · simp only [clockDist, hk, if_false]
    linarith [gap_le_one x.1, dist_nonneg (x := flag x) (y := flag y)]

local instance clockMetric : MetricSpace State := by
  letI : TopologicalSpace State := ⊥
  letI : DiscreteTopology State := ⟨rfl⟩
  apply MetricSpace.ofDistTopology clockDist
  · intro x
    simp [clockDist]
  · exact clockDist_comm
  · exact clockDist_triangle
  · intro U
    constructor
    · intro _ x hx
      refine ⟨gap x.1, gap_pos _, ?_⟩
      intro y hy
      change clockDist x y < gap x.1 at hy
      by_contra h
      exact (not_lt_of_ge (clockDist_lower x y (by rintro rfl; exact h hx))) hy
    · intro _
      exact isOpen_discrete U
  · intro x y h
    by_contra hxy
    linarith [clockDist_lower x y hxy, gap_pos x.1]

local instance : DiscreteTopology State := ⟨rfl⟩
local instance : BorelSpace State := by
  constructor
  exact borel_eq_top_of_discrete.symm

private def forward (n : ℕ) : ℝ≥0 := rate n
private def backward (n : ℕ) : ℝ≥0 := (forward n)⁻¹

private lemma forward_pos (n : ℕ) : 0 < forward n := by unfold forward rate scale; positivity
private lemma backward_pos (n : ℕ) : 0 < backward n := inv_pos.mpr (forward_pos n)

private def mass (v : ℝ≥0) (k : ℕ) : ℝ :=
  Real.exp (-(v : ℝ)) * (v : ℝ) ^ k / k.factorial

private lemma mass_nonneg (v : ℝ≥0) (k : ℕ) : 0 ≤ mass v k := by
  unfold mass
  positivity

private lemma mass_sum (v : ℝ≥0) : HasSum (mass v) 1 := by
  have hs : HasSum (fun k : ℕ => (v : ℝ) ^ k / k.factorial) (Real.exp v) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr
    have h := (Complex.exp' ((v : ℝ) : ℂ)).tendsto_limit
    rw [← Complex.exp] at h
    have hr := (Complex.continuous_re.tendsto _).comp h
    change Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ((v : ℝ) : ℂ) ^ k /
      (k.factorial : ℂ)).re) atTop (𝓝 (Real.exp v)) at hr
    simpa only [Complex.re_sum, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.ofReal_re] using hr
  have h := hs.mul_left (Real.exp (-(v : ℝ)))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  change HasSum (fun i => Real.exp (-(v : ℝ)) * (v : ℝ) ^ i / i.factorial) 1
  simpa only [mul_div_assoc] using h

private def poissonMeasure (v : ℝ≥0) : Measure ℕ :=
  Measure.sum (fun k => ENNReal.ofReal (mass v k) • Measure.dirac k)

private instance (v : ℝ≥0) : IsProbabilityMeasure (poissonMeasure v) :=
  (mass_sum v).isProbabilityMeasure_sum_dirac (mass_nonneg v)

private lemma poissonMeasure_singleton (v : ℝ≥0) (k : ℕ) :
    poissonMeasure v {k} = ENNReal.ofReal (mass v k) := Measure.sum_smul_dirac_singleton

private lemma poissonMeasure_real_singleton (v : ℝ≥0) (k : ℕ) :
    (poissonMeasure v).real {k} = mass v k := by
  rw [measureReal_def, poissonMeasure_singleton, ENNReal.toReal_ofReal (mass_nonneg _ _)]

private lemma integral_poissonMeasure (v : ℝ≥0) (g : ℕ → ℝ) :
    ∫ k, g k ∂poissonMeasure v = ∑' k, mass v k • g k := by
  rw [poissonMeasure, integral_sum_dirac (by simp)]
  congr with k
  rw [ENNReal.toReal_ofReal (mass_nonneg _ _)]

private lemma integrable_poissonMeasure_iff {v : ℝ≥0} {g : ℕ → ℝ} :
    Integrable g (poissonMeasure v) ↔ Summable (fun k => mass v k * ‖g k‖) := by
  rw [poissonMeasure, integrable_sum_dirac_iff (by simp)]
  simp_rw [ENNReal.toReal_ofReal (mass_nonneg _ _)]

private lemma poissonMeasure_conv_poissonMeasure (v w : ℝ≥0) :
    poissonMeasure v ∗ poissonMeasure w = poissonMeasure (v + w) := by
  apply Measure.ext_of_singleton
  intro k
  rw [← lintegral_indicator_one (measurableSet_singleton k), Measure.lintegral_conv
    (measurable_of_countable _), lintegral_countable', poissonMeasure_singleton]
  have h (i : ℕ) :
      (∫⁻ j, ({k} : Set ℕ).indicator 1 (i + j) ∂poissonMeasure w) =
        if i ≤ k then ENNReal.ofReal (mass w (k - i)) else 0 := by
    by_cases hi : i ≤ k
    · rw [if_pos hi]
      have he : (fun j : ℕ => ({k} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) (i + j)) =
          ({k - i} : Set ℕ).indicator 1 := by
        ext j
        have hj : i + j = k ↔ j = k - i := by omega
        simp [Set.indicator_apply, hj]
      rw [he, lintegral_indicator_one (measurableSet_singleton _), poissonMeasure_singleton]
    · rw [if_neg hi]
      have he (j : ℕ) : i + j ≠ k := by omega
      simp [he]
  simp_rw [h, poissonMeasure_singleton]
  rw [tsum_eq_sum (s := Finset.range (k + 1))]
  · have e : (∑ i ∈ Finset.range (k + 1),
          (if i ≤ k then ENNReal.ofReal (mass w (k - i)) else 0) * ENNReal.ofReal (mass v i)) =
        ∑ i ∈ Finset.range (k + 1), ENNReal.ofReal (mass w (k - i) * mass v i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (by simpa using hi), ENNReal.ofReal_mul (mass_nonneg _ _)]
    rw [e]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))]
    congr 1
    unfold mass
    rw [NNReal.coe_add, add_pow, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hchoose : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by simpa using hi)
    rw [show -((v : ℝ) + w) = -(v : ℝ) + -(w : ℝ) by ring, Real.exp_add]
    field_simp
    rw [← hchoose]
    ring
  · intro i hi
    rw [if_neg (by simpa using hi), zero_mul]

private def signedPoisson (v : ℝ≥0) (sign : ℤ) : Measure ℤ :=
  (poissonMeasure v).map fun k : ℕ => sign * (k : ℤ)

private instance (v : ℝ≥0) (sign : ℤ) : IsProbabilityMeasure (signedPoisson v sign) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

private lemma signedPoisson_add (v w : ℝ≥0) (sign : ℤ) :
    signedPoisson (v + w) sign = signedPoisson v sign ∗ signedPoisson w sign := by
  let g : ℕ →+ ℤ :=
    { toFun := fun k => sign * (k : ℤ)
      map_zero' := by simp
      map_add' := by intro i j; simp [mul_add] }
  change (poissonMeasure (v + w)).map g = (poissonMeasure v).map g ∗ (poissonMeasure w).map g
  rw [← poissonMeasure_conv_poissonMeasure, Measure.map_conv_addMonoidHom]
  exact measurable_of_countable _

private lemma poisson_zero : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro k
  cases k <;> simp [poissonMeasure_singleton, mass, Measure.dirac_apply']

private lemma signedPoisson_zero (sign : ℤ) : signedPoisson 0 sign = Measure.dirac 0 := by
  simp [signedPoisson, poisson_zero, Measure.map_dirac' (measurable_of_countable _)]

private def increments (n : ℕ) (t : ℝ≥0) : Measure ℤ :=
  signedPoisson (forward n * t) 1 ∗ signedPoisson (backward n * t) (-1)

private instance (n : ℕ) (t : ℝ≥0) : IsProbabilityMeasure (increments n t) := by
  unfold increments
  infer_instance

private lemma increments_add (n : ℕ) (s t : ℝ≥0) :
    increments n (s + t) = increments n s ∗ increments n t := by
  simp only [increments, mul_add, signedPoisson_add]
  repeat rw [Measure.conv_assoc]
  congr 1
  rw [← Measure.conv_assoc, Measure.conv_comm
      (signedPoisson (forward n * t) 1) (signedPoisson (backward n * s) (-1)),
    Measure.conv_assoc]

private def jump (x : State) (i j : ℕ) : State := ⟨x.1, x.2 + (i : ℤ) - (j : ℤ)⟩

private def kernels (t : ℝ≥0) : Kernel State State :=
  ⟨fun x => (increments x.1 t).map (fun z : ℤ => (⟨x.1, x.2 + z⟩ : State)),
    measurable_of_countable _⟩

private instance (t : ℝ≥0) : IsMarkovKernel (kernels t) :=
  ⟨fun _ => Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

private lemma kernels_zero : kernels 0 = Kernel.id := by
  ext x A hA
  change ((increments x.1 0).map (fun z : ℤ => (⟨x.1, x.2 + z⟩ : State))) A = _
  simp [increments, signedPoisson_zero, Measure.map_dirac' (measurable_of_countable _),
    Kernel.id_apply]

private lemma kernels_add (s t : ℝ≥0) : kernels (s + t) = kernels t ∘ₖ kernels s := by
  classical
  ext x A hA
  rw [Kernel.comp_apply' _ _ _ hA]
  change ((increments x.1 (s + t)).map (fun z : ℤ => (⟨x.1, x.2 + z⟩ : State))) A =
    ∫⁻ y, kernels t y A ∂((increments x.1 s).map (fun z : ℤ => (⟨x.1, x.2 + z⟩ : State)))
  simp only [Measure.map_apply (measurable_of_countable _) hA, increments_add]
  rw [← lintegral_indicator_one (hA.preimage (measurable_of_countable _)),
    Measure.lintegral_conv (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  refine lintegral_congr fun a => ?_
  change (∫⁻ b, _ ∂increments x.1 t) = ((increments x.1 t).map
    (fun z : ℤ => (⟨x.1, x.2 + a + z⟩ : State))) A
  rw [Measure.map_apply (measurable_of_countable _) hA,
    ← lintegral_indicator_one (hA.preimage (measurable_of_countable _))]
  refine lintegral_congr fun b => ?_
  have he : ((⟨x.1, x.2 + (a + b)⟩ : State) ∈ A) ↔
      ((⟨x.1, x.2 + a + b⟩ : State) ∈ A) := by rw [add_assoc]
  change (if (⟨x.1, x.2 + (a + b)⟩ : State) ∈ A then (1 : ℝ≥0∞) else 0) =
    (if (⟨x.1, x.2 + a + b⟩ : State) ∈ A then (1 : ℝ≥0∞) else 0)
  simp only [he]

private lemma lintegral_kernels (t : ℝ≥0) (x : State) (f : State → ℝ≥0∞) :
    ∫⁻ y, f y ∂(kernels t x) =
      ∫⁻ i, ∫⁻ j, f (jump x i j) ∂poissonMeasure (backward x.1 * t)
        ∂poissonMeasure (forward x.1 * t) := by
  change (∫⁻ y, f y ∂((increments x.1 t).map _)) = _
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  unfold increments
  rw [Measure.lintegral_conv (measurable_of_countable _)]
  unfold signedPoisson
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  refine lintegral_congr fun i => ?_
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  refine lintegral_congr fun j => ?_
  congr 1
  simp [jump, sub_eq_add_neg, add_assoc]

private lemma kernels_apply_sum (t : ℝ≥0) (x : State) (A : Set State) :
    kernels t x A =
      ∑' i : ℕ, ∑' j : ℕ, (ENNReal.ofReal (mass (forward x.1 * t) i) *
        ENNReal.ofReal (mass (backward x.1 * t) j)) * A.indicator 1 (jump x i j) := by
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := A)), lintegral_kernels,
    lintegral_countable']
  congr with i
  rw [lintegral_countable']
  simp_rw [poissonMeasure_singleton, ← ENNReal.tsum_mul_right]
  congr with j
  ac_rfl

private lemma kernels_sum_map (t : ℝ≥0) (x : State) :
    kernels t x = Measure.sum (fun i : ℕ => ENNReal.ofReal (mass (forward x.1 * t) i) •
      (poissonMeasure (backward x.1 * t)).map (jump x i)) := by
  ext A hA
  rw [Measure.sum_apply _ hA, ← lintegral_indicator_one hA, lintegral_kernels, lintegral_countable']
  apply tsum_congr
  intro i
  rw [poissonMeasure_singleton, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) hA,
    ← lintegral_indicator_one (hA.preimage (measurable_of_countable _)), mul_comm]
  exact congrArg (fun q => ENNReal.ofReal (mass (forward x.1 * t) i) * q)
    (lintegral_congr (fun _ => rfl))

private lemma integrable_bounded {A : Type*} [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsFiniteMeasure μ] {g : A → ℝ} {M : ℝ}
    (h : ∀ a, |g a| ≤ M) : Integrable g μ :=
  (integrable_const M).mono' (measurable_of_countable g).aestronglyMeasurable
    (Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using h a)

private lemma abs_integral_probability {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {g : A → ℝ} {M : ℝ} (h : ∀ a, |g a| ≤ M) :
    |∫ a, g a ∂μ| ≤ M := by
  rw [← Real.norm_eq_abs]
  have hn : ∀ᵐ a ∂μ, ‖g a‖ ≤ M :=
    Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using h a
  simpa using norm_integral_le_of_norm_le_const hn

private lemma transition_formula (t : ℝ≥0) (f : State → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (x : State) :
    transition kernels t f x =
      ∫ i, ∫ j, f (jump x i j) ∂poissonMeasure (backward x.1 * t)
        ∂poissonMeasure (forward x.1 * t) := by
  have h := integrable_bounded (kernels t x) hf
  rw [kernels_sum_map] at h
  rw [transition, kernels_sum_map, integral_sum_measure h, integral_poissonMeasure]
  apply tsum_congr
  intro i
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mass_nonneg _ _),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]

private lemma transition_measurable (f : State → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (x : State) :
    Measurable fun t => transition kernels t f x := by
  simp_rw [transition_formula _ f hf x, integral_poissonMeasure, smul_eq_mul]
  unfold mass
  apply Measurable.tsum
  intro i
  apply Measurable.mul (by fun_prop)
  apply Measurable.tsum
  intro j
  fun_prop

private def weight (x : State) : ℝ :=
  ((forward x.1 : ℝ) / (backward x.1 : ℝ)) ^ x.2

private lemma weight_pos (x : State) : 0 < weight x := by
  unfold weight
  exact zpow_pos (div_pos (forward_pos _) (backward_pos _)) _

private def reference : Measure State :=
  Measure.sum (fun x => ENNReal.ofReal (weight x) • Measure.dirac x)

private lemma reference_atom (x : State) : reference {x} = ENNReal.ofReal (weight x) :=
  Measure.sum_smul_dirac_singleton

private instance : SigmaFinite reference :=
  Measure.sigmaFinite_iff_measure_singleton_lt_top.mpr
    (fun x => by rw [reference_atom]; exact ENNReal.ofReal_lt_top)

private lemma power_swap (F B : ℝ) (hF : F ≠ 0) (hB : B ≠ 0) (i j : ℕ) :
    F ^ i * B ^ j = (F / B) ^ ((i : ℤ) - (j : ℤ)) * (F ^ j * B ^ i) := by
  rw [zpow_sub₀ (div_ne_zero hF hB), zpow_natCast, zpow_natCast, div_pow, div_pow]
  field_simp

private lemma weight_mass_swap (t : ℝ≥0) (x : State) (i j : ℕ) :
    weight x * (mass (forward x.1 * t) i * mass (backward x.1 * t) j) =
      weight (jump x i j) * (mass (forward x.1 * t) j * mass (backward x.1 * t) i) := by
  have hF : (forward x.1 : ℝ) ≠ 0 := ne_of_gt (forward_pos _)
  have hB : (backward x.1 : ℝ) ≠ 0 := ne_of_gt (backward_pos _)
  have hw : weight (jump x i j) =
      weight x * ((forward x.1 : ℝ) / (backward x.1 : ℝ)) ^ ((i : ℤ) - (j : ℤ)) := by
    unfold weight jump
    dsimp
    rw [show x.2 + (i : ℤ) - (j : ℤ) = x.2 + ((i : ℤ) - (j : ℤ)) by omega,
      zpow_add₀ (div_ne_zero hF hB)]
  rw [hw]
  unfold mass
  simp only [NNReal.coe_mul, mul_pow]
  calc
    _ = (weight x * (Real.exp (-((forward x.1 : ℝ) * t)) *
        Real.exp (-((backward x.1 : ℝ) * t)) * ((t : ℝ) ^ i * (t : ℝ) ^ j) /
        ((i.factorial : ℝ) * (j.factorial : ℝ)))) *
        ((forward x.1 : ℝ) ^ i * (backward x.1 : ℝ) ^ j) := by ring
    _ = _ := by rw [power_swap _ _ hF hB i j]; ring

private lemma atom_balance (t : ℝ≥0) (x y : State) :
    reference {x} * kernels t x {y} = reference {y} * kernels t y {x} := by
  simp only [reference_atom, kernels_apply_sum]
  simp_rw [← ENNReal.tsum_mul_left]
  conv_rhs => rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  have undo (z : State) (p q : ℕ) : jump (jump z p q) q p = z := by
    cases z
    simp [jump]
  have hiff : jump x i j = y ↔ jump y j i = x := by
    constructor <;> rintro rfl
    · exact undo x i j
    · exact undo y j i
  by_cases h : jump x i j = y
  · subst y
    have hr : jump (jump x i j) j i = x := hiff.mp rfl
    simp only [Set.indicator_apply, Set.mem_singleton_iff, hr, Pi.one_apply, if_true, mul_one]
    change ENNReal.ofReal (weight x) *
        (ENNReal.ofReal (mass (forward x.1 * t) i) *
          ENNReal.ofReal (mass (backward x.1 * t) j)) =
      ENNReal.ofReal (weight (jump x i j)) *
        (ENNReal.ofReal (mass (forward x.1 * t) j) *
          ENNReal.ofReal (mass (backward x.1 * t) i))
    simp only [← ENNReal.ofReal_mul (mass_nonneg _ _), ← ENNReal.ofReal_mul (weight_pos _).le]
    exact congrArg ENNReal.ofReal (weight_mass_swap t x i j)
  · simp [h, mt hiff.mpr h]

private lemma kernels_reversible (t : ℝ≥0) : (kernels t).IsReversible reference := by
  intro A B hA hB
  have expansion (S T : Set State) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      (∫⁻ x in S, kernels t x T ∂reference) =
        ∑' x : State, ∑' y : State,
          (S.indicator 1 x * T.indicator 1 y) *
            (reference {x} * kernels t x {y}) := by
    rw [← lintegral_indicator hS, lintegral_countable']
    congr with x
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      rw [← lintegral_indicator_one hT, lintegral_countable', ← ENNReal.tsum_mul_right]
      congr with y
      ac_rfl
    · simp [Set.indicator_of_notMem hx]
  rw [expansion A B hA hB, expansion B A hB hA]
  conv_rhs => rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  apply tsum_congr
  intro y
  rw [atom_balance t x y, mul_comm (A.indicator 1 x)]

private def pureTransition (t : ℝ≥0) (f : State → ℝ) (x : State) : ℝ :=
  ∫ i, f (jump x i 0) ∂poissonMeasure (forward x.1 * t)

private lemma pure_measurable (f : State → ℝ) (x : State) :
    Measurable fun t => pureTransition t f x := by
  simp_rw [pureTransition, integral_poissonMeasure, smul_eq_mul]
  unfold mass
  exact Measurable.tsum (fun i => by fun_prop)

private lemma pure_bound (t : ℝ≥0) (f : State → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (x : State) : |pureTransition t f x| ≤ M :=
  abs_integral_probability _ fun _ => hf _

private lemma transition_bound (t : ℝ≥0) (f : State → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (x : State) : |transition kernels t f x| ≤ M :=
  abs_integral_probability _ hf

private lemma poisson_perturb (u : ℝ≥0) (g : ℕ → ℝ) {M : ℝ}
    (hg : ∀ j, |g j| ≤ M) :
    |(∫ j, g j ∂poissonMeasure u) - g 0| ≤ 2 * M * u := by
  let μ := poissonMeasure u
  have hS : MeasurableSet ({0}ᶜ : Set ℕ) := (measurableSet_singleton _).compl
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg 0)
  calc
    _ = |∫ j, g j - g 0 ∂μ| := by
      rw [integral_sub (integrable_bounded μ hg) (integrable_const _)]
      simp [μ]
    _ = |∫ j in ({0}ᶜ : Set ℕ), g j - g 0 ∂μ| := by
      rw [← integral_indicator hS]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun j => by by_cases h : j = 0 <;> simp [h]
    _ ≤ ∫ _ in ({0}ᶜ : Set ℕ), 2 * M ∂μ := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (integrable_const _)
      exact Eventually.of_forall fun j => by
        rw [Real.norm_eq_abs]
        linarith [abs_sub (g j) (g 0), hg j, hg 0]
    _ = 2 * M * (1 - Real.exp (-(u : ℝ))) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_compl (measurableSet_singleton _)]
      simp [μ, poissonMeasure_real_singleton, mass, mul_comm]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(u : ℝ))])
        (by positivity)

private lemma transition_perturb (t : ℝ≥0) (f : State → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (x : State) :
    |transition kernels t f x - pureTransition t f x| ≤
      2 * M * (backward x.1 : ℝ) * (t : ℝ) := by
  rw [transition_formula _ _ hf, pureTransition, ← integral_sub]
  · simpa only [NNReal.coe_mul, mul_assoc] using
      (abs_integral_probability (poissonMeasure (forward x.1 * t))
        (g := fun i => (∫ j, f (jump x i j) ∂poissonMeasure (backward x.1 * t)) -
          f (jump x i 0))
        (fun i => poisson_perturb _ (fun j => f (jump x i j)) (fun _ => hf _)))
  · exact integrable_bounded _ fun i => abs_integral_probability _ (fun _ => hf _)
  · exact integrable_bounded _ fun _ => hf _

private def laplace (a : ℝ) (U : ℝ≥0 → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * U t.toNNReal

private def expPrimitive (a : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => -(1 / a) * Real.exp (-a * t)
  | k + 1 => fun t => ((k : ℝ) + 1) / a * expPrimitive a k t -
    (1 / a) * (t ^ (k + 1) * Real.exp (-a * t))

private lemma real_exp_deriv (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hp := Real.exp_pos x
  have he : 0 < min 1 (c / Real.exp x) := lt_min zero_lt_one (div_pos hc hp)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) he] with z hz
  have hz' : |z| < min 1 (c / Real.exp x) := by simpa [Metric.mem_ball, Real.dist_eq] using hz
  have hz₁ : |z| ≤ 1 := (lt_min_iff.mp hz').1.le
  have hz₂ : Real.exp x * |z| ≤ c := by
    have h := (le_div_iff₀ hp).mp (lt_min_iff.mp hz').2.le
    simpa [mul_comm] using h
  calc
    _ = Real.exp x * |Real.exp z - 1 - z| := by
      rw [Real.norm_eq_abs, smul_eq_mul, Real.exp_add,
        show Real.exp x * Real.exp z - Real.exp x - z * Real.exp x =
          Real.exp x * (Real.exp z - 1 - z) by ring, abs_mul, abs_of_pos hp]
    _ ≤ Real.exp x * z ^ 2 :=
      mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hz₁) hp.le
    _ = (Real.exp x * |z|) * |z| := by rw [← sq_abs, pow_two, mul_assoc]
    _ ≤ c * ‖z‖ := by simpa [Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right hz₂ (abs_nonneg z)

open Asymptotics in
private lemma deriv_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  have hcont : Tendsto (fun h : ℝ => g (x + h)) (𝓝 0) (𝓝 (g x)) := by
    refine hg.continuousAt.tendsto.comp ?_
    have hc : Continuous (fun z : ℝ => x + z) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  have hd : (fun h : ℝ => g (x + h) - g x) =o[𝓝 0] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff _).mpr (by simpa using hcont.sub_const (g x))
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf hg ⊢
  have h1 := hf.mul_isBigO (hcont.isBigO_one (F := ℝ))
  have h2 := hg.const_mul_left (f x)
  have h3 := ((isBigO_refl (fun h : ℝ => h) (𝓝 0)).const_mul_left f').mul_isLittleO hd
  simp only [mul_one] at h1 h3
  refine ((h1.add h2).add h3).congr_left fun h => ?_
  simp only [smul_eq_mul]
  ring

private lemma deriv_const_mul (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  simpa using deriv_mul (hasDerivAt_const x c) hf

private lemma deriv_power (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * t ^ (k - 1)) t := by
  induction k with
  | zero => simpa using hasDerivAt_const t (1 : ℝ)
  | succ k ih =>
    have h := deriv_mul ih (hasDerivAt_id t)
    simp only [id_eq] at h
    have he : (k : ℝ) * t ^ (k - 1) * t + t ^ k * 1 =
        ((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1) := by
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.cast_succ, Nat.add_sub_cancel, mul_one]
        rw [pow_succ t k]
        ring
    rw [he] at h
    simpa only [pow_succ] using h

private lemma expPrimitive_deriv (a : ℝ) (ha : 0 < a) (k : ℕ) (t : ℝ) :
    HasDerivAt (expPrimitive a k) (t ^ k * Real.exp (-a * t)) t := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-a * x))
      (Real.exp (-a * t) * (-a)) t := by
    exact (real_exp_deriv (-a * t)).comp t
      (by simpa only [id_eq, mul_one] using deriv_const_mul (-a) (hasDerivAt_id t))
  induction k with
  | zero =>
    have h := deriv_const_mul (-(1 / a)) he
    have hc : -(1 / a) * (Real.exp (-a * t) * (-a)) =
        t ^ (0 : ℕ) * Real.exp (-a * t) := by
      rw [pow_zero, one_mul]
      field_simp
    rw [hc] at h
    exact h
  | succ k ih =>
    have hp := deriv_power (k + 1) t
    have h := (deriv_const_mul (((k : ℝ) + 1) / a) ih).sub
      (deriv_const_mul (1 / a) (deriv_mul hp he))
    have hc : ((k : ℝ) + 1) / a * (t ^ k * Real.exp (-a * t)) -
        1 / a * (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1) * Real.exp (-a * t) +
          t ^ (k + 1) * (Real.exp (-a * t) * (-a))) =
        t ^ (k + 1) * Real.exp (-a * t) := by
      simp only [Nat.cast_succ, Nat.add_sub_cancel]
      field_simp
      ring
    rw [hc] at h
    exact h

private lemma expPrimitive_zero (a : ℝ) (ha : 0 < a) (k : ℕ) :
    expPrimitive a k 0 = -(k.factorial : ℝ) / a ^ (k + 1) := by
  induction k with
  | zero => simp [expPrimitive, neg_div]
  | succ k ih =>
    simp only [expPrimitive]
    rw [ih]
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ _ (k + 1)]
    field_simp

private lemma exp_power_limit (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-a * t)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop ha)
  have hc := h.const_mul (a ^ k)⁻¹
  simp only [mul_zero] at hc
  refine hc.congr fun t => ?_
  dsimp
  rw [mul_pow, neg_mul]
  field_simp

private lemma expPrimitive_limit (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Tendsto (expPrimitive a k) atTop (𝓝 0) := by
  induction k with
  | zero => simpa [expPrimitive] using (exp_power_limit a ha 0).const_mul (-(1 / a))
  | succ k ih =>
    simpa [expPrimitive] using
      (ih.const_mul (((k : ℝ) + 1) / a)).sub ((exp_power_limit a ha (k + 1)).const_mul (1 / a))

private lemma exp_power_integrals (a : ℝ) (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-a * t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t)) =
        (k.factorial : ℝ) / a ^ (k + 1) := by
  let g (t : ℝ) := t ^ k * Real.exp (-a * t)
  let L : ℝ := (k.factorial : ℝ) / a ^ (k + 1)
  let I (n : ℕ) : Set ℝ := Ioc 0 n
  have hg : Continuous g := by unfold g; fun_prop
  have hI : Monotone I := fun n m h => Ioc_subset_Ioc_right (Nat.cast_le.mpr h)
  have hUnion : (⋃ n : ℕ, I n) = Ioi (0 : ℝ) :=
    iUnion_Ioc_eq_Ioi_self_iff.mpr fun t _ => exists_nat_ge t
  have hnon (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t :=
    mul_nonneg (pow_nonneg ht _) (Real.exp_pos _).le
  have hInt (n : ℕ) : IntegrableOn g (I n) :=
    (hg.intervalIntegrable 0 (n : ℝ)).1
  have hFin (n : ℕ) :
      (∫ t in I n, g t) = expPrimitive a k n + L := by
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => expPrimitive_deriv a ha k t)
        (hg.intervalIntegrable _ _), expPrimitive_zero a ha]
    ring
  have hFin' (n : ℕ) :
      (∫⁻ t in I n, ENNReal.ofReal (g t)) = ENNReal.ofReal (expPrimitive a k n + L) := by
    rw [← hFin, ofReal_integral_eq_lintegral_ofReal (hInt n)]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    exact hnon t ht.1.le
  have hlim : Tendsto (fun n : ℕ => ∫⁻ t in I n, ENNReal.ofReal (g t)) atTop
      (𝓝 (ENNReal.ofReal L)) := by
    simp_rw [hFin']
    apply (ENNReal.continuous_ofReal.tendsto L).comp
    simpa using ((expPrimitive_limit a ha k).comp tendsto_natCast_atTop_atTop).add_const L
  have hSup : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t)) = ENNReal.ofReal L := by
    rw [← hUnion, setLIntegral_iUnion_of_directed _ hI.directed_le]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun n m h => lintegral_mono_set (hI h)) hlim
  have haen : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact hnon t (show 0 < t from ht).le
  have hIntl : IntegrableOn g (Ioi 0) :=
    ⟨hg.measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal haen).2 (hSup ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hIntl, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae haen hIntl.aestronglyMeasurable, hSup,
    ENNReal.toReal_ofReal (by unfold L; positivity)]

private lemma exp_power_integral (a : ℝ) (ha : 0 < a) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t)) =
      (k.factorial : ℝ) / a ^ (k + 1) :=
  (exp_power_integrals a ha k).2

private lemma exp_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) := by
  simpa using (exp_power_integrals a ha 0).1

private lemma exp_integral (a : ℝ) (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t)) = 1 / a := by
  simpa using exp_power_integral a ha 0

private lemma laplace_integrable {a : ℝ} (ha : 0 < a) {U : ℝ≥0 → ℝ}
    (hU : Measurable U) {M : ℝ} (hM : ∀ t, |U t| ≤ M) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) * U t.toNNReal) (Ioi 0) := by
  apply ((exp_integrable a ha).const_mul M).mono'
  · exact ((show Continuous fun t : ℝ => Real.exp (-a * t) by fun_prop).measurable.mul
      (hU.comp continuous_real_toNNReal.measurable)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le

private lemma laplace_bound {a : ℝ} (ha : 0 < a) {U : ℝ≥0 → ℝ}
    (_hU : Measurable U) {M : ℝ} (hM : ∀ t, |U t| ≤ M) :
    |laplace a U| ≤ M / a := by
  unfold laplace
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), M * Real.exp (-a * t) := by
      apply norm_integral_le_of_norm_le ((exp_integrable a ha).const_mul M)
      exact Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le
    _ = _ := by
      rw [integral_const_mul, exp_integral a ha]
      simp [div_eq_mul_inv]

private lemma laplace_perturb (a : ℝ) (ha : 0 < a) (f : State → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (x : State) :
    |resolvent kernels a f x - laplace a (fun t => pureTransition t f x)| ≤
      2 * M * (backward x.1 : ℝ) / a ^ 2 := by
  unfold resolvent laplace
  rw [← integral_sub
    (laplace_integrable ha (transition_measurable f hf x) (fun t => transition_bound t f hf x))
    (laplace_integrable ha (pure_measurable f x) (fun t => pure_bound t f hf x)),
    ← Real.norm_eq_abs]
  have hI : IntegrableOn (fun t : ℝ => t ^ (1 : ℕ) * Real.exp (-a * t)) (Ioi 0) :=
    (exp_power_integrals a ha 1).1
  let c := 2 * M * (backward x.1 : ℝ)
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), c * (t ^ (1 : ℕ) * Real.exp (-a * t)) := by
      apply norm_integral_le_of_norm_le (hI.const_mul c)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have ht' : 0 ≤ t := (show 0 < t from ht).le
      simp only [pow_one, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [show c * (t * Real.exp (-a * t)) = Real.exp (-a * t) * (c * t) by ring]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa [c, Real.toNNReal_of_nonneg ht'] using transition_perturb t.toNNReal f hf x
    _ = _ := by
      rw [integral_const_mul, exp_power_integral _ ha]
      simp [c, div_eq_mul_inv]

private def pureResolvent (a : ℝ) (f : State → ℝ) (x : State) : ℝ :=
  laplace a (fun t => pureTransition t f x)

private lemma pure_resolvent_series (a : ℝ) (ha : 0 < a) (f : State → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (x : State) :
    pureResolvent a f x = ∑' k : ℕ,
      (((forward x.1 : ℝ) / (a + forward x.1)) ^ k / (a + forward x.1)) * f (jump x k 0) := by
  let v : ℝ := forward x.1
  let g (k : ℕ) (t : ℝ) := Real.exp (-a * t) * mass (forward x.1 * t.toNNReal) k * f (jump x k 0)
  have hg (k : ℕ) : Measurable (g k) := by unfold g mass; fun_prop
  have hm (t : ℝ) : ∑' k, mass (forward x.1 * t.toNNReal) k = 1 :=
    (mass_sum _).tsum_eq
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf x)
  have hterm (k : ℕ) (t : ℝ) :
      |g k t| ≤ (M * Real.exp (-a * t)) * mass (forward x.1 * t.toNNReal) k := by
    rw [show g k t = (Real.exp (-a * t) * mass (forward x.1 * t.toNNReal) k) *
        f (jump x k 0) from rfl, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (mass_nonneg _ _)),
      show M * Real.exp (-a * t) * mass (forward x.1 * t.toNNReal) k =
          (Real.exp (-a * t) * mass (forward x.1 * t.toNNReal) k) * M by ring]
    exact mul_le_mul_of_nonneg_left (hf _) (mul_nonneg (Real.exp_pos _).le (mass_nonneg _ _))
  have hexp := (exp_integrable a ha).const_mul M
  have hfinite : (∑' k, ∫⁻ t in Ioi (0 : ℝ), ‖g k t‖ₑ) ≠ ∞ := by
    rw [← lintegral_tsum (fun k => (hg k).enorm.aemeasurable)]
    apply ne_top_of_le_ne_top (hasFiniteIntegral_iff_enorm.1 hexp.2).ne
    apply lintegral_mono
    intro t
    have hE (k : ℕ) : ‖g k t‖ₑ ≤ ENNReal.ofReal
        ((M * Real.exp (-a * t)) * mass (forward x.1 * t.toNNReal) k) := by
      simpa [← ofReal_norm, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal (hterm k t)
    refine (ENNReal.tsum_le_tsum hE).trans_eq ?_
    simp only [ENNReal.ofReal_mul (show 0 ≤ M * Real.exp (-a * t) by positivity),
      ENNReal.tsum_mul_left]
    rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg _) (mass_sum _).summable, hm]
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ M * Real.exp (-a * t) by positivity)]
    simp
  unfold pureResolvent laplace
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∑' k, g k t := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        simp only [pureTransition, integral_poissonMeasure, smul_eq_mul, g, mass]
        rw [← tsum_mul_left]
        congr with k
        ring
    _ = ∑' k, ∫ t in Ioi (0 : ℝ), g k t :=
      integral_tsum (fun k => (hg k).aestronglyMeasurable) hfinite
    _ = _ := by
      congr with k
      have hav : 0 < a + v := add_pos ha (forward_pos _)
      calc
        _ = ∫ t in Ioi (0 : ℝ), ((v ^ k / k.factorial) * f (jump x k 0)) *
            (t ^ k * Real.exp (-(a + v) * t)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht' : 0 ≤ t := (show 0 < t from ht).le
          simp only [g, mass, NNReal.coe_mul, Real.coe_toNNReal _ ht']
          change Real.exp (-a * t) * (Real.exp (-(v * t)) * (v * t) ^ k / _) * _ = _
          rw [show -(a + v) * t = -a * t + -(v * t) by ring, Real.exp_add, mul_pow]
          ring
        _ = _ := by
          rw [integral_const_mul, exp_power_integral _ hav]
          rw [div_pow, pow_succ]
          field_simp
          ring

private lemma pure_resolvent_step (a : ℝ) (ha : 0 < a) (f : State → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (x : State) :
    |pureResolvent a f x - pureResolvent a f (jump x 1 0)| ≤ 2 * M / (forward x.1 : ℝ) := by
  let v : ℝ := forward x.1
  let c : ℝ := v / (a + v)
  have hv : 0 < v := forward_pos _
  have hav : 0 < a + v := by positivity
  have hc : 0 ≤ c := by positivity
  have hc' : c < 1 := (div_lt_one hav).2 (by linarith)
  have hsum : Summable fun k : ℕ => (c ^ k / (a + v)) * f (jump x k 0) := by
    refine ((summable_geometric_of_lt_one hc hc').mul_right (M / (a + v))).of_norm_bounded ?_
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (mul_le_mul_of_nonneg_left (hf (jump x k 0)) (div_nonneg (pow_nonneg hc k) hav.le))
  have hsplit : pureResolvent a f x = f x / (a + v) + c * pureResolvent a f (jump x 1 0) := by
    rw [pure_resolvent_series a ha f hf x, hsum.tsum_eq_zero_add,
      pure_resolvent_series a ha f hf (jump x 1 0), ← tsum_mul_left]
    congr 1
    · have h0 : jump x 0 0 = x := by cases x; simp [jump]
      simp [h0, v, div_eq_mul_inv, mul_comm]
    · congr with k
      have hj : jump x (k + 1) 0 = jump (jump x 1 0) k 0 := by
        simp [jump]
        omega
      rw [hj, pow_succ]
      change _ * f _ = c * ((c ^ k / (a + v)) * f _)
      ring
  have hbound := laplace_bound ha (pure_measurable f (jump x 1 0))
    (fun t => pure_bound t f hf (jump x 1 0))
  change |pureResolvent a f (jump x 1 0)| ≤ M / a at hbound
  have hcoef : 1 - c = a / (a + v) := by dsimp [c]; field_simp; ring
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf x)
  rw [hsplit, show f x / (a + v) + c * pureResolvent a f (jump x 1 0) -
      pureResolvent a f (jump x 1 0) =
    f x / (a + v) - (1 - c) * pureResolvent a f (jump x 1 0) by ring, hcoef]
  calc
    _ ≤ |f x / (a + v)| + |a / (a + v) * pureResolvent a f (jump x 1 0)| := abs_sub _ _
    _ ≤ M / (a + v) + a / (a + v) * (M / a) := by
      rw [abs_div, abs_of_pos hav, abs_mul (a / (a + v)),
        abs_of_nonneg (div_nonneg ha.le hav.le)]
      exact add_le_add (div_le_div_of_nonneg_right (hf x) hav.le)
        (mul_le_mul_of_nonneg_left hbound (by positivity))
    _ = 2 * M / (a + v) := by
      field_simp
      ring
    _ ≤ 2 * M / v := div_le_div_of_nonneg_left (by positivity) hv (by linarith)

private lemma pure_resolvent_shift (a : ℝ) (ha : 0 < a) (f : State → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (x : State) (k : ℕ) :
    |pureResolvent a f x - pureResolvent a f (jump x k 0)| ≤
      k * (2 * M / (forward x.1 : ℝ)) := by
  induction k with
  | zero => cases x; simp [jump]
  | succ k ih =>
    have hj : jump x (k + 1) 0 = jump (jump x k 0) 1 0 := by simp [jump, add_assoc]
    rw [hj, Nat.cast_succ, add_mul, one_mul]
    exact (abs_sub_le _ (pureResolvent a f (jump x k 0)) _).trans
      (add_le_add ih (pure_resolvent_step a ha f hf _))

private lemma width_rate (n : ℕ) : (width n : ℝ) / (forward n : ℝ) = gap n := by
  have hn : (0 : ℝ) < scale n := by unfold scale; positivity
  change ((width n : ℝ) / ((rate n : ℝ≥0) : ℝ)) = _
  rw [NNReal.coe_natCast]
  simp only [width, rate, Nat.cast_pow, gap]
  field_simp

private lemma backward_gap (n : ℕ) : (backward n : ℝ) = gap n ^ 4 := by
  simp [backward, forward, rate, gap, inv_pow]

private lemma jump_pair (n : ℕ) : jump (left n) (2 * width n) 0 = right n := by
  simp [jump, left, right]
  ring

private lemma pair_resolvent (a : ℝ) (ha : 0 < a) (f : State → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (n : ℕ) :
    |resolvent kernels a f (left n) - resolvent kernels a f (right n)| ≤
      (4 + 4 / a ^ 2) * M * gap n := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf (left n))
  have hn := gap_pos n
  have hle := gap_le_one n
  have h1 := laplace_perturb a ha f hf (left n)
  have h2 := laplace_perturb a ha f hf (right n)
  change |resolvent kernels a f (left n) - pureResolvent a f (left n)| ≤ _ at h1
  change |resolvent kernels a f (right n) - pureResolvent a f (right n)| ≤ _ at h2
  have h3 := pure_resolvent_shift a ha f hf (left n) (2 * width n)
  rw [jump_pair] at h3
  simp only [left, right, Nat.cast_mul, Nat.cast_ofNat] at h1 h2 h3
  have hpow : gap n ^ 4 ≤ gap n := by
    calc
      _ ≤ gap n ^ 1 := pow_le_pow_of_le_one hn.le hle (by decide)
      _ = _ := pow_one _
  calc
    _ ≤ |resolvent kernels a f (left n) - pureResolvent a f (left n)| +
        (|pureResolvent a f (left n) - pureResolvent a f (right n)| +
        |resolvent kernels a f (right n) - pureResolvent a f (right n)|) := by
      have h := abs_sub_le (pureResolvent a f (left n)) (pureResolvent a f (right n))
        (resolvent kernels a f (right n))
      rw [abs_sub_comm (pureResolvent a f (right n))] at h
      exact (abs_sub_le _ (pureResolvent a f (left n)) _).trans (add_le_add_right h _)
    _ ≤ 2 * M * (backward n : ℝ) / a ^ 2 +
        (2 * (width n : ℝ) * (2 * M / (forward n : ℝ)) +
          2 * M * (backward n : ℝ) / a ^ 2) := add_le_add h1 (add_le_add h3 h2)
    _ = 4 * M * ((width n : ℝ) / (forward n : ℝ)) +
        (4 * M / a ^ 2) * (backward n : ℝ) := by ring
    _ ≤ _ := by
      rw [width_rate, backward_gap]
      calc
        _ ≤ 4 * M * gap n + (4 * M / a ^ 2) * gap n :=
          add_le_add_right (mul_le_mul_of_nonneg_left hpow (by positivity)) _
        _ = _ := by ring

private lemma resolvent_holder (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : State → ℝ), Measurable f →
      BddAbove (range fun x => |f x|) →
      ∀ x y, |resolvent kernels a f x - resolvent kernels a f y| ≤
        C * supNorm f * dist x y ^ (1 : ℝ) := by
  refine ⟨4 + 4 / a ^ 2 + 2 / a, by positivity, ?_⟩
  intro f _ hbounded x y
  have hf (z : State) : |f z| ≤ supNorm f := le_ciSup hbounded z
  have hM : 0 ≤ supNorm f := (abs_nonneg _).trans (hf x)
  have hC : 4 + 4 / a ^ 2 ≤ 4 + 4 / a ^ 2 + 2 / a :=
    le_add_of_nonneg_right (by positivity)
  rw [Real.rpow_one]
  change _ ≤ _ * clockDist x y
  by_cases hk : key x = key y
  · rcases key_eq x y hk with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp [clockDist]
    · let n := x.1
      change x = left n at hx
      change y = right n at hy
      rw [hx, hy, clockDist_pair]
      exact (pair_resolvent a ha f hf n).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hM) (gap_pos _).le)
    · let n := x.1
      change x = right n at hx
      change y = left n at hy
      rw [hx, hy, clockDist_comm, abs_sub_comm, clockDist_pair]
      exact (pair_resolvent a ha f hf n).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hM) (gap_pos _).le)
  · have hd : 1 ≤ clockDist x y := by simp [clockDist, hk]
    have hb (z : State) : |resolvent kernels a f z| ≤ supNorm f / a :=
      laplace_bound ha (transition_measurable f hf z) (fun t => transition_bound t f hf z)
    calc
      _ ≤ |resolvent kernels a f x| + |resolvent kernels a f y| := abs_sub _ _
      _ ≤ supNorm f / a + supNorm f / a := add_le_add (hb x) (hb y)
      _ = (2 / a) * supNorm f := by ring
      _ ≤ (4 + 4 / a ^ 2 + 2 / a) * supNorm f :=
        mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 4 / a ^ 2 by positivity]) hM
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hd

private lemma mass_succ (v : ℝ≥0) (k : ℕ) :
    mass v (k + 1) * ((k : ℝ) + 1) = (v : ℝ) * mass v k := by
  unfold mass
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

private lemma poisson_mean (v : ℝ≥0) :
    HasSum (fun k : ℕ => mass v k * (k : ℝ)) (v : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  have h := (mass_sum v).mul_left (v : ℝ)
  simpa [Nat.cast_succ, mass_succ] using h

private lemma poisson_second (v : ℝ≥0) :
    HasSum (fun k : ℕ => mass v k * (k : ℝ)^2) ((v : ℝ)^2 + v) := by
  apply (hasSum_nat_add_iff' 1).mp
  have h := ((poisson_mean v).add (mass_sum v)).mul_left (v : ℝ)
  have he : (fun k : ℕ => mass v (k + 1) * ((k + 1 : ℕ) : ℝ)^2) =
      fun k => (v : ℝ) * (mass v k * (k : ℝ) + mass v k) := by
    funext k
    rw [Nat.cast_succ, pow_two, ← mul_assoc, mass_succ]
    ring
  rw [he]
  simpa [pow_two, mul_add] using h

private lemma poisson_centered (v : ℝ≥0) :
    HasSum (fun k : ℕ => mass v k * ((k : ℝ) - (v : ℝ))^2) (v : ℝ) := by
  have h := ((poisson_second v).sub ((poisson_mean v).mul_left (2 * (v : ℝ)))).add
    ((mass_sum v).mul_left ((v : ℝ)^2))
  have he : (fun k : ℕ => mass v k * ((k : ℝ) - (v : ℝ))^2) =
      fun k => mass v k * (k : ℝ)^2 - 2 * (v : ℝ) * (mass v k * (k : ℝ)) +
        (v : ℝ)^2 * mass v k := by
    funext k
    ring
  rw [he]
  have hr : (v : ℝ)^2 + v - 2 * (v : ℝ) * v + (v : ℝ)^2 * 1 = v := by ring
  rw [hr] at h
  exact h

private lemma poisson_square (v : ℝ≥0) :
    Integrable (fun i : ℕ => ((i : ℝ) - v)^2) (poissonMeasure v) ∧
      (∫ i : ℕ, ((i : ℝ) - v)^2 ∂poissonMeasure v) = v := by
  have h := poisson_centered v
  constructor
  · rw [integrable_poissonMeasure_iff]
    apply h.summable.congr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ((i : ℝ) - (v : ℝ)))]
  · rw [integral_poissonMeasure]
    exact h.tsum_eq

private def test (x : State) : ℝ := if (rate x.1 : ℤ) ≤ x.2 then 1 else 0

private lemma test_bound (x : State) : |test x| ≤ 1 := by
  unfold test
  split <;> norm_num

private lemma concentration (n : ℕ) :
    pureTransition 1 test (left n) ≤ gap n ^ 2 ∧
      1 - pureTransition 1 test (right n) ≤ gap n ^ 2 := by
  have hw : (0 : ℝ) < width n := by exact_mod_cast width_pos n
  have heq : (forward n : ℝ) / (width n : ℝ) ^ 2 = gap n ^ 2 := by
    have hn : (0 : ℝ) < scale n := by unfold scale; positivity
    change (((rate n : ℝ≥0) : ℝ) / (width n : ℝ) ^ 2) = _
    rw [NNReal.coe_natCast]
    simp only [rate, width, Nat.cast_pow, gap]
    field_simp
  let q (i : ℕ) : ℝ := ((i : ℝ) - (forward n : ℝ)) ^ 2 / (width n : ℝ) ^ 2
  let μ := poissonMeasure (forward n)
  obtain ⟨hiq, hq⟩ := poisson_square (forward n)
  have hiq' : Integrable q μ := hiq.div_const _
  have hq' : (∫ i, q i ∂μ) = gap n ^ 2 := by
    rw [show q = fun i : ℕ => ((i : ℝ) - (forward n : ℝ)) ^ 2 / (width n : ℝ) ^ 2 from rfl,
      integral_div, show μ = poissonMeasure (forward n) from rfl, hq, heq]
  have hleft (i : ℕ) : test (jump (left n) i 0) ≤ q i := by
    simp only [test, jump, left, Nat.cast_zero, sub_zero]
    split
    · rename_i h
      apply (le_div_iff₀ (sq_pos_of_pos hw)).mpr
      have hh : (rate n : ℝ) ≤ -(width n : ℝ) + i := by exact_mod_cast h
      have hf : (forward n : ℝ) = rate n := NNReal.coe_natCast _
      have hle : (width n : ℝ) ≤ (i : ℝ) - forward n := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hle)
        (show 0 ≤ ((i : ℝ) - forward n) + width n by linarith)]
    · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hright (i : ℕ) : 1 - test (jump (right n) i 0) ≤ q i := by
    simp only [test, jump, right, Nat.cast_zero, sub_zero]
    split
    · simp only [sub_self]
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    · rename_i h
      simp only [sub_zero]
      apply (le_div_iff₀ (sq_pos_of_pos hw)).mpr
      have hh : (width n : ℝ) + i < (rate n : ℝ) := by
        exact_mod_cast (lt_of_not_ge h)
      have hf : (forward n : ℝ) = rate n := NNReal.coe_natCast _
      have hle : (width n : ℝ) ≤ (forward n : ℝ) - i := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hle)
        (show 0 ≤ ((forward n : ℝ) - i) + width n by linarith)]
  have hInt (x : State) : Integrable (fun i => test (jump x i 0)) μ :=
    integrable_bounded μ (fun _ => test_bound _)
  have hμ (x : State) (hx : x.1 = n) :
      pureTransition 1 test x = ∫ i, test (jump x i 0) ∂μ := by
    rw [pureTransition, hx, mul_one]
  rw [hμ _ rfl, hμ _ rfl]
  constructor
  · rw [← hq']
    exact integral_mono (hInt _) hiq' hleft
  · rw [← hq', ← show (∫ _ : ℕ, (1 : ℝ) ∂μ) = 1 from by simp [μ],
      ← integral_sub (integrable_const _) (hInt _)]
    exact integral_mono ((integrable_const _).sub (hInt _)) hiq' hright

private lemma time_one_gap (n : ℕ) :
    (1 : ℝ) / 2 ≤ |transition kernels 1 test (left n) - transition kernels 1 test (right n)| := by
  obtain ⟨hleft, hright⟩ := concentration n
  have hx := transition_perturb 1 test test_bound (left n)
  have hy := transition_perturb 1 test test_bound (right n)
  simp only [left, right, NNReal.coe_one, mul_one, backward_gap] at hx hy
  have hsmall : gap n ≤ 1 / 8 := by
    unfold gap
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by simp [scale])
  have hpos := gap_pos n
  have hsq : gap n ^ 2 ≤ (1/8 : ℝ) ^ 2 := by gcongr
  have hfour : gap n ^ 4 ≤ (1/8 : ℝ) ^ 4 := by gcongr
  have hgap := le_abs_self (transition kernels 1 test (right n) -
    transition kernels 1 test (left n))
  rw [abs_sub_comm] at hgap
  change |transition kernels 1 test (left n) - pureTransition 1 test (left n)| ≤ _ at hx
  change |transition kernels 1 test (right n) - pureTransition 1 test (right n)| ≤ _ at hy
  linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]

private lemma not_holder_at_one :
    ¬ ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧
      ∀ x y : State, |transition kernels 1 test x - transition kernels 1 test y| ≤
        C * dist x y ^ β := by
  rintro ⟨β, C, hβ, _, h⟩
  have hs : Tendsto (fun n : ℕ => (scale n : ℝ)) atTop atTop := by
    simpa [scale] using tendsto_atTop_add_const_right atTop (8 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg : Tendsto gap atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hp : Tendsto (fun n => C * gap n ^ β) atTop (𝓝 0) := by
    have hc := (Real.continuous_rpow_const hβ.le).tendsto (0 : ℝ)
    simpa [Real.zero_rpow hβ.ne'] using (hc.comp hg).const_mul C
  obtain ⟨n, hn⟩ := (hp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have he := h (left n) (right n)
  change _ ≤ C * clockDist (left n) (right n) ^ β at he
  rw [clockDist_pair] at he
  exact (not_lt_of_ge ((time_one_gap n).trans he)) hn

private lemma counterexample (h : type_of% @OMA.S_mo_356455.main) : False := by
  have hs : MarkovSemigroup kernels := by
    refine ⟨inferInstance, kernels_zero, kernels_add, ?_⟩
    intro f _ hb x
    exact transition_measurable f (fun z => le_ciSup hb z) x
  apply not_holder_at_one
  exact h State reference kernels hs kernels_reversible 1 (by norm_num) resolvent_holder
    1 (by norm_num) test (measurable_of_countable _) ⟨1, by rintro _ ⟨x, rfl⟩; exact test_bound x⟩

end

end OMA.S_mo_356455

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356455.main) :=
  OMA.S_mo_356455.counterexample
