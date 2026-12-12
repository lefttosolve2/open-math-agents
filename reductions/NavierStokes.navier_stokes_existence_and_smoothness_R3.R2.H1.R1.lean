import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2
import Mathlib

/-
# Smooth finite-radius Navier–Stokes approximants from linear Oseen theory

Reduction of NavierStokes.navier_stokes_existence_and_smoothness_R3.R2.H1.
Credit: @rautej1. The compactness and coordinate arguments build on the
parent reduction of @Ethant35, PR 264058.

Hold the averaging radius r fixed and prescribe the transporting field.
Use the weak equation first with the solution as test and then, for two
successive outputs, with their difference. An exact completed square
in an orthonormal basis and Jensen on balls give

  e_{n+1}' ≤ (M/(2ν |B_r|)) e_n,

where e is the squared L² norm of the discrepancy and M is the initial
energy. Thus e_n ≤ M (Mt/(2ν |B_r|))^n / n! on every fixed horizon.
This costs no smallness and no estimates on derivatives of the drift.
Triangular linear estimates control the jets by order, independently of
iteration count. Compactness gives a smooth limit. The L² estimate
identifies the lagged drift in its equation, and Fatou preserves the
exact initial energy bound. To extend through t = 0 we construct finite
reflection formulas of increasing order with uniformly bounded fixed
absolute moments. The two jet limits therefore glue smoothly.
No uniformity as r tends to zero is claimed.
-/

/- Factorial decay from a one-sided differential inequality. -/

open Filter Topology Set

namespace OseenPicard

lemma decrease {T : ℝ} {a : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 T, ∃ d : ℝ, HasDerivWithinAt a d (Icc 0 T) t ∧ d ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : a t ≤ a 0 := by
  choose! d hd' hn using hd
  have ha : AntitoneOn a (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs => (hd' s hs).continuousWithinAt)
      (fun s hs => (hd' s (interior_subset hs)).mono interior_subset)
      (fun s hs => hn s (interior_subset hs))
  exact ha ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

/-- No small-time assumption and no continuity assumption on the
chosen derivatives. The initial bound can be independent of time. -/
theorem factorial {e : ℕ → ℝ → ℝ} {T B L : ℝ} (hL : 0 ≤ L)
    (hB : ∀ t ∈ Icc 0 T, e 0 t ≤ B)
    (h0 : ∀ n : ℕ, e (n+1) 0 = 0)
    (hd : ∀ (n : ℕ), ∀ t ∈ Icc 0 T, ∃ d : ℝ,
      HasDerivWithinAt (e (n+1)) d (Icc 0 T) t ∧ d ≤ L * e n t) :
    ∀ n, ∀ t ∈ Icc 0 T, e n t ≤ B * (L*t)^n / (n.factorial:ℝ) := by
  intro n
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    let g (t : ℝ) := B * (L*t)^(n+1) / ((n+1).factorial:ℝ)
    have dg (t : ℝ) : HasDerivAt g (L * (B * (L*t)^n / (n.factorial:ℝ))) t := by
      have hh := ((((hasDerivAt_id' t).const_mul L).pow (n+1)).const_mul B).div_const
        ((n+1).factorial:ℝ)
      convert! hh using 1
      simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    intro t ht
    have hm : e (n+1) t - g t ≤ e (n+1) 0 - g 0 := by
      apply decrease (a := fun s => e (n+1) s - g s) (T := T) _ ht
      intro s hs
      obtain ⟨d, h, hle⟩ := hd n s hs
      exact ⟨_, h.sub (dg s).hasDerivWithinAt, sub_nonpos.mpr
        (hle.trans (mul_le_mul_of_nonneg_left (ih s hs) hL))⟩
    rw [h0 n, show g 0 = 0 by simp [g], sub_zero] at hm
    exact sub_nonpos.mp hm

theorem vanish {e : ℕ → ℝ → ℝ} {T B L : ℝ} (hL : 0 ≤ L)
    (hn : ∀ n, ∀ t ∈ Icc 0 T, 0 ≤ e n t)
    (hB : ∀ t ∈ Icc 0 T, e 0 t ≤ B)
    (h0 : ∀ n : ℕ, e (n+1) 0 = 0)
    (hd : ∀ (n : ℕ), ∀ t ∈ Icc 0 T, ∃ d : ℝ,
      HasDerivWithinAt (e (n+1)) d (Icc 0 T) t ∧ d ≤ L * e n t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => e n t) atTop (𝓝 0) := by
  have h := (Real.summable_pow_div_factorial (L*t)).tendsto_atTop_zero.const_mul B
  rw [mul_zero] at h
  refine squeeze_zero (fun n => hn n t ht) (fun n => ?_) h
  rw [← mul_div_assoc]
  exact factorial hL hB h0 hd n t ht

end OseenPicard

/- The exact L² to L∞ bound for ball averaging, including a limit criterion. -/
open Filter Topology MeasureTheory Metric Set

namespace OseenAverage

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F]

lemma on_ball {f : E → F} (hf : Continuous f) (x : E) (r : ℝ) :
    IntegrableOn f (ball x r) := by
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
    ball_subset_closedBall

theorem bound [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} (hf : Continuous f) (hi : Integrable fun y => ‖f y‖^2)
    (x : E) {r : ℝ} (hr : 0 < r) :
    ‖⨍ y in ball x r, f y‖^2 ≤
      (volume.real (ball (0 : E) r))⁻¹ * ∫ y, ‖f y‖^2 := by
  have hc : ConvexOn ℝ univ (fun z : F => ‖z‖^2) :=
    (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  have hb := hc.map_set_average_le (f := f) (by fun_prop) isClosed_univ
    (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
    (Eventually.of_forall (fun _ => mem_univ _)) (on_ball hf x r) hi.integrableOn
  refine hb.trans ?_
  rw [setAverage_eq, smul_eq_mul, Measure.addHaar_real_ball_center]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)

variable [NormedSpace ℝ F]

lemma sub {f g : E → F} (hf : Continuous f) (hg : Continuous g) (x : E) (r : ℝ) :
    (⨍ y in ball x r, f y) - (⨍ y in ball x r, g y) = ⨍ y in ball x r, f y - g y := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq,
      integral_sub (on_ball hf x r) (on_ball hg x r), smul_sub]


theorem tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {v : ι → E → F} {w : E → F} (he : Equicontinuous v)
    (hv : ∀ i, Continuous (v i)) (hw : Continuous w)
    (ht : ∀ x, Tendsto (fun i => v i x) l (𝓝 (w x)))
    (x : E) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => ⨍ y in ball x r, v i y) l (𝓝 (⨍ y in ball x r, w y)) := by
  let S := {K : Set E | IsCompact K}
  have hu : ⋃₀ S = univ := eq_univ_iff_forall.mpr fun y =>
    mem_sUnion.mpr ⟨{y}, isCompact_singleton, mem_singleton y⟩
  have h := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi (F := v) (𝔖 := S)
    (fun K hK => hK) hu (fun K _ => he.equicontinuousOn K) l w).mpr (tendsto_pi_nhds.mpr ht)
  have hc : TendstoUniformlyOn v w l (closedBall x r) :=
    UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp h _ (isCompact_closedBall x r)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc (ε/2) (by positivity)] with i hi
  rw [dist_comm, dist_eq_norm, sub hw (hv i), setAverage_eq, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos _ x hr).ne' measure_ball_lt_top.ne
  calc
    _ ≤ (volume.real (ball x r))⁻¹ * (ε/2 * volume.real (ball x r)) := by
      refine mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
        measure_ball_lt_top fun y hy => ?_) (by positivity)
      rw [← dist_eq_norm]
      exact (hi y (ball_subset_closedBall hy)).le
    _ = ε/2 := by field_simp
    _ < ε := by linarith

/-- Equicontinuity, pointwise convergence of the current iterates and L² agreement
of adjacent iterates identify the limit of the lagged transport field. -/
theorem lag [CompleteSpace F] {ι : Type*} {l : Filter ι} [l.NeBot]
    {v a : ι → E → F} {w : E → F} (he : Equicontinuous v)
    (hv : ∀ i, Continuous (v i)) (ha : ∀ i, Continuous (a i)) (hw : Continuous w)
    (ht : ∀ x, Tendsto (fun i => v i x) l (𝓝 (w x)))
    (hi : ∀ i, Integrable fun y => ‖v i y - a i y‖^2)
    (hd : Tendsto (fun i => ∫ y, ‖v i y - a i y‖^2) l (𝓝 0))
    (x : E) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => ⨍ y in ball x r, a i y) l (𝓝 (⨍ y in ball x r, w y)) := by
  let V := fun i => ⨍ y in ball x r, v i y
  let A := fun i => ⨍ y in ball x r, a i y
  have hh : Tendsto (fun i => ‖V i - A i‖^2) l (𝓝 0) := by
    have hu := hd.const_mul (volume.real (ball (0 : E) r))⁻¹
    rw [mul_zero] at hu
    refine squeeze_zero (fun i => sq_nonneg _) (fun i => ?_) hu
    unfold V A
    rw [sub (hv i) (ha i)]
    exact bound ((hv i).sub (ha i)) (hi i) x hr
  have hd' : Tendsto (fun i => V i - A i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.sqrt_sq (norm_nonneg _)] using hh.sqrt
  have h := (tendsto he hv hw ht x hr).sub hd'
  simpa only [V, sub_sub_cancel, sub_zero] using h

end OseenAverage


/- Dissipation and L² testing for the Oseen iteration. -/
open Filter Topology MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace OseenTesting

variable {E : Type*} [NormedAddCommGroup E]

/-- Absorb the transport term one coordinate at a time. The bound is
independent of dimension and uses the exact Young constant. -/
theorem absorb [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {ν : ℝ} (hν : 0 < ν) (D : E →L[ℝ] E) (x v : E) :
    2 * (⟪v, D x⟫ - ν * ∑ i, ‖D (b i)‖^2) ≤ (2*ν)⁻¹ * ‖x‖^2 * ‖v‖^2 := by
  have he : ⟪v, D x⟫ = ∑ i, ⟪b i, x⟫ * ⟪v, D (b i)⟫ := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right,
      OrthonormalBasis.repr_apply_apply]
  rw [he, ← b.sum_sq_norm_inner_right x]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := sq_nonneg ‖(2 * ν) • D (b i) - ⟪b i, x⟫ • v‖
  rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_comm v (D (b i))] at h
  rw [mul_assoc (2*ν)⁻¹, inv_mul_eq_div]
  apply (le_div_iff₀ (by positivity : 0 < 2*ν)).mpr
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem mass [InnerProductSpace ℝ E] {f : X → E} {F : Lp E 2 μ} (h : (F : X → E) =ᵐ[μ] f) :
    (∫ x, ‖f x‖^2 ∂μ) = ‖F‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem integrable {f : X → E} {F : Lp E 2 μ} (h : (F : X → E) =ᵐ[μ] f) :
    Integrable (fun x => ‖f x‖^2) μ := by
  have h2 := (Lp.memLp F).ae_eq h
  exact h2.integrable_norm_pow (p := 2) (by decide)

theorem sub_repr {f g : X → E} {F G : Lp E 2 μ} (hf : (F : X → E) =ᵐ[μ] f)
    (hg : (G : X → E) =ᵐ[μ] g) :
    (⇑(F-G) : X → E) =ᵐ[μ] fun x => f x - g x := by
  filter_upwards [Lp.coeFn_sub F G, hf, hg] with x hx hx₁ hx₂
  rw [hx, Pi.sub_apply, hx₁, hx₂]



variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A ball-averaged drift enters the derivative bound with the inverse
volume of the ball. No derivative estimate on either drift is needed. -/
theorem stress {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r)
    {w a u : E → E} {W A U : Lp E 2 (volume : Measure E)}
    (hw : Continuous w) (ha : Continuous a)
    (hW : (W : E → E) =ᵐ[volume] w) (hA : (A : E → E) =ᵐ[volume] a)
    (hU : (U : E → E) =ᵐ[volume] u)
    (D : E → E →L[ℝ] E)
    {f : E → ℝ} (hi : Integrable f)
    (hf : ∀ x, f x = ⟪u x, D x ((⨍ y in ball x r, w y) - (⨍ y in ball x r, a y))⟫ -
      ν * ∑ i, ‖D x (b i)‖^2) :
    2 * (∫ x, f x) ≤ ((2*ν)⁻¹ * (volume.real (ball (0 : E) r))⁻¹ * ‖U‖^2) * ‖W-A‖^2 := by
  let c := (2*ν)⁻¹ * ((volume.real (ball (0 : E) r))⁻¹ * ‖W-A‖^2)
  have he (x : E) : 2 * f x ≤ c * ‖u x‖^2 := by
    rw [hf]
    refine (absorb b hν _ _ _).trans ?_
    have hb := OseenAverage.bound (hw.sub ha) (integrable (sub_repr hW hA)) x hr
    simp only [Pi.sub_apply] at hb
    rw [mass (sub_repr hW hA)] at hb
    rw [OseenAverage.sub hw ha]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
  rw [← integral_const_mul]
  refine (integral_mono (hi.const_mul 2) ((integrable hU).const_mul c) he).trans_eq ?_
  rw [integral_const_mul, mass hU]
  unfold c
  ring

end OseenTesting

/- Finite reflection formulas of arbitrarily high order with bounds
uniform at every fixed lower order. This construction needs neither
an infinite system of moment equations nor interpolation estimates. -/

namespace ReflectionWeights
open Finset

/-- A signed finite family annihilating the first n moments. Its higher
moments are all positive. Doubling the nodes is the induction step. -/
lemma shell (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (b c : I → ℝ), (∀ i, 1 ≤ b i) ∧
      (∀ k < n, ∑ i, c i * (b i)^k = 0) ∧
      ∀ k ≥ n, 0 < ∑ i, c i * (b i)^k := by
  induction n with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨I, inst, b, c, hb, hz, hp⟩ := ih
    let B : I ⊕ I → ℝ := Sum.elim (fun i => 2 * b i) b
    let C : I ⊕ I → ℝ := Sum.elim c (fun i => -2^n * c i)
    have h (k : ℕ) : ∑ i, C i * (B i)^k =
        (2^k - 2^n) * ∑ i, c i * (b i)^k := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [B,C,Sum.elim_inl,Sum.elim_inr,mul_pow]
      ring
    refine ⟨I ⊕ I, inferInstance, B, C, ?_, ?_, ?_⟩
    · rintro (i | i)
      · change 1 ≤ 2 * b i
        linarith [hb i]
      · exact hb i
    · intro k hk
      rw [h]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | rfl
      · rw [hz k hl, mul_zero]
      · rw [sub_self, zero_mul]
    · intro k hk
      rw [h]
      exact mul_pos (sub_pos.mpr (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hk))
        (hp k (by omega))

/-- Correct one moment at an arbitrarily small cost in lower orders. -/
lemma correction (n : ℕ) (δ ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (b c : I → ℝ), (∀ i, 1 ≤ b i) ∧
      (∀ k < n, ∑ i, c i * (b i)^k = 0) ∧
      (∑ i, c i * (b i)^n = δ) ∧
      ∀ k < n, ∑ i, |c i| * (b i)^k ≤ ε := by
  obtain ⟨I, inst, b, c, hb, hz, hp⟩ := shell n
  let d := δ / ∑ i, c i * (b i)^n
  let A := ∑ i, |c i| * (b i)^n
  let L := max 1 (|d| * A / ε)
  have hl : 1 ≤ L := le_max_left _ _
  have hl0 : 0 < L := by linarith
  have hc : |d| * A ≤ ε * L := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp (le_max_right _ _)
  let a := fun i => L * b i
  let w := fun i => (d / L^n) * c i
  have he (k : ℕ) : ∑ i, w i * (a i)^k =
      d / L^n * L^k * ∑ i, c i * (b i)^k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold w a
    rw [mul_pow]
    ring
  refine ⟨I, inst, a, w, fun i => one_le_mul_of_one_le_of_one_le hl (hb i), ?_, ?_, ?_⟩
  · intro k hk
    rw [he, hz k hk, mul_zero]
  · rw [he, div_mul_cancel₀ _ (by positivity : L^n ≠ 0)]
    exact div_mul_cancel₀ _ (hp n le_rfl).ne'
  · intro k hk
    calc
      _ = |d| / L^n * L^k * ∑ i, |c i| * (b i)^k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold w a
        rw [abs_mul, abs_div, abs_of_pos (pow_pos hl0 n), mul_pow]
        ring
      _ ≤ |d| / L^n * L^k * A := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hb i) hk.le) (abs_nonneg _)
      _ = |d| * A * L^k / L^n := by ring
      _ ≤ ε := by
        apply (div_le_iff₀ (by positivity : 0 < L^n)).mpr
        refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ L^k)).trans ?_
        rw [mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hk) hε.le

/-- Each row reproduces the identity up to order n (exclusive)
after reflecting the last variable. In each fixed order the absolute
moments stay bounded over all rows. -/
theorem stencils :
    ∃ (I : ℕ → Type) (_ : ∀ n, Fintype (I n)) (b c : ∀ n, I n → ℝ),
      (∀ n i, 1 ≤ b n i) ∧ (∀ n, ∀ k < n, ∑ i, c n i * (-(b n i))^k = 1) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∑ i, |c n i| * (b n i)^k ≤ C := by
  let X := Σ I : Type, Fintype I × (I → ℝ) × (I → ℝ)
  let val (x : X) (k : ℕ) : ℝ :=
    let _ := x.2.1
    ∑ i : x.1, x.2.2.2 i * (x.2.2.1 i)^k
  let cost (x : X) (k : ℕ) : ℝ :=
    let _ := x.2.1
    ∑ i : x.1, |x.2.2.2 i| * (x.2.2.1 i)^k
  let pos (x : X) := ∀ i, 1 ≤ x.2.2.1 i
  have build (n : ℕ) (x : X) : ∃ y : X, (pos x → pos y) ∧
      (∀ k < n, val y k = val x k) ∧ val y n = (-1 : ℝ)^n ∧
      (∀ k < n, cost y k ≤ cost x k + (1/2:ℝ)^n) := by
    obtain ⟨J, inst', a, w, ha, hz, hn, hw⟩ :=
      correction n ((-1 : ℝ)^n - val x n) ((1/2:ℝ)^n) (by positivity)
    rcases x with ⟨I, inst, b, c⟩
    refine ⟨⟨I ⊕ J, inferInstance, Sum.elim b a, Sum.elim c w⟩, ?_, ?_, ?_, ?_⟩
    · intro h
      rintro (i | j)
      · exact h i
      · exact ha j
    · intro k hk
      simp only [val, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hz k hk, add_zero]
    · simp only [val, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hn ⊢
      rw [hn, add_sub_cancel]
    · intro k hk
      simp only [cost, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      exact add_le_add le_rfl (hw k hk)
  choose step hs using build
  let S : ℕ → X := Nat.rec (motive := fun _ => X)
    ⟨Unit, inferInstance, fun _ => 1, fun _ => 0⟩ step
  have hpos (n : ℕ) : pos (S n) := by
    induction n with
    | zero => intro i; exact le_rfl
    | succ n ih => exact (hs n (S n)).1 ih
  have hval (n : ℕ) : ∀ k < n, val (S n) k = (-1 : ℝ)^k := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | rfl
      · exact ((hs n (S n)).2.1 k hl).trans (ih k hl)
      · exact (hs k (S k)).2.2.1
  refine ⟨fun n => (S n).1, fun n => (S n).2.1, fun n => (S n).2.2.1,
    fun n => (S n).2.2.2, hpos, ?_, ?_⟩
  · intro n k hk
    let x := S n
    let _ := x.2.1
    change ∑ i, x.2.2.2 i * (-x.2.2.1 i)^k = 1
    calc
      _ = val x k * (-1:ℝ)^k := by
        dsimp only [val]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, ← mul_pow, mul_neg_one]
      _ = 1 := by rw [show val x k = _ from hval n k hk, ← mul_pow]; norm_num
  · intro k
    let B (n : ℕ) := cost (S n) k + 2 * (1/2:ℝ)^n
    let C := ∑ m ∈ range (k+2), |B m|
    have hlo (n : ℕ) (hn : n < k+2) : B n ≤ C :=
      (le_abs_self _).trans (single_le_sum (f := fun m => |B m|)
        (fun _ _ => abs_nonneg _) (mem_range.mpr hn))
    have hu (n : ℕ) : B n ≤ C := by
      induction n with
      | zero => exact hlo 0 (by omega)
      | succ n ih =>
        by_cases h : k < n
        · have hb : cost (S (n+1)) k ≤ cost (S n) k + (1/2:ℝ)^n :=
            (hs n (S n)).2.2.2 k h
          unfold B at ih ⊢
          rw [pow_succ]
          linarith
        · exact hlo (n+1) (by omega)
    refine ⟨C, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * (1/2:ℝ)^n)).trans (hu n)

end ReflectionWeights

namespace JetReflection
open Set Filter Topology MeasureTheory Metric ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A moment identity implies the full multilinear identity on mixed
spatial and time directions. -/
lemma mixed {k : ℕ} {I : Type} [Fintype I] (b c : I → ℝ)
    (hm : ∀ j ≤ k, ∑ i, c i * (-b i)^j = 1)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E × ℝ) F)
    (v : Fin k → E × ℝ) :
    (∑ i, c i • M (fun j => ((v j).1, -b i * (v j).2))) = M v := by
  let B (j : Fin k) : E × ℝ := (0, (v j).2)
  let A (j : Fin k) : E × ℝ := ((v j).1, 0)
  have he (i : I) : M (fun j => ((v j).1, -b i * (v j).2)) =
      ∑ s : Finset (Fin k), (-b i)^s.card • M (s.piecewise B A) := by
    have hu : (fun j => ((v j).1, -b i * (v j).2)) = (-b i) • B + A := by
      ext j <;> simp [B,A]
    rw [hu, M.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    have hv : s.piecewise ((-b i) • B) A =
        fun j => (if j ∈ s then -b i else (1:ℝ)) • s.piecewise B A j := by
      funext j
      by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj]
    rw [hv, M.map_smul_univ, Finset.prod_ite_mem Finset.univ s (fun _ => -b i),
      Finset.univ_inter, Finset.prod_const]
  have hv : B + A = v := by ext j <;> simp [B,A]
  have hM : M v = ∑ s : Finset (Fin k), M (s.piecewise B A) :=
    hv ▸ M.map_add_univ B A
  simp only [he, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, hM]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_smul, hm s.card (by simpa using s.card_le_univ), one_smul]

/-- The order-n row of reflections matches all jets of order strictly
less than n, with an explicit bound in every order. -/
lemma reflected {n : ℕ} {I : Type} [Fintype I] (b c : I → ℝ)
    (hp : ∀ i, 1 ≤ b i) (hm : ∀ j < n, ∑ i, c i * (-b i)^j = 1)
    {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ∃ g : E × ℝ → F, ContDiff ℝ ∞ g ∧
      (∀ k < n, ∀ z : E × ℝ, z.2 = 0 →
        iteratedFDeriv ℝ k g z = iteratedFDeriv ℝ k f z) ∧
      ∀ (k : ℕ) (C : ℝ), 0 ≤ C →
        (∀ z : E × ℝ, 0 ≤ z.2 → ‖iteratedFDeriv ℝ k f z‖ ≤ C) →
        ∀ z : E × ℝ, z.2 ≤ 0 →
          ‖iteratedFDeriv ℝ k g z‖ ≤ (∑ i, |c i| * (b i)^k) * C := by
  let L (i : I) : (E × ℝ) →L[ℝ] (E × ℝ) :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod ((-b i) • ContinuousLinearMap.snd ℝ E ℝ)
  have he (i : I) (z : E × ℝ) : L i z = (z.1, -b i * z.2) := rfl
  have hn (i : I) : ‖L i‖ ≤ b i := by
    have hi := zero_le_one.trans (hp i)
    apply ContinuousLinearMap.opNorm_le_bound _ hi
    intro z
    rw [he, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_nonneg hi]
    exact max_le ((le_max_left _ _).trans (le_mul_of_one_le_left
      (le_max_of_le_left (norm_nonneg _)) (hp i)))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hi)
  let g := fun z => ∑ i, c i • f (L i z)
  have hc : ∀ i, ContDiff ℝ ∞ (f ∘ L i) := fun i => hf.comp (L i).contDiff
  have hd (k : ℕ) (z : E × ℝ) : iteratedFDeriv ℝ k g z =
      ∑ i, c i • (iteratedFDeriv ℝ k f (L i z)).compContinuousLinearMap
        (fun _ : Fin k => L i) := by
    have hk : (k : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
    change (iteratedFDeriv ℝ k (fun y => ∑ i, (c i • (f ∘ L i)) y)) z = _
    rw [iteratedFDeriv_sum (f := fun i => c i • (f ∘ L i))
      (fun i _ => ((hc i).const_smul (c i)).of_le hk), Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_const_smul_apply ((hc i).of_le hk).contDiffAt,
      (L i).iteratedFDeriv_comp_right hf z hk]
  refine ⟨g, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun i _ => (hc i).const_smul (c i)
  · intro k hk z hz
    rw [hd]
    have hfix (i : I) : L i z = z := by rw [he]; ext <;> simp [hz]
    ext v
    rw [sum_apply]
    simp only [hfix]
    exact mixed b c (fun j hj => hm j (hj.trans_lt hk)) (iteratedFDeriv ℝ k f z) v
  · intro k C hC hb z hz
    rw [hd, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hi := zero_le_one.trans (hp i)
    have hpos : 0 ≤ (L i z).2 := by
      rw [he]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hi) hz
    rw [norm_smul, Real.norm_eq_abs, mul_assoc, mul_comm ((b i)^k)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _ |>.trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hb (L i z) hpos) (pow_le_pow_left₀ (norm_nonneg _) (hn i) k)
      (by positivity) hC

/-- A scalar cutoff turns uniform bounds on a double slab into
bounds on the upper half-space, preserving the original slab. -/
lemma cutoff {T : ℝ} (hT : 0 < T) {f : ℕ → E × ℝ → F}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z : E × ℝ, z.2 ∈ Icc 0 (2*T) →
      ‖iteratedFDeriv ℝ m (f i) z‖ ≤ C) :
    ∃ a : ℕ → E × ℝ → F, (∀ i, ContDiff ℝ ∞ (a i)) ∧
      (∀ i, EqOn (a i) (f i) (univ ×ˢ Icc 0 T)) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z : E × ℝ, 0 ≤ z.2 →
        ‖iteratedFDeriv ℝ m (a i) z‖ ≤ C := by
  let ψ : ContDiffBump (0:ℝ) := ⟨T,2*T,hT,by linarith⟩
  let P := ContinuousLinearMap.snd ℝ E ℝ
  let φ : E × ℝ → ℝ := ψ ∘ P
  have hψ : ContDiff ℝ ∞ (ψ : ℝ → ℝ) := ψ.contDiff
  have hφ : ContDiff ℝ ∞ φ := hψ.comp P.contDiff
  have hc (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : E × ℝ, ‖iteratedFDeriv ℝ k φ z‖ ≤ C := by
    have hk : (k : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
    obtain ⟨C,h⟩ := (ψ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
      (hψ.continuous_iteratedFDeriv hk)
    have hC := (norm_nonneg _).trans (h 0)
    refine ⟨C,hC,fun z => ?_⟩
    unfold φ
    rw [P.iteratedFDeriv_comp_right hψ z hk]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_mul (h _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ E ℝ)) (by positivity) hC).trans_eq (mul_one C)
  let a := fun i z => φ z • f i z
  refine ⟨a, fun i => hφ.smul (hf i), ?_, ?_⟩
  · intro i z hz
    have ho : φ z = 1 := ψ.one_of_mem_closedBall (by
      change dist z.2 0 ≤ T
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.2.1]
      exact hz.2.2)
    simp [a,ho]
  choose B hB hB' using hb
  choose D hD hD' using hc
  intro m
  let K := ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ) * D k * B (m-k)
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (by positivity) (hD k)) (hB _)
  refine ⟨K,hK,fun i z hz => ?_⟩
  rcases le_or_gt z.2 (2*T) with ht|ht
  · have hm : (m : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
    refine (norm_iteratedFDeriv_smul_le hφ (hf i) z hm).trans ?_
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul (mul_le_mul_of_nonneg_left (hD' k z) (by positivity))
        (hB' (m-k) i z ⟨hz,ht⟩) (norm_nonneg _) (mul_nonneg (by positivity) (hD k))
  · have he : a i =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds ht)] with y hy
      have hy' : 2*T < y.2 := hy
      have hzero : φ y = 0 := ψ.zero_of_le_dist (by
        change 2*T ≤ dist y.2 0
        rw [Real.dist_eq, sub_zero]
        exact hy'.le.trans (le_abs_self _))
      simp [a,hzero]
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact hK

end JetReflection

open NavierStokes OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2
open Set Filter Topology MeasureTheory Metric InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian RealInnerProductSpace

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H1_R1

/-- Smooth linear Oseen solvability for a *prescribed* transporting
field w, with its L² path and the pressure-free weak equation. The
free scalar c expresses skew symmetry of solenoidal transport against z.
This asks for no solution with w tied to the output, no estimate on
the size of that output, and no smallness condition. -/
def H1 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T r M : ℝ, 0 < T → 0 < r → 0 ≤ M →
    ∀ (w : ℝ³ → ℝ → ℝ³) (W : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)),
    (ContDiff ℝ ∞ (↿w) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ (w · t) x = 0) ∧
      (∀ k : ℕ, ∃ B : ℝ, ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T →
        ‖iteratedFDeriv ℝ k (↿w) z‖ ≤ B) ∧
      (∀ t ∈ Icc 0 T, (⇑(W t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => w x t) ∧ ‖W t‖^2 ≤ M)) →
    ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) (V : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)),
    (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
      (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 T, p 0 t = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ (v · t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T,
        derivWithin (v x ·) (Ici 0) t +
          fderiv ℝ (v · t) x (⨍ y in ball x r, w y t) =
            ν • Δ (v · t) x - gradient (p · t) x)) ∧
    (∀ t ∈ Icc 0 T,
      (⇑(V t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => v x t) ∧
      MemLp (fderiv ℝ (v · t)) 2 ∧
      ∃ D : Lp ℝ³ 2 (volume : Measure ℝ³), HasDerivWithinAt V D (Icc 0 T) t ∧
        ∀ z : ℝ³ → ℝ³, ContDiff ℝ ∞ z → (∀ x, ∇⬝ z x = 0) →
          MemLp (fderiv ℝ z) 2 →
          ∀ Z : Lp ℝ³ 2 (volume : Measure ℝ³), (Z : ℝ³ → ℝ³) =ᵐ[volume] z → ∀ c : ℝ,
            let F := fun x => ⟪v x t - c • z x,
              fderiv ℝ z x (⨍ y in ball x r, w y t)⟫ -
                ν * ∑ i, ⟪fderiv ℝ (v · t) x (stdOrthonormalBasis ℝ ℝ³ i),
                  fderiv ℝ z x (stdOrthonormalBasis ℝ ℝ³ i)⟫
            Integrable F ∧ ⟪Z, D⟫ = ∫ x, F x)

/-- A fixed-scale a priori estimate on solutions of the linear system.
Order m of velocity and orders below m of pressure need only lower
orders of the prescribed field w. Even at order zero constants can
depend on the radius and the horizon. -/
def H2 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T r M : ℝ, 0 < T → 0 < r → 0 ≤ M →
    ∀ (m : ℕ) (B : ℝ), 0 ≤ B → ∃ C : ℝ,
    ∀ (w : ℝ³ → ℝ → ℝ³) (W : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³))
      (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) (V : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)),
    (ContDiff ℝ ∞ (↿w) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ (w · t) x = 0) ∧
      (∀ k : ℕ, ∃ B : ℝ, ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T →
        ‖iteratedFDeriv ℝ k (↿w) z‖ ≤ B) ∧
      (∀ t ∈ Icc 0 T, (⇑(W t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => w x t) ∧ ‖W t‖^2 ≤ M)) →
    (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
      (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 T, p 0 t = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ (v · t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T,
        derivWithin (v x ·) (Ici 0) t +
          fderiv ℝ (v · t) x (⨍ y in ball x r, w y t) =
            ν • Δ (v · t) x - gradient (p · t) x)) →
    (∀ t ∈ Icc 0 T, (⇑(V t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => v x t) ∧ ‖V t‖^2 ≤ M) →
    (∀ j < m, ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T → ‖iteratedFDeriv ℝ j (↿w) z‖ ≤ B) →
    ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T →
      ‖iteratedFDeriv ℝ m (↿v) z‖ ≤ C ∧
      ∀ j < m, ‖iteratedFDeriv ℝ j (↿p) z‖ ≤ C

lemma slice_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℝ³ → ℝ → F} (hv : ContDiff ℝ ∞ (↿v)) (t : ℝ) :
    ContDiff ℝ ∞ (v · t) :=
  hv.comp (contDiff_id.prodMk contDiff_const)

/-- Test the weak linear equation against the solution itself. -/
lemma no_growth {T r ν : ℝ} (hν : 0 < ν)
    {w v : ℝ³ → ℝ → ℝ³} {V : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)}
    (hv : ContDiff ℝ ∞ (↿v)) (hd : ∀ x, ∀ t ∈ Icc 0 T, ∇⬝ (v · t) x = 0)
    (htest : ∀ t ∈ Icc 0 T,
      (⇑(V t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => v x t) ∧
      MemLp (fderiv ℝ (v · t)) 2 ∧
      ∃ D : Lp ℝ³ 2 (volume : Measure ℝ³), HasDerivWithinAt V D (Icc 0 T) t ∧
        ∀ z : ℝ³ → ℝ³, ContDiff ℝ ∞ z → (∀ x, ∇⬝ z x = 0) →
          MemLp (fderiv ℝ z) 2 →
          ∀ Z : Lp ℝ³ 2 (volume : Measure ℝ³), (Z : ℝ³ → ℝ³) =ᵐ[volume] z → ∀ c : ℝ,
            let F := fun x => ⟪v x t - c • z x,
              fderiv ℝ z x (⨍ y in ball x r, w y t)⟫ -
                ν * ∑ i, ⟪fderiv ℝ (v · t) x (stdOrthonormalBasis ℝ ℝ³ i),
                  fderiv ℝ z x (stdOrthonormalBasis ℝ ℝ³ i)⟫
            Integrable F ∧ ⟪Z, D⟫ = ∫ x, F x) :
    ∀ t ∈ Icc 0 T, ‖V t‖^2 ≤ ‖V 0‖^2 := by
  intro t ht
  apply OseenPicard.decrease (T := T) (a := fun s => ‖V s‖^2) _ ht
  intro s hs
  obtain ⟨he, heD, D, hD, hflux⟩ := htest s hs
  refine ⟨_, hD.norm_sq, mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_⟩
  have hh := hflux (v · s) (slice_smooth hv s) (fun x => hd x s hs) heD (V s) he 1
  rw [hh.2]
  apply integral_nonpos
  intro x
  simp only [one_smul, sub_self, inner_zero_left, zero_sub, real_inner_self_eq_norm_sq]
  exact neg_nonpos.mpr (mul_nonneg hν.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/- The weak equation for two different prescribed fields gives a
one-step differential estimate with no loss in time or iteration index. -/
set_option maxHeartbeats 1000000 in
lemma two_flows {T r ν : ℝ} (hν : 0 < ν) (hr : 0 < r)
    {w a v u : ℝ³ → ℝ → ℝ³} {W A V U : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)}
    (hw : ContDiff ℝ ∞ (↿w)) (ha : ContDiff ℝ ∞ (↿a))
    (hW : ∀ t ∈ Icc 0 T, (⇑(W t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => w x t))
    (hA : ∀ t ∈ Icc 0 T, (⇑(A t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => a x t))
    (hv : ContDiff ℝ ∞ (↿v)) (hdv : ∀ x, ∀ t ∈ Icc 0 T, ∇⬝ (v · t) x = 0)
    (hu : ContDiff ℝ ∞ (↿u)) (hdu : ∀ x, ∀ t ∈ Icc 0 T, ∇⬝ (u · t) x = 0)
    (hV : ∀ t ∈ Icc 0 T,
      (⇑(V t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => v x t) ∧
      MemLp (fderiv ℝ (v · t)) 2 ∧
      ∃ D : Lp ℝ³ 2 (volume : Measure ℝ³), HasDerivWithinAt V D (Icc 0 T) t ∧
        ∀ z : ℝ³ → ℝ³, ContDiff ℝ ∞ z → (∀ x, ∇⬝ z x = 0) →
          MemLp (fderiv ℝ z) 2 →
          ∀ Z : Lp ℝ³ 2 (volume : Measure ℝ³), (Z : ℝ³ → ℝ³) =ᵐ[volume] z → ∀ c : ℝ,
            let F := fun x => ⟪v x t - c • z x,
              fderiv ℝ z x (⨍ y in ball x r, w y t)⟫ -
                ν * ∑ i, ⟪fderiv ℝ (v · t) x (stdOrthonormalBasis ℝ ℝ³ i),
                  fderiv ℝ z x (stdOrthonormalBasis ℝ ℝ³ i)⟫
            Integrable F ∧ ⟪Z, D⟫ = ∫ x, F x)
    (hU : ∀ t ∈ Icc 0 T,
      (⇑(U t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => u x t) ∧
      MemLp (fderiv ℝ (u · t)) 2 ∧
      ∃ D : Lp ℝ³ 2 (volume : Measure ℝ³), HasDerivWithinAt U D (Icc 0 T) t ∧
        ∀ z : ℝ³ → ℝ³, ContDiff ℝ ∞ z → (∀ x, ∇⬝ z x = 0) →
          MemLp (fderiv ℝ z) 2 →
          ∀ Z : Lp ℝ³ 2 (volume : Measure ℝ³), (Z : ℝ³ → ℝ³) =ᵐ[volume] z → ∀ c : ℝ,
            let F := fun x => ⟪u x t - c • z x,
              fderiv ℝ z x (⨍ y in ball x r, a y t)⟫ -
                ν * ∑ i, ⟪fderiv ℝ (u · t) x (stdOrthonormalBasis ℝ ℝ³ i),
                  fderiv ℝ z x (stdOrthonormalBasis ℝ ℝ³ i)⟫
            Integrable F ∧ ⟪Z, D⟫ = ∫ x, F x)
    {M : ℝ} (hb : ∀ t ∈ Icc 0 T, ‖U t‖^2 ≤ M) :
    ∀ t ∈ Icc 0 T, ∃ d : ℝ,
      HasDerivWithinAt (fun s => ‖V s - U s‖^2) d (Icc 0 T) t ∧
        d ≤ ((2*ν)⁻¹ * (volume.real (ball (0 : ℝ³) r))⁻¹ * M) * ‖W t - A t‖^2 := by
  intro t ht
  obtain ⟨ve, vg, D, dD, f⟩ := hV t ht
  obtain ⟨ue, ug, C, dC, g⟩ := hU t ht
  let z := fun x => v x t - u x t
  let Z := V t - U t
  have ze : (Z : ℝ³ → ℝ³) =ᵐ[volume] z := OseenTesting.sub_repr ve ue
  have vs := slice_smooth hv t
  have us := slice_smooth hu t
  have zs : ContDiff ℝ ∞ z := vs.sub us
  have vd := vs.differentiable (by simp)
  have ud := us.differentiable (by simp)
  have zd (x) : ∇⬝ z x = 0 := by
    unfold divergence z
    rw [fderiv_fun_sub (vd x) (ud x)]
    simp only [ContinuousLinearMap.toLinearMap_sub, map_sub]
    change ∇⬝ (v · t) x - ∇⬝ (u · t) x = 0
    rw [hdv x t ht, hdu x t ht, sub_zero]
  have zf : fderiv ℝ z = fderiv ℝ (v · t) - fderiv ℝ (u · t) := by
    funext x
    exact fderiv_fun_sub (vd x) (ud x)
  have zm : MemLp (fderiv ℝ z) 2 := zf.symm ▸ vg.sub ug
  obtain ⟨hf, fe⟩ := f z zs zd zm Z ze 1
  obtain ⟨hg, ge⟩ := g z zs zd zm Z ze 0
  refine ⟨_, (dD.sub dC).norm_sq, ?_⟩
  change 2 * ⟪Z, D-C⟫ ≤ _
  rw [inner_sub_right, fe, ge, ← integral_sub hf hg]
  refine le_trans (OseenTesting.stress (stdOrthonormalBasis ℝ ℝ³) hν hr
    (slice_smooth hw t).continuous (slice_smooth ha t).continuous (hW t ht) (hA t ht)
    ue (fderiv ℝ z) (hf.sub hg) ?_) ?_
  · intro x
    have hz : v x t - z x = u x t := sub_sub_cancel _ _
    simp only [one_smul, hz, zero_smul, sub_zero, map_sub, inner_sub_right]
    rw [sub_sub_sub_comm, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [← inner_sub_left, ← real_inner_self_eq_norm_sq, zf, Pi.sub_apply,
      sub_apply]
  · gcongr
    exact hb t ht

lemma bounded_orders {X : Type} (f : ℕ → X → ℝ) (s : Set X)
    (h : ∀ k, ∃ B, ∀ x ∈ s, f k x ≤ B) :
    ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j < n, ∀ x ∈ s, f j x ≤ B := by
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨A, hA, hg⟩ := ih
    obtain ⟨B,hB⟩ := h n
    refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
    intro j hj x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact (hg j hlt x hx).trans (le_max_left _ _)
    · exact (hB x hx).trans (le_max_right _ _)

/- Iterate on the set of regular prescribed fields. A new stage belongs to
this set by energy testing and fixed-scale linear estimates. -/
set_option maxHeartbeats 1400000 in
lemma iterate (h1 : H1) (h2 : H2) {ν T r M : ℝ} (hν : 0 < ν)
    (hT : 0 < T) (hr : 0 < r) {u₀ : ℝ³ → ℝ³} (hu : InitialVelocityConditionDecay u₀)
    (hM : M = ∫ x, ‖u₀ x‖^2) :
    ∃ (w : ℕ → ℝ³ → ℝ → ℝ³) (p : ℕ → ℝ³ → ℝ → ℝ) (W : ℕ → ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)),
    w 0 = 0 ∧ W 0 = 0 ∧
    (∀ i, ContDiff ℝ ∞ (↿(w i)) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ ((w i) · t) x = 0) ∧
      (∀ k : ℕ, ∃ B : ℝ, ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T →
        ‖iteratedFDeriv ℝ k (↿(w i)) z‖ ≤ B) ∧
      (∀ t ∈ Icc 0 T, (⇑((W i) t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => (w i) x t) ∧ ‖(W i) t‖^2 ≤ M)) ∧
    ∀ i, (ContDiff ℝ ∞ (↿(w (i+1))) ∧ ContDiff ℝ ∞ (↿(p i)) ∧
      (∀ x, (w (i+1)) x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 T, (p i) 0 t = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ ((w (i+1)) · t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T,
        derivWithin ((w (i+1)) x ·) (Ici 0) t +
          fderiv ℝ ((w (i+1)) · t) x (⨍ y in ball x r, (w i) y t) =
            ν • Δ ((w (i+1)) · t) x - gradient ((p i) · t) x)) ∧
    (∀ t ∈ Icc 0 T,
      (⇑((W (i+1)) t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => (w (i+1)) x t) ∧
      MemLp (fderiv ℝ ((w (i+1)) · t)) 2 ∧
      ∃ D : Lp ℝ³ 2 (volume : Measure ℝ³), HasDerivWithinAt (W (i+1)) D (Icc 0 T) t ∧
        ∀ z : ℝ³ → ℝ³, ContDiff ℝ ∞ z → (∀ x, ∇⬝ z x = 0) →
          MemLp (fderiv ℝ z) 2 →
          ∀ Z : Lp ℝ³ 2 (volume : Measure ℝ³), (Z : ℝ³ → ℝ³) =ᵐ[volume] z → ∀ c : ℝ,
            let F := fun x => ⟪(w (i+1)) x t - c • z x,
              fderiv ℝ z x (⨍ y in ball x r, (w i) y t)⟫ -
                ν * ∑ l, ⟪fderiv ℝ ((w (i+1)) · t) x (stdOrthonormalBasis ℝ ℝ³ l),
                  fderiv ℝ z x (stdOrthonormalBasis ℝ ℝ³ l)⟫
            Integrable F ∧ ⟪Z, D⟫ = ∫ x, F x) := by
  classical
  have hm : 0 ≤ M := hM.symm ▸ integral_nonneg (fun _ => sq_nonneg _)
  let good := fun (w : ℝ³ → ℝ → ℝ³) (W : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)) =>
    ContDiff ℝ ∞ (↿w) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ (w · t) x = 0) ∧
      (∀ k : ℕ, ∃ B : ℝ, ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T →
        ‖iteratedFDeriv ℝ k (↿w) z‖ ≤ B) ∧
      (∀ t ∈ Icc 0 T, (⇑(W t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => w x t) ∧ ‖W t‖^2 ≤ M)
  let law := fun (w v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) (V : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)) =>
    (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
      (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 T, p 0 t = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ (v · t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T,
        derivWithin (v x ·) (Ici 0) t +
          fderiv ℝ (v · t) x (⨍ y in ball x r, w y t) =
            ν • Δ (v · t) x - gradient (p · t) x)) ∧
    (∀ t ∈ Icc 0 T,
      (⇑(V t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => v x t) ∧
      MemLp (fderiv ℝ (v · t)) 2 ∧
      ∃ D : Lp ℝ³ 2 (volume : Measure ℝ³), HasDerivWithinAt V D (Icc 0 T) t ∧
        ∀ z : ℝ³ → ℝ³, ContDiff ℝ ∞ z → (∀ x, ∇⬝ z x = 0) →
          MemLp (fderiv ℝ z) 2 →
          ∀ Z : Lp ℝ³ 2 (volume : Measure ℝ³), (Z : ℝ³ → ℝ³) =ᵐ[volume] z → ∀ c : ℝ,
            let F := fun x => ⟪v x t - c • z x,
              fderiv ℝ z x (⨍ y in ball x r, w y t)⟫ -
                ν * ∑ l, ⟪fderiv ℝ (v · t) x (stdOrthonormalBasis ℝ ℝ³ l),
                  fderiv ℝ z x (stdOrthonormalBasis ℝ ℝ³ l)⟫
            Integrable F ∧ ⟪Z, D⟫ = ∫ x, F x)
  let X := {z : (ℝ³ → ℝ → ℝ³) × (ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)) // good z.1 z.2}
  have nextField (x : X) : ∃ (y : X) (p : ℝ³ → ℝ → ℝ), law x.val.1 y.val.1 p y.val.2 := by
    obtain ⟨v,p,V,hclass,htest⟩ := h1 ν hν u₀ hu T r M hT hr hm x.val.1 x.val.2 x.property
    have hv := hclass.1
    have hv₀ := hclass.2.2.1
    have hd := hclass.2.2.2.2.1
    have e0 : ‖V 0‖^2 = M := by
      rw [hM, ← OseenTesting.mass (htest 0 ⟨le_rfl, hT.le⟩).1]
      simp only [hv₀]
    have hb (t) (ht : t ∈ Icc 0 T) :
        (⇑(V t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => v x t) ∧ ‖V t‖^2 ≤ M :=
      ⟨(htest t ht).1, (no_growth hν hv hd htest t ht).trans_eq e0⟩
    have hg : good v V := by
      refine ⟨hv, hd, ?_, hb⟩
      intro k
      obtain ⟨B,hB,ha⟩ := bounded_orders
        (fun j z => ‖iteratedFDeriv ℝ j (↿(x.val.1)) z‖)
        {z : ℝ³ × ℝ | z.2 ∈ Icc 0 T} x.property.2.2.1 k
      obtain ⟨C,hC⟩ := h2 ν hν u₀ hu T r M hT hr hm k B hB
      exact ⟨C, fun z hz => (hC _ _ v p V x.property hclass hb ha z hz).1⟩
    exact ⟨⟨(v,V), hg⟩, p, hclass, htest⟩
  have hz : good 0 0 := by
    refine ⟨contDiff_const, fun _ _ _ => divergence_zero _, ?_, ?_⟩
    · exact fun k => ⟨0, fun z _ => by
        change ‖iteratedFDeriv ℝ k (fun _ : ℝ³ × ℝ => (0:ℝ³)) z‖ ≤ 0
        simp⟩
    · intro t _
      exact ⟨Lp.coeFn_zero .., by simpa using hm⟩
  let start : X := ⟨(0,0), hz⟩
  choose step p hp using nextField
  let S : ℕ → X := fun n => step^[n] start
  refine ⟨fun i => (S i).val.1, fun i => p (S i), fun i => (S i).val.2,
    rfl, rfl, fun i => (S i).property, ?_⟩
  intro i
  have hs : S (i+1) = step (S i) := Function.iterate_succ_apply' step i start
  change law (S i).val.1 (S (i+1)).val.1 (p (S i)) (S (i+1)).val.2
  rw [hs]
  exact hp (S i)

set_option maxHeartbeats 1300000 in
lemma residual {ν T r M : ℝ} (hν : 0 < ν)
    (hT : 0 < T) (hr : 0 < r) (hM : 0 ≤ M) {u₀ : ℝ³ → ℝ³}
    {w : ℕ → ℝ³ → ℝ → ℝ³} {p : ℕ → ℝ³ → ℝ → ℝ} {W : ℕ → ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)}
    (good : ∀ i, ContDiff ℝ ∞ (↿(w i)) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ ((w i) · t) x = 0) ∧
      (∀ k : ℕ, ∃ B : ℝ, ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T →
        ‖iteratedFDeriv ℝ k (↿(w i)) z‖ ≤ B) ∧
      (∀ t ∈ Icc 0 T, (⇑((W i) t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => (w i) x t) ∧ ‖(W i) t‖^2 ≤ M))
    (law : ∀ i, (ContDiff ℝ ∞ (↿(w (i+1))) ∧ ContDiff ℝ ∞ (↿(p i)) ∧
      (∀ x, (w (i+1)) x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 T, (p i) 0 t = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ ((w (i+1)) · t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T,
        derivWithin ((w (i+1)) x ·) (Ici 0) t +
          fderiv ℝ ((w (i+1)) · t) x (⨍ y in ball x r, (w i) y t) =
            ν • Δ ((w (i+1)) · t) x - gradient ((p i) · t) x)) ∧
    (∀ t ∈ Icc 0 T,
      (⇑((W (i+1)) t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => (w (i+1)) x t) ∧
      MemLp (fderiv ℝ ((w (i+1)) · t)) 2 ∧
      ∃ D : Lp ℝ³ 2 (volume : Measure ℝ³), HasDerivWithinAt (W (i+1)) D (Icc 0 T) t ∧
        ∀ z : ℝ³ → ℝ³, ContDiff ℝ ∞ z → (∀ x, ∇⬝ z x = 0) →
          MemLp (fderiv ℝ z) 2 →
          ∀ Z : Lp ℝ³ 2 (volume : Measure ℝ³), (Z : ℝ³ → ℝ³) =ᵐ[volume] z → ∀ c : ℝ,
            let F := fun x => ⟪(w (i+1)) x t - c • z x,
              fderiv ℝ z x (⨍ y in ball x r, (w i) y t)⟫ -
                ν * ∑ l, ⟪fderiv ℝ ((w (i+1)) · t) x (stdOrthonormalBasis ℝ ℝ³ l),
                  fderiv ℝ z x (stdOrthonormalBasis ℝ ℝ³ l)⟫
            Integrable F ∧ ⟪Z, D⟫ = ∫ x, F x))
    (hzero : W 0 = 0) :
    ∀ t ∈ Icc 0 T, Tendsto (fun n => ∫ x, ‖w (n+1) x t - w n x t‖^2) atTop (𝓝 0) := by
  let e (i : ℕ) (s : ℝ) := ‖W (i+1) s - W i s‖^2
  let L : ℝ := (2*ν)⁻¹ * (volume.real (ball (0 : ℝ³) r))⁻¹ * M
  have hL : 0 ≤ L := by unfold L; positivity
  have hi (n : ℕ) : (⇑(W (n+1) 0) : ℝ³ → ℝ³) =ᵐ[volume] u₀ := by
    refine ((good (n+1)).2.2.2 0 ⟨le_rfl, hT.le⟩).1.trans ?_
    exact Eventually.of_forall (law n).1.2.2.1
  have h0 (n : ℕ) : e (n+1) 0 = 0 := by
    have hh : W (n+1+1) 0 = W (n+1) 0 := Lp.ext ((hi (n+1)).trans (hi n).symm)
    simp [e, hh]
  have hB (s) (hs : s ∈ Icc 0 T) : e 0 s ≤ M := by
    simpa [e, hzero] using ((good 1).2.2.2 s hs).2
  have hd (n : ℕ) : ∀ t ∈ Icc 0 T, ∃ d : ℝ,
      HasDerivWithinAt (e (n+1)) d (Icc 0 T) t ∧ d ≤ L * e n t :=
    two_flows hν hr (good (n+1)).1 (good n).1
      (fun s hs => ((good (n+1)).2.2.2 s hs).1) (fun s hs => ((good n).2.2.2 s hs).1)
      (good (n+1+1)).1 (good (n+1+1)).2.1 (good (n+1)).1 (good (n+1)).2.1
      (law (n+1)).2 (law n).2 (fun s hs => ((good (n+1)).2.2.2 s hs).2)
  intro t ht
  refine (OseenPicard.vanish (e := e) hL (fun _ _ _ => sq_nonneg _) hB h0 hd ht).congr ?_
  intro n
  exact (OseenTesting.mass (OseenTesting.sub_repr
    ((good (n+1)).2.2.2 t ht).1 ((good n).2.2.2 t ht).1)).symm

/- The lower-order dependence gives bounds independent of the number
of Picard iterations. At no stage do we take a supremum over radii. -/
set_option maxHeartbeats 1300000 in
lemma uniform_jets (h2 : H2) {ν T r M : ℝ} (hν : 0 < ν)
    (hT : 0 < T) (hr : 0 < r) (hM : 0 ≤ M) {u₀ : ℝ³ → ℝ³}
    (hu : InitialVelocityConditionDecay u₀)
    {w : ℕ → ℝ³ → ℝ → ℝ³} {p : ℕ → ℝ³ → ℝ → ℝ} {W : ℕ → ℝ → Lp ℝ³ 2 (volume : Measure ℝ³)}
    (good : ∀ i, ContDiff ℝ ∞ (↿(w i)) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ ((w i) · t) x = 0) ∧
      (∀ k : ℕ, ∃ B : ℝ, ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T →
        ‖iteratedFDeriv ℝ k (↿(w i)) z‖ ≤ B) ∧
      (∀ t ∈ Icc 0 T, (⇑((W i) t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => (w i) x t) ∧ ‖(W i) t‖^2 ≤ M))
    (law : ∀ i, (ContDiff ℝ ∞ (↿(w (i+1))) ∧ ContDiff ℝ ∞ (↿(p i)) ∧
      (∀ x, (w (i+1)) x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 T, (p i) 0 t = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ ((w (i+1)) · t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T,
        derivWithin ((w (i+1)) x ·) (Ici 0) t +
          fderiv ℝ ((w (i+1)) · t) x (⨍ y in ball x r, (w i) y t) =
            ν • Δ ((w (i+1)) · t) x - gradient ((p i) · t) x)) ∧
    (∀ t ∈ Icc 0 T,
      (⇑((W (i+1)) t) : ℝ³ → ℝ³) =ᵐ[volume] (fun x => (w (i+1)) x t) ∧
      MemLp (fderiv ℝ ((w (i+1)) · t)) 2 ∧
      ∃ D : Lp ℝ³ 2 (volume : Measure ℝ³), HasDerivWithinAt (W (i+1)) D (Icc 0 T) t ∧
        ∀ z : ℝ³ → ℝ³, ContDiff ℝ ∞ z → (∀ x, ∇⬝ z x = 0) →
          MemLp (fderiv ℝ z) 2 →
          ∀ Z : Lp ℝ³ 2 (volume : Measure ℝ³), (Z : ℝ³ → ℝ³) =ᵐ[volume] z → ∀ c : ℝ,
            let F := fun x => ⟪(w (i+1)) x t - c • z x,
              fderiv ℝ z x (⨍ y in ball x r, (w i) y t)⟫ -
                ν * ∑ l, ⟪fderiv ℝ ((w (i+1)) · t) x (stdOrthonormalBasis ℝ ℝ³ l),
                  fderiv ℝ z x (stdOrthonormalBasis ℝ ℝ³ l)⟫
            Integrable F ∧ ⟪Z, D⟫ = ∫ x, F x)) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T →
      ‖iteratedFDeriv ℝ k (↿(w (i+1))) z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ k (↿(p i)) z‖ ≤ C := by
  have boot (m : ℕ) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ j < m, ∀ z : ℝ³ × ℝ, z.2 ∈ Icc 0 T →
        ‖iteratedFDeriv ℝ j (↿(w i)) z‖ ≤ B := by
    induction m with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨B,hB,h⟩ := ih
      obtain ⟨D,hD⟩ := (good 0).2.2.1 m
      obtain ⟨C,hC⟩ := h2 ν hν u₀ hu T r M hT hr hM m B hB
      refine ⟨max B (max D C), hB.trans (le_max_left _ _), ?_⟩
      intro i j hj z hz
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact (h i j hlt z hz).trans (le_max_left _ _)
      refine le_trans ?_ (le_max_right _ _)
      cases i with
      | zero => exact (hD z hz).trans (le_max_left _ _)
      | succ i =>
        exact (hC (w i) (W i) (w (i+1)) (p i) (W (i+1))
          (good i) (law i).1 (good (i+1)).2.2.2 (h i) z hz).1.trans (le_max_right _ _)
  intro k
  obtain ⟨B,hB,h⟩ := boot (k+1)
  obtain ⟨C,hC⟩ := h2 ν hν u₀ hu T r M hT hr hM (k+1) B hB
  refine ⟨max B C, hB.trans (le_max_left _ _), ?_⟩
  intro i z hz
  have he := hC (w i) (W i) (w (i+1)) (p i) (W (i+1))
    (good i) (law i).1 (good (i+1)).2.2.2 (h i) z hz
  exact ⟨(h (i+1) k (Nat.lt_succ_self k) z hz).trans (le_max_left _ _),
    (he.2 k (Nat.lt_succ_self k)).trans (le_max_right _ _)⟩

/- Pass from a locally bounded family of jets to the jets of any
smooth extension of its limit. The derivatives on the two bounding
faces are uniquely determined even though the extension is not. -/
lemma boundary_jets {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {S : Set E} {f : ℕ → E → F} {w : E → F}
    (u : Ultrafilter ℕ) (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ (m : ℕ) (z : E), z ∈ S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ S ∩ closedBall z 1,
        ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C)
    (hw : ContDiff ℝ ∞ w) (he : EqOn w (fun z => limUnder (u : Filter ℕ) fun i => f i z) S) :
    EqOn (fderiv ℝ w) (fun z => limUnder (u : Filter ℕ) fun i => fderiv ℝ (f i) z) S := by
  intro z hz
  have ha := ((hw.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt (s := S))
  exact (hU z hz).eq ha ((jet_deriv u hS hf hb z hz).congr he (he hz))

/- The coordinate formulas for the spatial, time and Laplace derivatives
and the spatial equicontinuity proof are adapted from Ethant35, parent
reduction R2 (blob 645d0c6aca697b037d7a26d7edaf8cd018ba08bc).
Here we need both boundary faces and use a smooth extension. -/
lemma slab_limits {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (u : Ultrafilter ℕ) {f : ℕ → ℝ³ × ℝ → F}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {T : ℝ} (hT : 0 < T)
    (hb : ∀ (m : ℕ) (z : ℝ³ × ℝ), z ∈ univ ×ˢ Icc 0 T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ (univ ×ˢ Icc 0 T) ∩ closedBall z 1,
        ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C)
    {w : ℝ³ × ℝ → F} (hw : ContDiff ℝ ∞ w)
    (he : EqOn w (fun z => limUnder (u : Filter ℕ) fun i => f i z) (univ ×ˢ Icc 0 T))
    (x : ℝ³) (t : ℝ) (ht' : t ∈ Icc 0 T) :
    let l := (u : Filter ℕ)
    Tendsto (fun i => fderiv ℝ (fun y => f i (y,t)) x) l
      (𝓝 (fderiv ℝ (fun y => w (y,t)) x)) ∧
    Tendsto (fun i => derivWithin (fun s => f i (x,s)) (Ici 0) t) l
      (𝓝 (derivWithin (fun s => w (x,s)) (Ici 0) t)) ∧
    Tendsto (fun i => Δ (fun y => f i (y,t)) x) l
      (𝓝 (Δ (fun y => w (y,t)) x)) := by
  intro l
  let R := (univ : Set ℝ³) ×ˢ Icc (0 : ℝ) T
  have hR : Convex ℝ R := convex_univ.prod (convex_Icc _ _)
  have hU : UniqueDiffOn ℝ R := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hz : (x,t) ∈ R := ⟨mem_univ _, ht'⟩
  have ht := ht'.1
  let S := (univ : Set ℝ³) ×ˢ Ici (0 : ℝ)
  let D := fderiv ℝ w
  let A := fderiv ℝ D
  have hf' : ∀ i, ContDiff ℝ ∞ (fderiv ℝ (f i)) :=
    fun i => (hf i).fderiv_right (by simp)
  have hw' : ContDiff ℝ ∞ D := hw.fderiv_right (by simp)
  have hD : ∀ z ∈ S, HasFDerivWithinAt w (D z) S z :=
    fun z _ => (hw.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hA : ∀ z ∈ S, HasFDerivWithinAt D (A z) S z :=
    fun z _ => (hw'.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hdi (i) : ∀ z ∈ S, HasFDerivWithinAt (f i) (fderiv ℝ (f i) z) S z :=
    fun z _ => ((hf i).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hai (i) : ∀ z ∈ S, HasFDerivWithinAt (fderiv ℝ (f i))
      (fderiv ℝ (fderiv ℝ (f i)) z) S z :=
    fun z _ => ((hf' i).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have h₁ := boundary_jets u hR hU hf hb hw he
  have h₂ := boundary_jets u hR hU hf' (shifted_jets hb) hw' h₁
  have hd : Tendsto (fun i => fderiv ℝ (f i) (x,t)) l (𝓝 (D (x,t))) := by
    unfold D
    rw [h₁ hz]
    exact jet_limit u (shifted_jets hb) (x,t) hz
  have ha : Tendsto (fun i => fderiv ℝ (fderiv ℝ (f i)) (x,t)) l (𝓝 (A (x,t))) := by
    unfold A
    rw [h₂ hz]
    exact jet_limit u (shifted_jets (shifted_jets hb)) (x,t) hz
  refine ⟨?_, ?_, ?_⟩
  · rw [horizontal _ ht hD]
    let Q : ((ℝ³ × ℝ) →L[ℝ] F) →L[ℝ] (ℝ³ →L[ℝ] F) :=
      (ContinuousLinearMap.inl ℝ ℝ³ ℝ).precomp F
    refine ((Q.continuous.tendsto _).comp hd).congr ?_
    intro i
    rw [horizontal _ ht (hdi i)]
    rfl
  · rw [vertical _ _ ht hD]
    refine (apply_limit hd (tendsto_const_nhds (x := ((0 : ℝ³),(1 : ℝ))))).congr ?_
    intro i
    rw [vertical _ _ ht (hdi i)]
  · simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine tendsto_finsetSum _ fun j _ => ?_
    let q := stdOrthonormalBasis ℝ ℝ³ j
    rw [horizontal_two t ht hD hA x q]
    have hq : Tendsto (fun _ : ℕ => (q, (0 : ℝ))) l (𝓝 (q,0)) := tendsto_const_nhds
    refine (apply_limit (apply_limit ha hq) hq).congr ?_
    intro i
    exact (horizontal_two t ht (hdi i) (hai i) x q).symm

lemma slab_equicontinuous {T : ℝ} {f : ℕ → ℝ³ × ℝ → ℝ³}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ (m : ℕ) (z : ℝ³ × ℝ), z ∈ univ ×ˢ Icc 0 T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ (univ ×ˢ Icc 0 T) ∩ closedBall z 1,
        ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Equicontinuous (fun i (x : ℝ³) => f i (x,t)) := by
  intro x
  obtain ⟨C, _, hC⟩ := local_modulus (convex_univ.prod (convex_Icc _ _)) hf hb
    (x,t) ⟨mem_univ _, ht⟩
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have h0 : Tendsto (fun y : ℝ³ => C * ‖y-x‖) (𝓝 x) (𝓝 0) := by
    have h : Continuous (fun y : ℝ³ => C * ‖y-x‖) := by fun_prop
    simpa using h.tendsto x
  filter_upwards [h0.eventually (gt_mem_nhds hε), closedBall_mem_nhds x zero_lt_one]
    with y hy hby
  intro i
  have hd : (y,t) ∈ closedBall (x,t) 1 := by
    simpa [mem_closedBall, Prod.dist_eq] using (mem_closedBall.mp hby)
  have h := hC i (y,t) ⟨⟨mem_univ _, ht⟩, hd⟩
  rw [dist_comm, dist_eq_norm]
  apply lt_of_le_of_lt h
  simpa [Prod.norm_def] using hy

section Extension
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- If the finite approximants agree to arbitrarily high order at the
seam, the two jet limits glue to a globally smooth map. -/
lemma glue_limits (u : Ultrafilter ℕ) {s t : Set E}
    (hs : Convex ℝ s) (ht : Convex ℝ t) (cs : IsClosed s) (ct : IsClosed t)
    (hu : s ∪ t = univ) {a b : ℕ → E → F}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (ba : ∀ (m : ℕ) (x : E), x ∈ s → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ y ∈ s ∩ closedBall x 1, ‖iteratedFDeriv ℝ m (a i) y‖ ≤ C)
    (bb : ∀ (m : ℕ) (x : E), x ∈ t → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ y ∈ t ∩ closedBall x 1, ‖iteratedFDeriv ℝ m (b i) y‖ ≤ C)
    (hm : ∀ (m : ℕ) (x : E), x ∈ s ∩ t → ∀ᶠ i in (u : Filter ℕ),
      iteratedFDeriv ℝ m (a i) x = iteratedFDeriv ℝ m (b i) x)
    {w : E → F}
    (ea : EqOn w (fun z => limUnder (u : Filter ℕ) fun i => a i z) s)
    (eb : EqOn w (fun z => limUnder (u : Filter ℕ) fun i => b i z) t) :
    ContDiff ℝ ∞ w := by
  classical
  rw [contDiff_infty]
  intro n
  induction n generalizing F
  all_goals
    let A (x : E) := limUnder (u : Filter ℕ) fun i => fderiv ℝ (a i) x
    let B (x : E) := limUnder (u : Filter ℕ) fun i => fderiv ℝ (b i) x
    let D := s.piecewise A B
    have eA : EqOn D A s := by intro x hx; simp [D,hx]
    have eB : EqOn D B t := by
      intro x hx
      by_cases h : x ∈ s
      · rw [eA h]
        have hev : (fun i => fderiv ℝ (a i) x) =ᶠ[(u : Filter ℕ)] fun i => fderiv ℝ (b i) x := by
          filter_upwards [hm 1 x ⟨h,hx⟩] with i hi
          ext v
          simpa only [iteratedFDeriv_one_apply] using
            congrArg (fun M => M (fun _ : Fin 1 => v)) hi
        unfold A B limUnder
        rw [Filter.map_congr hev]
      · simp [D,h]
    have hD (x : E) : HasFDerivAt w (D x) x := by
      have ha' (hx : x ∈ s) : HasFDerivWithinAt w (D x) s x := by
        rw [eA hx]
        exact (jet_deriv u hs ha ba x hx).congr ea (ea hx)
      have hb' (hx : x ∈ t) : HasFDerivWithinAt w (D x) t x := by
        rw [eB hx]
        exact (jet_deriv u ht hb bb x hx).congr eb (eb hx)
      have hcover (y : E) : y ∈ s ∨ y ∈ t := show y ∈ s ∪ t from hu.symm ▸ mem_univ y
      by_cases hx : x ∈ s
      · by_cases hy : x ∈ t
        · have hd := (ha' hx).union (hb' hy)
          rw [hu] at hd
          exact hd.hasFDerivAt_of_univ
        · exact (ha' hx).hasFDerivAt (mem_of_superset (ct.isOpen_compl.mem_nhds hy)
            fun y h => (hcover y).resolve_right h)
      · exact (hb' ((hcover x).resolve_left hx)).hasFDerivAt
          (mem_of_superset (cs.isOpen_compl.mem_nhds hx) fun y h => (hcover y).resolve_left h)
  · rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  case succ n ih _ _ _ =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨D, ?_, hD⟩
    refine ih (fun i => (ha i).fderiv_right (by simp))
      (fun i => (hb i).fderiv_right (by simp)) (shifted_jets ba) (shifted_jets bb) ?_ eA eB
    intro m x hx
    filter_upwards [hm (m+1) x hx] with i hi
    ext v y
    have eq := congrArg (fun M => M (Fin.snoc (α := fun _ => E) v y)) hi
    simpa only [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last] using eq

/-- A common smooth extension of the limiting field across the time
boundary. Only the approximants need to be globally defined. Their
behaviour outside the doubled time interval is immaterial. -/
lemma smooth_limit {T : ℝ} (hT : 0 < T) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {f : ℕ → E × ℝ → F} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hf' : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z : E × ℝ, z.2 ∈ Icc 0 (2*T) →
      ‖iteratedFDeriv ℝ m (f i) z‖ ≤ C) :
    ∃ w : E × ℝ → F, ContDiff ℝ ∞ w ∧
      EqOn w (fun z => limUnder (u : Filter ℕ) fun i => f i z) (univ ×ˢ Icc 0 T) := by
  classical
  obtain ⟨a,ha,ea,hA⟩ := JetReflection.cutoff hT hf hf'
  obtain ⟨I, inst, b, c, hp, hm, hc⟩ := ReflectionWeights.stencils
  choose g hg eqg bg using fun n =>
    JetReflection.reflected (b n) (c n) (hp n) (hm n) (ha n)
  let s := (univ : Set E) ×ˢ Ici (0:ℝ)
  let t := (univ : Set E) ×ˢ Iic (0:ℝ)
  have st : s ∪ t = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases le_total 0 z.2 with h|h
    · exact Or.inl ⟨mem_univ _,h⟩
    · exact Or.inr ⟨mem_univ _,h⟩
  have matchjets (k : ℕ) (z : E × ℝ) (hz : z ∈ s ∩ t) :
      ∀ᶠ i in (u : Filter ℕ), iteratedFDeriv ℝ k (a i) z = iteratedFDeriv ℝ k (g i) z := by
    filter_upwards [(eventually_gt_atTop k).filter_mono hu] with i hi
    exact (eqg i k hi z (le_antisymm hz.2.2 hz.1.2)).symm
  let A (z : E × ℝ) := limUnder (u : Filter ℕ) fun i => a i z
  let G (z : E × ℝ) := limUnder (u : Filter ℕ) fun i => g i z
  let w := s.piecewise A G
  have eA : EqOn w A s := by intro z hz; simp [w,hz]
  have eG : EqOn w G t := by
    intro z hz
    by_cases h : z ∈ s
    · rw [eA h]
      have he : (fun i => a i z) =ᶠ[(u : Filter ℕ)] fun i => g i z := by
        filter_upwards [matchjets 0 z ⟨h,hz⟩] with i hi
        simpa only [iteratedFDeriv_zero_apply] using
          congrArg (fun M => M (fun _ : Fin 0 => (0 : E × ℝ))) hi
      unfold A G limUnder
      rw [Filter.map_congr he]
    · simp [w,h]
  refine ⟨w, ?_, ?_⟩
  · refine glue_limits u (convex_univ.prod (convex_Ici _)) (convex_univ.prod (convex_Iic _))
      (isClosed_univ.prod isClosed_Ici) (isClosed_univ.prod isClosed_Iic)
      st ha hg ?_ ?_ matchjets eA eG
    · intro k _ _
      obtain ⟨C,hC,h⟩ := hA k
      exact ⟨C,hC,fun i y hy => h i y hy.1.2⟩
    · intro k _ _
      obtain ⟨C,hC,h⟩ := hA k
      obtain ⟨D,hD,hd⟩ := hc k
      exact ⟨D*C,mul_nonneg hD hC,fun i y hy =>
        (bg i k C hC (h i) y hy.1.2).trans (mul_le_mul_of_nonneg_right (hd i) hC)⟩
  · intro z hz
    rw [eA (show z ∈ s from ⟨hz.1,hz.2.1⟩)]
    change limUnder (u : Filter ℕ) (fun i => a i z) = _
    rw [show (fun i => a i z) = fun i => f i z from funext fun i => ea i hz]

end Extension

open scoped ENNReal
/- Retain the exact bound at the Fatou step in the energy_limit
argument of the same parent file by Ethant35. -/
lemma energy_nonincrease {l : Filter ℕ} [l.NeBot] {v : ℕ → ℝ³ → ℝ³} {w : ℝ³ → ℝ³}
    (hc : ∀ i, Continuous (v i)) (hw : Continuous w)
    (he : Equicontinuous v) (hl : ∀ x, Tendsto (fun i => v i x) l (𝓝 (w x)))
    {M : ℝ≥0∞}
    (hb : ∀ᶠ i in l, (∫⁻ x, ENNReal.ofReal (‖v i x‖^2)) ≤ M) :
    (∫⁻ x, ENNReal.ofReal (‖w x‖^2)) ≤ M := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ³
  let J := {i | (∫⁻ x, ENNReal.ofReal (‖v i x‖^2)) ≤ M}
  let r := fun i n => v i (d n)
  have hseq : Tendsto r l (𝓝 fun n => w (d n)) :=
    tendsto_pi_nhds.mpr fun n => hl (d n)
  have hmem : (fun n => w (d n)) ∈ closure (r '' J) :=
    mem_closure_of_tendsto hseq (hb.mono fun i hi => mem_image_of_mem r (show i ∈ J from hi))
  obtain ⟨a, ha, hat⟩ := mem_closure_iff_seq_limit.mp hmem
  choose j hj hj' using ha
  have hjt : ∀ x, Tendsto (fun i => v (j i) x) atTop (𝓝 (w x)) := by
    intro x
    refine (he.comp j x).tendsto_of_mem_closure
      (hw.continuousWithinAt (s := range d) (x := x)) ?_ (hd x)
    rintro _ ⟨n, rfl⟩
    have h := tendsto_pi_nhds.mp hat n
    exact h.congr' (Eventually.of_forall fun i => congrFun (hj' i).symm n)
  let A := fun i (x : ℝ³) => ENNReal.ofReal (‖v (j i) x‖^2)
  have ha' : ∀ x, liminf (fun i => A i x) atTop = ENNReal.ofReal (‖w x‖^2) :=
    fun x => (ENNReal.tendsto_ofReal ((hjt x).norm.pow 2)).liminf_eq
  have hi : (∫⁻ x, ENNReal.ofReal (‖w x‖^2)) ≤ M := by
    have hm : ∀ i, Measurable (A i) := fun i =>
      ((hc (j i)).norm.pow 2).measurable.ennreal_ofReal
    calc
      _ = ∫⁻ x, liminf (fun i => A i x) atTop := by simp_rw [ha']
      _ ≤ liminf (fun i => ∫⁻ x, A i x) atTop := lintegral_liminf_le hm
      _ ≤ M := liminf_le_of_frequently_le (Eventually.of_forall hj).frequently
  exact hi

/- Preserve the initial energy bound for every strictly positive radius
and for any fixed time horizon, without using a smallness hypothesis. -/
set_option maxHeartbeats 2300000 in
lemma positive_radius (h1 : H1) (h2 : H2)
    {ν T r M : ℝ} (hν : 0 < ν) (hT : 0 < T) (hr : 0 < r)
    {u₀ : ℝ³ → ℝ³} (hu : InitialVelocityConditionDecay u₀)
    (hM : M = ∫ x, ‖u₀ x‖^2) :
    ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
      (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 T, p 0 t = 0) ∧
      (∀ t ∈ Icc 0 T, (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ ENNReal.ofReal M) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ∇⬝ (v · t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T,
        derivWithin (v x ·) (Ici 0) t +
          fderiv ℝ (v · t) x (⨍ y in ball x r, v y t) =
            ν • Δ (v · t) x - gradient (p · t) x) := by
  have hm : 0 ≤ M := hM.symm ▸ integral_nonneg (fun _ => sq_nonneg _)
  have h2T : 0 < 2*T := by positivity
  have wide : Icc (0:ℝ) T ⊆ Icc (0:ℝ) (2*T) := Icc_subset_Icc_right (by linarith)
  obtain ⟨w,p,W,_,hzero,good,law⟩ := iterate h1 h2 hν h2T hr hu hM
  have bd := uniform_jets h2 hν h2T hr hm hu good law
  have agree := residual hν h2T hr hm good law hzero
  let V : ℕ → ℝ³ × ℝ → ℝ³ := fun i z => w (i+1) z.1 z.2
  let P : ℕ → ℝ³ × ℝ → ℝ := fun i z => p i z.1 z.2
  let S := (univ : Set ℝ³) ×ˢ Icc (0 : ℝ) T
  have hv : ∀ i, ContDiff ℝ ∞ (V i) := fun i => (good (i+1)).1
  have hp : ∀ i, ContDiff ℝ ∞ (P i) := fun i => (law i).1.2.1
  have bv : ∀ (m : ℕ) (z : ℝ³ × ℝ), z ∈ S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ S ∩ closedBall z 1,
        ‖iteratedFDeriv ℝ m (V i) y‖ ≤ C := by
    intro m _ _
    obtain ⟨C,hC,h⟩ := bd m
    exact ⟨C,hC,fun i y hy => (h i y (wide hy.1.2)).1⟩
  have bp : ∀ (m : ℕ) (z : ℝ³ × ℝ), z ∈ S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ S ∩ closedBall z 1,
        ‖iteratedFDeriv ℝ m (P i) y‖ ≤ C := by
    intro m _ _
    obtain ⟨C,hC,h⟩ := bd m
    exact ⟨C,hC,fun i y hy => (h i y (wide hy.1.2)).2⟩
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let l := (u : Filter ℕ)
  have hl : l ≤ atTop := Ultrafilter.of_le _
  obtain ⟨v,hv',ev⟩ := smooth_limit hT u hl hv (by
    intro m
    obtain ⟨C,hC,h⟩ := bd m
    exact ⟨C,hC,fun i y hy => (h i y hy).1⟩)
  obtain ⟨q,hq',eq⟩ := smooth_limit hT u hl hp (by
    intro m
    obtain ⟨C,hC,h⟩ := bd m
    exact ⟨C,hC,fun i y hy => (h i y hy).2⟩)
  have hw (i t) : Continuous (fun x => w i x t) := (slice_smooth (good i).1 t).continuous
  have hc (t) : Continuous (fun x => v (x,t)) :=
    hv'.continuous.comp (continuous_id.prodMk continuous_const)
  have val (t) (ht : t ∈ Icc 0 T) (x) :
      Tendsto (fun i => w (i+1) x t) l (𝓝 (v (x,t))) := by
    rw [ev (show (x,t) ∈ S from ⟨mem_univ _, ht⟩)]
    exact jet_limit u bv (x,t) ⟨mem_univ _, ht⟩
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine ⟨fun x t => v (x,t), fun x t => q (x,t), hv', hq', ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact tendsto_nhds_unique (val 0 h0 x)
      (tendsto_const_nhds.congr (fun i => ((law i).1.2.2.1 x).symm))
  · intro t ht
    change q (0,t) = 0
    rw [eq (show ((0:ℝ³),t) ∈ S from ⟨mem_univ _, ht⟩)]
    exact tendsto_nhds_unique (jet_limit u bp (0,t) ⟨mem_univ _, ht⟩)
      (tendsto_const_nhds.congr (fun i => ((law i).1.2.2.2.1 t (wide ht)).symm))
  · intro t ht
    apply energy_nonincrease (fun i => hw (i+1) t) (hc t)
      (slab_equicontinuous hv bv ht) (val t ht)
    refine Eventually.of_forall fun i => ?_
    obtain ⟨hw',hb⟩ := (good (i+1)).2.2.2 t (wide ht)
    rw [← ofReal_integral_eq_lintegral_ofReal (OseenTesting.integrable hw')
      (Eventually.of_forall fun x => sq_nonneg _), OseenTesting.mass hw']
    exact ENNReal.ofReal_le_ofReal hb
  · intro x t ht
    exact trace_limit (v := fun i y => w (i+1) y t) (w := fun y => v (y,t))
      (slab_limits u hv hT bv hv' ev x t ht).1
      (Eventually.of_forall fun i => (good (i+1)).2.1 x t (wide ht))
  · intro x t ht
    obtain ⟨hDx,hDt,hΔ⟩ := slab_limits u hv hT bv hv' ev x t ht
    have hg : Tendsto (fun i => gradient (p i · t) x) l (𝓝 (gradient (fun y => q (y,t)) x)) :=
      ((toDual ℝ ℝ³).symm.continuous.tendsto _).comp (slab_limits u hp hT bp hq' eq x t ht).1
    have hA := OseenAverage.lag (v := fun i y => w (i+1) y t) (a := fun i y => w i y t)
      (slab_equicontinuous hv bv ht) (fun i => hw (i+1) t) (fun i => hw i t)
      (hc t) (val t ht) (fun i => OseenTesting.integrable (OseenTesting.sub_repr
        ((good (i+1)).2.2.2 t (wide ht)).1 ((good i).2.2.2 t (wide ht)).1))
      ((agree t (wide ht)).mono_left hl) x hr
    exact tendsto_nhds_unique_of_eventuallyEq (hDt.add (apply_limit hDx hA))
      ((tendsto_const_nhds (x := ν) |>.smul hΔ).sub hg)
      (Eventually.of_forall fun i => (law i).1.2.2.2.2.2 x t (wide ht))

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2.H1 := by
  intro h1 h2 ν hν u₀ h₀
  let M := ∫ x, ‖u₀ x‖^2
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, ?_⟩
  intro N
  obtain ⟨v,p,hv,hp,hi,hn,he,hd,hs⟩ :=
    positive_radius h1 h2 hν (T := (N:ℝ)+1) (r := 1/((N:ℝ)+1))
      (by positivity) (by positivity) h₀ (M := M) rfl
  have inc : Icc (0:ℝ) N ⊆ Icc (0:ℝ) ((N:ℝ)+1) :=
    Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one)
  exact ⟨v,p,hv,hp,hi,fun t ht => hn t (inc ht), fun t ht => he t (inc ht),
    fun x t ht => hd x t (inc ht), fun x t ht => hs x t (inc ht)⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H1_R1

