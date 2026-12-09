import OMAStatements.S_mo_324403
import Mathlib

/-!
# Proof of Weighted Green's Formula and Vanishing Normal Trace

For every dimension `d ≥ 1` and weight exponent `σ > 0`, we establish:
1. A direct `d`-dimensional weighted Hardy inequality (proved via the divergence theorem on a
   truncated radial vector field, with no spherical coordinates): for all smooth `f`,
   `∫_{B_1} ρ^σ f² dx ≤ C(σ, d) (∫_{B_1} ρ^{σ+1} f² dx + ∑_i ∫_{B_1} ρ^{σ+2} (∂_i f)² dx)`.
2. Density of global smooth functions `C^∞(ℝ^d)` in both `H¹ = L²_σ ∩ Ḣ¹_{σ+1}` and
   `H² = L²_σ ∩ Ḣ¹_{σ+1} ∩ Ḣ²_{σ+2}`, via radial dilation `x ↦ κ x` (`κ → 1⁻`) followed by
   smooth bump convolution.
3. For every `u ∈ H²`, `∇u ∈ L²_σ` and the explicit weak divergence
   `divF = ρ^{σ+1} Δu - (σ + 1) ρ^σ (x / |x|) · ∇u`
   belongs to `L²_{-σ} = L²(B_1, ρ^{-σ} dx) ⊆ L²(B_1)`, yielding both the weighted Green's
   identity `∫_{B_1} (∇u · ∇v) ρ^{σ+1} dx = -∫_{B_1} ∇ · (ρ^{σ+1} ∇u) v dx` for all `v ∈ H¹`
   and membership `ρ^{σ+1} ∇u ∈ H¹_0(B_1; ℝ^d) ⊆ H_0(div; B_1)` (vanishing normal trace on
   `∂B_1`).
-/

namespace OMA.Mo324403Proof

open OMA.S_mo_324403 MeasureTheory Filter Metric Set
open scoped BigOperators ContDiff Topology Convolution Pointwise

noncomputable section

/-! ## Section 1: Calculus of truncated weights and zero-boundary divergence theorem -/

/-- Truncated radial distance `max (r - ‖x‖) 0`. -/
private def rhoPos {d : ℕ} (r : ℝ) (x : Eucl d) : ℝ :=
  max (r - ‖x‖) 0

private lemma rhoPos_nonneg {d : ℕ} (r : ℝ) (x : Eucl d) : 0 ≤ rhoPos r x :=
  le_max_right _ _

private lemma rhoPos_eq_sub {d : ℕ} {r : ℝ} {x : Eucl d} (hx : ‖x‖ < r) :
    rhoPos r x = r - ‖x‖ :=
  max_eq_left (by linarith)

private lemma rhoPos_eq_zero {d : ℕ} {r : ℝ} {x : Eucl d} (hx : r ≤ ‖x‖) :
    rhoPos r x = 0 :=
  max_eq_right (by linarith)

private lemma rhoPos_one_eq_rho {d : ℕ} {x : Eucl d} (hx : x ∈ unitBall d) :
    rhoPos 1 x = rho x := by
  have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
  exact rhoPos_eq_sub hlt

private lemma rho_pos {d : ℕ} {x : Eucl d} (hx : x ∈ unitBall d) : 0 < rho x := by
  have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
  exact sub_pos.mpr hlt

private lemma rho_le_one {d : ℕ} (x : Eucl d) : rho x ≤ 1 := by
  unfold rho; linarith [norm_nonneg x]

private lemma three_sq_ineq (a b c : ℝ) :
    (a + b - c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]

private lemma setIntegral_add3 {d : ℕ} {s : Set (Eucl d)} {f₁ f₂ f₃ : Eucl d → ℝ}
    (h₁ : IntegrableOn f₁ s volume) (h₂ : IntegrableOn f₂ s volume)
    (h₃ : IntegrableOn f₃ s volume) :
    (∫ x in s, ((f₁ + f₂) + f₃) x) =
      (∫ x in s, f₁ x) + (∫ x in s, f₂ x) + (∫ x in s, f₃ x) := by
  have h12 : IntegrableOn (fun x => f₁ x + f₂ x) s volume := h₁.add h₂
  change (∫ x in s, (f₁ x + f₂ x) + f₃ x) = _
  rw [integral_add h12 h₃, integral_add h₁ h₂]

private lemma rpow_le_rpow_of_exponent_ge_ball {d : ℕ} {x : Eucl d} (hx : x ∈ unitBall d)
    {a b : ℝ} (hab : b ≤ a) : rho x ^ a ≤ rho x ^ b :=
  Real.rpow_le_rpow_of_exponent_ge (rho_pos hx) (rho_le_one x) hab

/-- For `α > 1`, `s ↦ (max (r - s) 0) ^ α` is everywhere differentiable on `ℝ` with derivative
`-α * (max (r - s) 0) ^ (α - 1)`. -/
private lemma hasDerivAt_max_sub_rpow (r : ℝ) {α : ℝ} (hα : 1 < α) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max (r - s) 0) ^ α) (-α * (max (r - t) 0) ^ (α - 1)) t := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  rcases lt_trichotomy t r with hlt | htr | hgt
  · have hpos : 0 < r - t := sub_pos.mpr hlt
    have hd : HasDerivAt (fun u : ℝ => (r - u) ^ α) (-α * (r - t) ^ (α - 1)) t := by
      have h1 : HasDerivAt (fun u : ℝ => r - u) (0 - 1) t :=
        (hasDerivAt_const t r).sub (hasDerivAt_id t)
      have h2 := h1.rpow_const (p := α) (Or.inl hpos.ne')
      convert h2 using 1
      ring
    have heq : (fun u : ℝ => (max (r - u) 0) ^ α) =ᶠ[nhds t] fun u : ℝ => (r - u) ^ α := by
      filter_upwards [gt_mem_nhds hlt] with u hu
      rw [max_eq_left (by linarith)]
    have hmax : max (r - t) 0 = r - t := max_eq_left hpos.le
    rw [hmax]
    exact hd.congr_of_eventuallyEq heq
  · subst htr
    have hzero : -α * (max (t - t) 0) ^ (α - 1) = 0 := by
      rw [sub_self, max_self, Real.zero_rpow hα1.ne', mul_zero]
    rw [hzero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun h : ℝ => |h| ^ (α - 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : Continuous (fun h : ℝ => |h| ^ (α - 1)) :=
        continuous_abs.rpow_const fun _ => Or.inr hα1.le
      have h0 : (|(0 : ℝ)|) ^ (α - 1) = 0 := by rw [abs_zero, Real.zero_rpow hα1.ne']
      exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    have habs_pos : 0 < |h| := abs_pos.mpr hh0
    have hval : (max (t - (t + h)) 0) = max (-h) 0 := by congr 1; ring
    have hle : max (-h) 0 ≤ |h| := max_le (neg_le_abs h) (abs_nonneg h)
    have hrpow : (max (-h) 0) ^ α ≤ |h| ^ α :=
      Real.rpow_le_rpow (le_max_right _ _) hle hα0.le
    have hnn : 0 ≤ (max (-h) 0) ^ α := Real.rpow_nonneg (le_max_right _ _) α
    simp only [smul_eq_mul, sub_self, max_self, Real.zero_rpow hα0.ne', sub_zero, hval,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg hnn]
    calc |h|⁻¹ * (max (-h) 0) ^ α
        ≤ |h|⁻¹ * |h| ^ α :=
          mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr habs_pos.le)
      _ = |h| ^ ((-1 : ℝ) + α) := by
          rw [← Real.rpow_neg_one |h|, ← Real.rpow_add habs_pos]
      _ = |h| ^ (α - 1) := by congr 1; ring
  · have hzero : -α * (max (r - t) 0) ^ (α - 1) = 0 := by
      rw [max_eq_right (by linarith), Real.zero_rpow hα1.ne', mul_zero]
    rw [hzero]
    have heq : (fun s : ℝ => (max (r - s) 0) ^ α) =ᶠ[nhds t] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hgt] with s hs
      rw [max_eq_right (by linarith), Real.zero_rpow hα0.ne']
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq

/-- Fréchet derivative of the Euclidean norm `x ↦ ‖x‖` at `x ≠ 0`. -/
private lemma hasFDerivAt_eucl_norm {d : ℕ} {x : Eucl d} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Eucl d => ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : Eucl d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')
  have hcomp : HasFDerivAt (fun y : Eucl d => Real.sqrt (‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ x)) x :=
    hsqrt.comp_hasFDerivAt x hsq
  have heq : (fun y : Eucl d => Real.sqrt (‖y‖ ^ 2)) = fun y : Eucl d => ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq, Real.sqrt_sq hpos.le, smul_smul] at hcomp
  convert hcomp using 2
  field_simp

private lemma innerSL_eBasis {d : ℕ} (x : Eucl d) (i : Fin d) :
    innerSL ℝ x (eBasis i) = x i := by
  simp [eBasis, EuclideanSpace.inner_single_right]

/-- Fréchet derivative of `y ↦ rhoPos r y ^ α` (`α > 1`) at `x ≠ 0`. -/
private lemma hasFDerivAt_rhoPos_rpow {d : ℕ} (r : ℝ) {α : ℝ} (hα : 1 < α)
    {x : Eucl d} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Eucl d => rhoPos r y ^ α)
      (((-α * rhoPos r x ^ (α - 1)) * ‖x‖⁻¹) • innerSL ℝ x) x := by
  have h1 := hasDerivAt_max_sub_rpow r hα ‖x‖
  have h2 : HasFDerivAt (fun y : Eucl d => rhoPos r y ^ α)
      ((-α * rhoPos r x ^ (α - 1)) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    h1.comp_hasFDerivAt x (hasFDerivAt_eucl_norm hx)
  rwa [smul_smul] at h2

private lemma continuous_rhoPos_rpow {d : ℕ} (r : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Continuous (fun x : Eucl d => rhoPos r x ^ α) :=
  ((continuous_const.sub continuous_norm).max continuous_const).rpow_const
    fun _ => Or.inr hα

/-- Zero-boundary divergence theorem on `ball 0 r ⊂ Eucl d` (`1 ≤ d`, `0 < r < 2`): if a
continuous vector field vanishes for `‖x‖ ≥ r` and is differentiable on `Eucl d \ {0}` with
derivative vanishing on `‖x‖ ≥ r` and integrable divergence on `ball 0 r`, then the integral of
its divergence over `ball 0 r` is zero. -/
private lemma integral_ball_div_eq_zero {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (_hr0 : 0 < r) (hr2 : r < 2)
    (F : Fin d → Eucl d → ℝ) (F' : Fin d → Eucl d → Eucl d →L[ℝ] ℝ)
    (hcont : ∀ i : Fin d, Continuous (F i))
    (hsupp : ∀ i : Fin d, ∀ x : Eucl d, r ≤ ‖x‖ → F i x = 0)
    (hsupp' : ∀ i : Fin d, ∀ x : Eucl d, r ≤ ‖x‖ → F' i x = 0)
    (hderiv : ∀ x : Eucl d, x ≠ 0 → ∀ i : Fin d, HasFDerivAt (F i) (F' i x) x)
    (hint : IntegrableOn (fun x : Eucl d => ∑ i : Fin d, F' i x (eBasis i))
      (ball 0 r) volume) :
    (∫ x in ball 0 r, ∑ i : Fin d, F' i x (eBasis i)) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let L : (Fin (n + 1) → ℝ) →L[ℝ] Eucl (n + 1) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap
  let a : Fin (n + 1) → ℝ := fun _ => (-2 : ℝ)
  let b : Fin (n + 1) → ℝ := fun _ => (2 : ℝ)
  have hle : a ≤ b := fun _ => by norm_num [a, b]
  let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i y => F i (L y)
  let g' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun i y => (F' i (L y)).comp L
  have hLe : ∀ i : Fin (n + 1), L (Pi.single i (1 : ℝ)) = eBasis i := by
    intro i; ext j; simp [L, eBasis]
  have hdiv_eq : ∀ y : Fin (n + 1) → ℝ,
      (∑ i : Fin (n + 1), g' i y (Pi.single i 1)) =
        ∑ i : Fin (n + 1), F' i (L y) (eBasis i) := by
    intro y; refine Finset.sum_congr rfl fun i _ => ?_
    simp [g', hLe i]
  have hball_sub : L ⁻¹' ball (0 : Eucl (n + 1)) r ⊆ Set.Icc a b := by
    intro y hy
    have hyr : ‖L y‖ < r := by simpa using hy
    constructor <;> intro i
    · have : |y i| ≤ ‖L y‖ := by
        have h1 : (y i) ^ 2 ≤ ‖L y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (fun j _ => sq_nonneg ‖(L y) j‖) (Finset.mem_univ i)
            |>.trans_eq' (by simp [L])
        exact abs_le_of_sq_le_sq h1 (norm_nonneg _)
      simp only [a]; linarith [(abs_le.mp this).1]
    · have h1 : (y i) ^ 2 ≤ ‖L y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖(L y) j‖) (Finset.mem_univ i)
          |>.trans_eq' (by simp [L])
      have this : |y i| ≤ ‖L y‖ := abs_le_of_sq_le_sq h1 (norm_nonneg _)
      simp only [b]; linarith [(abs_le.mp this).2]
  have hmp : MeasurePreserving (fun y : Fin (n + 1) → ℝ => L y) volume volume :=
    PiLp.volume_preserving_toLp (Fin (n + 1))
  have hdiv_zero_off : ∀ x : Eucl (n + 1), x ∉ ball (0 : Eucl (n + 1)) r →
      (∑ i : Fin (n + 1), F' i x (eBasis i)) = 0 := by
    intro x hx
    have hrx : r ≤ ‖x‖ := by simpa [not_lt] using hx
    exact Finset.sum_eq_zero fun i _ => by simp [hsupp' i x hrx]
  have hint_all : Integrable (fun x : Eucl (n + 1) => ∑ i : Fin (n + 1), F' i x (eBasis i))
      volume := by
    have heq : (fun x : Eucl (n + 1) => ∑ i : Fin (n + 1), F' i x (eBasis i)) =
        (ball (0 : Eucl (n + 1)) r).indicator
          (fun x => ∑ i : Fin (n + 1), F' i x (eBasis i)) := by
      ext x
      by_cases hx : x ∈ ball (0 : Eucl (n + 1)) r
      · simp [hx]
      · simp [hx, hdiv_zero_off x hx]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_ball).mpr hint
  have hint_pi : Integrable (fun y : Fin (n + 1) → ℝ =>
      ∑ i : Fin (n + 1), g' i y (Pi.single i 1)) volume := by
    have := hmp.integrable_comp_of_integrable hint_all
    simpa only [Function.comp_def, hdiv_eq] using this
  have hdiv_thm := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    a b hle g g' {(0 : Fin (n + 1) → ℝ)} (Set.countable_singleton 0)
    (fun i => ((hcont i).comp L.continuous).continuousOn)
    (fun y hy i => by
      have hy0 : y ≠ 0 := fun h => hy.2 (by simp [h])
      have hLy0 : L y ≠ 0 := fun h => hy0 ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.injective
        (by simpa [L] using h))
      exact (hderiv (L y) hLy0 i).comp y L.hasFDerivAt)
    hint_pi.integrableOn
  have hface : ∀ i : Fin (n + 1), ∀ z : Fin n → ℝ,
      g i (i.insertNth (b i) z) = 0 ∧ g i (i.insertNth (a i) z) = 0 := by
    intro i z
    have hnorm_ge : ∀ c : ℝ, |c| = 2 → r ≤ ‖L (i.insertNth c z)‖ := by
      intro c hc
      have hsq : (2 : ℝ) ^ 2 ≤ ‖L (i.insertNth c z)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hmem := Finset.single_le_sum
          (fun j _ => sq_nonneg ‖(L (i.insertNth c z)) j‖) (Finset.mem_univ i)
        have hval : ‖(L (i.insertNth c z)) i‖ ^ 2 = (2 : ℝ) ^ 2 := by
          simp [L, Real.norm_eq_abs, hc]
        linarith
      have h2le : (2 : ℝ) ≤ ‖L (i.insertNth c z)‖ := by
        nlinarith [norm_nonneg (L (i.insertNth c z))]
      linarith
    exact ⟨hsupp i _ (hnorm_ge (b i) (by norm_num [b])),
      hsupp i _ (hnorm_ge (a i) (by norm_num [a]))⟩
  have hrhs0 : (∫ y in Set.Icc a b, ∑ i : Fin (n + 1), g' i y (Pi.single i 1)) = 0 := by
    rw [hdiv_thm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [(hface i _).1, (hface i _).2]
  have hall_eq : (∫ x in ball (0 : Eucl (n + 1)) r, ∑ i : Fin (n + 1), F' i x (eBasis i)) =
      ∫ y in Set.Icc a b, ∑ i : Fin (n + 1), g' i y (Pi.single i 1) := by
    have h1 : (∫ x in ball (0 : Eucl (n + 1)) r, ∑ i : Fin (n + 1), F' i x (eBasis i)) =
        ∫ x : Eucl (n + 1), ∑ i : Fin (n + 1), F' i x (eBasis i) := by
      rw [← integral_indicator measurableSet_ball]
      congr 1; ext x
      by_cases hx : x ∈ ball (0 : Eucl (n + 1)) r
      · simp [hx]
      · simp [hx, hdiv_zero_off x hx]
    have h2 : (∫ y : Fin (n + 1) → ℝ, ∑ i : Fin (n + 1), g' i y (Pi.single i 1)) =
        ∫ x : Eucl (n + 1), ∑ i : Fin (n + 1), F' i x (eBasis i) := by
      simp_rw [hdiv_eq]
      exact hmp.integral_comp
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
        (fun x => ∑ i : Fin (n + 1), F' i x (eBasis i))
    have h3 : (∫ y in Set.Icc a b, ∑ i : Fin (n + 1), g' i y (Pi.single i 1)) =
        ∫ y : Fin (n + 1) → ℝ, ∑ i : Fin (n + 1), g' i y (Pi.single i 1) := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext y
      by_cases hy : y ∈ Set.Icc a b
      · simp [hy]
      · have hnot : L y ∉ ball (0 : Eucl (n + 1)) r := fun hb => hy (hball_sub hb)
        simp [hy, hdiv_eq, hdiv_zero_off (L y) hnot]
    rw [h1, ← h2, h3]
  exact hall_eq.trans hrhs0

/-! ## Section 2: Direct `d`-dimensional weighted Hardy inequality -/

/-- Explicit `C¹` radial cutoff `0` on `(-∞, 1/4]`, cubic Hermite on `(1/4, 3/4)`, `1` on
`[3/4, ∞)`. -/
private def radialChi (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 0
  else if t < 3 / 4 then (2 * t - 1 / 2) ^ 2 * (3 - 2 * (2 * t - 1 / 2))
  else 1

private def radialChiDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 0
  else if t < 3 / 4 then 12 * (2 * t - 1 / 2) * (1 - (2 * t - 1 / 2))
  else 0

private lemma radialChi_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : radialChi t = 0 :=
  if_pos ht

private lemma radialChi_eq_one {t : ℝ} (ht : 3 / 4 ≤ t) : radialChi t = 1 := by
  unfold radialChi
  rw [if_neg (by linarith), if_neg (by linarith)]

private lemma radialChi_bounds (t : ℝ) : 0 ≤ radialChi t ∧ radialChi t ≤ 1 := by
  unfold radialChi
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · have hs0 : 0 ≤ 2 * t - 1 / 2 := by linarith
    have hs1 : 2 * t - 1 / 2 ≤ 1 := by linarith
    refine ⟨by nlinarith, ?_⟩
    have : 1 - (2 * t - 1 / 2) ^ 2 * (3 - 2 * (2 * t - 1 / 2)) =
        (1 - (2 * t - 1 / 2)) ^ 2 * (1 + 2 * (2 * t - 1 / 2)) := by ring
    nlinarith
  · exact ⟨zero_le_one, le_rfl⟩

private lemma radialChiDeriv_bounds (t : ℝ) :
    0 ≤ radialChiDeriv t ∧ radialChiDeriv t ≤ 3 := by
  unfold radialChiDeriv
  split_ifs with h1 h2
  · exact ⟨le_rfl, by norm_num⟩
  · have hs0 : 0 ≤ 2 * t - 1 / 2 := by linarith
    have hs1 : 2 * t - 1 / 2 ≤ 1 := by linarith
    refine ⟨by nlinarith, ?_⟩
    have : 3 - 12 * (2 * t - 1 / 2) * (1 - (2 * t - 1 / 2)) =
        3 * (2 * (2 * t - 1 / 2) - 1) ^ 2 := by ring
    nlinarith
  · exact ⟨le_rfl, by norm_num⟩

private lemma hasDerivAt_radialChi (t : ℝ) :
    HasDerivAt radialChi (radialChiDeriv t) t := by
  let p : ℝ → ℝ := fun s => (2 * s - 1 / 2) ^ 2 * (3 - 2 * (2 * s - 1 / 2))
  let p' : ℝ → ℝ := fun s => 12 * (2 * s - 1 / 2) * (1 - (2 * s - 1 / 2))
  have hp : ∀ s : ℝ, HasDerivAt p (p' s) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => 2 * u - 1 / 2) (2 * 1) s :=
      ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (1 / 2 : ℝ)
    have h2 := h1.pow 2
    have h3 : HasDerivAt (fun u : ℝ => 3 - 2 * (2 * u - 1 / 2)) (0 - 2 * (2 * 1)) s :=
      (hasDerivAt_const s (3 : ℝ)).sub (h1.const_mul (2 : ℝ))
    have h4 := h2.mul h3
    refine h4.congr_deriv ?_
    dsimp [p']; ring
  by_cases hlt1 : t < 1 / 4
  · have hd0 : radialChiDeriv t = 0 := if_pos hlt1.le
    rw [hd0]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt1] with s hs
    exact radialChi_eq_zero hs.le
  · by_cases heq1 : t = 1 / 4
    · subst heq1
      have hd0 : radialChiDeriv (1 / 4) = 0 := if_pos le_rfl
      rw [hd0, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun h : ℝ => 12 * |h|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        have hc : Continuous (fun h : ℝ => 12 * |h|) := continuous_const.mul continuous_abs
        have h0 : 12 * |(0 : ℝ)| = 0 := by norm_num
        exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))]
        with h hh hball
      have hh0 : h ≠ 0 := hh
      have habs : |h| < 1 / 2 := by simpa [Real.dist_eq] using hball
      rw [radialChi_eq_zero le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hpos : h ≤ 0
      · rw [radialChi_eq_zero (by linarith), abs_zero, mul_zero]; positivity
      · push Not at hpos
        have hval' : radialChi (1 / 4 + h) = 4 * h ^ 2 * (3 - 4 * h) := by
          unfold radialChi
          rw [if_neg (by linarith), if_pos (by linarith [(abs_lt.mp habs).2])]
          ring
        rw [hval', abs_of_pos hpos, abs_of_nonneg (by nlinarith [(abs_lt.mp habs).2])]
        have hle : 4 * h ^ 2 * (3 - 4 * h) ≤ 12 * h ^ 2 := by nlinarith
        calc h⁻¹ * (4 * h ^ 2 * (3 - 4 * h))
            ≤ h⁻¹ * (12 * h ^ 2) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          _ = 12 * h := by field_simp
    · have hgt1 : 1 / 4 < t := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq1)
      by_cases hlt3 : t < 3 / 4
      · have hd : radialChiDeriv t = p' t := by
          unfold radialChiDeriv; rw [if_neg (by linarith), if_pos hlt3]
        rw [hd]
        refine (hp t).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds hgt1, gt_mem_nhds hlt3] with s hs1 hs2
        unfold radialChi; rw [if_neg (by linarith), if_pos hs2]
      · by_cases heq3 : t = 3 / 4
        · subst heq3
          have hd0 : radialChiDeriv (3 / 4) = 0 := by
            unfold radialChiDeriv; rw [if_neg (by norm_num), if_neg (by norm_num)]
          rw [hd0, hasDerivAt_iff_tendsto_slope_zero]
          have hlim : Tendsto (fun h : ℝ => 12 * |h|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
            have hc : Continuous (fun h : ℝ => 12 * |h|) := continuous_const.mul continuous_abs
            have h0 : 12 * |(0 : ℝ)| = 0 := by norm_num
            exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
          refine squeeze_zero_norm' ?_ hlim
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))]
            with h hh hball
          have habs : |h| < 1 / 2 := by simpa [Real.dist_eq] using hball
          rw [radialChi_eq_one le_rfl, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          by_cases hnn : 0 ≤ h
          · rw [radialChi_eq_one (by linarith), sub_self, abs_zero, mul_zero]; positivity
          · push Not at hnn
            have hval : radialChi (3 / 4 + h) - 1 = -4 * h ^ 2 * (3 + 4 * h) := by
              unfold radialChi
              rw [if_neg (by linarith [(abs_lt.mp habs).1]), if_pos (by linarith)]
              ring
            have h34 : 0 ≤ 3 + 4 * h := by linarith [(abs_lt.mp habs).1]
            have habs_val : |radialChi (3 / 4 + h) - 1| = 4 * h ^ 2 * (3 + 4 * h) := by
              rw [hval]
              have : -4 * h ^ 2 * (3 + 4 * h) = -(4 * h ^ 2 * (3 + 4 * h)) := by ring
              rw [this, abs_neg, abs_of_nonneg (by positivity)]
            rw [habs_val, abs_of_neg hnn]
            have hle : 4 * h ^ 2 * (3 + 4 * h) ≤ 12 * (-h) ^ 2 := by nlinarith
            calc (-h)⁻¹ * (4 * h ^ 2 * (3 + 4 * h))
                ≤ (-h)⁻¹ * (12 * (-h) ^ 2) :=
                  mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by linarith))
              _ = 12 * (-h) := by
                  have hne : -h ≠ 0 := by linarith
                  field_simp
        · have hgt3 : 3 / 4 < t := lt_of_le_of_ne (not_lt.mp hlt3) (Ne.symm heq3)
          have hd0 : radialChiDeriv t = 0 := by
            unfold radialChiDeriv; rw [if_neg (by linarith), if_neg (by linarith)]
          rw [hd0]
          refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds hgt3] with s hs
          exact radialChi_eq_one hs.le

private lemma continuous_radialChi : Continuous radialChi :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radialChi t).continuousAt

private lemma continuous_radialChiDeriv : Continuous radialChiDeriv := by
  have hmid : Continuous (fun s : ℝ => 12 * (2 * s - 1 / 2) * (1 - (2 * s - 1 / 2))) := by
    continuity
  have h34 : Continuous (fun s : ℝ =>
      if s ≤ 3 / 4 then 12 * (2 * s - 1 / 2) * (1 - (2 * s - 1 / 2)) else 0) :=
    Continuous.if_le hmid continuous_const continuous_id continuous_const
      fun s hs => by rw [hs]; norm_num
  have hall : Continuous (fun s : ℝ =>
      if s ≤ 1 / 4 then 0
      else if s ≤ 3 / 4 then 12 * (2 * s - 1 / 2) * (1 - (2 * s - 1 / 2)) else 0) :=
    Continuous.if_le continuous_const h34 continuous_id continuous_const
      fun s hs => by rw [hs]; norm_num
  refine hall.congr fun s => ?_
  unfold radialChiDeriv
  by_cases h1 : s ≤ 1 / 4
  · rw [if_pos h1, if_pos h1]
  · simp only [if_neg h1]
    by_cases h2 : s < 3 / 4
    · rw [if_pos h2.le, if_pos h2]
    · by_cases h3 : s = 3 / 4
      · subst h3; norm_num
      · have hgt : ¬(s ≤ 3 / 4) := fun h => h3 (le_antisymm h (not_lt.mp h2))
        rw [if_neg hgt, if_neg h2]

/-- Explicit constant in the weighted Hardy inequality on `B_1 ⊂ ℝ^d` for `σ > 0`. -/
private def hardyConst (σ : ℝ) (d : ℕ) : ℝ :=
  4 + (8 * (d : ℝ) + 72 * (d : ℝ) ^ 2 / (σ + 1)) / (σ + 1) + 8 * (d : ℝ) / (σ + 1) ^ 2

private lemma hardyConst_pos {σ : ℝ} (hσ : 0 < σ) (d : ℕ) : 0 < hardyConst σ d := by
  unfold hardyConst; positivity

/-- Weighted Hardy inequality on `B_1 ⊂ ℝ^d` (`d ≥ 1`, `σ > 0`) for smooth functions `f`:
`∫_{B_1} ρ^σ f² ≤ C(σ, d) (∫_{B_1} ρ^{σ+1} f² + ∑_i ∫_{B_1} ρ^{σ+2} (∂_i f)²)`. -/
private noncomputable def uDirFn {d : ℕ} (i : Fin d) (x : Eucl d) : ℝ :=
  if x = 0 then 0 else x.ofLp i * ‖x‖⁻¹

private noncomputable def uDirDeriv {d : ℕ} (i : Fin d) (x : Eucl d) : Eucl d →L[ℝ] ℝ :=
  if x = 0 then 0
  else ‖x‖⁻¹ • EuclideanSpace.proj i - (x.ofLp i * (‖x‖ ^ 3)⁻¹) • innerSL ℝ x

private lemma hasFDerivAt_uDirFn {d : ℕ} {x : Eucl d} (hx : x ≠ 0) (i : Fin d) :
    HasFDerivAt (uDirFn i) (uDirDeriv i x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpi : HasFDerivAt (fun y : Eucl d => y.ofLp i)
      (EuclideanSpace.proj i : Eucl d →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : Eucl d →L[ℝ] ℝ).hasFDerivAt
  have hinv : HasFDerivAt (fun y : Eucl d => ‖y‖⁻¹) ((-(‖x‖ ^ 3)⁻¹) • innerSL ℝ x) x := by
    have h1 := (hasDerivAt_inv hnx.ne').comp_hasFDerivAt x (hasFDerivAt_eucl_norm hx)
    refine h1.congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]
    have hne : ‖x‖ ≠ 0 := hnx.ne'
    field_simp
  have hprod := hpi.mul hinv
  have heq : (fun y : Eucl d => y.ofLp i * ‖y‖⁻¹) =ᶠ[nhds x] uDirFn i := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [uDirFn, hy]
  refine (hprod.congr_of_eventuallyEq heq.symm).congr_fderiv ?_
  simp only [uDirDeriv, if_neg hx]
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, neg_mul, mul_neg]
  have hne : ‖x‖ ≠ 0 := hnx.ne'
  field_simp; ring

private lemma weighted_hardy_smooth {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ)
    (f : Eucl d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∫ x in unitBall d, rho x ^ σ * (f x) ^ 2) ≤
      hardyConst σ d *
        ((∫ x in unitBall d, rho x ^ (σ + 1) * (f x) ^ 2) +
          ∑ i : Fin d, ∫ x in unitBall d,
            rho x ^ (σ + 2) * (fderiv ℝ f x (eBasis i)) ^ 2) := by
  have hσ1 : 1 < σ + 1 := by linarith
  have hσ1_pos : 0 < σ + 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let g : Eucl d → ℝ := fun x => radialChi ‖x‖ * f x
  let g' : Eucl d → Eucl d →L[ℝ] ℝ := fun x =>
    if x = 0 then 0
    else f x • ((radialChiDeriv ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) + radialChi ‖x‖ • fderiv ℝ f x
  have hg_cont : Continuous g := (continuous_radialChi.comp continuous_norm).mul hf.continuous
  have hg_deriv : ∀ x : Eucl d, x ≠ 0 → HasFDerivAt g (g' x) x := by
    intro x hx
    have hc : HasFDerivAt (fun y : Eucl d => radialChi ‖y‖)
        ((radialChiDeriv ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
      have h0 := (hasDerivAt_radialChi ‖x‖).comp_hasFDerivAt x (hasFDerivAt_eucl_norm hx)
      rw [smul_smul] at h0; exact h0
    have hfd : HasFDerivAt f (fderiv ℝ f x) x :=
      (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hmul := hc.mul hfd
    simp only [g', if_neg hx]
    refine hmul.congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  let uDir : Fin d → Eucl d → ℝ := fun i x => if x = 0 then 0 else x.ofLp i * ‖x‖⁻¹
  let uDir' : Fin d → Eucl d → (Eucl d →L[ℝ] ℝ) := fun i x =>
    if x = 0 then 0
    else ‖x‖⁻¹ • EuclideanSpace.proj i - (x.ofLp i * (‖x‖ ^ 3)⁻¹) • innerSL ℝ x
  have huDir_deriv : ∀ x : Eucl d, x ≠ 0 → ∀ i : Fin d, HasFDerivAt (uDir i) (uDir' i x) x :=
    fun x hx i => hasFDerivAt_uDirFn hx i
  let F : Fin d → Eucl d → ℝ := fun i x =>
    rhoPos 1 x ^ (σ + 1) * (g x) ^ 2 * uDir i x
  let w' : Eucl d → Eucl d →L[ℝ] ℝ := fun x =>
    if x = 0 then 0
    else ((-(σ + 1) * rhoPos 1 x ^ σ) * ‖x‖⁻¹) • innerSL ℝ x
  let F' : Fin d → Eucl d → Eucl d →L[ℝ] ℝ := fun i x =>
    if 1 ≤ ‖x‖ then 0
    else if x = 0 then 0
    else ((g x) ^ 2 * uDir i x) • w' x +
      (rhoPos 1 x ^ (σ + 1) * uDir i x * (2 * g x)) • g' x +
      (rhoPos 1 x ^ (σ + 1) * (g x) ^ 2) • uDir' i x
  have hF_cont : ∀ i : Fin d, Continuous (F i) := by
    intro i
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst hx
      have heq : F i =ᶠ[nhds (0 : Eucl d)] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Eucl d) (by norm_num : (0 : ℝ) < 1 / 4)]
          with y hy
        have hyn : ‖y‖ ≤ 1 / 4 := le_of_lt (by simpa using hy)
        simp [F, g, radialChi_eq_zero hyn]
      exact (continuousAt_const.congr heq.symm)
    · have hu : ContinuousAt (uDir i) x := (huDir_deriv x hx i).continuousAt
      exact (((continuous_rhoPos_rpow 1 (by linarith)).continuousAt.mul
        (hg_cont.pow 2).continuousAt).mul hu)
  have hF_supp : ∀ i : Fin d, ∀ x : Eucl d, 1 ≤ ‖x‖ → F i x = 0 := by
    intro i x hx
    simp [F, rhoPos_eq_zero hx, Real.zero_rpow hσ1_pos.ne']
  have hF'_supp : ∀ i : Fin d, ∀ x : Eucl d, 1 ≤ ‖x‖ → F' i x = 0 := by
    intro i x hx; simp [F', hx]
  have hF_deriv : ∀ x : Eucl d, x ≠ 0 → ∀ i : Fin d, HasFDerivAt (F i) (F' i x) x := by
    intro x hx i
    have hw : HasFDerivAt (fun y : Eucl d => rhoPos 1 y ^ (σ + 1)) (w' x) x := by
      have := hasFDerivAt_rhoPos_rpow 1 hσ1 hx
      simpa [w', if_neg hx, add_sub_cancel_right] using this
    have hg2 : HasFDerivAt (fun y : Eucl d => (g y) ^ 2) ((2 * g x) • g' x) x := by
      simpa using (hg_deriv x hx).pow 2
    have h12 := hw.mul hg2
    have h123 := h12.mul (huDir_deriv x hx i)
    have hlin : F' i x =
        ((g x) ^ 2 * uDir i x) • w' x +
          (rhoPos 1 x ^ (σ + 1) * uDir i x * (2 * g x)) • g' x +
          (rhoPos 1 x ^ (σ + 1) * (g x) ^ 2) • uDir' i x := by
      by_cases hx1 : 1 ≤ ‖x‖
      · simp [F', hx1, w', if_neg hx, rhoPos_eq_zero hx1, Real.zero_rpow hσ.ne',
          Real.zero_rpow hσ1_pos.ne']
      · simp [F', hx1, hx]
    rw [hlin]
    refine h123.congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hsum_u : ∀ x : Eucl d, x ≠ 0 → (∑ i : Fin d, (x i) ^ 2) = ‖x‖ ^ 2 := by
    intro x _; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hdiv_formula : ∀ x ∈ unitBall d,
      (∑ i : Fin d, F' i x (eBasis i)) =
        if x = 0 then 0
        else -(σ + 1) * rho x ^ σ * (g x) ^ 2 +
          rho x ^ (σ + 1) * (g x) ^ 2 * (((d : ℝ) - 1) * ‖x‖⁻¹) +
          2 * rho x ^ (σ + 1) * g x * (∑ i : Fin d, uDir i x * g' x (eBasis i)) := by
    intro x hx
    have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
    have hnot1 : ¬(1 ≤ ‖x‖) := not_le.mpr hlt
    by_cases hx0 : x = 0
    · simp [F', hx0]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hne : ‖x‖ ≠ 0 := hpos.ne'
      have hrho : rhoPos 1 x = rho x := rhoPos_one_eq_rho hx
      have hsum1 : (∑ i : Fin d, uDir i x * w' x (eBasis i)) = -(σ + 1) * rho x ^ σ := by
        have : ∀ i : Fin d, uDir i x * w' x (eBasis i) =
            -(σ + 1) * rho x ^ σ * (‖x‖ ^ 2)⁻¹ * (x i) ^ 2 := by
          intro i
          simp only [uDir, w', if_neg hx0, smul_apply, innerSL_eBasis, smul_eq_mul, hrho]
          field_simp
        simp_rw [this, ← Finset.mul_sum, hsum_u x hx0]
        field_simp
      have hsum3 : (∑ i : Fin d, uDir' i x (eBasis i)) = ((d : ℝ) - 1) * ‖x‖⁻¹ := by
        have : ∀ i : Fin d, uDir' i x (eBasis i) =
            ‖x‖⁻¹ - (‖x‖ ^ 3)⁻¹ * (x i) ^ 2 := by
          intro i
          have hp1 : (EuclideanSpace.proj i : Eucl d →L[ℝ] ℝ) (eBasis i) = 1 := by simp [eBasis]
          simp only [uDir', if_neg hx0, sub_apply, smul_apply,
            hp1, innerSL_eBasis, smul_eq_mul]
          ring
        simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, hsum_u x hx0]
        field_simp
      simp only [F', if_neg hnot1, if_neg hx0, hrho, add_apply,
        smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      have ht1 : (∑ i : Fin d, (g x) ^ 2 * uDir i x * w' x (eBasis i)) =
          -(σ + 1) * rho x ^ σ * (g x) ^ 2 := by
        have : (∑ i : Fin d, (g x) ^ 2 * uDir i x * w' x (eBasis i)) =
            (g x) ^ 2 * ∑ i : Fin d, uDir i x * w' x (eBasis i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hsum1]; ring
      have ht2 : (∑ i : Fin d, rho x ^ (σ + 1) * uDir i x * (2 * g x) * g' x (eBasis i)) =
          2 * rho x ^ (σ + 1) * g x * ∑ i : Fin d, uDir i x * g' x (eBasis i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have ht3 : (∑ i : Fin d, rho x ^ (σ + 1) * (g x) ^ 2 * uDir' i x (eBasis i)) =
          rho x ^ (σ + 1) * (g x) ^ 2 * (((d : ℝ) - 1) * ‖x‖⁻¹) := by
        have : (∑ i : Fin d, rho x ^ (σ + 1) * (g x) ^ 2 * uDir' i x (eBasis i)) =
            (rho x ^ (σ + 1) * (g x) ^ 2) * ∑ i : Fin d, uDir' i x (eBasis i) :=
          (Finset.mul_sum _ _ _).symm
        rw [this, hsum3]
      rw [ht1, ht2, ht3]; ring
  -- Continuity and boundedness on `closedBall 0 1` yield integrability of every term on `B_1`.
  have hK : IsCompact (closedBall (0 : Eucl d) 1) := isCompact_closedBall 0 1
  have hint_cont : ∀ h : Eucl d → ℝ, ContinuousOn h (closedBall 0 1) →
      IntegrableOn h (unitBall d) volume := fun h hh =>
    (hh.integrableOn_compact hK).mono_set ball_subset_closedBall
  have hcont_rho : ∀ α : ℝ, 0 ≤ α → ContinuousOn (fun x : Eucl d => rho x ^ α) (closedBall 0 1) :=
    fun α hα => (continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
      Or.inr hα
  have hint_t1 : IntegrableOn (fun x : Eucl d => rho x ^ σ * (g x) ^ 2) (unitBall d) volume :=
    hint_cont _ ((hcont_rho σ hσ.le).mul (hg_cont.pow 2).continuousOn)
  have hint_f0 : IntegrableOn (fun x : Eucl d => rho x ^ σ * (f x) ^ 2) (unitBall d) volume :=
    hint_cont _ ((hcont_rho σ hσ.le).mul (hf.continuous.pow 2).continuousOn)
  have hint_f1 : IntegrableOn (fun x : Eucl d => rho x ^ (σ + 1) * (f x) ^ 2)
      (unitBall d) volume :=
    hint_cont _ ((hcont_rho (σ + 1) (by linarith)).mul (hf.continuous.pow 2).continuousOn)
  have hcont_df : ∀ i : Fin d, Continuous (fun x : Eucl d => fderiv ℝ f x (eBasis i)) :=
    fun i => (hf.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
      1 ≤ (⊤ : ℕ∞))).continuous.clm_apply continuous_const
  have hint_df : ∀ i : Fin d, IntegrableOn
      (fun x : Eucl d => rho x ^ (σ + 2) * (fderiv ℝ f x (eBasis i)) ^ 2) (unitBall d) volume :=
    fun i => hint_cont _ ((hcont_rho (σ + 2) (by linarith)).mul ((hcont_df i).pow 2).continuousOn)

  have hcont_div : ContinuousOn
      (fun x : Eucl d =>
        -(σ + 1) * rhoPos 1 x ^ σ * (g x) ^ 2 +
          (if x = 0 then 0 else rhoPos 1 x ^ (σ + 1) * (g x) ^ 2 * (((d : ℝ) - 1) * ‖x‖⁻¹)) +
          2 * rhoPos 1 x ^ (σ + 1) * g x *
            ∑ i : Fin d, uDir i x * g' x (eBasis i)) (closedBall 0 1) := by
    refine ((Continuous.continuousOn ?_).add ?_).add ?_
    · exact (continuous_const.mul (continuous_rhoPos_rpow 1 hσ.le)).mul (hg_cont.pow 2)
    · intro x _
      refine ContinuousAt.continuousWithinAt ?_
      by_cases hx0 : x = 0
      · subst hx0
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Metric.ball_mem_nhds (0 : Eucl d) (by norm_num : (0 : ℝ) < 1 / 4)]
          with y hy
        have hyn : ‖y‖ ≤ 1 / 4 := le_of_lt (by simpa using hy)
        by_cases hy0 : y = 0 <;> simp [hy0, g, radialChi_eq_zero hyn]
      · have hca : ContinuousAt (fun y : Eucl d =>
            rhoPos 1 y ^ (σ + 1) * (g y) ^ 2 * (((d : ℝ) - 1) * ‖y‖⁻¹)) x :=
          ((continuous_rhoPos_rpow 1 (by linarith)).continuousAt.mul
            (hg_cont.pow 2).continuousAt).mul
            (continuousAt_const.mul
              (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx0)))
        refine hca.congr ?_
        filter_upwards [compl_singleton_mem_nhds hx0] with y hy
        simp [show y ≠ 0 from hy]
    · intro x _
      refine ContinuousAt.continuousWithinAt ?_
      by_cases hx0 : x = 0
      · subst hx0
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Metric.ball_mem_nhds (0 : Eucl d) (by norm_num : (0 : ℝ) < 1 / 4)]
          with y hy
        have hyn : ‖y‖ ≤ 1 / 4 := le_of_lt (by simpa using hy)
        simp [g, radialChi_eq_zero hyn]
      · have hsum_c : ContinuousAt
            (fun y : Eucl d => ∑ i : Fin d, uDir i y * g' y (eBasis i)) x := by
          change Tendsto _ _ _; refine tendsto_finsetSum _ fun i _ => ?_
          have hu : ContinuousAt (uDir i) x := (huDir_deriv x hx0 i).continuousAt
          have hg'i : ContinuousAt (fun y : Eucl d => g' y (eBasis i)) x := by
            have hc0 : ContinuousAt (fun y : Eucl d =>
                f y * (radialChiDeriv ‖y‖ * ‖y‖⁻¹ * y i) +
                  radialChi ‖y‖ * fderiv ℝ f y (eBasis i)) x :=
              (hf.continuous.continuousAt.mul
                (((continuous_radialChiDeriv.comp continuous_norm).continuousAt.mul
                  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx0))).mul
                  ((EuclideanSpace.proj i : Eucl d →L[ℝ] ℝ).continuous.continuousAt))).add
                ((continuous_radialChi.comp continuous_norm).continuousAt.mul
                  (hcont_df i).continuousAt)
            refine hc0.congr ?_
            filter_upwards [compl_singleton_mem_nhds hx0] with y hy
            simp [g', show y ≠ 0 from hy, innerSL_eBasis, smul_eq_mul, mul_assoc]
          exact hu.mul hg'i
        exact (((continuous_const.mul (continuous_rhoPos_rpow 1 (by linarith))).mul
          hg_cont).continuousAt).mul hsum_c
  have hdiv_eq_ball : Set.EqOn (fun x : Eucl d => ∑ i : Fin d, F' i x (eBasis i))
      (fun x : Eucl d =>
        -(σ + 1) * rhoPos 1 x ^ σ * (g x) ^ 2 +
          (if x = 0 then 0 else rhoPos 1 x ^ (σ + 1) * (g x) ^ 2 * (((d : ℝ) - 1) * ‖x‖⁻¹)) +
          2 * rhoPos 1 x ^ (σ + 1) * g x *
            ∑ i : Fin d, uDir i x * g' x (eBasis i)) (unitBall d) := by
    intro x hx
    dsimp only; rw [hdiv_formula x hx]; simp_rw [rhoPos_one_eq_rho hx]
    by_cases hx0 : x = 0
    · subst hx0; simp [g, radialChi_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    · simp [hx0]
  have hint_div : IntegrableOn (fun x : Eucl d => ∑ i : Fin d, F' i x (eBasis i))
      (unitBall d) volume :=
    (hint_cont _ hcont_div).congr_fun hdiv_eq_ball.symm measurableSet_ball
  have hzero : (∫ x in unitBall d, ∑ i : Fin d, F' i x (eBasis i)) = 0 :=
    integral_ball_div_eq_zero hd zero_lt_one (by norm_num) F F'
      hF_cont hF_supp hF'_supp hF_deriv hint_div
  -- Pointwise upper bound on the tail terms yields the weighted Hardy bound for `g`.
  have hpt : ∀ x ∈ unitBall d,
      ((σ + 1) / 2) * (rho x ^ σ * (g x) ^ 2) ≤
        -(∑ i : Fin d, F' i x (eBasis i)) +
          (4 * (d : ℝ) + 36 * (d : ℝ) ^ 2 / (σ + 1)) * (rho x ^ (σ + 1) * (f x) ^ 2) +
          (4 * (d : ℝ) / (σ + 1)) *
            ∑ i : Fin d, rho x ^ (σ + 2) * (fderiv ℝ f x (eBasis i)) ^ 2 := by
    intro x hx
    have hrp : 0 < rho x := rho_pos hx
    rw [hdiv_formula x hx]
    by_cases hsmall : ‖x‖ ≤ 1 / 4
    · have hgx : g x = 0 := by simp [g, radialChi_eq_zero hsmall]
      have hterm1 : 0 ≤ (4 * (d : ℝ) + 36 * (d : ℝ) ^ 2 / (σ + 1)) *
          (rho x ^ (σ + 1) * (f x) ^ 2) := by positivity
      have hterm2 : 0 ≤ (4 * (d : ℝ) / (σ + 1)) *
          ∑ i : Fin d, rho x ^ (σ + 2) * (fderiv ℝ f x (eBasis i)) ^ 2 :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg hrp.le _) (sq_nonneg _))
      by_cases hx0 : x = 0
      · simp only [if_pos hx0, hgx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, neg_zero, zero_add]
        linarith
      · simp only [if_neg hx0, hgx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_mul, add_zero, neg_zero, zero_add]
        linarith
    · push Not at hsmall
      have hx0 : x ≠ 0 := fun h => by simp [h] at hsmall; linarith
      rw [if_neg hx0]
      have hinv4 : ‖x‖⁻¹ ≤ 4 := by
        rw [← one_div]; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hmid_le : rho x ^ (σ + 1) * (g x) ^ 2 * (((d : ℝ) - 1) * ‖x‖⁻¹) ≤
          4 * (d : ℝ) * (rho x ^ (σ + 1) * (f x) ^ 2) := by
        have hchi := radialChi_bounds ‖x‖
        have hg2 : (g x) ^ 2 ≤ (f x) ^ 2 := by
          dsimp [g]; rw [mul_pow]
          have hc2 : radialChi ‖x‖ ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (f x)]
        have hd1 : ((d : ℝ) - 1) * ‖x‖⁻¹ ≤ 4 * (d : ℝ) := by
          have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
          nlinarith [inv_nonneg.mpr (norm_nonneg x)]
        have hr1_nn : 0 ≤ rho x ^ (σ + 1) := Real.rpow_nonneg hrp.le _
        calc rho x ^ (σ + 1) * (g x) ^ 2 * (((d : ℝ) - 1) * ‖x‖⁻¹)
            ≤ rho x ^ (σ + 1) * (g x) ^ 2 * (4 * (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hd1 (by positivity)
          _ ≤ rho x ^ (σ + 1) * (f x) ^ 2 * (4 * (d : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hg2 hr1_nn) (by positivity)
          _ = 4 * (d : ℝ) * (rho x ^ (σ + 1) * (f x) ^ 2) := by ring
      have hcross : ∀ i : Fin d,
          2 * rho x ^ (σ + 1) * g x * (uDir i x * g' x (eBasis i)) ≤
            ((σ + 1) / (2 * (d : ℝ))) * (rho x ^ σ * (g x) ^ 2) +
              (2 * (d : ℝ) / (σ + 1)) * (rho x ^ (σ + 2) * (g' x (eBasis i)) ^ 2) := by
        intro i
        have hu1 : (uDir i x) ^ 2 ≤ 1 := by
          simp only [uDir, if_neg hx0, mul_pow, inv_pow]
          have hxi : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [← hsum_u x hx0]
            exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          have hpos2 : 0 < ‖x‖ ^ 2 := by positivity
          exact (mul_inv_le_iff₀ hpos2).mpr (by linarith)
        have hrprod : rho x ^ σ * rho x ^ (σ + 2) = (rho x ^ (σ + 1)) ^ 2 := by
          rw [← Real.rpow_add hrp, ← Real.rpow_natCast, ← Real.rpow_mul hrp.le]
          congr 1; push_cast; ring
        set ε : ℝ := (σ + 1) / (2 * (d : ℝ))
        have hε : 0 < ε := by positivity
        have hεinv : ε⁻¹ = 2 * (d : ℝ) / (σ + 1) := by dsimp [ε]; rw [inv_div]
        have hr0 : 0 ≤ rho x ^ σ := Real.rpow_nonneg hrp.le _
        have hr2 : 0 ≤ rho x ^ (σ + 2) := Real.rpow_nonneg hrp.le _
        have hamgm : 0 ≤ (Real.sqrt ε * (Real.sqrt (rho x ^ σ) * g x) -
            (Real.sqrt ε)⁻¹ * (Real.sqrt (rho x ^ (σ + 2)) *
              (uDir i x * g' x (eBasis i)))) ^ 2 := sq_nonneg _
        have hsq_exp :
            ε * (rho x ^ σ * (g x) ^ 2) +
              ε⁻¹ * (rho x ^ (σ + 2) * ((uDir i x) ^ 2 * (g' x (eBasis i)) ^ 2)) -
              2 * rho x ^ (σ + 1) * g x * (uDir i x * g' x (eBasis i)) =
            (Real.sqrt ε * (Real.sqrt (rho x ^ σ) * g x) -
              (Real.sqrt ε)⁻¹ * (Real.sqrt (rho x ^ (σ + 2)) *
                (uDir i x * g' x (eBasis i)))) ^ 2 := by
          have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
          have hsr : Real.sqrt (rho x ^ σ) * Real.sqrt (rho x ^ (σ + 2)) = rho x ^ (σ + 1) := by
            rw [← Real.sqrt_mul hr0, hrprod, Real.sqrt_sq (Real.rpow_nonneg hrp.le _)]
          calc ε * (rho x ^ σ * (g x) ^ 2) +
                ε⁻¹ * (rho x ^ (σ + 2) * ((uDir i x) ^ 2 * (g' x (eBasis i)) ^ 2)) -
                2 * rho x ^ (σ + 1) * g x * (uDir i x * g' x (eBasis i))
              = (Real.sqrt ε) ^ 2 * ((Real.sqrt (rho x ^ σ)) ^ 2 * (g x) ^ 2) +
                ((Real.sqrt ε) ^ 2)⁻¹ * ((Real.sqrt (rho x ^ (σ + 2))) ^ 2 *
                  ((uDir i x) ^ 2 * (g' x (eBasis i)) ^ 2)) -
                2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) *
                  (Real.sqrt (rho x ^ σ) * Real.sqrt (rho x ^ (σ + 2))) *
                  g x * (uDir i x * g' x (eBasis i)) := by
                  rw [Real.sq_sqrt hε.le, Real.sq_sqrt hr0, Real.sq_sqrt hr2,
                    mul_inv_cancel₀ hsε, mul_one, hsr]
            _ = _ := by rw [← inv_pow]; ring
        have hstep1 : 2 * rho x ^ (σ + 1) * g x * (uDir i x * g' x (eBasis i)) ≤
            ε * (rho x ^ σ * (g x) ^ 2) +
              ε⁻¹ * (rho x ^ (σ + 2) * ((uDir i x) ^ 2 * (g' x (eBasis i)) ^ 2)) := by
          linarith
        have hstep2 : (uDir i x) ^ 2 * (g' x (eBasis i)) ^ 2 ≤ (g' x (eBasis i)) ^ 2 := by
          nlinarith [sq_nonneg (g' x (eBasis i))]
        rw [← hεinv]
        exact hstep1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          hstep2 hr2) (inv_pos.mpr hε).le))
      have hg'_sq : ∀ i : Fin d,
          rho x ^ (σ + 2) * (g' x (eBasis i)) ^ 2 ≤
            18 * (rho x ^ (σ + 1) * (f x) ^ 2) +
              2 * (rho x ^ (σ + 2) * (fderiv ℝ f x (eBasis i)) ^ 2) := by
        intro i
        have hcd := radialChiDeriv_bounds ‖x‖
        have hc := radialChi_bounds ‖x‖
        have hxi : |x i| ≤ ‖x‖ := by
          have : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [← hsum_u x hx0]
            exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          simpa using abs_le_of_sq_le_sq this (norm_nonneg x)
        have hval : g' x (eBasis i) =
            f x * (radialChiDeriv ‖x‖ * (x i * ‖x‖⁻¹)) +
              radialChi ‖x‖ * fderiv ℝ f x (eBasis i) := by
          simp only [g', if_neg hx0, add_apply, smul_apply, innerSL_eBasis, smul_eq_mul]; ring
        have h2sq : (g' x (eBasis i)) ^ 2 ≤
            2 * (f x * (radialChiDeriv ‖x‖ * (x i * ‖x‖⁻¹))) ^ 2 +
              2 * (radialChi ‖x‖ * fderiv ℝ f x (eBasis i)) ^ 2 := by
          rw [hval]
          nlinarith [sq_nonneg (f x * (radialChiDeriv ‖x‖ * (x i * ‖x‖⁻¹)) -
            radialChi ‖x‖ * fderiv ℝ f x (eBasis i))]
        have hxu : (x i * ‖x‖⁻¹) ^ 2 ≤ 1 := by
          have hpos : 0 < ‖x‖ := by linarith
          rw [mul_pow, inv_pow]
          have hsqi : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxi 2
          exact (mul_inv_le_iff₀ (pow_pos hpos 2)).mpr (by linarith)
        have hcd9 : (radialChiDeriv ‖x‖ * (x i * ‖x‖⁻¹)) ^ 2 ≤ 9 := by
          rw [mul_pow]
          have h9 : (radialChiDeriv ‖x‖) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ hcd.1 hcd.2 2
          exact (mul_le_mul h9 hxu (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
        have hc1 : (radialChi ‖x‖) ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ hc.1 hc.2 2
        have hcomb : (g' x (eBasis i)) ^ 2 ≤
            18 * (f x) ^ 2 + 2 * (fderiv ℝ f x (eBasis i)) ^ 2 := by
          have ha : (f x * (radialChiDeriv ‖x‖ * (x i * ‖x‖⁻¹))) ^ 2 ≤ 9 * (f x) ^ 2 := by
            rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right hcd9 (sq_nonneg _)
          have hb : (radialChi ‖x‖ * fderiv ℝ f x (eBasis i)) ^ 2 ≤
              (fderiv ℝ f x (eBasis i)) ^ 2 :=
            by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hc1
          linarith
        have hr21 : rho x ^ (σ + 2) ≤ rho x ^ (σ + 1) :=
          rpow_le_rpow_of_exponent_ge_ball hx (by linarith)
        have hr2_nn : 0 ≤ rho x ^ (σ + 2) := Real.rpow_nonneg hrp.le _
        calc rho x ^ (σ + 2) * (g' x (eBasis i)) ^ 2
            ≤ rho x ^ (σ + 2) * (18 * (f x) ^ 2 + 2 * (fderiv ℝ f x (eBasis i)) ^ 2) :=
              mul_le_mul_of_nonneg_left hcomb hr2_nn
          _ = 18 * (rho x ^ (σ + 2) * (f x) ^ 2) +
              2 * (rho x ^ (σ + 2) * (fderiv ℝ f x (eBasis i)) ^ 2) := by ring
          _ ≤ 18 * (rho x ^ (σ + 1) * (f x) ^ 2) +
              2 * (rho x ^ (σ + 2) * (fderiv ℝ f x (eBasis i)) ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hr21 (sq_nonneg _)) (by norm_num)) le_rfl
      have hcross_sum :
          2 * rho x ^ (σ + 1) * g x * (∑ i : Fin d, uDir i x * g' x (eBasis i)) ≤
            ((σ + 1) / 2) * (rho x ^ σ * (g x) ^ 2) +
              (36 * (d : ℝ) ^ 2 / (σ + 1)) * (rho x ^ (σ + 1) * (f x) ^ 2) +
              (4 * (d : ℝ) / (σ + 1)) *
                ∑ i : Fin d, rho x ^ (σ + 2) * (fderiv ℝ f x (eBasis i)) ^ 2 := by
        rw [Finset.mul_sum]
        have hs1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun i _ =>
          (hcross i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg'_sq i) (by
            positivity)))
        refine hs1.trans_eq ?_
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hsne : σ + 1 ≠ 0 := hσ1_pos.ne'
        field_simp
        ring
      linarith
  have hint_rhs : IntegrableOn
      (fun x : Eucl d =>
        -(∑ i : Fin d, F' i x (eBasis i)) +
          (4 * (d : ℝ) + 36 * (d : ℝ) ^ 2 / (σ + 1)) * (rho x ^ (σ + 1) * (f x) ^ 2) +
          (4 * (d : ℝ) / (σ + 1)) *
            ∑ i : Fin d, rho x ^ (σ + 2) * (fderiv ℝ f x (eBasis i)) ^ 2)
      (unitBall d) volume :=
    (hint_div.neg.add (hint_f1.const_mul _)).add
      ((integrable_finsetSum _ fun i _ => hint_df i).const_mul _)
  have hint_g_ineq := setIntegral_mono_on (hint_t1.const_mul _) hint_rhs measurableSet_ball hpt
  rw [integral_const_mul] at hint_g_ineq
  rw [integral_add (show IntegrableOn (fun x : Eucl d => -(∑ i : Fin d, F' i x (eBasis i)) +
          (4 * (d : ℝ) + 36 * (d : ℝ) ^ 2 / (σ + 1)) * (rho x ^ (σ + 1) * (f x) ^ 2))
          (unitBall d) volume from hint_div.neg.add (hint_f1.const_mul _))
        ((integrable_finsetSum _ fun i _ => hint_df i).const_mul _),
      integral_add (show IntegrableOn (fun x : Eucl d => -(∑ i : Fin d,
        F' i x (eBasis i))) (unitBall d) volume from hint_div.neg) (hint_f1.const_mul _),
      integral_neg, hzero, neg_zero, zero_add,
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => hint_df i] at hint_g_ineq
  -- Combine interior (`‖x‖ < 3/4`, where `ρ(x) ≥ 1/4`) and boundary shell (`3/4 ≤ ‖x‖`, `f = g`).
  have hf_split : ∀ x ∈ unitBall d,
      rho x ^ σ * (f x) ^ 2 ≤ 4 * (rho x ^ (σ + 1) * (f x) ^ 2) + rho x ^ σ * (g x) ^ 2 := by
    intro x hx
    have hrp : 0 < rho x := rho_pos hx
    by_cases h34 : 3 / 4 ≤ ‖x‖
    · have hgx : g x = f x := by simp [g, radialChi_eq_one h34]
      have : 0 ≤ 4 * (rho x ^ (σ + 1) * (f x) ^ 2) := by positivity
      rw [hgx]; linarith
    · have hr14 : 1 / 4 ≤ rho x := by unfold rho; linarith
      have hrpow : rho x ^ (σ + 1) = rho x ^ σ * rho x := Real.rpow_add_one hrp.ne' σ
      have h4 : rho x ^ σ ≤ 4 * rho x ^ (σ + 1) := by
        rw [hrpow]; nlinarith [Real.rpow_nonneg hrp.le σ]
      have hg_nn : 0 ≤ rho x ^ σ * (g x) ^ 2 := by positivity
      nlinarith [sq_nonneg (f x)]
  have hf_int := setIntegral_mono_on hint_f0 ((hint_f1.const_mul 4).add hint_t1)
    measurableSet_ball hf_split
  dsimp only [Pi.add_apply] at hf_int
  rw [integral_add (hint_f1.const_mul 4) hint_t1, integral_const_mul] at hf_int
  set I0 := ∫ x in unitBall d, rho x ^ σ * (f x) ^ 2
  set Ig := ∫ x in unitBall d, rho x ^ σ * (g x) ^ 2
  set I1 := ∫ x in unitBall d, rho x ^ (σ + 1) * (f x) ^ 2
  set I2 := ∑ i : Fin d, ∫ x in unitBall d, rho x ^ (σ + 2) * (fderiv ℝ f x (eBasis i)) ^ 2
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_ball fun x hx =>
    mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _)
  have hI2_nn : 0 ≤ I2 := Finset.sum_nonneg fun i _ =>
    setIntegral_nonneg measurableSet_ball fun x hx =>
      mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _)
  have hIg_le : Ig ≤
      ((8 * (d : ℝ) + 72 * (d : ℝ) ^ 2 / (σ + 1)) / (σ + 1)) * I1 +
        (8 * (d : ℝ) / (σ + 1) ^ 2) * I2 := by
    have h2 : Ig ≤ (2 / (σ + 1)) * (((σ + 1) / 2) * Ig) := by
      have hsne : σ + 1 ≠ 0 := hσ1_pos.ne'
      field_simp; exact le_rfl
    have h3 : (2 / (σ + 1)) * (((σ + 1) / 2) * Ig) ≤
        (2 / (σ + 1)) * ((4 * (d : ℝ) + 36 * (d : ℝ) ^ 2 / (σ + 1)) * I1 +
          (4 * (d : ℝ) / (σ + 1)) * I2) :=
      mul_le_mul_of_nonneg_left hint_g_ineq (by positivity)
    refine (h2.trans h3).trans_eq ?_
    have hsne : σ + 1 ≠ 0 := hσ1_pos.ne'
    field_simp; ring
  have hcomb : I0 ≤
      (4 + (8 * (d : ℝ) + 72 * (d : ℝ) ^ 2 / (σ + 1)) / (σ + 1)) * I1 +
        (8 * (d : ℝ) / (σ + 1) ^ 2) * I2 := by linarith
  refine hcomb.trans ?_
  unfold hardyConst
  have hc1 : 0 ≤ 4 + (8 * (d : ℝ) + 72 * (d : ℝ) ^ 2 / (σ + 1)) / (σ + 1) := by positivity
  have hc2 : 0 ≤ 8 * (d : ℝ) / (σ + 1) ^ 2 := by positivity
  nlinarith

/-! ## Section 3: Smooth bump mollification and smooth density in `H¹` and `H²` -/

/-- Normalized smooth radial bump `ψ_η ∈ C^∞_c(ball 0 η)` of integral `1` (for `η > 0`). -/
private def stdBump {d : ℕ} (η : ℝ) (hη : 0 < η) : ContDiffBump (0 : Eucl d) :=
  ⟨η / 2, η, half_pos hη, half_lt_self hη⟩

private def mollify {d : ℕ} (η : ℝ) (hη : 0 < η) (f : Eucl d → ℝ) : Eucl d → ℝ :=
  (stdBump η hη).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

private lemma contDiff_mollify {d : ℕ} {η : ℝ} (hη : 0 < η) {f : Eucl d → ℝ}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ (⊤ : ℕ∞) (mollify η hη f) :=
  (stdBump η hη).hasCompactSupport_normed.contDiff_convolution_left _
    (stdBump η hη).contDiff_normed hf

private lemma mollify_support_subset_closedBall {d : ℕ} {η r : ℝ} (hη : 0 < η)
    {f : Eucl d → ℝ} (hf : ∀ x : Eucl d, r ≤ ‖x‖ → f x = 0) :
    tsupport (mollify η hη f) ⊆ closedBall 0 (r + η) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  have hsub := support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := (stdBump η hη).normed volume) (g := f) hx
  rcases Set.mem_add.mp hsub with ⟨y, hy, z, hz, rfl⟩
  rw [(stdBump η hη).support_normed_eq] at hy
  have hy' : ‖y‖ < η := by simpa [stdBump] using hy
  have hz' : ‖z‖ < r := not_le.mp fun hrz => hz (hf z hrz)
  simp only [mem_closedBall, dist_zero_right]
  linarith [norm_add_le y z]

private lemma isTestFunction_mollify {d : ℕ} {η r : ℝ} (hη : 0 < η)
    (hrη : r + η < 1) {f : Eucl d → ℝ} (hf : LocallyIntegrable f volume)
    (hsupp : ∀ x : Eucl d, r ≤ ‖x‖ → f x = 0) :
    IsTestFunction (mollify η hη f) := by
  have hts := mollify_support_subset_closedBall hη hsupp
  refine ⟨contDiff_mollify hη hf, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (r + η)) (subset_tsupport _ |>.trans hts), ?_⟩
  exact hts.trans (closedBall_subset_ball hrη)

/-- Pointwise Jensen inequality `(∫ ψ h)² ≤ ∫ ψ h²` for the normalized bump `ψ_η`. -/
private lemma sq_mollify_le {d : ℕ} {η : ℝ} (hη : 0 < η) {h : Eucl d → ℝ}
    (hh : Integrable h volume) (hh2 : Integrable (fun x => (h x) ^ 2) volume) (x : Eucl d) :
    (mollify η hη h x) ^ 2 ≤ ∫ t : Eucl d, (stdBump η hη).normed volume t * (h (x - t)) ^ 2 := by
  let ψ : Eucl d → ℝ := (stdBump (d := d) η hη).normed (volume : Measure (Eucl d))
  have hψ_nn : ∀ t, 0 ≤ ψ t := (stdBump (d := d) η hη).nonneg_normed
  have hψ_int : Integrable ψ volume := (stdBump (d := d) η hη).integrable_normed
  have hψ_one : (∫ t, ψ t) = 1 := (stdBump (d := d) η hη).integral_normed
  have hψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ψ t ≤ M := by
    rcases ((stdBump (d := d) η hη).hasCompactSupport_normed (μ :=
      volume)).exists_bound_of_continuous
      (stdBump (d := d) η hη).continuous_normed with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
    exact (le_abs_self _).trans ((by simpa using hM t : |ψ t| ≤ M).trans (le_max_left _ _))
  rcases hψ_bdd with ⟨M, hM0, hM⟩
  have hh_sub : Integrable (fun t => h (x - t)) volume := hh.comp_sub_left x
  have hh2_sub : Integrable (fun t => (h (x - t)) ^ 2) volume := hh2.comp_sub_left x
  have hint1 : Integrable (fun t => ψ t * h (x - t)) volume := by
    refine (hh_sub.norm.const_mul M).mono'
      (hψ_int.aestronglyMeasurable.mul hh_sub.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn t)]
    simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (hM t) (abs_nonneg _)
  have hint2 : Integrable (fun t => ψ t * (h (x - t)) ^ 2) volume := by
    refine (hh2_sub.const_mul M).mono'
      (hψ_int.aestronglyMeasurable.mul hh2_sub.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn t), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hM t) (sq_nonneg _)
  set m : ℝ := ∫ t, ψ t * h (x - t)
  have hm_eq : mollify η hη h x = m := by simp [mollify, m, ψ, convolution_lsmul]
  rw [hm_eq]
  have hnn : 0 ≤ ∫ t, ψ t * (h (x - t) - m) ^ 2 :=
    integral_nonneg fun t => mul_nonneg (hψ_nn t) (sq_nonneg _)
  have hexp : (fun t => ψ t * (h (x - t) - m) ^ 2) =
      fun t => (ψ t * (h (x - t)) ^ 2 - (2 * m) * (ψ t * h (x - t))) + m ^ 2 * ψ t := by
    ext t; ring
  rw [hexp] at hnn
  rw [integral_add (show Integrable (fun t =>
    ψ t * (h (x - t)) ^ 2 - 2 * m * (ψ t * h (x - t))) volume from
    hint2.sub (hint1.const_mul _)) (hψ_int.const_mul _),
    integral_sub hint2 (hint1.const_mul _), integral_const_mul, integral_const_mul,
    hψ_one] at hnn
  change 0 ≤ (∫ t, ψ t * (h (x - t)) ^ 2) - 2 * m * m + m ^ 2 * 1 at hnn
  linarith

/-- `L²`-contraction of mollification: `∫ (ψ_η ⋆ h)² ≤ ∫ h²`. -/
private lemma integral_sq_mollify_le {d : ℕ} {η : ℝ} (hη : 0 < η) {h : Eucl d → ℝ}
    (hh : Integrable h volume) (hh2 : Integrable (fun x => (h x) ^ 2) volume) :
    Integrable (fun x => (mollify η hη h x) ^ 2) volume ∧
      (∫ x, (mollify η hη h x) ^ 2) ≤ ∫ x, (h x) ^ 2 := by
  let ψ : Eucl d → ℝ := (stdBump (d := d) η hη).normed (volume : Measure (Eucl d))
  have hψ_nn : ∀ t, 0 ≤ ψ t := (stdBump (d := d) η hη).nonneg_normed
  have hψ_int : Integrable ψ volume := (stdBump (d := d) η hη).integrable_normed
  have hψ_one : (∫ t, ψ t) = 1 := (stdBump (d := d) η hη).integral_normed
  have hprod : Integrable (Function.uncurry fun t x : Eucl d => ψ t * (h (x - t)) ^ 2)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun t x : Eucl d => ψ t * (h (x - t)) ^ 2) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : Eucl d × Eucl d => ψ p.1) (volume.prod volume) :=
        hψ_int.aestronglyMeasurable.comp_fst
      have h2 : AEStronglyMeasurable (fun p : Eucl d × Eucl d => (h (p.2 - p.1)) ^ 2)
          (volume.prod volume) := by
        have hmp_shear : MeasurePreserving (fun p : Eucl d × Eucl d => (p.1, p.2 - p.1))
            (volume.prod volume) (volume.prod volume) := by
          have hm : Measurable (fun p : Eucl d × Eucl d => (p.1, p.2 - p.1)) :=
            measurable_fst.prodMk (measurable_snd.sub measurable_fst)
          refine ⟨hm, (Measure.prod_eq fun A B hA hB => ?_).symm⟩
          rw [Measure.map_apply hm (hA.prod hB), Measure.prod_apply (hm (hA.prod hB))]
          have hslice : ∀ t : Eucl d,
              volume (Prod.mk t ⁻¹' ((fun p : Eucl d × Eucl d => (p.1, p.2 - p.1)) ⁻¹'
                (A ×ˢ B))) = A.indicator (fun _ => volume B) t := by
            intro t
            by_cases ht : t ∈ A
            · have hpre : Prod.mk t ⁻¹' ((fun p : Eucl d × Eucl d => (p.1, p.2 - p.1)) ⁻¹'
                  (A ×ˢ B)) = (fun x : Eucl d => x - t) ⁻¹' B := by ext x; simp [ht]
              rw [hpre, Set.indicator_of_mem ht,
                (measurePreserving_sub_right volume t).measure_preimage hB.nullMeasurableSet]
            · have hpre : Prod.mk t ⁻¹' ((fun p : Eucl d × Eucl d => (p.1, p.2 - p.1)) ⁻¹'
                  (A ×ˢ B)) = ∅ := by ext x; simp [ht]
              simp [hpre, ht]
          simp_rw [hslice, lintegral_indicator hA, setLIntegral_const, mul_comm]
        exact hh2.aestronglyMeasurable.comp_snd.comp_measurePreserving hmp_shear
      exact h1.mul h2
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun t => (hh2.comp_sub_right t).const_mul (ψ t), ?_⟩
    have hnorm : (fun t : Eucl d => ∫ x, ‖ψ t * (h (x - t)) ^ 2‖) =
        fun t => (∫ x, (h x) ^ 2) * ψ t := by
      ext t
      have : (fun x : Eucl d => ‖ψ t * (h (x - t)) ^ 2‖) =
          fun x => ψ t * (h (x - t)) ^ 2 := by
        ext x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn t), abs_of_nonneg (sq_nonneg _)]
      rw [this, integral_const_mul, integral_sub_right_eq_self (fun x => (h x) ^ 2) t, mul_comm]
    dsimp only [Function.uncurry]; rw [hnorm]
    exact hψ_int.const_mul _
  have hrhs_int : Integrable (fun x : Eucl d => ∫ t, ψ t * (h (x - t)) ^ 2) volume :=
    hprod.swap.integral_prod_left
  have hm_cont : Continuous (mollify η hη h) :=
    (contDiff_mollify hη hh.locallyIntegrable).continuous
  have hm2_int : Integrable (fun x => (mollify η hη h x) ^ 2) volume := by
    refine hrhs_int.mono' (hm_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_mollify_le hη hh hh2 x
  refine ⟨hm2_int, (integral_mono hm2_int hrhs_int (sq_mollify_le hη hh hh2)).trans_eq ?_⟩
  rw [← integral_integral_swap hprod]
  have : (fun t : Eucl d => ∫ x, ψ t * (h (x - t)) ^ 2) = fun t => ψ t * ∫ x, (h x) ^ 2 := by
    ext t
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => (h x) ^ 2) t]
  simp_rw [this]; rw [integral_mul_const, hψ_one, one_mul]

/-- `L²` approximation by mollification: for any `h ∈ L¹(ℝ^d) ∩ L²(ℝ^d)` and `ε > 0`, there is
`δ > 0` such that `∫ (ψ_η ⋆ h - h)² < ε` for all `0 < η < δ`. -/
private lemma exists_mollify_l2_close {d : ℕ} {h : Eucl d → ℝ}
    (hh : Integrable h volume) (hh2 : Integrable (fun x => (h x) ^ 2) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (η : ℝ) (hη : 0 < η), η < δ →
      (∫ x, (mollify η hη h x - h x) ^ 2) < ε := by
  have hmem : MemLp h 2 volume :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr hh2
  have hη_rad : 0 < Real.sqrt (ε / 12) := Real.sqrt_pos.mpr (by positivity)
  rcases hmem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ENNReal.ofReal_pos.mpr hη_rad).ne' with ⟨g, hg_supp, hg_close, hg_cont, _⟩
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg_mem2 : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hg2_int : Integrable (fun x => (g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).mp hg_mem2
  have hdiff_int : Integrable (h - g) volume := hh.sub hg_int
  have hdiff_mem : MemLp (h - g) 2 volume := hmem.sub hg_mem2
  have hdiff2 : Integrable (fun x => (h x - g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hdiff_int.aestronglyMeasurable).mp hdiff_mem
  have hdiff_small : (∫ x, (h x - g x) ^ 2) ≤ ε / 12 := by
    have h1 : eLpNorm (h - g) 2 volume ^ 2 ≤ ENNReal.ofReal (ε / 12) := by
      have hlt := hg_close
      have hmul : eLpNorm (h - g) 2 volume ^ 2 ≤ (ENNReal.ofReal (Real.sqrt (ε / 12))) ^ 2 := by
        rw [sq, sq]; exact mul_le_mul' hlt hlt
      refine hmul.trans_eq ?_
      rw [sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← sq, Real.sq_sqrt (by positivity)]
    have heq : ENNReal.ofReal (∫ x, (h x - g x) ^ 2) = eLpNorm (h - g) 2 volume ^ 2 := by
      rw [hdiff_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      have hnn : 0 ≤ ∫ x, ‖(h - g) x‖ ^ (2 : ℝ) :=
        integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
        ← Real.rpow_mul hnn, (by norm_num : (2⁻¹ : ℝ) * ((2 : ℕ) : ℝ) = 1), Real.rpow_one]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [Real.norm_eq_abs, sq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (heq ▸ h1)
  -- Uniform continuity of `g ∈ C_c(ℝ^d)`.
  let K : Set (Eucl d) := tsupport g + closedBall 0 1
  have hK_comp : IsCompact K := hg_supp.isCompact.add (isCompact_closedBall 0 1)
  have hvolK : volume K < ⊤ := hK_comp.measure_lt_top
  set Mvol : ℝ := (volume K).toReal + 1
  have hMvol : 0 < Mvol := by
    have : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
    linarith
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  have hτ : 0 < Real.sqrt (ε / (6 * Mvol)) := Real.sqrt_pos.mpr (by positivity)
  rcases Metric.uniformContinuous_iff.mp huc _ hτ with ⟨δ₀, hδ₀, hδ_uc⟩
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun η hη hηδ => ?_⟩
  have hη0 : η < δ₀ := hηδ.trans_le (min_le_left _ _)
  have hη1 : η ≤ 1 := (hηδ.trans_le (min_le_right _ _)).le
  have hmg_pt : ∀ x : Eucl d, |mollify η hη g x - g x| ≤ Real.sqrt (ε / (6 * Mvol)) := by
    intro x
    have := (stdBump (d := d) η hη).dist_normed_convolution_le (μ :=
      (volume : Measure (Eucl d))) hg_cont.aestronglyMeasurable
      (x₀ := x) (ε := Real.sqrt (ε / (6 * Mvol))) fun y hy => by
        have hlt : dist x y < δ₀ := by
          have : ‖x - y‖ < η := by rw [norm_sub_rev]; simpa [stdBump, dist_eq_norm] using hy
          rw [dist_eq_norm]; exact this.trans hη0
        exact (hδ_uc (by rwa [dist_comm])).le
    simpa [mollify, Real.dist_eq] using this
  have hmg_supp : ∀ x : Eucl d, x ∉ K → mollify η hη g x - g x = 0 := by
    intro x hx
    have hxg : g x = 0 := by
      by_contra hne
      exact hx ⟨x, subset_tsupport g hne, 0, mem_closedBall_self zero_le_one, by simp⟩
    have hxm : mollify η hη g x = 0 := by
      by_contra hne
      have hsub := support_convolution_subset_swap (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (μ := volume) (f := (stdBump η hη).normed volume) (g := g) hne
      rcases Set.mem_add.mp hsub with ⟨y, hy, z, hz, rfl⟩
      rw [(stdBump η hη).support_normed_eq] at hz
      have hz1 : ‖z‖ ≤ 1 := (by simpa [stdBump] using hz : ‖z‖ < η).le.trans hη1
      exact hx ⟨y, subset_tsupport g hy, z, by simpa using hz1, rfl⟩
    simp [hxg, hxm]
  have hmg2_int : Integrable (fun x => (mollify η hη g x - g x) ^ 2) volume := by
      refine (((integral_sq_mollify_le hη hg_int hg2_int).1.add hg2_int).const_mul 2).mono'
        (((contDiff_mollify hη hg_int.locallyIntegrable).continuous.sub hg_cont).pow
          2).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (mollify η hη g x + g x)]
  have hmg_small : (∫ x, (mollify η hη g x - g x) ^ 2) < ε / 6 := by
    have heq : (∫ x, (mollify η hη g x - g x) ^ 2) = ∫ x in K, (mollify η hη g x - g x) ^ 2 := by
      rw [← integral_indicator hK_comp.isClosed.measurableSet]
      congr 1; ext x
      by_cases hx : x ∈ K <;> simp [hx, hmg_supp x]
    rw [heq]
    have hptK : ∀ x ∈ K, (mollify η hη g x - g x) ^ 2 ≤ ε / (6 * Mvol) := by
      intro x _
      have := hmg_pt x
      calc (mollify η hη g x - g x) ^ 2 = |mollify η hη g x - g x| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (ε / (6 * Mvol))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = ε / (6 * Mvol) := Real.sq_sqrt (by positivity)
    have hint_c : IntegrableOn (fun _ : Eucl d => ε / (6 * Mvol)) K volume :=
      integrableOn_const hvolK.ne
    have hle := setIntegral_mono_on hmg2_int.integrableOn hint_c
      hK_comp.isClosed.measurableSet hptK
    rw [setIntegral_const, smul_eq_mul] at hle
    have hvr : (volume K).toReal < Mvol := by dsimp only [Mvol]; linarith
    refine hle.trans_lt ?_
    unfold Measure.real at hle
    calc (volume K).toReal * (ε / (6 * Mvol))
        < Mvol * (ε / (6 * Mvol)) := mul_lt_mul_of_pos_right hvr (by positivity)
      _ = ε / 6 := by field_simp
  have hm_sub : ∀ x : Eucl d, mollify η hη h x - mollify η hη g x = mollify η hη (h - g) x := by
    intro x
    have h1 := (((stdBump (d := d) η hη).hasCompactSupport_normed (μ :=
      (volume : Measure (Eucl d)))).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((stdBump (d := d) η hη).continuous_normed (μ :=
        (volume : Measure (Eucl d)))) hh.locallyIntegrable) x
    have h2 := (((stdBump (d := d) η hη).hasCompactSupport_normed (μ :=
      (volume : Measure (Eucl d)))).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((stdBump (d := d) η hη).continuous_normed (μ :=
        (volume : Measure (Eucl d)))) hg_int.locallyIntegrable) x
    simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      Pi.sub_apply, mul_sub]
    exact (integral_sub h1 h2).symm
  have h3sq : ∀ x : Eucl d, (mollify η hη h x - h x) ^ 2 ≤
      3 * (mollify η hη (h - g) x) ^ 2 + 3 * (mollify η hη g x - g x) ^ 2 +
        3 * (h x - g x) ^ 2 := by
    intro x
    have hid : mollify η hη h x - h x =
        mollify η hη (h - g) x + (mollify η hη g x - g x) - (h x - g x) := by
      rw [← hm_sub x]; ring
    rw [hid]
    set a := mollify η hη (h - g) x
    set b := mollify η hη g x - g x
    set c := h x - g x
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
  have hmd := integral_sq_mollify_le hη hdiff_int hdiff2
  have hrhs3 : Integrable (fun x =>
      3 * (mollify η hη (h - g) x) ^ 2 + 3 * (mollify η hη g x - g x) ^ 2 +
        3 * (h x - g x) ^ 2) volume :=
    ((hmd.1.const_mul 3).add (hmg2_int.const_mul 3)).add (hdiff2.const_mul 3)
  have hlhs3 : Integrable (fun x => (mollify η hη h x - h x) ^ 2) volume :=
    hrhs3.mono'
      ((((contDiff_mollify hη hh.locallyIntegrable).continuous.aestronglyMeasurable).sub
        hh.aestronglyMeasurable).pow 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact h3sq x)
  have hint3 := integral_mono hlhs3 hrhs3 h3sq
  rw [integral_add (show Integrable (fun x => 3 * (mollify η hη (h - g) x) ^ 2 +
    3 * (mollify η hη g x - g x) ^ 2) volume from
    (hmd.1.const_mul 3).add (hmg2_int.const_mul 3)) (hdiff2.const_mul 3),
    integral_add (hmd.1.const_mul 3) (hmg2_int.const_mul 3),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint3
  have hmd_le : (∫ x, (mollify η hη (h - g) x) ^ 2) ≤ ε / 12 := hmd.2.trans hdiff_small
  have hdiff_le : (∫ x, (h x - g x) ^ 2) ≤ ε / 12 := hdiff_small
  linarith

/-- Derivative of mollification equals mollification of the weak partial derivative on `ball 0 r`
when `u, g` are truncated to `ball 0 R` (`r + η < R < 1`). -/
private lemma fderiv_mollify_ball_eq {d : ℕ} {u g : Eucl d → ℝ} {i : Fin d}
    (hw : HasWeakPartial u g i) {r η R : ℝ} (hη : 0 < η)
    (hrη : r + η < R) (hR : R < 1) {x : Eucl d} (hx : x ∈ ball (0 : Eucl d) r) :
    fderiv ℝ (mollify η hη ((ball 0 R).indicator u)) x (eBasis i) =
      mollify η hη ((ball 0 R).indicator g) x := by
  let ψ : Eucl d → ℝ := (stdBump (d := d) η hη).normed (volume : Measure (Eucl d))
  let uR := (ball (0 : Eucl d) R).indicator u
  let gR := (ball (0 : Eucl d) R).indicator g
  have hcb_ball : closedBall (0 : Eucl d) R ⊆ unitBall d := closedBall_subset_ball hR
  have huR_int : Integrable uR volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (((hw.1.mono_set hcb_ball).integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall)
  have hfd := (((stdBump (d := d) η hη).hasCompactSupport_normed (μ :=
    volume)).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((stdBump η hη).contDiff_normed (n := 1))
    huR_int.locallyIntegrable x).fderiv
  change (fderiv ℝ (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uR) x) (eBasis i) =
    mollify η hη gR x
  rw [hfd, convolution_eq_swap]
  have happly : (∫ t : Eucl d, (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Eucl d)
      (fderiv ℝ ψ (x - t)) (uR t)) (eBasis i) =
      ∫ t : Eucl d, uR t * fderiv ℝ ψ (x - t) (eBasis i) := by
    have hint_clm : Integrable (fun t : Eucl d =>
        (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Eucl d) (fderiv ℝ ψ (x - t)) (uR t)) volume := by
      have hce := (((stdBump (d := d) η hη).hasCompactSupport_normed (μ :=
        (volume : Measure (Eucl d)))).fderiv ℝ).convolutionExists_left
        ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Eucl d)) ((((stdBump (d :=
          d) η hη).contDiff_normed (μ :=
          (volume : Measure (Eucl d)))).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
          1 ≤ (⊤ : ℕ∞))).continuous) huR_int.locallyIntegrable x
      rwa [convolutionExistsAt_iff_integrable_swap] at hce
    let ev : (Eucl d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eBasis i)
    have := ev.integral_comp_comm hint_clm
    refine this.symm.trans ?_
    congr 1; ext t; simp [ev, mul_comm]
  rw [happly]
  let φ : Eucl d → ℝ := fun y => ψ (x - y)
  have hcb_sub : closedBall x η ⊆ ball (0 : Eucl d) R := by
    intro y hy
    have hxy : ‖y - x‖ ≤ η := by simpa [dist_eq_norm] using hy
    have hxr : ‖x‖ < r := by simpa using hx
    simp only [mem_ball, dist_zero_right]
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - x) x
    linarith
  have hφ_sub : tsupport φ ⊆ closedBall x η := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    have hmem : x - y ∈ Function.support ψ := hy
    rw [(stdBump η hη).support_normed_eq] at hmem
    have hlt : ‖x - y‖ < η := by simpa [stdBump] using hmem
    simp only [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hlt.le
  have hφ_test : IsTestFunction φ :=
    ⟨(stdBump η hη).contDiff_normed.comp (contDiff_const.sub contDiff_id),
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x η)
        ((subset_tsupport φ).trans hφ_sub),
      hφ_sub.trans (hcb_sub.trans (ball_subset_ball hR.le))⟩
  have hφ_deriv : ∀ t : Eucl d, fderiv ℝ φ t (eBasis i) = -fderiv ℝ ψ (x - t) (eBasis i) := by
    intro t
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ (x - t)) (x - t) :=
      ((((stdBump (d := d) η hη).contDiff_normed (n := 1) (μ :=
        (volume : Measure (Eucl d)))).differentiable one_ne_zero).differentiableAt).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Eucl d => x - y) (-ContinuousLinearMap.id ℝ (Eucl d)) t := by
      have hs := (hasFDerivAt_const (𝕜 := ℝ) x t).sub (hasFDerivAt_id (𝕜 := ℝ) t)
      rw [zero_sub] at hs; exact hs
    have h3 := (h1.comp t h2).fderiv
    change (fderiv ℝ (ψ ∘ fun y : Eucl d => x - y) t) (eBasis i) = _
    rw [h3]; simp
  have hsupp_φ : ∀ t : Eucl d, t ∉ ball (0 : Eucl d) R →
      φ t = 0 ∧ fderiv ℝ ψ (x - t) (eBasis i) = 0 := by
    intro t ht
    have hnot : t ∉ tsupport φ := fun h => ht (hcb_sub (hφ_sub h))
    have hφ0 : φ t = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hfd0 : fderiv ℝ φ t = 0 := by
      have heq : φ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_tsupport φ |>.isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact ((hasFDerivAt_const (0 : ℝ) t).congr_of_eventuallyEq heq).fderiv
    have hψ0 : fderiv ℝ ψ (x - t) (eBasis i) = 0 := by
      have := hφ_deriv t; rw [hfd0] at this; simp at this; linarith
    exact ⟨hφ0, hψ0⟩
  have hlhs : (∫ t : Eucl d, uR t * fderiv ℝ ψ (x - t) (eBasis i)) =
      -∫ t in unitBall d, u t * fderiv ℝ φ t (eBasis i) := by
    have : (fun t : Eucl d => uR t * fderiv ℝ ψ (x - t) (eBasis i)) =
        fun t => -((unitBall d).indicator (fun y => u y * fderiv ℝ φ y (eBasis i)) t) := by
      ext t
      by_cases htR : t ∈ ball (0 : Eucl d) R
      · have ht1 : t ∈ unitBall d := ball_subset_ball hR.le htR
        simp [uR, htR, ht1, hφ_deriv t]
      · by_cases ht1 : t ∈ unitBall d
        · simp [uR, htR, ht1, hφ_deriv t, (hsupp_φ t htR).2]
        · simp [uR, htR, ht1]
    rw [this, integral_neg]; congr 1; exact integral_indicator (measurableSet_ball : MeasurableSet
      (unitBall d))
  have hrhs : mollify η hη gR x = ∫ t in unitBall d, g t * φ t := by
    change (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gR) x = _
    rw [convolution_eq_swap]
    refine Eq.trans ?_ (integral_indicator (f := fun t =>
      g t * φ t) (measurableSet_ball : MeasurableSet (unitBall d)))
    congr 1; ext t
    by_cases htR : t ∈ ball (0 : Eucl d) R
    · have ht1 : t ∈ unitBall d := ball_subset_ball hR.le htR
      simp [gR, φ, htR, ht1, mul_comm]
    · by_cases ht1 : t ∈ unitBall d
      · simp [gR, htR, ht1, (hsupp_φ t htR).1]
      · simp [gR, htR, ht1]
  rw [hlhs, hrhs, hw.2.2 φ hφ_test, neg_neg]

/-- Weighted `L²_α` implies unweighted `L¹` and `L²` on every strict sub-ball `ball 0 R` (`R < 1`).
-/
private lemma integrable_indicator_of_inWeightedL2 {d : ℕ} {α : ℝ} {f : Eucl d → ℝ}
    (hf : InWeightedL2 α f) {R : ℝ} (hR : R < 1) :
    Integrable ((ball 0 R).indicator f) volume ∧
      Integrable (fun x => ((ball 0 R).indicator f x) ^ 2) volume := by
  by_cases hR0 : R ≤ 0
  · have hemp : ball (0 : Eucl d) R = ∅ := ball_eq_empty.mpr hR0
    simp [hemp]
  push Not at hR0
  have hsub : ball (0 : Eucl d) R ⊆ unitBall d := ball_subset_ball hR.le
  set c : ℝ := min ((1 - R) ^ α) 1
  have hc_pos : 0 < c := lt_min (Real.rpow_pos_of_pos (by linarith) α) zero_lt_one
  have hc_le : ∀ x ∈ ball (0 : Eucl d) R, c ≤ rho x ^ α := by
    intro x hx
    have hxr : ‖x‖ < R := by simpa using hx
    have hr1 : 1 - R ≤ rho x := by unfold rho; linarith
    have hrle1 : rho x ≤ 1 := rho_le_one x
    by_cases hα : 0 ≤ α
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by linarith) hr1 hα)
    · push Not at hα
      have : (1 : ℝ) ≤ rho x ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < rho x) hrle1 hα.le
      exact (min_le_right _ _).trans this
  have hf2_ball : IntegrableOn (fun x => (f x) ^ 2) (ball 0 R) volume := by
    refine ((hf.2.mono_set hsub).const_mul c⁻¹).mono'
      ((hf.1.mono_set hsub).pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := mul_le_mul_of_nonneg_right (hc_le x hx) (sq_nonneg (f x))
    exact (le_inv_mul_iff₀ hc_pos).mpr h1
  have hf1_ball : IntegrableOn f (ball 0 R) volume := by
    have h1 : IntegrableOn (fun _ : Eucl d => (1 : ℝ)) (ball 0 R) volume :=
      integrableOn_const measure_ball_lt_top.ne
    refine (hf2_ball.add h1).mono' (hf.1.mono_set hsub) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x), abs_nonneg (f x)]
  have hsq_ind : (fun x => ((ball 0 R).indicator f x) ^ 2) =
      (ball 0 R).indicator (fun x => (f x) ^ 2) := by
    ext x; by_cases hx : x ∈ ball (0 : Eucl d) R <;> simp [hx]
  exact ⟨(integrable_indicator_iff measurableSet_ball).mpr hf1_ball,
    hsq_ind ▸ (integrable_indicator_iff measurableSet_ball).mpr hf2_ball⟩

/-- Radial dilation approximation in `L²_α` (`α > 0`): for `f ∈ L²_α` and `ε > 0`, for `κ ∈ (0, 1)`
sufficiently close to `1`, `∫_{B_1} ρ(x)^α (κ^k f(κ • x) - f(x))² dx < ε`. -/
private lemma dilated_setIntegral_eq {d : ℕ} {κ : ℝ} (hκ_pos : 0 < κ)
    (φ : Eucl d → ℝ) (S : Set (Eucl d)) (hS : MeasurableSet S)
    (hφ : IntegrableOn φ ((fun x : Eucl d => κ • x) '' S) volume) :
    IntegrableOn (fun x : Eucl d => φ (κ • x)) S volume ∧
      (∫ x in S, φ (κ • x)) = (κ⁻¹) ^ d * ∫ y in (fun x : Eucl d => κ • x) '' S, φ y := by
  have hfinrank : Module.finrank ℝ (Eucl d) = d := finrank_euclideanSpace_fin
  let T : Set (Eucl d) := (fun x : Eucl d => κ • x) '' S
  have hpre : T = (fun y : Eucl d => κ⁻¹ • y) ⁻¹' S := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simpa [smul_smul, inv_mul_cancel₀ hκ_pos.ne'] using hx
    · intro hy; exact ⟨κ⁻¹ • y, hy, by simp [smul_smul, mul_inv_cancel₀ hκ_pos.ne']⟩
  have hT : MeasurableSet T := by
    rw [hpre]; exact (continuous_const_smul κ⁻¹).measurable hS
  have h1 : Integrable (T.indicator φ) volume := (integrable_indicator_iff hT).mpr hφ
  have hcomp_eq : (fun x : Eucl d => T.indicator φ (κ • x)) = S.indicator (fun x => φ (κ • x)) := by
    ext x
    by_cases hx : x ∈ S
    · have hxT : κ • x ∈ T := ⟨x, hx, rfl⟩
      simp [hx, hxT]
    · have hxT : κ • x ∉ T := by
        intro h; rw [hpre] at h
        simp only [Set.mem_preimage, smul_smul, inv_mul_cancel₀ hκ_pos.ne', one_smul] at h
        exact hx h
      simp [hx, hxT]
  have hscale : (∫ x : Eucl d, T.indicator φ (κ • x)) =
      |(κ⁻¹) ^ d| * ∫ y : Eucl d, T.indicator φ y := by
    have := Measure.integral_comp_smul (μ := (volume : Measure (Eucl d))) (T.indicator φ) κ
    simpa [hfinrank, smul_eq_mul, abs_of_pos (pow_pos (inv_pos.mpr hκ_pos) d)] using this
  have hint_comp : Integrable (fun x : Eucl d => T.indicator φ (κ • x)) volume := by
    have hmap : Measure.map (fun x : Eucl d => κ • x) volume =
        ENNReal.ofReal ((κ⁻¹) ^ d) • (volume : Measure (Eucl d)) := by
      ext U hU
      rw [Measure.map_apply (continuous_const_smul κ).measurable hU]
      have hpreU : (fun x : Eucl d => κ • x) ⁻¹' U = κ⁻¹ • U := by
        ext x; simp only [Set.mem_preimage,
          Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hκ_pos.ne'), inv_inv]
      rw [hpreU, Measure.addHaar_smul, hfinrank, Measure.smul_apply, smul_eq_mul,
        abs_of_pos (pow_pos (inv_pos.mpr hκ_pos) d)]
    have hint_smul : Integrable (T.indicator φ) (Measure.map (fun x : Eucl d => κ • x) volume) := by
      rw [hmap]; exact h1.smul_measure ENNReal.ofReal_ne_top
    exact hint_smul.comp_measurable (continuous_const_smul κ).measurable
  refine ⟨(integrable_indicator_iff hS).mp (hcomp_eq ▸ hint_comp), ?_⟩
  rw [← integral_indicator hS, ← hcomp_eq, hscale,
    abs_of_pos (pow_pos (inv_pos.mpr hκ_pos) d), integral_indicator hT]

private lemma aestronglyMeasurable_dilated_ball {d : ℕ} {κ : ℝ} (hκ_pos : 0 < κ) (hκ1 : κ < 1)
    {f : Eucl d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (unitBall d))) :
    AEStronglyMeasurable (fun x : Eucl d => f (κ • x)) (volume.restrict (unitBall d)) := by
  have himg : (fun x : Eucl d => κ • x) '' unitBall d ⊆ unitBall d := by
    rintro _ ⟨x, hx, rfl⟩
    have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
    simp only [unitBall, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos]
    exact (mul_le_of_le_one_left (norm_nonneg x) hκ1.le).trans_lt hlt
  have hq : Measure.QuasiMeasurePreserving (fun x : Eucl d => κ • x)
      (volume.restrict (unitBall d)) (volume.restrict (unitBall d)) := by
    refine ⟨(continuous_const_smul κ).measurable, Measure.AbsolutelyContinuous.mk fun U hU hU0 =>
      ?_⟩
    rw [Measure.map_apply (continuous_const_smul κ).measurable hU,
      Measure.restrict_apply ((continuous_const_smul κ).measurable hU)]
    have hsubU : (fun x : Eucl d => κ • x) ⁻¹' U ∩ unitBall d ⊆ κ⁻¹ • (U ∩ unitBall d) :=
      fun x ⟨hxU, hxB⟩ => ⟨κ • x, ⟨hxU, himg ⟨x, hxB, rfl⟩⟩,
        by simp [smul_smul, inv_mul_cancel₀ hκ_pos.ne']⟩
    refine measure_mono_null hsubU ?_
    rw [Measure.addHaar_smul, ← Measure.restrict_apply hU, hU0, mul_zero]
  exact hf.comp_quasiMeasurePreserving hq

private lemma setIntegral_ball_lt_of_le {d : ℕ} {S : Set (Eucl d)} {h : Eucl d → ℝ} {ε V : ℝ}
    (hε : 0 < ε) (hV : 0 < V) (hS_meas : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    (hvlt : (volume S).toReal < V) (hint : IntegrableOn h S volume)
    (hpt : ∀ x ∈ S, h x ≤ ε / (12 * V)) :
    (∫ x in S, h x) < ε / 12 := by
  have hle := setIntegral_mono_on hint (integrableOn_const hS_fin) hS_meas hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
  refine hle.trans_lt ?_
  calc (volume S).toReal * (ε / (12 * V))
      < V * (ε / (12 * V)) := mul_lt_mul_of_pos_right hvlt (by positivity)
    _ = ε / 12 := by have : V ≠ 0 := hV.ne'; field_simp

private lemma dilation_uc_sq_le {d : ℕ} {g : Eucl d → ℝ} {κ η_g η_k Mg A : ℝ} {k : ℕ}
    (hA : 0 < A) (hκ1 : κ < 1)
    (hκ_g : 1 - η_g / 2 < κ) (hκ_k : 1 - η_k / 2 < κ)
    (huc_g : ∀ {u v : Eucl d}, dist u v < η_g → dist (g u) (g v) < Real.sqrt A / 2)
    (hk_close : ∀ {t : ℝ}, dist t 1 < η_k → dist (t ^ k) 1 < (Real.sqrt A / 2) / (max Mg 0 + 1))
    (hMg : ∀ y : Eucl d, ‖g y‖ ≤ Mg)
    {x : Eucl d} (hx1 : ‖x‖ < 1) :
    (κ ^ k * g (κ • x) - g x) ^ 2 ≤ A := by
  let τ : ℝ := Real.sqrt A / 2
  have hMg1 : 0 < max Mg 0 + 1 := by positivity
  have hdg : dist (κ • x) x < η_g := by
    rw [dist_eq_norm, show κ • x - x = (κ - 1) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have : (1 - κ) * ‖x‖ ≤ 1 - κ := mul_le_of_le_one_right (by linarith) hx1.le
    linarith
  have h1 : |g (κ • x) - g x| < τ := by rw [← Real.dist_eq]; exact huc_g hdg
  have hdk : dist κ 1 < η_k := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
  have h2 : |κ ^ k - 1| * |g (κ • x)| ≤ τ := by
    have hk1 : |κ ^ k - 1| < τ / (max Mg 0 + 1) := by rw [← Real.dist_eq]; exact hk_close hdk
    have hgb : |g (κ • x)| ≤ max Mg 0 + 1 := by
      have : |g (κ • x)| ≤ Mg := by rw [← Real.norm_eq_abs]; exact hMg (κ • x)
      linarith [le_max_left Mg 0]
    exact (mul_le_mul hk1.le hgb (abs_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ τ
      hMg1.ne')
  have htot : |κ ^ k * g (κ • x) - g x| ≤ Real.sqrt A := by
    rw [show κ ^ k * g (κ • x) - g x = (κ ^ k - 1) * g (κ • x) + (g (κ • x) - g x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add h2 h1.le).trans_eq (by dsimp only [τ]; ring)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) htot 2).trans_eq (Real.sq_sqrt hA.le)

private lemma exists_outer_shell_weightedL2_small {d : ℕ} {α : ℝ} (hα : 0 < α)
    {f : Eucl d → ℝ} (hf : InWeightedL2 α f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      (∫ x in unitBall d \ ball 0 (1 - δ), rho x ^ α * (f x) ^ 2) < ε / 32 := by
  -- Choose `δ ∈ (0, 1/4)` with tail integral `< ε / 32` via dominated convergence.
  have htail_lim : Tendsto
      (fun m : ℕ => ∫ x in unitBall d,
        (unitBall d \ ball 0 (1 - 1 / ((m : ℝ) + 4))).indicator
          (fun y => rho y ^ α * (f y) ^ 2) x)
      atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ in unitBall d, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => rho x ^ α * (f x) ^ 2) ?_ ?_ hf.2 ?_
    · exact Eventually.of_forall fun m =>
        hf.2.aestronglyMeasurable.indicator
          (measurableSet_ball.diff measurableSet_ball)
    · refine Eventually.of_forall fun m => ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      by_cases hxm : x ∈ unitBall d \ ball 0 (1 - 1 / ((m : ℝ) + 4))
      · rw [indicator_of_mem hxm, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))]
      · rw [indicator_of_notMem hxm, norm_zero]
        exact mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < 1 - ‖x‖ := rho_pos hx
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 - ‖x‖))
      filter_upwards [eventually_ge_atTop M] with m hm
      have hlt : 1 / ((m : ℝ) + 4) < 1 - ‖x‖ := by
        have hmpos : 0 < (m : ℝ) + 4 := by positivity
        have hgt : 1 / (1 - ‖x‖) < (m : ℝ) + 4 := by
          have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        exact (div_lt_iff₀ hmpos).mpr
          (by have := (div_lt_iff₀ hpos).mp hgt; linarith)
      have hmem : x ∈ ball (0 : Eucl d) (1 - 1 / ((m : ℝ) + 4)) := by
        simp only [mem_ball, dist_zero_right]; linarith
      have hnot : x ∉ unitBall d \ ball 0 (1 - 1 / ((m : ℝ) + 4)) := fun h => h.2 hmem
      rw [indicator_of_notMem hnot]
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htail_lim (ε / 32) (by positivity))
  set δ : ℝ := 1 / ((m : ℝ) + 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ ≤ 1 / 4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have htail : (∫ x in unitBall d \ ball 0 (1 - δ), rho x ^ α * (f x) ^ 2) < ε / 32 := by
    have h0 := hm m le_rfl
    have heq_i : (∫ x in unitBall d,
        (unitBall d \ ball 0 (1 - 1 / ((m : ℝ) + 4))).indicator
          (fun y => rho y ^ α * (f y) ^ 2) x) =
        ∫ x in unitBall d \ ball 0 (1 - δ), rho x ^ α * (f x) ^ 2 := by
      change (∫ x in ball (0 : Eucl d) 1,
        (ball (0 : Eucl d) 1 \ ball 0 (1 - δ)).indicator
          (fun y => rho y ^ α * (f y) ^ 2) x) =
        ∫ x in ball (0 : Eucl d) 1 \ ball 0 (1 - δ), rho x ^ α * (f x) ^ 2
      rw [setIntegral_indicator (measurableSet_ball.diff measurableSet_ball),
        Set.inter_eq_right.mpr sdiff_subset]
    have hnn_tail : 0 ≤ ∫ x in unitBall d \ ball 0 (1 - δ), rho x ^ α * (f x) ^ 2 :=
      setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball)
        fun x hx => mul_nonneg (Real.rpow_nonneg (rho_pos hx.1).le _) (sq_nonneg _)
    rw [Real.dist_eq, sub_zero, heq_i, abs_of_nonneg hnn_tail] at h0
    exact h0
  exact ⟨δ, hδ_pos, hδ_lt, htail⟩

private lemma exists_dilation_weightedL2_close {d : ℕ} (_hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (k : ℕ) {f : Eucl d → ℝ} (hf : InWeightedL2 α f) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ₀ : ℝ, 1 / 2 ≤ κ₀ ∧ κ₀ < 1 ∧ ∀ κ : ℝ, κ₀ < κ → κ < 1 →
      (∫ x in unitBall d, rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2) < ε := by
  obtain ⟨δ, hδ_pos, hδ_lt, htail⟩ := exists_outer_shell_weightedL2_small hα hf hε
  -- On `ball 0 (1 - δ / 2)`, approximate `fR = (ball 0 (1 - δ / 4)).indicator f` by `g ∈ C_c`.
  set R : ℝ := 1 - δ / 4
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hfR := integrable_indicator_of_inWeightedL2 hf hR_lt
  let fR := (ball (0 : Eucl d) R).indicator f
  have hmemR : MemLp fR 2 volume :=
    (memLp_two_iff_integrable_sq hfR.1.aestronglyMeasurable).mpr hfR.2
  rcases hmemR.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (show (0 : ℝ) < ε / 48 by positivity))).ne'
    with ⟨g, hg_supp, hg_close, hg_cont, _⟩
  have hg_mem : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hfg_mem : MemLp (fR - g) 2 volume := hmemR.sub hg_mem
  have hfg_int2 : Integrable (fun x => (fR x - g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hfR.1.aestronglyMeasurable.sub
      hg_cont.aestronglyMeasurable)).mp hfg_mem
  have hfg_small : (∫ x, (fR x - g x) ^ 2) ≤ ε / 48 := by
    have h1 : eLpNorm (fR - g) 2 volume ^ 2 ≤ ENNReal.ofReal (ε / 48) := by
      rw [sq]
      refine (mul_le_mul' hg_close hg_close).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← sq, Real.sq_sqrt (by positivity)]
    have heq : ENNReal.ofReal (∫ x, (fR x - g x) ^ 2) = eLpNorm (fR - g) 2 volume ^ 2 := by
      rw [hfg_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      have hnn : 0 ≤ ∫ x, ‖(fR - g) x‖ ^ (2 : ℝ) :=
        integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
        ← Real.rpow_mul hnn, (by norm_num : (2⁻¹ : ℝ) * ((2 : ℕ) : ℝ) = 1), Real.rpow_one]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [Real.norm_eq_abs, sq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (heq ▸ h1)
  -- Continuity of `κ ↦ κ^k g(κ • x)` uniformly on `closedBall 0 1` as `κ → 1`.
  have hvolB : 0 < (volume (unitBall d)).toReal + 1 := by
    have := ENNReal.toReal_nonneg (a := volume (unitBall d)); linarith
  set V : ℝ := (volume (unitBall d)).toReal + 1
  rcases hg_supp.exists_bound_of_continuous hg_cont with ⟨Mg, hMg⟩
  have hMg1 : 0 < max Mg 0 + 1 := by positivity
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  set τ : ℝ := Real.sqrt (ε / (12 * V)) / 2
  have hτ : 0 < τ := by positivity
  rcases Metric.uniformContinuous_iff.mp huc τ hτ with ⟨η_g, hη_g, huc_g⟩
  have hpow_lim : Tendsto (fun κ : ℝ => κ ^ k) (nhds (1 : ℝ)) (nhds (1 : ℝ)) := by
    simpa using ((continuous_pow k).continuousAt (x := (1 : ℝ))).tendsto
  rcases Metric.tendsto_nhds_nhds.mp hpow_lim (τ / (max Mg 0 + 1)) (by positivity)
    with ⟨η_k, hη_k, hk_close⟩
  have hinv_lim : Tendsto (fun κ : ℝ => (κ⁻¹) ^ d) (nhds (1 : ℝ)) (nhds (1 : ℝ)) := by
    have hc : ContinuousAt (fun κ : ℝ => (κ⁻¹) ^ d) 1 :=
      (continuousAt_id.inv₀ one_ne_zero).pow d
    simpa using hc.tendsto
  rcases Metric.tendsto_nhds_nhds.mp hinv_lim 1 zero_lt_one with ⟨η_d, hη_d, hd_close⟩
  set κ₀ : ℝ := max (max (1 / 2) ((1 - δ) / (1 - δ / 2)))
    (max (1 - η_g / 2) (max (1 - η_k / 2) (1 - η_d / 2)))
  have hκ₀_lt : κ₀ < 1 := by
    have hfrac : (1 - δ) / (1 - δ / 2) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    simp only [κ₀, max_lt_iff]
    exact ⟨⟨by norm_num, hfrac⟩, by linarith, by linarith, by linarith⟩
  refine ⟨κ₀, (le_max_left _ _).trans (le_max_left _ _), hκ₀_lt, fun κ hκ0 hκ1 => ?_⟩
  have hκ_pos : 0 < κ := by
    have : 1 / 2 ≤ κ₀ := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hκ_inv2 : (κ⁻¹) ^ d ≤ 2 := by
    have hdist : dist κ 1 < η_d := by
      have : 1 - η_d / 2 < κ :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hκ0
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    have := hd_close hdist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have hκ_pow1 : κ ^ k ≤ 1 := pow_le_one₀ hκ_pos.le hκ1.le
  have hκ_pow0 : 0 ≤ κ ^ k := pow_nonneg hκ_pos.le k
  -- Change of variables for `x ↦ κ • x` on `Eucl d` (`volume` scales by `|κ|^{-d}`).
  have hdil_int := dilated_setIntegral_eq (d := d) hκ_pos
  -- Split `unitBall d` into inner `S₁ = ball 0 (1 - δ / 2)` and outer `S₂ = unitBall d \ S₁`.
  let S₁ : Set (Eucl d) := ball 0 (1 - δ / 2)
  let S₂ : Set (Eucl d) := unitBall d \ S₁
  have hS₁_sub : S₁ ⊆ unitBall d := ball_subset_ball (by linarith)
  have hS_union : unitBall d = S₁ ∪ S₂ := (Set.union_sdiff_cancel hS₁_sub).symm
  have hmeas_dil := aestronglyMeasurable_dilated_ball hκ_pos hκ1 hf.1
  have hint_dil_all : IntegrableOn (fun x : Eucl d => rho x ^ α * (f (κ • x)) ^ 2)
      (unitBall d) volume := by
    have himg : (fun x : Eucl d => κ • x) '' unitBall d ⊆ unitBall d := by
      rintro _ ⟨x, hx, rfl⟩
      have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
      simp only [unitBall, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hκ_pos]
      nlinarith
    have hd1 := (hdil_int (fun y => rho y ^ α * (f y) ^ 2) (unitBall d) measurableSet_ball
      (hf.2.mono_set himg)).1
    refine hd1.mono'
      (((continuous_const.sub continuous_norm).continuousOn.rpow_const fun x hx =>
        Or.inr hα.le).aestronglyMeasurable measurableSet_ball |>.mul (hmeas_dil.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _)
      (sq_nonneg _))]
    have hle_rho : rho x ≤ rho (κ • x) := by
      unfold rho
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos]
      nlinarith [norm_nonneg x]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (rho_pos hx).le hle_rho hα.le)
      (sq_nonneg _)
  have hint_main : IntegrableOn
      (fun x : Eucl d => rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2) (unitBall d) volume := by
    refine ((hint_dil_all.add hf.2).const_mul 2).mono'
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun x hx =>
        Or.inr hα.le).aestronglyMeasurable measurableSet_ball).mul
        (((hmeas_dil.const_mul _).sub hf.1).pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hrnn : 0 ≤ rho x ^ α := Real.rpow_nonneg (rho_pos hx).le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
    have h2 : (κ ^ k * f (κ • x) - f x) ^ 2 ≤ 2 * (f (κ • x)) ^ 2 + 2 * (f x) ^ 2 := by
      have : (κ ^ k) ^ 2 ≤ 1 := by nlinarith
      have : (κ ^ k * f (κ • x)) ^ 2 ≤ (f (κ • x)) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (f (κ • x))]
      nlinarith [sq_nonneg (κ ^ k * f (κ • x) + f x)]
    calc rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2
        ≤ rho x ^ α * (2 * (f (κ • x)) ^ 2 + 2 * (f x) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hrnn
      _ = 2 * (rho x ^ α * (f (κ • x)) ^ 2 + rho x ^ α * (f x) ^ 2) := by ring
  -- Outer estimate on `S₂`: `< ε / 2`.
  have hS₂_est : (∫ x in S₂, rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2) < ε / 2 := by
    have himg2 : (fun x : Eucl d => κ • x) '' S₂ ⊆ unitBall d \ ball 0 (1 - δ) := by
      rintro _ ⟨x, ⟨hxB, hxnot⟩, rfl⟩
      have hlt : ‖x‖ < 1 := by simpa [unitBall] using hxB
      have hge : 1 - δ / 2 ≤ ‖x‖ := by simpa [S₁, not_lt] using hxnot
      have hfrac : (1 - δ) / (1 - δ / 2) < κ :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hκ0
      have hmul : 1 - δ < κ * (1 - δ / 2) := (div_lt_iff₀ (by linarith)).mp hfrac
      refine ⟨?_, ?_⟩
      · simp only [unitBall, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hκ_pos]; nlinarith
      · simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hκ_pos, not_lt]
        have : κ * (1 - δ / 2) ≤ κ * ‖x‖ := mul_le_mul_of_nonneg_left hge hκ_pos.le
        linarith
    have hS₂_meas : MeasurableSet S₂ := measurableSet_ball.diff measurableSet_ball
    have hd2 := hdil_int (fun y => rho y ^ α * (f y) ^ 2) S₂ hS₂_meas
      (hf.2.mono_set (himg2.trans sdiff_subset))
    have hpt2 : ∀ x ∈ S₂, rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2 ≤
        2 * (rho (κ • x) ^ α * (f (κ • x)) ^ 2) + 2 * (rho x ^ α * (f x) ^ 2) := by
      intro x hx
      have hrp := rho_pos hx.1
      have hrle : rho x ^ α ≤ rho (κ • x) ^ α := by
        refine Real.rpow_le_rpow hrp.le ?_ hα.le
        unfold rho; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos]
        nlinarith [norm_nonneg x]
      have h2 : (κ ^ k * f (κ • x) - f x) ^ 2 ≤ 2 * (f (κ • x)) ^ 2 + 2 * (f x) ^ 2 := by
        have hk2 : (κ ^ k) ^ 2 ≤ 1 := by nlinarith
        have : (κ ^ k * f (κ • x)) ^ 2 ≤ (f (κ • x)) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg (f (κ • x))]
        nlinarith [sq_nonneg (κ ^ k * f (κ • x) + f x)]
      calc rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2
          ≤ rho x ^ α * (2 * (f (κ • x)) ^ 2 + 2 * (f x) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hrp.le _)
        _ ≤ 2 * (rho (κ • x) ^ α * (f (κ • x)) ^ 2) + 2 * (rho x ^ α * (f x) ^ 2) := by
            nlinarith [sq_nonneg (f (κ • x))]
    have hS₂_sub_tail : S₂ ⊆ unitBall d \ ball 0 (1 - δ) :=
      Set.sdiff_subset_sdiff_right (ball_subset_ball (by linarith))
    have hmono := setIntegral_mono_on (hint_main.mono_set sdiff_subset)
      ((hd2.1.const_mul 2).add ((hf.2.mono_set sdiff_subset).const_mul 2)) hS₂_meas hpt2
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hd2.1.const_mul 2) ((hf.2.mono_set sdiff_subset).const_mul 2),
      integral_const_mul, integral_const_mul, hd2.2] at hmono
    have hi1 : (∫ y in (fun x : Eucl d => κ • x) '' S₂, rho y ^ α * (f y) ^ 2) ≤
        ∫ y in unitBall d \ ball 0 (1 - δ), rho y ^ α * (f y) ^ 2 :=
        setIntegral_mono_set (hf.2.mono_set sdiff_subset)
          ((ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)).mono fun y hy =>
            mul_nonneg (Real.rpow_nonneg (rho_pos hy.1).le _) (sq_nonneg _))
          himg2.eventuallyLE
    have hi2 : (∫ x in S₂, rho x ^ α * (f x) ^ 2) ≤
        ∫ y in unitBall d \ ball 0 (1 - δ), rho y ^ α * (f y) ^ 2 :=
      setIntegral_mono_set (hf.2.mono_set sdiff_subset)
        ((ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)).mono fun y hy =>
          mul_nonneg (Real.rpow_nonneg (rho_pos hy.1).le _) (sq_nonneg _))
        hS₂_sub_tail.eventuallyLE
    have hi1_nn : 0 ≤ ∫ y in (fun x : Eucl d => κ • x) '' S₂, rho y ^ α * (f y) ^ 2 :=
      setIntegral_nonneg
        (by
          have : (fun x : Eucl d => κ • x) '' S₂ = (fun y : Eucl d => κ⁻¹ • y) ⁻¹' S₂ := by
            ext y; constructor
            · rintro ⟨x, hx, rfl⟩; simpa [smul_smul, inv_mul_cancel₀ hκ_pos.ne'] using hx
            · intro hy; exact ⟨κ⁻¹ • y, hy, by simp [smul_smul, mul_inv_cancel₀ hκ_pos.ne']⟩
          rw [this]; exact (continuous_const_smul κ⁻¹).measurable hS₂_meas)
        fun y hy => mul_nonneg (Real.rpow_nonneg (rho_pos (himg2 hy).1).le _) (sq_nonneg _)
    have hmul_kd : (κ⁻¹) ^ d * (∫ y in (fun x : Eucl d => κ • x) '' S₂, rho y ^ α * (f y) ^ 2) ≤
        2 * (∫ y in unitBall d \ ball 0 (1 - δ), rho y ^ α * (f y) ^ 2) :=
      (mul_le_mul_of_nonneg_right hκ_inv2 hi1_nn).trans (mul_le_mul_of_nonneg_left hi1 (by
        norm_num))
    linarith
  -- Inner estimate on `S₁`: `< ε / 2`.
  have hS₁_est : (∫ x in S₁, rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2) < ε / 2 := by
    have hpt1 : ∀ x ∈ S₁, rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2 ≤
        3 * (fR (κ • x) - g (κ • x)) ^ 2 + 3 * (κ ^ k * g (κ • x) - g x) ^ 2 +
          3 * (fR x - g x) ^ 2 := by
      intro x hx
      have hxr : ‖x‖ < 1 - δ / 2 := by rwa [mem_ball, dist_zero_right] at hx
      have hR_gt : 1 - δ / 2 < R := by dsimp only [R]; linarith
      have hxR : x ∈ ball (0 : Eucl d) R := by
        rw [mem_ball, dist_zero_right]; exact hxr.trans hR_gt
      have hκxR : κ • x ∈ ball (0 : Eucl d) R := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos]
        exact (mul_le_of_le_one_left (norm_nonneg x) hκ1.le).trans_lt (hxr.trans hR_gt)
      have hf1 : f x = fR x := (Set.indicator_of_mem hxR f).symm
      have hf2 : f (κ • x) = fR (κ • x) := (Set.indicator_of_mem hκxR f).symm
      have hr1 : rho x ^ α ≤ 1 := Real.rpow_le_one (rho_pos (hS₁_sub hx)).le (rho_le_one x) hα.le
      have hr0 : 0 ≤ rho x ^ α := Real.rpow_nonneg (rho_pos (hS₁_sub hx)).le _
      rw [hf1, hf2]
      have hsub_id : κ ^ k * fR (κ • x) - fR x =
          (κ ^ k * (fR (κ • x) - g (κ • x))) + (κ ^ k * g (κ • x) - g x) - (fR x - g x) := by
        ring
      have h3 := three_sq_ineq (κ ^ k * (fR (κ • x) - g (κ • x)))
        (κ ^ k * g (κ • x) - g x) (fR x - g x)
      have ha : 3 * (κ ^ k * (fR (κ • x) - g (κ • x))) ^ 2 ≤
          3 * (fR (κ • x) - g (κ • x)) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hκ_pow0 hκ_pow1)) (by norm_num)
      rw [hsub_id]
      exact (mul_le_of_le_one_left (sq_nonneg _) hr1).trans
        (h3.trans (add_le_add (add_le_add ha le_rfl) le_rfl))
    have hd_fg := hdil_int (fun y => (fR y - g y) ^ 2) S₁ measurableSet_ball
      hfg_int2.integrableOn
    have hg_diff_int : IntegrableOn (fun x : Eucl d => (κ ^ k * g (κ • x) - g x) ^ 2)
        S₁ volume :=
      ((((hg_cont.comp (continuous_const_smul κ)).const_mul _).sub hg_cont).pow
        2).continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 - δ / 2))
        |>.mono_set ball_subset_closedBall
    have hmono1 := setIntegral_mono_on (hint_main.mono_set hS₁_sub)
      (((hd_fg.1.const_mul 3).add (hg_diff_int.const_mul 3)).add
        (hfg_int2.integrableOn.const_mul 3)) measurableSet_ball hpt1
    rw [setIntegral_add3 (hd_fg.1.const_mul 3) (hg_diff_int.const_mul 3)
          (hfg_int2.integrableOn.const_mul 3),
        integral_const_mul, integral_const_mul, integral_const_mul, hd_fg.2] at hmono1
    have hj1 : (∫ y in (fun x : Eucl d => κ • x) '' S₁, (fR y - g y) ^ 2) ≤ ε / 48 :=
      (setIntegral_le_integral hfg_int2 (Eventually.of_forall fun _ => sq_nonneg _)).trans
        hfg_small
    have hj1_nn : 0 ≤ ∫ y in (fun x : Eucl d => κ • x) '' S₁, (fR y - g y) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hj3 : (∫ x in S₁, (fR x - g x) ^ 2) ≤ ε / 48 :=
      (setIntegral_le_integral hfg_int2 (Eventually.of_forall fun _ => sq_nonneg _)).trans
        hfg_small
    have hj2_pt : ∀ x ∈ S₁, (κ ^ k * g (κ • x) - g x) ^ 2 ≤ ε / (12 * V) := fun x hx =>
      dilation_uc_sq_le (by positivity) hκ1
        (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hκ0)
        (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hκ0)
        (fun h => huc_g h) (fun h => hk_close h) hMg
        (by have hlt := hS₁_sub hx; rwa [unitBall, mem_ball, dist_zero_right] at hlt)
    have hvlt : (volume S₁).toReal < V :=
      (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hS₁_sub)).trans_lt
        (lt_add_one (volume (unitBall d)).toReal)
    have hj2 : (∫ x in S₁, (κ ^ k * g (κ • x) - g x) ^ 2) < ε / 12 :=
      setIntegral_ball_lt_of_le hε (by positivity) measurableSet_ball measure_ball_lt_top.ne
        hvlt hg_diff_int hj2_pt
    have hmul_j1 : (κ⁻¹) ^ d * (∫ y in (fun x : Eucl d => κ • x) '' S₁, (fR y - g y) ^ 2) ≤
        ε / 24 :=
      ((mul_le_mul_of_nonneg_right hκ_inv2 hj1_nn).trans
        (mul_le_mul_of_nonneg_left hj1 (by norm_num))).trans_eq (by ring)
    have h3_sum : 3 * ((κ⁻¹) ^ d * ∫ y in (fun x : Eucl d => κ • x) '' S₁, (fR y - g y) ^ 2) +
        3 * (∫ x in S₁, (κ ^ k * g (κ • x) - g x) ^ 2) +
        3 * (∫ x in S₁, (fR x - g x) ^ 2) <
        3 * (ε / 24) + 3 * (ε / 12) + 3 * (ε / 48) :=
      add_lt_add_of_lt_of_le
        (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hmul_j1 (by norm_num))
          (mul_lt_mul_of_pos_left hj2 (by norm_num)))
        (mul_le_mul_of_nonneg_left hj3 (by norm_num))
    exact (hmono1.trans_lt h3_sum).trans (by linarith)
  have hsplit : (∫ x in unitBall d, rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2) =
      (∫ x in S₁, rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2) +
        (∫ x in S₂, rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2) := by
    conv_lhs => rw [hS_union]
    exact setIntegral_union disjoint_sdiff_right
      (measurableSet_ball.diff measurableSet_ball)
      (hint_main.mono_set hS₁_sub) (hint_main.mono_set sdiff_subset)
  linarith

/-- Smooth approximation of `w(x) = u(κ • x)` (`κ ∈ (1/2, 1)`) via mollification on `ball 0 R`. -/
private lemma smooth_of_dilated_mollify {d : ℕ} {κ η : ℝ} (hκ0 : 0 < κ) (_hκ1 : κ < 1)
    (hη : 0 < η) (hη_small : κ + η < (1 + κ) / 2)
    {u g : Eucl d → ℝ} {i : Fin d} (hw : HasWeakPartial u g i) :
    let R := (1 + κ) / 2
    let w : Eucl d → ℝ := fun x => mollify η hη ((ball 0 R).indicator u) (κ • x)
    ContDiff ℝ (⊤ : ℕ∞) w ∧
      ∀ x ∈ unitBall d,
        fderiv ℝ w x (eBasis i) = κ * mollify η hη ((ball 0 R).indicator g) (κ • x) := by
  intro R w
  have hR1 : R < 1 := by dsimp [R]; linarith
  have huR : Integrable ((ball 0 R).indicator u) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (((hw.1.mono_set (closedBall_subset_ball hR1)).integrableOn_isCompact (isCompact_closedBall 0
        R)).mono_set ball_subset_closedBall)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (mollify η hη ((ball 0 R).indicator u)) :=
    contDiff_mollify hη huR.locallyIntegrable
  have hcd_w : ContDiff ℝ (⊤ : ℕ∞) w := hcd.comp (κ • ContinuousLinearMap.id ℝ (Eucl d)).contDiff
  refine ⟨hcd_w, fun x hx => ?_⟩
  have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
  have hκx : κ • x ∈ ball (0 : Eucl d) κ := by
    simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hκ0]
    nlinarith
  let m := mollify η hη ((ball 0 R).indicator u)
  have h1 : HasFDerivAt m (fderiv ℝ m (κ • x)) (κ • x) :=
    (hcd.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun y : Eucl d => κ • y) (κ • ContinuousLinearMap.id ℝ (Eucl d)) x :=
    (κ • ContinuousLinearMap.id ℝ (Eucl d)).hasFDerivAt
  have h3 := (h1.comp x h2).fderiv
  change (fderiv ℝ (m ∘ fun y : Eucl d => κ • y) x) (eBasis i) = _
  rw [h3]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  rw [fderiv_mollify_ball_eq hw hη hη_small hR1 hκx]

private lemma weighted_mollify_dilated_close {d : ℕ} (_hd : 1 ≤ d) {α κ η : ℝ}
    (hα : 0 < α) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hη : 0 < η) (k : ℕ)
    {f : Eucl d → ℝ} (hf : InWeightedL2 α f) :
    let R := (1 + κ) / 2
    (∫ x in unitBall d,
        rho x ^ α * (κ ^ k * mollify η hη ((ball 0 R).indicator f) (κ • x) -
          κ ^ k * f (κ • x)) ^ 2) ≤
      (κ⁻¹) ^ d * ∫ y, (mollify η hη ((ball 0 R).indicator f) y -
        (ball 0 R).indicator f y) ^ 2 := by
  intro R
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hfR := integrable_indicator_of_inWeightedL2 hf hR1
  let fR := (ball (0 : Eucl d) R).indicator f
  let m := mollify η hη fR
  have hdiff2 : Integrable (fun y : Eucl d => (m y - fR y) ^ 2) volume := by
    refine (((integral_sq_mollify_le hη hfR.1 hfR.2).1.add hfR.2).const_mul 2).mono'
      ((((contDiff_mollify hη hfR.1.locallyIntegrable).continuous.aestronglyMeasurable).sub
        hfR.1.aestronglyMeasurable).pow 2)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (m y + fR y)]
  have hscale : (∫ x : Eucl d, (m (κ • x) - fR (κ • x)) ^ 2) =
      (κ⁻¹) ^ d * ∫ y : Eucl d, (m y - fR y) ^ 2 := by
    have := Measure.integral_comp_smul (μ := (volume : Measure (Eucl d)))
      (fun y : Eucl d => (m y - fR y) ^ 2) κ
    simpa [finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos hκ0, inv_pow] using this
  have hcomp_int : Integrable (fun x : Eucl d => (m (κ • x) - fR (κ • x)) ^ 2) volume := by
    have hmap : Measure.map (fun x : Eucl d => κ • x) volume =
        ENNReal.ofReal ((κ⁻¹) ^ d) • (volume : Measure (Eucl d)) := by
      ext U hU
      rw [Measure.map_apply (continuous_const_smul κ).measurable hU]
      have hpreU : (fun x : Eucl d => κ • x) ⁻¹' U = κ⁻¹ • U := by
        ext x
        simp only [Set.mem_preimage,
          Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hκ0.ne'), inv_inv]
      rw [hpreU, Measure.addHaar_smul, finrank_euclideanSpace_fin, Measure.smul_apply,
        smul_eq_mul, abs_of_pos (pow_pos (inv_pos.mpr hκ0) d)]
    have hs : Integrable (fun y : Eucl d => (m y - fR y) ^ 2)
        (Measure.map (fun x : Eucl d => κ • x) volume) := by
      rw [hmap]; exact hdiff2.smul_measure ENNReal.ofReal_ne_top
    exact hs.comp_measurable (continuous_const_smul κ).measurable
  have hpt : ∀ x ∈ unitBall d,
      rho x ^ α * (κ ^ k * m (κ • x) - κ ^ k * f (κ • x)) ^ 2 ≤
        (m (κ • x) - fR (κ • x)) ^ 2 := by
    intro x hx
    have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
    have hκR : κ • x ∈ ball (0 : Eucl d) R := by
      simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hκ0, R]
      nlinarith [norm_nonneg x]
    have hfx : f (κ • x) = fR (κ • x) := by simp [fR, hκR]
    have hr1 : rho x ^ α ≤ 1 := Real.rpow_le_one (rho_pos hx).le (rho_le_one x) hα.le
    have hk1 : (κ ^ k) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg hκ0.le k) (pow_le_one₀ hκ0.le hκ1.le)
    rw [hfx, ← mul_sub, mul_pow]
    calc rho x ^ α * ((κ ^ k) ^ 2 * (m (κ • x) - fR (κ • x)) ^ 2)
        ≤ 1 * (1 * (m (κ • x) - fR (κ • x)) ^ 2) :=
          mul_le_mul hr1 (mul_le_mul_of_nonneg_right hk1 (sq_nonneg _))
            (by positivity) zero_le_one
      _ = (m (κ • x) - fR (κ • x)) ^ 2 := by ring
  have hlhs_meas : AEStronglyMeasurable
      (fun x : Eucl d => rho x ^ α * (κ ^ k * m (κ • x) - κ ^ k * f (κ • x)) ^ 2)
      (volume.restrict (unitBall d)) := by
    have heq : Set.EqOn
        (fun x : Eucl d => rho x ^ α * (κ ^ k * m (κ • x) - κ ^ k * f (κ • x)) ^ 2)
        (fun x : Eucl d => rho x ^ α * (κ ^ k * m (κ • x) - κ ^ k * fR (κ • x)) ^ 2)
        (unitBall d) := by
      intro x hx
      have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
      have hκR : κ • x ∈ ball (0 : Eucl d) R := by
        simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hκ0, R]
        nlinarith [norm_nonneg x]
      simp [fR, hκR]
    have hmap : Measure.map (fun x : Eucl d => κ • x) volume =
        ENNReal.ofReal ((κ⁻¹) ^ d) • (volume : Measure (Eucl d)) := by
      ext U hU
      rw [Measure.map_apply (continuous_const_smul κ).measurable hU]
      have hpreU : (fun x : Eucl d => κ • x) ⁻¹' U = κ⁻¹ • U := by
        ext x
        simp only [Set.mem_preimage,
          Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hκ0.ne'), inv_inv]
      rw [hpreU, Measure.addHaar_smul, finrank_euclideanSpace_fin, Measure.smul_apply,
        smul_eq_mul, abs_of_pos (pow_pos (inv_pos.mpr hκ0) d)]
    have hq : Measure.QuasiMeasurePreserving (fun x : Eucl d => κ • x) volume volume :=
      ⟨(continuous_const_smul κ).measurable,
        Measure.AbsolutelyContinuous.mk fun U hU hU0 => by rw [hmap]; simp [hU0]⟩
    have hm2 : AEStronglyMeasurable
        (fun x : Eucl d => rho x ^ α * (κ ^ k * m (κ • x) - κ ^ k * fR (κ • x)) ^ 2)
        (volume.restrict (unitBall d)) :=
      (((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hα.le).aestronglyMeasurable measurableSet_ball).mul
        ((((((contDiff_mollify hη hfR.1.locallyIntegrable).continuous.comp
          (continuous_const_smul κ)).aestronglyMeasurable.const_mul _).sub
          ((hfR.1.aestronglyMeasurable.comp_quasiMeasurePreserving hq).const_mul _)).pow
          2).restrict)
    exact hm2.congr (ae_restrict_of_forall_mem measurableSet_ball fun x hx => (heq hx).symm)
  have hlhs_int : IntegrableOn
      (fun x : Eucl d => rho x ^ α * (κ ^ k * m (κ • x) - κ ^ k * f (κ • x)) ^ 2)
      (unitBall d) volume := by
    refine hcomp_int.integrableOn.mono' hlhs_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _)
      (sq_nonneg _))]
    exact hpt x hx
  exact (setIntegral_mono_on hlhs_int hcomp_int.integrableOn measurableSet_ball hpt).trans
    ((setIntegral_le_integral hcomp_int (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq
      hscale)

/-- Helper combining dilation and mollification errors in `L²_α`. -/
private lemma combine_weighted_sq_err {d : ℕ} {α : ℝ} (hα : 0 < α)
    {a b c : Eucl d → ℝ}
    (hab_m : AEStronglyMeasurable (fun x => a x - b x) (volume.restrict (unitBall d)))
    (hbc_m : AEStronglyMeasurable (fun x => b x - c x) (volume.restrict (unitBall d)))
    (hab : IntegrableOn (fun x => rho x ^ α * (a x - b x) ^ 2) (unitBall d) volume)
    (hbc : IntegrableOn (fun x => rho x ^ α * (b x - c x) ^ 2) (unitBall d) volume) :
    IntegrableOn (fun x => rho x ^ α * (a x - c x) ^ 2) (unitBall d) volume ∧
      (∫ x in unitBall d, rho x ^ α * (a x - c x) ^ 2) ≤
        2 * (∫ x in unitBall d, rho x ^ α * (a x - b x) ^ 2) +
          2 * (∫ x in unitBall d, rho x ^ α * (b x - c x) ^ 2) := by
  have hpt : ∀ x ∈ unitBall d, rho x ^ α * (a x - c x) ^ 2 ≤
      2 * (rho x ^ α * (a x - b x) ^ 2) + 2 * (rho x ^ α * (b x - c x) ^ 2) := by
    intro x hx
    have hr := Real.rpow_nonneg (rho_pos hx).le α
    have h2 : (a x - c x) ^ 2 ≤ 2 * (a x - b x) ^ 2 + 2 * (b x - c x) ^ 2 := by
      nlinarith [sq_nonneg ((a x - b x) - (b x - c x))]
    nlinarith
  have hac_m : AEStronglyMeasurable (fun x => rho x ^ α * (a x - c x) ^ 2)
      (volume.restrict (unitBall d)) := by
    have hsub : ∀ x, a x - c x = (a x - b x) + (b x - c x) := fun x => by ring
    simp_rw [hsub]
    exact (((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
      Or.inr hα.le).aestronglyMeasurable measurableSet_ball).mul ((hab_m.add hbc_m).pow 2)
  have hrhs : IntegrableOn
      (fun x => 2 * (rho x ^ α * (a x - b x) ^ 2) + 2 * (rho x ^ α * (b x - c x) ^ 2))
      (unitBall d) volume := (hab.const_mul 2).add (hbc.const_mul 2)
  have hint : IntegrableOn (fun x => rho x ^ α * (a x - c x) ^ 2) (unitBall d) volume := by
    refine hrhs.mono' hac_m ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _)
      (sq_nonneg _))]
    exact hpt x hx
  refine ⟨hint, ?_⟩
  refine (setIntegral_mono_on hint hrhs measurableSet_ball hpt).trans_eq ?_
  rw [integral_add (hab.const_mul 2) (hbc.const_mul 2), integral_const_mul, integral_const_mul]

/-- Smooth density in `H¹ = L²_σ ∩ Ḣ¹_{σ+1}`: every `(v, dv)` with `InWeightedH1 σ v dv` can be
approximated arbitrarily closely in `‖·‖_1` by a globally smooth `w ∈ C^∞(ℝ^d)`. -/
private lemma dilated_mollify_total_err {d : ℕ} (hd : 1 ≤ d) {κ η ε : ℝ}
    (hκ_pos : 0 < κ) (hκ_lt1 : κ < 1) (hη : 0 < η)
    (α : ℝ) (hα : 0 < α) (k : ℕ) (f : Eucl d → ℝ) (hf : InWeightedL2 α f)
    (he1 : (∫ x in unitBall d, rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2) < ε / 4)
    (he2 : (∫ y, (mollify η hη ((ball 0 ((1 + κ) / 2)).indicator f) y -
      (ball 0 ((1 + κ) / 2)).indicator f y) ^ 2) < ε / (4 * (κ⁻¹) ^ d)) :
    (∫ x in unitBall d, rho x ^ α *
      (κ ^ k * mollify η hη ((ball 0 ((1 + κ) / 2)).indicator f) (κ • x) - f x) ^ 2) < ε := by
  let R : ℝ := (1 + κ) / 2
  have hR_lt1 : R < 1 := by dsimp only [R]; linarith
  have hc_pos : 0 < (κ⁻¹) ^ d := pow_pos (inv_pos.mpr hκ_pos) d
  have hm1 := weighted_mollify_dilated_close hd hα hκ_pos hκ_lt1 hη k hf
  have hfR := integrable_indicator_of_inWeightedL2 hf hR_lt1
  have hm_c : Continuous (fun x : Eucl d =>
      κ ^ k * mollify η hη ((ball 0 R).indicator f) (κ • x)) :=
    continuous_const.mul
      ((contDiff_mollify hη hfR.1.locallyIntegrable).continuous.comp (continuous_const_smul κ))
  have hm0 : IntegrableOn (fun x : Eucl d => rho x ^ α *
      (κ ^ k * mollify η hη ((ball 0 R).indicator f) (κ • x)) ^ 2) (unitBall d) volume :=
    ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
      Or.inr hα.le).mul (hm_c.pow 2).continuousOn).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have himg_u : (fun x : Eucl d => κ • x) '' unitBall d ⊆ unitBall d := by
    rintro _ ⟨x, hx, rfl⟩
    have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
    simp only [unitBall, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hκ_pos]
    nlinarith
  have hq : Measure.QuasiMeasurePreserving (fun x : Eucl d => κ • x)
      (volume.restrict (unitBall d)) (volume.restrict (unitBall d)) := by
    refine ⟨(continuous_const_smul κ).measurable, Measure.AbsolutelyContinuous.mk fun U hU hU0 =>
      ?_⟩
    rw [Measure.map_apply (continuous_const_smul κ).measurable hU,
      Measure.restrict_apply ((continuous_const_smul κ).measurable hU)]
    have hsubU : (fun x : Eucl d => κ • x) ⁻¹' U ∩ unitBall d ⊆ κ⁻¹ • (U ∩ unitBall d) :=
      fun x ⟨hxU, hxB⟩ => ⟨κ • x, ⟨hxU, himg_u ⟨x, hxB, rfl⟩⟩,
        by simp [smul_smul, inv_mul_cancel₀ hκ_pos.ne']⟩
    refine measure_mono_null hsubU ?_
    rw [Measure.addHaar_smul, ← Measure.restrict_apply hU, hU0, mul_zero]
  have hf_dil_m : AEStronglyMeasurable (fun x : Eucl d => κ ^ k * f (κ • x))
      (volume.restrict (unitBall d)) :=
    (hf.1.comp_quasiMeasurePreserving hq).const_mul _
  have hfdil_int : IntegrableOn (fun x : Eucl d => rho x ^ α * (f (κ • x)) ^ 2)
      (unitBall d) volume := by
    have hd_fR := (dilated_setIntegral_eq hκ_pos
      (fun y : Eucl d => ((ball 0 R).indicator f y) ^ 2) (unitBall d) measurableSet_ball
      hfR.2.integrableOn).1
    refine hd_fR.mono'
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hα.le).aestronglyMeasurable measurableSet_ball).mul
        ((hf.1.comp_quasiMeasurePreserving hq).pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
    have hκR : κ • x ∈ ball (0 : Eucl d) R := by
      simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos, R]
      nlinarith [norm_nonneg x]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _)
      (sq_nonneg _))]
    simp only [hκR, indicator_of_mem]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (Real.rpow_le_one (rho_pos hx).le (rho_le_one x) hα.le)
  have hk1 : (κ ^ k) ^ 2 ≤ 1 :=
    pow_le_one₀ (pow_nonneg hκ_pos.le k) (pow_le_one₀ hκ_pos.le hκ_lt1.le)
  have hint1 : IntegrableOn (fun x : Eucl d => rho x ^ α *
      (κ ^ k * mollify η hη ((ball 0 R).indicator f) (κ • x) - κ ^ k * f (κ • x)) ^ 2)
      (unitBall d) volume := by
    refine ((hm0.add hfdil_int).const_mul 2).mono'
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hα.le).aestronglyMeasurable measurableSet_ball).mul
        ((hm_c.aestronglyMeasurable.restrict.sub hf_dil_m).pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hrnn := Real.rpow_nonneg (rho_pos hx).le α
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
    have hq2 : (κ ^ k * f (κ • x)) ^ 2 ≤ (f (κ • x)) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (f (κ • x))]
    set p := κ ^ k * mollify η hη ((ball 0 R).indicator f) (κ • x)
    set q := κ ^ k * f (κ • x)
    have : (p - q) ^ 2 ≤ 2 * p ^ 2 + 2 * (f (κ • x)) ^ 2 := by nlinarith [sq_nonneg (p + q)]
    dsimp only [Pi.add_apply]; nlinarith
  have hint2 : IntegrableOn (fun x : Eucl d => rho x ^ α * (κ ^ k * f (κ • x) - f x) ^ 2)
      (unitBall d) volume := by
    refine ((hfdil_int.add hf.2).const_mul 2).mono'
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hα.le).aestronglyMeasurable measurableSet_ball).mul
        ((hf_dil_m.sub hf.1).pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hrnn := Real.rpow_nonneg (rho_pos hx).le α
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
    have hq2 : (κ ^ k * f (κ • x)) ^ 2 ≤ (f (κ • x)) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (f (κ • x))]
    have : (κ ^ k * f (κ • x) - f x) ^ 2 ≤ 2 * (f (κ • x)) ^ 2 + 2 * (f x) ^ 2 := by
      nlinarith [sq_nonneg (κ ^ k * f (κ • x) + f x)]
    dsimp only [Pi.add_apply]; nlinarith
  have hc := (combine_weighted_sq_err hα
    (hm_c.aestronglyMeasurable.restrict.sub hf_dil_m) (hf_dil_m.sub hf.1) hint1 hint2).2
  have hm1_lt : (∫ x in unitBall d, rho x ^ α *
      (κ ^ k * mollify η hη ((ball 0 R).indicator f) (κ • x) - κ ^ k * f (κ • x)) ^ 2) <
      ε / 4 :=
    hm1.trans_lt ((mul_lt_mul_of_pos_left he2 hc_pos).trans_eq (by
      have hne : (κ⁻¹) ^ d ≠ 0 := hc_pos.ne'; field_simp))
  linarith

private lemma exists_smooth_approx_H1 {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ)
    {v : Eucl d → ℝ} {dv : Fin d → Eucl d → ℝ} (hv : InWeightedH1 σ v dv)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Eucl d → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧
      (∫ x in unitBall d, rho x ^ σ * (w x - v x) ^ 2) < ε ∧
      ∀ i : Fin d,
        (∫ x in unitBall d, rho x ^ (σ + 1) * (fderiv ℝ w x (eBasis i) - dv i x) ^ 2) < ε := by
  rcases exists_dilation_weightedL2_close hd hσ 0 hv.2.1 (show 0 < ε / 4 by positivity)
    with ⟨κ₀, hκ₀_ge, hκ₀_lt, hκ_v⟩
  choose κ₁ hκ₁_ge hκ₁_lt hκ_dv using fun i : Fin d =>
    exists_dilation_weightedL2_close hd (by linarith : 0 < σ + 1) 1 (hv.2.2 i)
      (show 0 < ε / 4 by positivity)
  let Λ : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) κ₁
  have hΛ_lt : max κ₀ Λ < 1 :=
    max_lt hκ₀_lt ((Finset.sup'_lt_iff _).mpr fun i _ => hκ₁_lt i)
  set κ : ℝ := (max κ₀ Λ + 1) / 2
  have hκ_gt0 : κ₀ < κ := by dsimp [κ]; linarith [le_max_left κ₀ Λ]
  have hκ_gt1 : ∀ i : Fin d, κ₁ i < κ := fun i => by
    have : κ₁ i ≤ Λ := Finset.le_sup' κ₁ (Finset.mem_univ i)
    dsimp [κ]; linarith [le_max_right κ₀ Λ]
  have hκ_lt1 : κ < 1 := by dsimp [κ]; linarith
  have hκ_pos : 0 < κ := by linarith
  set R : ℝ := (1 + κ) / 2
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hc_pos : 0 < (κ⁻¹) ^ d := pow_pos (inv_pos.mpr hκ_pos) d
  have hvR := integrable_indicator_of_inWeightedL2 hv.2.1 hR1
  rcases exists_mollify_l2_close hvR.1 hvR.2 (show 0 < ε / (4 * (κ⁻¹) ^ d) by positivity)
    with ⟨δ₀, hδ₀, hδ_v⟩
  choose δ₁ hδ₁ hδ_dv using fun i : Fin d =>
    let hR := integrable_indicator_of_inWeightedL2 (hv.2.2 i) hR1
    exists_mollify_l2_close hR.1 hR.2 (show 0 < ε / (4 * (κ⁻¹) ^ d) by positivity)
  let Δ : ℝ := Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) δ₁
  have hΔ_pos : 0 < min (min δ₀ Δ) ((1 - κ) / 2) :=
    lt_min (lt_min hδ₀ ((Finset.lt_inf'_iff _).mpr fun i _ => hδ₁ i)) (by linarith)
  set η : ℝ := min (min δ₀ Δ) ((1 - κ) / 2) / 2
  have hη : 0 < η := half_pos hΔ_pos
  have hη_lt : η < min (min δ₀ Δ) ((1 - κ) / 2) := half_lt_self hΔ_pos
  have hη_small : κ + η < R := by
    have : η < (1 - κ) / 2 := hη_lt.trans_le (min_le_right _ _)
    dsimp [R]; linarith
  let w : Eucl d → ℝ := fun x => mollify η hη ((ball 0 R).indicator v) (κ • x)
  have hcd_w : ContDiff ℝ (⊤ : ℕ∞) w :=
    (smooth_of_dilated_mollify hκ_pos hκ_lt1 hη hη_small (hv.1 ⟨0, by omega⟩)).1
  have hq : Measure.QuasiMeasurePreserving (fun x : Eucl d => κ • x)
      (volume.restrict (unitBall d)) (volume.restrict (unitBall d)) := by
    refine ⟨(continuous_const_smul κ).measurable,
      Measure.AbsolutelyContinuous.mk fun U hU hU0 => ?_⟩
    rw [Measure.map_apply (continuous_const_smul κ).measurable hU,
      Measure.restrict_apply ((continuous_const_smul κ).measurable hU)]
    have hsubU : (fun x : Eucl d => κ • x) ⁻¹' U ∩ unitBall d ⊆ κ⁻¹ • (U ∩ unitBall d) := by
      intro x ⟨hxU, hxB⟩
      have hlt : ‖x‖ < 1 := by simpa [unitBall] using hxB
      exact ⟨κ • x, ⟨hxU, by simp [unitBall, norm_smul, abs_of_pos hκ_pos]; nlinarith⟩,
        by simp [smul_smul, inv_mul_cancel₀ hκ_pos.ne']⟩
    refine nonpos_iff_eq_zero.mp ((measure_mono hsubU).trans ?_)
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin]
    rw [Measure.restrict_apply hU] at hU0
    simp [hU0]
  have hint_err := dilated_mollify_total_err (ε := ε) hd hκ_pos hκ_lt1 hη
  refine ⟨w, hcd_w, ?_, fun i => ?_⟩
  · have := hint_err σ hσ 0 v hv.2.1 (hκ_v κ hκ_gt0 hκ_lt1)
      (hδ_v η hη (hη_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    simpa [w] using this
  · have hη_i : η < δ₁ i := hη_lt.trans_le
      ((min_le_left _ _).trans ((min_le_right _ _).trans (Finset.inf'_le δ₁ (Finset.mem_univ i))))
    have := hint_err (σ + 1) (by linarith) 1 (dv i) (hv.2.2 i)
      (hκ_dv i κ (hκ_gt1 i) hκ_lt1) (hδ_dv i η hη hη_i)
    have hfd_eq := (smooth_of_dilated_mollify hκ_pos hκ_lt1 hη hη_small (hv.1 i)).2
    have hcongr : (∫ x in unitBall d,
        rho x ^ (σ + 1) * (fderiv ℝ w x (eBasis i) - dv i x) ^ 2) =
        ∫ x in unitBall d, rho x ^ (σ + 1) *
          (κ ^ 1 * mollify η hη ((ball 0 R).indicator (dv i)) (κ • x) - dv i x) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      rw [hfd_eq x hx, pow_one]
    exact hcongr.trans_lt this

/-- Smooth density in `H² = L²_σ ∩ Ḣ¹_{σ+1} ∩ Ḣ²_{σ+2}`: every `(u, du, d2u)` with
`InWeightedH2 σ u du d2u` can be approximated arbitrarily closely in `‖·‖_2` by `w ∈ C^∞(ℝ^d)`. -/
private lemma exists_smooth_approx_H2 {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ)
    {u : Eucl d → ℝ} {du : Fin d → Eucl d → ℝ} {d2u : Fin d → Fin d → Eucl d → ℝ}
    (hu : InWeightedH2 σ u du d2u) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Eucl d → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧
      (∫ x in unitBall d, rho x ^ σ * (w x - u x) ^ 2) < ε ∧
      (∀ i : Fin d,
        (∫ x in unitBall d, rho x ^ (σ + 1) * (fderiv ℝ w x (eBasis i) - du i x) ^ 2) < ε) ∧
      ∀ i j : Fin d,
        (∫ x in unitBall d, rho x ^ (σ + 2) *
          (fderiv ℝ (fun y => fderiv ℝ w y (eBasis i)) x (eBasis j) - d2u i j x) ^ 2) < ε := by
  have hne1 : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hne2 : (Finset.univ : Finset (Fin d × Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rcases exists_dilation_weightedL2_close hd hσ 0 hu.2.1 (show 0 < ε / 4 by positivity)
    with ⟨κ₀, hκ₀_ge, hκ₀_lt, hκ_u⟩
  choose κ₁ _ hκ₁_lt hκ_du using fun i : Fin d =>
    exists_dilation_weightedL2_close hd (by linarith : 0 < σ + 1) 1 (hu.2.2.1 i)
      (show 0 < ε / 4 by positivity)
  choose κ₂ _ hκ₂_lt hκ_d2u using fun p : Fin d × Fin d =>
    exists_dilation_weightedL2_close hd (by linarith : 0 < σ + 2) 2 (hu.2.2.2 p.1 p.2)
      (show 0 < ε / 4 by positivity)
  let Λ : ℝ := max κ₀ (max (Finset.univ.sup' hne1 κ₁) (Finset.univ.sup' hne2 κ₂))
  have hΛ_lt : Λ < 1 := max_lt hκ₀_lt
    (max_lt ((Finset.sup'_lt_iff _).mpr fun i _ => hκ₁_lt i)
      ((Finset.sup'_lt_iff _).mpr fun p _ => hκ₂_lt p))
  set κ : ℝ := (Λ + 1) / 2
  have hκ_lt1 : κ < 1 := by dsimp [κ]; linarith
  have hκ_gtΛ : Λ < κ := by dsimp [κ]; linarith
  have hκ_pos : 0 < κ := by have : κ₀ ≤ Λ := le_max_left _ _; linarith
  set R : ℝ := (1 + κ) / 2
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hc_pos : 0 < (κ⁻¹) ^ d := pow_pos (inv_pos.mpr hκ_pos) d
  have huR := integrable_indicator_of_inWeightedL2 hu.2.1 hR1
  rcases exists_mollify_l2_close huR.1 huR.2 (show 0 < ε / (4 * (κ⁻¹) ^ d) by positivity)
    with ⟨δ₀, hδ₀, hδ_u⟩
  choose δ₁ hδ₁ hδ_du using fun i : Fin d =>
    let hR := integrable_indicator_of_inWeightedL2 (hu.2.2.1 i) hR1
    exists_mollify_l2_close hR.1 hR.2 (show 0 < ε / (4 * (κ⁻¹) ^ d) by positivity)
  choose δ₂ hδ₂ hδ_d2u using fun p : Fin d × Fin d =>
    let hR := integrable_indicator_of_inWeightedL2 (hu.2.2.2 p.1 p.2) hR1
    exists_mollify_l2_close hR.1 hR.2 (show 0 < ε / (4 * (κ⁻¹) ^ d) by positivity)
  let Δ : ℝ := min (min δ₀ ((1 - κ) / 4))
    (min (Finset.univ.inf' hne1 δ₁) (Finset.univ.inf' hne2 δ₂))
  have hΔ_pos : 0 < Δ := lt_min (lt_min hδ₀ (by linarith))
    (lt_min ((Finset.lt_inf'_iff _).mpr fun i _ => hδ₁ i)
      ((Finset.lt_inf'_iff _).mpr fun p _ => hδ₂ p))
  set η : ℝ := Δ / 2
  have hη : 0 < η := half_pos hΔ_pos
  have hη_lt : η < Δ := half_lt_self hΔ_pos
  have hη_quarter : η < (1 - κ) / 4 :=
    hη_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη_small : κ + η < R := by dsimp [R]; linarith
  let r' : ℝ := (κ + R) / 2
  have hκ_lt_r' : κ < r' := by dsimp [r', R]; linarith
  have hr'_η : r' + η < R := by dsimp [r', R]; linarith
  let w : Eucl d → ℝ := fun x => mollify η hη ((ball 0 R).indicator u) (κ • x)
  have hcd_w : ContDiff ℝ (⊤ : ℕ∞) w :=
    (smooth_of_dilated_mollify hκ_pos hκ_lt1 hη hη_small (hu.1.1 ⟨0, by omega⟩)).1
  have hfd1 : ∀ i : Fin d, ∀ x ∈ ball (0 : Eucl d) (r' / κ),
      fderiv ℝ w x (eBasis i) = κ * mollify η hη ((ball 0 R).indicator (du i)) (κ • x) := by
    intro i x hx
    have hκx : κ • x ∈ ball (0 : Eucl d) r' := by
      have hlt : ‖x‖ < r' / κ := by simpa using hx
      simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos]
      exact (lt_div_iff₀' hκ_pos).mp hlt
    have huR_loc := huR.1.locallyIntegrable
    have hcd := contDiff_mollify hη huR_loc
    have h1 : HasFDerivAt (mollify η hη ((ball 0 R).indicator u))
        (fderiv ℝ (mollify η hη ((ball 0 R).indicator u)) (κ • x)) (κ • x) :=
      (hcd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun y : Eucl d => κ • y) (κ • ContinuousLinearMap.id ℝ (Eucl d)) x :=
      (κ • ContinuousLinearMap.id ℝ (Eucl d)).hasFDerivAt
    have hcomp : HasFDerivAt w ((fderiv ℝ (mollify η hη ((ball 0 R).indicator u)) (κ • x)).comp
        (κ • ContinuousLinearMap.id ℝ (Eucl d))) x := h1.comp x h2
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [fderiv_mollify_ball_eq (hu.1.1 i) hη hr'_η hR1 hκx]
  have hfd2 : ∀ i j : Fin d, ∀ x ∈ unitBall d,
      fderiv ℝ (fun y => fderiv ℝ w y (eBasis i)) x (eBasis j) =
        κ ^ 2 * mollify η hη ((ball 0 R).indicator (d2u i j)) (κ • x) := by
    intro i j x hx
    have hlt : ‖x‖ < 1 := by simpa [unitBall] using hx
    have h1_lt : 1 < r' / κ := (one_lt_div hκ_pos).mpr hκ_lt_r'
    have hx_open : x ∈ ball (0 : Eucl d) (r' / κ) := by simp; linarith
    let wi : Eucl d → ℝ := fun y => mollify η hη ((ball 0 R).indicator (du i)) (κ • y)
    have heq : (fun y => fderiv ℝ w y (eBasis i)) =ᶠ[nhds x] fun y => κ * wi y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_open] with y hy
      exact hfd1 i y hy
    have hwi := smooth_of_dilated_mollify hκ_pos hκ_lt1 hη hη_small (hu.1.2 i j)
    have hwi_hd : HasFDerivAt (fun y => κ * wi y) (κ • fderiv ℝ wi x) x :=
      ((hwi.1.differentiable (by simp)).differentiableAt.hasFDerivAt).const_mul κ
    have hfd_eq : fderiv ℝ (fun y => fderiv ℝ w y (eBasis i)) x = fderiv ℝ (fun y => κ * wi y) x :=
      Filter.EventuallyEq.fderiv_eq heq
    rw [hfd_eq, hwi_hd.fderiv]
    change κ * (fderiv ℝ wi x (eBasis j)) = _
    rw [hwi.2 x hx]; ring
  have hq : Measure.QuasiMeasurePreserving (fun x : Eucl d => κ • x)
      (volume.restrict (unitBall d)) (volume.restrict (unitBall d)) := by
    refine ⟨(continuous_const_smul κ).measurable,
      Measure.AbsolutelyContinuous.mk fun U hU hU0 => ?_⟩
    rw [Measure.map_apply (continuous_const_smul κ).measurable hU,
      Measure.restrict_apply ((continuous_const_smul κ).measurable hU)]
    have hsubU : (fun x : Eucl d => κ • x) ⁻¹' U ∩ unitBall d ⊆ κ⁻¹ • (U ∩ unitBall d) := by
      intro x ⟨hxU, hxB⟩
      have hlt : ‖x‖ < 1 := by simpa [unitBall] using hxB
      exact ⟨κ • x, ⟨hxU, by simp [unitBall, norm_smul, abs_of_pos hκ_pos]; nlinarith⟩,
        by simp [smul_smul, inv_mul_cancel₀ hκ_pos.ne']⟩
    refine nonpos_iff_eq_zero.mp ((measure_mono hsubU).trans ?_)
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin]
    rw [Measure.restrict_apply hU] at hU0
    simp [hU0]
  have hint_err := dilated_mollify_total_err (ε := ε) hd hκ_pos hκ_lt1 hη
  refine ⟨w, hcd_w, ?_, fun i => ?_, fun i j => ?_⟩
  · have := hint_err σ hσ 0 u hu.2.1
      (hκ_u κ ((le_max_left _ _).trans_lt hκ_gtΛ) hκ_lt1)
      (hδ_u η hη (hη_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    simpa [w] using this
  · have hκi : κ₁ i < κ :=
      ((Finset.le_sup' κ₁ (Finset.mem_univ i)).trans
        ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hκ_gtΛ
    have hηi : η < δ₁ i := hη_lt.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le δ₁ (Finset.mem_univ i))))
    have := hint_err (σ + 1) (by linarith) 1 (du i) (hu.2.2.1 i)
      (hκ_du i κ hκi hκ_lt1) (hδ_du i η hη hηi)
    have h1_lt : 1 < r' / κ := (one_lt_div hκ_pos).mpr hκ_lt_r'
    have hcongr : (∫ x in unitBall d,
        rho x ^ (σ + 1) * (fderiv ℝ w x (eBasis i) - du i x) ^ 2) =
        ∫ x in unitBall d, rho x ^ (σ + 1) *
          (κ ^ 1 * mollify η hη ((ball 0 R).indicator (du i)) (κ • x) - du i x) ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun x hx => by
        rw [hfd1 i x (ball_subset_ball h1_lt.le hx), pow_one]
    exact hcongr.trans_lt this
  · have hκij : κ₂ (i, j) < κ :=
      ((Finset.le_sup' κ₂ (Finset.mem_univ (i, j))).trans
        ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hκ_gtΛ
    have hηij : η < δ₂ (i, j) := hη_lt.trans_le
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans (Finset.inf'_le δ₂ (Finset.mem_univ (i, j)))))
    have := hint_err (σ + 2) (by linarith) 2 (d2u i j) (hu.2.2.2 i j)
      (hκ_d2u (i, j) κ hκij hκ_lt1) (hδ_d2u (i, j) η hη hηij)
    have hcongr : (∫ x in unitBall d, rho x ^ (σ + 2) *
        (fderiv ℝ (fun y => fderiv ℝ w y (eBasis i)) x (eBasis j) - d2u i j x) ^ 2) =
        ∫ x in unitBall d, rho x ^ (σ + 2) *
          (κ ^ 2 * mollify η hη ((ball 0 R).indicator (d2u i j)) (κ • x) - d2u i j x) ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun x hx =>
        congrArg (fun t => rho x ^ (σ + 2) * (t - d2u i j x) ^ 2) (hfd2 i j x hx)
    exact hcongr.trans_lt this

/-! ## Section 4: Extension of Hardy inequality, explicit `divF ∈ L²_{-σ}`, and Green's identity -/

/-- Weighted Cauchy-Schwarz inequality `∫_{B_1} |f g| ≤ √(∫ ρ^α f²) · √(∫ ρ^{-α} g²)`. -/
private lemma weighted_cauchy_schwarz {d : ℕ} (α : ℝ) {f g : Eucl d → ℝ}
    (hf : InWeightedL2 α f) (hg : InWeightedL2 (-α) g) :
    IntegrableOn (fun x => f x * g x) (unitBall d) volume ∧
      (∫ x in unitBall d, |f x * g x|) ≤
        Real.sqrt (∫ x in unitBall d, rho x ^ α * (f x) ^ 2) *
          Real.sqrt (∫ x in unitBall d, rho x ^ (-α) * (g x) ^ 2) := by
  have hint_abs : IntegrableOn (fun x => |f x * g x|) (unitBall d) volume := by
    refine (hf.2.add hg.2).mono' (hf.1.mul hg.1).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hrp := rho_pos hx
    have hprod : rho x ^ α * rho x ^ (-α) = 1 := by
      rw [← Real.rpow_add hrp, add_neg_cancel, Real.rpow_zero]
    have hr1 : 0 ≤ rho x ^ α := Real.rpow_nonneg hrp.le _
    have hr2 : 0 ≤ rho x ^ (-α) := Real.rpow_nonneg hrp.le _
    have hsr : Real.sqrt (rho x ^ α) * Real.sqrt (rho x ^ (-α)) = 1 := by
      rw [← Real.sqrt_mul hr1, hprod, Real.sqrt_one]
    have hsq : 0 ≤ (Real.sqrt (rho x ^ α) * |f x| - Real.sqrt (rho x ^ (-α)) * |g x|) ^ 2 :=
      sq_nonneg _
    have hexp : rho x ^ α * (f x) ^ 2 + rho x ^ (-α) * (g x) ^ 2 - 2 * |f x * g x| =
        (Real.sqrt (rho x ^ α) * |f x| - Real.sqrt (rho x ^ (-α)) * |g x|) ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hr1, Real.sq_sqrt hr2, sq_abs, sq_abs, abs_mul]
      have : 2 * (Real.sqrt (rho x ^ α) * |f x|) * (Real.sqrt (rho x ^ (-α)) * |g x|) =
          2 * (Real.sqrt (rho x ^ α) * Real.sqrt (rho x ^ (-α))) * (|f x| * |g x|) := by ring
      rw [this, hsr]; ring
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    linarith [abs_nonneg (f x * g x)]
  have hint : IntegrableOn (fun x => f x * g x) (unitBall d) volume :=
    hint_abs.mono' (hf.1.mul hg.1) (Eventually.of_forall fun x => by simp)
  refine ⟨hint, ?_⟩
  set A := ∫ x in unitBall d, rho x ^ α * (f x) ^ 2
  set B := ∫ x in unitBall d, rho x ^ (-α) * (g x) ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_ball fun x hx =>
    mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _)
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_ball fun x hx =>
    mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _)
  have hcs : ∀ t : ℝ, 0 < t → (∫ x in unitBall d, |f x * g x|) ≤ (t * A + t⁻¹ * B) / 2 := by
    intro t ht
    have hpt : ∀ x ∈ unitBall d,
        |f x * g x| ≤ (t / 2) * (rho x ^ α * (f x) ^ 2) +
          (t⁻¹ / 2) * (rho x ^ (-α) * (g x) ^ 2) := by
      intro x hx
      have hrp := rho_pos hx
      have hr1 : 0 ≤ rho x ^ α := Real.rpow_nonneg hrp.le _
      have hr2 : 0 ≤ rho x ^ (-α) := Real.rpow_nonneg hrp.le _
      have hsr : Real.sqrt (rho x ^ α) * Real.sqrt (rho x ^ (-α)) = 1 := by
        rw [← Real.sqrt_mul hr1, ← Real.rpow_add hrp, add_neg_cancel, Real.rpow_zero,
          Real.sqrt_one]
      have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
      have hnn := sq_nonneg (Real.sqrt t * Real.sqrt (rho x ^ α) * |f x| -
        (Real.sqrt t)⁻¹ * Real.sqrt (rho x ^ (-α)) * |g x|)
      have hexp : t * (rho x ^ α * (f x) ^ 2) + t⁻¹ * (rho x ^ (-α) * (g x) ^ 2) -
          2 * |f x * g x| =
          (Real.sqrt t * Real.sqrt (rho x ^ α) * |f x| -
            (Real.sqrt t)⁻¹ * Real.sqrt (rho x ^ (-α)) * |g x|) ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le, inv_pow,
          Real.sq_sqrt ht.le, Real.sq_sqrt hr1, Real.sq_sqrt hr2, sq_abs, sq_abs, abs_mul]
        have : 2 * (Real.sqrt t * Real.sqrt (rho x ^ α) * |f x|) *
            ((Real.sqrt t)⁻¹ * Real.sqrt (rho x ^ (-α)) * |g x|) =
            2 * (Real.sqrt t * (Real.sqrt t)⁻¹) *
              (Real.sqrt (rho x ^ α) * Real.sqrt (rho x ^ (-α))) * (|f x| * |g x|) := by ring
        rw [this, hst, hsr]; ring
      linarith
    have hm := setIntegral_mono_on hint_abs ((hf.2.const_mul _).add (hg.2.const_mul _))
      measurableSet_ball hpt
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (hf.2.const_mul _) (hg.2.const_mul _),
      integral_const_mul, integral_const_mul] at hm
    exact hm.trans_eq (by dsimp [A, B]; ring)
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have ht : 0 < B / (2 * ε) + 1 := by positivity
    refine (hcs (B / (2 * ε) + 1) ht).trans ?_
    rw [hA0, mul_zero, zero_add]
    have : (B / (2 * ε) + 1)⁻¹ * B ≤ 2 * ε := by
      rw [inv_mul_le_iff₀ ht]
      have hcan : B / (2 * ε) * (2 * ε) = B := div_mul_cancel₀ B (by positivity)
      linarith
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      refine (hcs (2 * ε / A) (by positivity)).trans ?_
      rw [hB0, mul_zero, add_zero, div_mul_cancel₀ _ hAp.ne']
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hAp
      have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBp
      refine (hcs (Real.sqrt B / Real.sqrt A) (by positivity)).trans_eq ?_
      rw [inv_div]
      have h1 : Real.sqrt B / Real.sqrt A * A = Real.sqrt A * Real.sqrt B := by
        have hsne : Real.sqrt A ≠ 0 := hsA.ne'
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
        calc Real.sqrt B / Real.sqrt A * A = Real.sqrt B / Real.sqrt A * (Real.sqrt A * Real.sqrt A)
          := by rw [hsqA]
          _ = Real.sqrt A * Real.sqrt B := by field_simp
      have h2 : Real.sqrt A / Real.sqrt B * B = Real.sqrt A * Real.sqrt B := by
        have hsne : Real.sqrt B ≠ 0 := hsB.ne'
        have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
        calc Real.sqrt A / Real.sqrt B * B = Real.sqrt A / Real.sqrt B * (Real.sqrt B * Real.sqrt B)
          := by rw [hsqB]
          _ = Real.sqrt A * Real.sqrt B := by field_simp
      rw [h1, h2]; ring

/-- Extension of the weighted Hardy inequality to `f ∈ L²_{σ+1}` approximated by smooth `w_n`. -/
private lemma tendsto_const_mul_add_sum_zero {ι : Type*} [Fintype ι] (C : ℝ)
    {a : ℕ → ℝ} {b : ι → ℕ → ℝ}
    (ha : Tendsto a atTop (nhds 0)) (hb : ∀ j, Tendsto (b j) atTop (nhds 0)) :
    Tendsto (fun m => C * (a m + ∑ j : ι, b j m)) atTop (nhds 0) := by
  have hs : Tendsto (fun m => ∑ j : ι, b j m) atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hb j
  simpa using (ha.add hs).const_mul C

private lemma inWeightedL2_grad_of_H2 {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ)
    {u : Eucl d → ℝ} {du : Fin d → Eucl d → ℝ} {d2u : Fin d → Fin d → Eucl d → ℝ}
    (hu : InWeightedH2 σ u du d2u) (w : ℕ → Eucl d → ℝ)
    (hw_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (w n))
    (hw_du : ∀ i : Fin d, Tendsto
      (fun n => ∫ x in unitBall d, rho x ^ (σ + 1) * (fderiv ℝ (w n) x (eBasis i) - du i x) ^ 2)
      atTop (nhds 0))
    (hw_d2u : ∀ i j : Fin d, Tendsto
      (fun n => ∫ x in unitBall d, rho x ^ (σ + 2) *
        (fderiv ℝ (fun y => fderiv ℝ (w n) y (eBasis i)) x (eBasis j) - d2u i j x) ^ 2)
      atTop (nhds 0)) :
    ∀ i : Fin d, InWeightedL2 σ (du i) ∧
      Tendsto (fun n => ∫ x in unitBall d,
        rho x ^ σ * (fderiv ℝ (w n) x (eBasis i) - du i x) ^ 2) atTop (nhds 0) := by
  intro i
  let f : ℕ → Eucl d → ℝ := fun n x => fderiv ℝ (w n) x (eBasis i)
  have hf_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n) := fun n =>
    ((hw_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
      1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
  -- Monotone exhaustion `ball 0 (1 - 1/(k+2))` + uniform bound transfers `Hardy` to `du i`.
  have hsub_int : ∀ (n : ℕ) (r : ℝ), 0 < r → r < 1 →
      (∫ x in ball 0 r, rho x ^ σ * (du i x) ^ 2) ≤
        2 * (∫ x in ball 0 r, rho x ^ σ * (f n x - du i x) ^ 2) +
          2 * (∫ x in unitBall d, rho x ^ σ * (f n x) ^ 2) := by
    intro n r hr0 hr1
    have hsub : ball (0 : Eucl d) r ⊆ unitBall d := ball_subset_ball hr1.le
    have hdu_r : IntegrableOn (fun x => rho x ^ σ * (du i x) ^ 2) (ball 0 r) volume := by
      have hfR := (integrable_indicator_of_inWeightedL2 (hu.2.2.1 i) hr1).2
      have hsq : IntegrableOn (fun x => (du i x) ^ 2) (ball 0 r) volume :=
        (integrable_indicator_iff measurableSet_ball).mp (by
          have heq : (ball 0 r).indicator (fun x => (du i x) ^ 2) = fun x =>
            ((ball 0 r).indicator (du i) x) ^ 2 :=
            by ext x; by_cases hx : x ∈ ball (0 : Eucl d) r <;> simp [hx]
          exact heq ▸ hfR)
      refine hsq.mono'
        ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
          Or.inr hσ.le).aestronglyMeasurable measurableSet_ball).mul
          ((hu.2.2.1 i).1.mono_set hsub |>.pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (rho_pos (hsub hx)).le _)
        (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (Real.rpow_le_one (rho_pos (hsub hx)).le (rho_le_one x) hσ.le)
    have hfn_B : IntegrableOn (fun x => rho x ^ σ * (f n x) ^ 2) (unitBall d) volume :=
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hσ.le).mul (((hf_smooth n).continuous.pow 2).continuousOn)).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hdiff_r : IntegrableOn (fun x => rho x ^ σ * (f n x - du i x) ^ 2) (ball 0 r) volume := by
      refine (((hfn_B.mono_set hsub).add hdu_r).const_mul 2).mono'
        ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
          Or.inr hσ.le).aestronglyMeasurable measurableSet_ball).mul
          ((((hf_smooth n).continuous.aestronglyMeasurable.restrict.sub
            ((hu.2.2.1 i).1.mono_set hsub))).pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hrnn := Real.rpow_nonneg (rho_pos (hsub hx)).le σ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f n x + du i x)]
    have hpt : ∀ x ∈ ball (0 : Eucl d) r,
        rho x ^ σ * (du i x) ^ 2 ≤
          2 * (rho x ^ σ * (f n x - du i x) ^ 2) + 2 * (rho x ^ σ * (f n x) ^ 2) := by
      intro x hx
      have hrnn := Real.rpow_nonneg (rho_pos (hsub hx)).le σ
      have : (du i x) ^ 2 ≤ 2 * (f n x - du i x) ^ 2 + 2 * (f n x) ^ 2 := by
        nlinarith [sq_nonneg ((f n x - du i x) + f n x)]
      nlinarith
    have hm := setIntegral_mono_on hdu_r
      ((hdiff_r.const_mul 2).add ((hfn_B.mono_set hsub).const_mul 2)) measurableSet_ball hpt
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (hdiff_r.const_mul 2) ((hfn_B.mono_set hsub).const_mul 2),
      integral_const_mul, integral_const_mul] at hm
    have hle_B : (∫ x in ball 0 r, rho x ^ σ * (f n x) ^ 2) ≤
        ∫ x in unitBall d, rho x ^ σ * (f n x) ^ 2 :=
      setIntegral_mono_set hfn_B
        ((ae_restrict_mem measurableSet_ball).mono fun x hx =>
          mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
        hsub.eventuallyLE
    linarith
  -- Bound `∫_{ball 0 r} ρ^σ (f m - du i)²` by letting `n → ∞` in `weighted_hardy_smooth (f m - f
  -- n)`.
  have hdiff_sub_bound : ∀ (m : ℕ) (r : ℝ), 0 < r → r < 1 →
      (∫ x in ball 0 r, rho x ^ σ * (f m x - du i x) ^ 2) ≤
        hardyConst σ d *
          ((∫ x in unitBall d, rho x ^ (σ + 1) * (f m x - du i x) ^ 2) +
            ∑ j : Fin d, ∫ x in unitBall d, rho x ^ (σ + 2) *
              (fderiv ℝ (f m) x (eBasis j) - d2u i j x) ^ 2) := by
    intro m r hr0 hr1
    have hsub : ball (0 : Eucl d) r ⊆ unitBall d := ball_subset_ball hr1.le
    have hlim_lhs : ∀ ε : ℝ, 0 < ε →
        (∫ x in ball 0 r, rho x ^ σ * (f m x - du i x) ^ 2) ≤
          hardyConst σ d *
            ((∫ x in unitBall d, rho x ^ (σ + 1) * (f m x - du i x) ^ 2) +
              ∑ j : Fin d, ∫ x in unitBall d, rho x ^ (σ + 2) *
                (fderiv ℝ (f m) x (eBasis j) - d2u i j x) ^ 2) + ε := by
      intro ε hε
      -- Use `(1 + δ)` AM-GM: `(a - b)² ≤ (1 + δ)(a - c)² + (1 + δ⁻¹)(c - b)²`!
      set RHS := hardyConst σ d *
        ((∫ x in unitBall d, rho x ^ (σ + 1) * (f m x - du i x) ^ 2) +
          ∑ j : Fin d, ∫ x in unitBall d, rho x ^ (σ + 2) *
            (fderiv ℝ (f m) x (eBasis j) - d2u i j x) ^ 2)
      have hRHS_nn : 0 ≤ RHS := mul_nonneg (hardyConst_pos hσ d).le (add_nonneg
        (setIntegral_nonneg measurableSet_ball fun x hx =>
          mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
        (Finset.sum_nonneg fun j _ => setIntegral_nonneg measurableSet_ball fun x hx =>
          mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _)))
      set τ : ℝ := min 1 (ε / (4 * (RHS + 1)))
      have hτ : 0 < τ := lt_min zero_lt_one (by positivity)
      have τ_mul : (3 * τ) * RHS ≤ (3 / 4) * ε := by
        have h1 : τ ≤ ε / (4 * (RHS + 1)) := min_le_right _ _
        have h2 : τ * (RHS + 1) ≤ ε / 4 := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ RHS + 1)
          refine this.trans_eq ?_; field_simp
        nlinarith
      have hC_pos : 0 < hardyConst σ d := hardyConst_pos hσ d
      have hK_pos : 0 < (1 - r)⁻¹ := inv_pos.mpr (by linarith)
      set η : ℝ := ε / (8 * (1 + τ⁻¹) * ((1 + τ) * hardyConst σ d * ((d : ℝ) + 1) + (1 - r)⁻¹))
      have hη_pos : 0 < η := by positivity
      have hev1 : ∀ᶠ n in atTop,
          (∫ x in unitBall d, rho x ^ (σ + 1) * (f n x - du i x) ^ 2) < η :=
        (tendsto_order.mp (hw_du i)).2 η hη_pos
      have hev2 : ∀ᶠ n in atTop, ∀ j : Fin d,
          (∫ x in unitBall d, rho x ^ (σ + 2) *
            (fderiv ℝ (f n) x (eBasis j) - d2u i j x) ^ 2) < η :=
        eventually_all.mpr fun j => (tendsto_order.mp (hw_d2u i j)).2 η hη_pos
      obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
      have h_amgm : ∀ a b : ℝ, (a + b) ^ 2 ≤ (1 + τ) * a ^ 2 + (1 + τ⁻¹) * b ^ 2 := by
        intro a b
        have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
        have hnn := sq_nonneg (Real.sqrt τ * a - (Real.sqrt τ)⁻¹ * b)
        have hexp : τ * a ^ 2 + τ⁻¹ * b ^ 2 - 2 * a * b =
            (Real.sqrt τ * a - (Real.sqrt τ)⁻¹ * b) ^ 2 := by
          rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hτ.le]
          have : 2 * (Real.sqrt τ * a) * ((Real.sqrt τ)⁻¹ * b) =
              2 * (Real.sqrt τ * (Real.sqrt τ)⁻¹) * (a * b) := by ring
          rw [this, mul_inv_cancel₀ hs.ne']; ring
        linarith
      have hcont_w : ∀ (α : ℝ), 0 < α → ∀ h : Eucl d → ℝ, ContDiff ℝ (⊤ : ℕ∞) h →
          IntegrableOn (fun x => rho x ^ α * (h x) ^ 2) (unitBall d) volume :=
        fun α hα h hh =>
          ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr hα.le).mul (hh.continuous.pow 2).continuousOn).integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint_diff : ∀ (α : ℝ), 0 < α → ∀ (h g : Eucl d → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) h → InWeightedL2 α g →
          IntegrableOn (fun x => rho x ^ α * (h x - g x) ^ 2) (unitBall d) volume := by
        intro α hα h g hh hg
        refine (((hcont_w α hα h hh).add hg.2).const_mul 2).mono'
          ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr hα.le).aestronglyMeasurable measurableSet_ball).mul
            ((hh.continuous.aestronglyMeasurable.restrict.sub hg.1).pow 2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hrnn := Real.rpow_nonneg (rho_pos hx).le α
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (h x + g x)]
      -- Step A: on `ball 0 r`, split `f m - du i = (f m - f n) + (f n - du i)`.
      have hdu_r : IntegrableOn (fun x => rho x ^ σ * (du i x) ^ 2) (ball 0 r) volume := by
        refine ((hu.2.2.1 i).2.mono_set hsub |>.const_mul (1 - r)⁻¹).mono'
          ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr hσ.le).aestronglyMeasurable measurableSet_ball).mul
            ((hu.2.2.1 i).1.mono_set hsub |>.pow 2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hxr : ‖x‖ < r := by simpa using hx
        have hr_ge : 1 - r ≤ rho x := by unfold rho; linarith
        have hrp := rho_pos (hsub hx)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hrp.le _) (sq_nonneg _)),
          Real.rpow_add_one hrp.ne' σ]
        refine (le_inv_mul_iff₀ (by linarith)).mpr ?_
        have := mul_le_mul_of_nonneg_right hr_ge
          (mul_nonneg (Real.rpow_nonneg hrp.le σ) (sq_nonneg (du i x)))
        linarith
      have hdiff_r : ∀ k : ℕ,
          IntegrableOn (fun x => rho x ^ σ * (f k x - du i x) ^ 2) (ball 0 r) volume := by
        intro k
        refine ((((hcont_w σ hσ (f k) (hf_smooth k)).mono_set hsub).add hdu_r).const_mul 2).mono'
          ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr hσ.le).aestronglyMeasurable measurableSet_ball).mul
            (((hf_smooth k).continuous.aestronglyMeasurable.restrict.sub
              ((hu.2.2.1 i).1.mono_set hsub)).pow 2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hrnn := Real.rpow_nonneg (rho_pos (hsub hx)).le σ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f k x + du i x)]
      have hfn_sub : ContDiff ℝ (⊤ : ℕ∞) (fun x => f m x - f n x) :=
        (hf_smooth m).sub (hf_smooth n)
      have hA : (∫ x in ball 0 r, rho x ^ σ * (f m x - du i x) ^ 2) ≤
          (1 + τ) * (∫ x in unitBall d, rho x ^ σ * (f m x - f n x) ^ 2) +
            (1 + τ⁻¹) * (1 - r)⁻¹ * η := by
        have hpt : ∀ x ∈ ball (0 : Eucl d) r,
            rho x ^ σ * (f m x - du i x) ^ 2 ≤
              (1 + τ) * (rho x ^ σ * (f m x - f n x) ^ 2) +
                (1 + τ⁻¹) * (rho x ^ σ * (f n x - du i x) ^ 2) := by
          intro x hx
          have hrnn := Real.rpow_nonneg (rho_pos (hsub hx)).le σ
          have := h_amgm (f m x - f n x) (f n x - du i x)
          have hid : f m x - du i x = (f m x - f n x) + (f n x - du i x) := by ring
          rw [hid]; nlinarith
        have hi1 := (hcont_w σ hσ _ hfn_sub).mono_set hsub
        have hi2 := hdiff_r n
        have hm1 := setIntegral_mono_on (hdiff_r m)
          ((hi1.const_mul (1 + τ)).add (hi2.const_mul (1 + τ⁻¹))) measurableSet_ball hpt
        dsimp only [Pi.add_apply] at hm1
        rw [integral_add (hi1.const_mul _) (hi2.const_mul _),
          integral_const_mul, integral_const_mul] at hm1
        have hle1 : (∫ x in ball 0 r, rho x ^ σ * (f m x - f n x) ^ 2) ≤
            ∫ x in unitBall d, rho x ^ σ * (f m x - f n x) ^ 2 :=
          setIntegral_mono_set (hcont_w σ hσ _ hfn_sub)
            ((ae_restrict_mem measurableSet_ball).mono fun x hx =>
              mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
            hsub.eventuallyLE
        have hle2 : (∫ x in ball 0 r, rho x ^ σ * (f n x - du i x) ^ 2) ≤ (1 - r)⁻¹ * η := by
          have hpt2 : ∀ x ∈ ball (0 : Eucl d) r,
              rho x ^ σ * (f n x - du i x) ^ 2 ≤
                (1 - r)⁻¹ * (rho x ^ (σ + 1) * (f n x - du i x) ^ 2) := by
            intro x hx
            have hxr : ‖x‖ < r := by simpa using hx
            have hrp := rho_pos (hsub hx)
            rw [Real.rpow_add_one hrp.ne' σ]
            refine (le_inv_mul_iff₀ (by linarith)).mpr ?_
            have hr_ge : 1 - r ≤ rho x := by unfold rho; linarith
            have := mul_le_mul_of_nonneg_right hr_ge
              (mul_nonneg (Real.rpow_nonneg hrp.le σ) (sq_nonneg (f n x - du i x)))
            linarith
          have hi3 := (hint_diff (σ + 1) (by linarith) (f n) (du i) (hf_smooth n)
            (hu.2.2.1 i)).mono_set hsub
          have hm2 := setIntegral_mono_on hi2 (hi3.const_mul _) measurableSet_ball hpt2
          rw [integral_const_mul] at hm2
          have hle3 : (∫ x in ball 0 r, rho x ^ (σ + 1) * (f n x - du i x) ^ 2) ≤ η :=
            (setIntegral_mono_set (hint_diff (σ + 1) (by linarith) (f n) (du i) (hf_smooth n)
              (hu.2.2.1 i))
              ((ae_restrict_mem measurableSet_ball).mono fun x hx =>
                mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
              hsub.eventuallyLE).trans hn1.le
          exact hm2.trans (mul_le_mul_of_nonneg_left hle3 hK_pos.le)
        have h1t : 0 ≤ 1 + τ := by positivity
        have h1ti : 0 ≤ 1 + τ⁻¹ := by positivity
        calc (∫ x in ball 0 r, rho x ^ σ * (f m x - du i x) ^ 2)
            ≤ (1 + τ) * (∫ x in unitBall d, rho x ^ σ * (f m x - f n x) ^ 2) +
              (1 + τ⁻¹) * ((1 - r)⁻¹ * η) :=
              hm1.trans (add_le_add (mul_le_mul_of_nonneg_left hle1 h1t)
                (mul_le_mul_of_nonneg_left hle2 h1ti))
          _ = _ := by ring
      -- Step B: apply `weighted_hardy_smooth` to `f m - f n`.
      have hB := weighted_hardy_smooth hd hσ _ hfn_sub
      have hB1 : (∫ x in unitBall d, rho x ^ (σ + 1) * (f m x - f n x) ^ 2) ≤
          (1 + τ) * (∫ x in unitBall d, rho x ^ (σ + 1) * (f m x - du i x) ^ 2) +
            (1 + τ⁻¹) * η := by
        have hi_m := hint_diff (σ + 1) (by linarith) (f m) (du i) (hf_smooth m) (hu.2.2.1 i)
        have hi_n := hint_diff (σ + 1) (by linarith) (f n) (du i) (hf_smooth n) (hu.2.2.1 i)
        have hm1 := setIntegral_mono_on (hcont_w (σ + 1) (by linarith) _ hfn_sub)
          ((hi_m.const_mul (1 + τ)).add (hi_n.const_mul (1 + τ⁻¹))) measurableSet_ball
          fun x hx => by
            have hrnn := Real.rpow_nonneg (rho_pos hx).le (σ + 1)
            have := h_amgm (f m x - du i x) (du i x - f n x)
            have hid : f m x - f n x = (f m x - du i x) + (du i x - f n x) := by ring
            have hsym : (du i x - f n x) ^ 2 = (f n x - du i x) ^ 2 := by ring
            dsimp only [Pi.add_apply]; rw [hid]; rw [hsym] at this; nlinarith
        dsimp only [Pi.add_apply] at hm1
        rw [integral_add (hi_m.const_mul _) (hi_n.const_mul _),
          integral_const_mul, integral_const_mul] at hm1
        exact hm1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn1.le (by positivity)))
      have hB2 : ∀ j : Fin d,
          (∫ x in unitBall d, rho x ^ (σ + 2) *
            (fderiv ℝ (fun y => f m y - f n y) x (eBasis j)) ^ 2) ≤
          (1 + τ) * (∫ x in unitBall d, rho x ^ (σ + 2) *
            (fderiv ℝ (f m) x (eBasis j) - d2u i j x) ^ 2) + (1 + τ⁻¹) * η := by
        intro j
        have hdfm : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (f m) x (eBasis j)) :=
          ((hf_smooth m).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
            1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
        have hdfn : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (f n) x (eBasis j)) :=
          ((hf_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
            1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
        have hi_m := hint_diff (σ + 2) (by linarith) _ (d2u i j) hdfm (hu.2.2.2 i j)
        have hi_n := hint_diff (σ + 2) (by linarith) _ (d2u i j) hdfn (hu.2.2.2 i j)
        have hsub_fd : ∀ x : Eucl d, fderiv ℝ (fun y => f m y - f n y) x (eBasis j) =
            fderiv ℝ (f m) x (eBasis j) - fderiv ℝ (f n) x (eBasis j) := fun x => by
          change (fderiv ℝ (f m - f n) x) (eBasis j) = _; rw [fderiv_sub ((hf_smooth
            m).differentiable (by simp)).differentiableAt
            ((hf_smooth n).differentiable (by simp)).differentiableAt]; rfl
        have hdfn_sub : ContDiff ℝ (⊤ : ℕ∞)
            (fun x => fderiv ℝ (fun y => f m y - f n y) x (eBasis j)) :=
          (hfn_sub.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
            1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
        have hm1 := setIntegral_mono_on (hcont_w (σ + 2) (by linarith) _ hdfn_sub)
          ((hi_m.const_mul (1 + τ)).add (hi_n.const_mul (1 + τ⁻¹))) measurableSet_ball
          fun x hx => by
            have hrnn := Real.rpow_nonneg (rho_pos hx).le (σ + 2)
            rw [hsub_fd x]
            have := h_amgm (fderiv ℝ (f m) x (eBasis j) - d2u i j x)
              (d2u i j x - fderiv ℝ (f n) x (eBasis j))
            have hid : fderiv ℝ (f m) x (eBasis j) - fderiv ℝ (f n) x (eBasis j) =
                (fderiv ℝ (f m) x (eBasis j) - d2u i j x) +
                  (d2u i j x - fderiv ℝ (f n) x (eBasis j)) := by ring
            have hsym : (d2u i j x - fderiv ℝ (f n) x (eBasis j)) ^ 2 =
                (fderiv ℝ (f n) x (eBasis j) - d2u i j x) ^ 2 := by ring
            dsimp only [Pi.add_apply]; rw [hid]; rw [hsym] at this; nlinarith
        dsimp only [Pi.add_apply] at hm1
        rw [integral_add (hi_m.const_mul _) (hi_n.const_mul _),
          integral_const_mul, integral_const_mul] at hm1
        exact hm1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hn2 j).le (by positivity)))
      have hB2_sum : (∑ j : Fin d, ∫ x in unitBall d, rho x ^ (σ + 2) *
          (fderiv ℝ (fun y => f m y - f n y) x (eBasis j)) ^ 2) ≤
          (1 + τ) * (∑ j : Fin d, ∫ x in unitBall d, rho x ^ (σ + 2) *
            (fderiv ℝ (f m) x (eBasis j) - d2u i j x) ^ 2) + (d : ℝ) * ((1 + τ⁻¹) * η) := by
        refine (Finset.sum_le_sum fun j _ => hB2 j).trans_eq ?_
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      have h1t2 : (1 + τ) ^ 2 ≤ 1 + 3 * τ := by
        have : τ ≤ 1 := min_le_left _ _; nlinarith
      have htail_small : (1 + τ⁻¹) * ((1 + τ) * hardyConst σ d * ((d : ℝ) + 1) + (1 - r)⁻¹) * η =
          ε / 8 := by
        have h1 : 1 + τ⁻¹ ≠ 0 := (by positivity : (0 : ℝ) < 1 + τ⁻¹).ne'
        have h2 : (1 + τ) * hardyConst σ d * ((d : ℝ) + 1) + (1 - r)⁻¹ ≠ 0 :=
          (by positivity : (0 : ℝ) < (1 + τ) * hardyConst σ d * ((d : ℝ) + 1) + (1 - r)⁻¹).ne'
        dsimp only [η]
        rw [show 8 * (1 + τ⁻¹) * ((1 + τ) * hardyConst σ d * ((d : ℝ) + 1) + (1 - r)⁻¹) =
            8 * ((1 + τ⁻¹) * ((1 + τ) * hardyConst σ d * ((d : ℝ) + 1) + (1 - r)⁻¹)) by ring,
          ← div_div, mul_div_cancel₀ _ (mul_ne_zero h1 h2)]
      have hB_tot : (∫ x in unitBall d, rho x ^ σ * (f m x - f n x) ^ 2) ≤
          (1 + τ) * RHS + hardyConst σ d * ((d : ℝ) + 1) * (1 + τ⁻¹) * η := by
        have := hB.trans (mul_le_mul_of_nonneg_left (add_le_add hB1 hB2_sum) hC_pos.le)
        refine this.trans_eq ?_; dsimp [RHS]; ring
      have hA_tot : (∫ x in ball 0 r, rho x ^ σ * (f m x - du i x) ^ 2) ≤
          (1 + τ) ^ 2 * RHS + ε / 8 := by
        have := hA.trans (add_le_add
          (mul_le_mul_of_nonneg_left hB_tot (by positivity)) le_rfl)
        refine this.trans_eq ?_
        rw [← htail_small]; ring
      have : (1 + τ) ^ 2 * RHS ≤ (1 + 3 * τ) * RHS :=
        mul_le_mul_of_nonneg_right h1t2 hRHS_nn
      linarith
    exact le_of_forall_pos_le_add hlim_lhs
  -- Upgrade uniform bound over `r = 1 - 1/(k+2)` to `IntegrableOn` on `unitBall d` via `lintegral`.
  have hint_from_sub : ∀ g : Eucl d → ℝ,
      AEStronglyMeasurable g (volume.restrict (unitBall d)) →
      (∀ r : ℝ, 0 < r → r < 1 → 0 ≤ g → True) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ r : ℝ, 0 < r → r < 1 →
        IntegrableOn (fun x => rho x ^ σ * (g x) ^ 2) (ball 0 r) volume ∧
          (∫ x in ball 0 r, rho x ^ σ * (g x) ^ 2) ≤ M) →
      IntegrableOn (fun x => rho x ^ σ * (g x) ^ 2) (unitBall d) volume ∧
        (∫ x in unitBall d, rho x ^ σ * (g x) ^ 2) ≤ M := by
    intro g hg_m _ M hM hbound
    let F_nn : Eucl d → ℝ := fun x => rho x ^ σ * (g x) ^ 2
    have hF_m : AEStronglyMeasurable F_nn (volume.restrict (unitBall d)) :=
      (((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hσ.le).aestronglyMeasurable measurableSet_ball).mul (hg_m.pow 2)
    let rk : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hrk0 : ∀ k, 0 < rk k := fun k => by
      have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      dsimp [rk]; linarith
    have hrk1 : ∀ k, rk k < 1 := fun k => by
      dsimp [rk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hlin : (∫⁻ x in unitBall d, ENNReal.ofReal (F_nn x)) ≤ ENNReal.ofReal M := by
      have hlim : ∀ᵐ x ∂volume.restrict (unitBall d),
          ENNReal.ofReal (F_nn x) ≤
            Filter.liminf (fun k => (ball (0 : Eucl d) (rk k)).indicator
              (fun y => ENNReal.ofReal (F_nn y)) x) atTop := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hpos : 0 < 1 - ‖x‖ := rho_pos hx
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - ‖x‖))
        have hev : (fun k => (ball (0 : Eucl d) (rk k)).indicator
            (fun y => ENNReal.ofReal (F_nn y)) x) =ᶠ[atTop]
            fun _ => ENNReal.ofReal (F_nn x) := by
          filter_upwards [eventually_ge_atTop K] with k hk
          have hmem : x ∈ ball (0 : Eucl d) (rk k) := by
            have hk2 : 0 < (k : ℝ) + 2 := by positivity
            have hgt : 1 / (1 - ‖x‖) < (k : ℝ) + 2 := by
              have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              linarith
            have hlt : 1 / ((k : ℝ) + 2) < 1 - ‖x‖ :=
              (div_lt_iff₀ hk2).mpr (by have := (div_lt_iff₀ hpos).mp hgt; linarith)
            simp only [mem_ball, dist_zero_right, rk]; linarith
          simp [hmem]
        rw [Filter.liminf_congr hev, Filter.liminf_const]
      calc (∫⁻ x in unitBall d, ENNReal.ofReal (F_nn x))
          ≤ ∫⁻ x in unitBall d, Filter.liminf (fun k => (ball (0 : Eucl d) (rk k)).indicator
              (fun y => ENNReal.ofReal (F_nn y)) x) atTop := lintegral_mono_ae hlim
        _ ≤ Filter.liminf (fun k => ∫⁻ x in unitBall d,
              (ball (0 : Eucl d) (rk k)).indicator (fun y => ENNReal.ofReal (F_nn y)) x) atTop :=
            lintegral_liminf_le' fun k =>
              hF_m.aemeasurable.ennreal_ofReal.indicator measurableSet_ball
        _ ≤ ENNReal.ofReal M := by
            refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
            obtain ⟨k, hk⟩ := hb.exists
            refine hk.trans ?_
            have hsub : ball (0 : Eucl d) (rk k) ⊆ unitBall d := ball_subset_ball (hrk1 k).le
            rw [lintegral_indicator measurableSet_ball,
              Measure.restrict_restrict measurableSet_ball, Set.inter_eq_left.mpr hsub]
            have hbk := hbound (rk k) (hrk0 k) (hrk1 k)
            rw [← ofReal_integral_eq_lintegral_ofReal hbk.1
              ((ae_restrict_mem measurableSet_ball).mono fun x hx =>
                mul_nonneg (Real.rpow_nonneg (rho_pos (hsub hx)).le _) (sq_nonneg _))]
            exact ENNReal.ofReal_le_ofReal hbk.2
    have hint_B : IntegrableOn F_nn (unitBall d) volume := by
      refine ⟨hF_m, ?_⟩
      have heq : (∫⁻ x in unitBall d, ‖F_nn x‖ₑ) = ∫⁻ x in unitBall d, ENNReal.ofReal (F_nn x) :=
        setLIntegral_congr_fun measurableSet_ball fun x hx => by
          have hnn : 0 ≤ F_nn x :=
            mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _)
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [hasFiniteIntegral_def, heq]
      exact hlin.trans_lt ENNReal.ofReal_lt_top
    have hle_M : (∫ x in unitBall d, F_nn x) ≤ M := by
      have hnn : 0 ≤ᵐ[volume.restrict (unitBall d)] F_nn :=
        (ae_restrict_mem measurableSet_ball).mono fun x hx =>
          mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_B hnn] at hlin
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp hlin
    exact ⟨hint_B, hle_M⟩
  have hdiff_int_le : ∀ m : ℕ,
      let Mm := hardyConst σ d *
        ((∫ x in unitBall d, rho x ^ (σ + 1) * (f m x - du i x) ^ 2) +
          ∑ j : Fin d, ∫ x in unitBall d, rho x ^ (σ + 2) *
            (fderiv ℝ (f m) x (eBasis j) - d2u i j x) ^ 2)
      IntegrableOn (fun x => rho x ^ σ * (f m x - du i x) ^ 2) (unitBall d) volume ∧
        (∫ x in unitBall d, rho x ^ σ * (f m x - du i x) ^ 2) ≤ Mm := by
    intro m Mm
    have hMm : 0 ≤ Mm := mul_nonneg (hardyConst_pos hσ d).le (add_nonneg
      (setIntegral_nonneg measurableSet_ball fun x hx =>
        mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
      (Finset.sum_nonneg fun j _ => setIntegral_nonneg measurableSet_ball fun x hx =>
        mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _)))
    refine hint_from_sub (fun x => f m x - du i x)
      ((hf_smooth m).continuous.aestronglyMeasurable.restrict.sub (hu.2.2.1 i).1)
      (fun _ _ _ _ => trivial) Mm hMm fun r hr0 hr1 => ⟨?_, hdiff_sub_bound m r hr0 hr1⟩
    have hsub : ball (0 : Eucl d) r ⊆ unitBall d := ball_subset_ball hr1.le
    have h1 : IntegrableOn (fun x => rho x ^ σ * (f m x) ^ 2) (ball 0 r) volume :=
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hσ.le).mul (((hf_smooth m).continuous.pow 2).continuousOn)).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set (hsub.trans ball_subset_closedBall)
    have h2 : IntegrableOn (fun x => rho x ^ σ * (du i x) ^ 2) (ball 0 r) volume := by
      refine (((hu.2.2.1 i).2.mono_set hsub).const_mul (1 - r)⁻¹).mono'
        ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
          Or.inr hσ.le).aestronglyMeasurable measurableSet_ball).mul
          ((hu.2.2.1 i).1.mono_set hsub |>.pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hxr : ‖x‖ < r := by simpa using hx
      have hrp := rho_pos (hsub hx)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hrp.le _) (sq_nonneg _)),
        Real.rpow_add_one hrp.ne' σ]
      refine (le_inv_mul_iff₀ (by linarith)).mpr ?_
      have hr_ge : 1 - r ≤ rho x := by unfold rho; linarith
      have := mul_le_mul_of_nonneg_right hr_ge
        (mul_nonneg (Real.rpow_nonneg hrp.le σ) (sq_nonneg (du i x)))
      linarith
    refine (((h1.add h2).const_mul 2).mono'
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hσ.le).aestronglyMeasurable measurableSet_ball).mul
        (((hf_smooth m).continuous.aestronglyMeasurable.restrict.sub
          ((hu.2.2.1 i).1.mono_set hsub)).pow 2)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hrnn := Real.rpow_nonneg (rho_pos (hsub hx)).le σ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f m x + du i x)]
  have hdu_int : IntegrableOn (fun x => rho x ^ σ * (du i x) ^ 2) (unitBall d) volume := by
    have hf0 : IntegrableOn (fun x => rho x ^ σ * (f 0 x) ^ 2) (unitBall d) volume :=
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hσ.le).mul (((hf_smooth 0).continuous.pow 2).continuousOn)).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    refine (((hdiff_int_le 0).1.add hf0).const_mul 2).mono'
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hσ.le).aestronglyMeasurable measurableSet_ball).mul ((hu.2.2.1 i).1.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hrnn := Real.rpow_nonneg (rho_pos hx).le σ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
    have : (du i x) ^ 2 ≤ 2 * (f 0 x - du i x) ^ 2 + 2 * (f 0 x) ^ 2 := by
      nlinarith [sq_nonneg ((f 0 x - du i x) + f 0 x)]
    dsimp only [Pi.add_apply]; nlinarith
  refine ⟨⟨(hu.2.2.1 i).1, hdu_int⟩, ?_⟩
  have hrhs_lim := tendsto_const_mul_add_sum_zero (hardyConst σ d) (hw_du i) (fun j => hw_d2u i j)
  exact squeeze_zero
    (fun m => setIntegral_nonneg measurableSet_ball fun x hx =>
      mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
    (fun m => (hdiff_int_le m).2) hrhs_lim

/-- Explicit formula for `∇ · (ρPos r^{σ+1} ∇u)` on `ℝ^d` (set to `0` at `x = 0`). -/
private def explicitDiv {d : ℕ} (r σ : ℝ) (du : Fin d → Eucl d → ℝ)
    (d2u : Fin d → Fin d → Eucl d → ℝ) (x : Eucl d) : ℝ :=
  if x = 0 then 0
  else rhoPos r x ^ (σ + 1) * (∑ i : Fin d, d2u i i x) -
    (σ + 1) * rhoPos r x ^ σ * (∑ i : Fin d, (x i * ‖x‖⁻¹) * du i x)

private def smoothGrad {d : ℕ} (w : Eucl d → ℝ) : Fin d → Eucl d → ℝ :=
  fun i x => fderiv ℝ w x (eBasis i)

private def smoothHess {d : ℕ} (w : Eucl d → ℝ) : Fin d → Fin d → Eucl d → ℝ :=
  fun i j x => fderiv ℝ (fun y => fderiv ℝ w y (eBasis i)) x (eBasis j)

/-- Smooth weighted Green's identity on `ball 0 r` (`0 < r < 2`, `σ > 0`): for all `w,
  φ ∈ C^∞(ℝ^d)`,
`∫_{ball 0 r} (∇w · ∇φ) rhoPos r^{σ+1} = -∫_{ball 0 r} explicitDiv r σ (∇w) (D²w) * φ`. -/
private lemma smooth_weighted_green {d : ℕ} (hd : 1 ≤ d) {r σ : ℝ} (hr0 : 0 < r) (hr2 : r < 2)
    (hσ : 0 < σ) (w φ : Eucl d → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ x in ball 0 r, (∑ i : Fin d, smoothGrad w i x * smoothGrad φ i x) *
      rhoPos r x ^ (σ + 1)) =
      -∫ x in ball 0 r, explicitDiv r σ (smoothGrad w) (smoothHess w) x * φ x := by
  have hσ1 : 1 < σ + 1 := by linarith
  have hσ1_pos : 0 < σ + 1 := by linarith
  have hdw : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (smoothGrad w i) := fun i =>
    (hw.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
  let F : Fin d → Eucl d → ℝ := fun i x => rhoPos r x ^ (σ + 1) * smoothGrad w i x * φ x
  let ρ' : Eucl d → Eucl d →L[ℝ] ℝ := fun x =>
    if x = 0 then 0 else ((-(σ + 1) * rhoPos r x ^ σ) * ‖x‖⁻¹) • innerSL ℝ x
  let F' : Fin d → Eucl d → Eucl d →L[ℝ] ℝ := fun i x =>
    if r ≤ ‖x‖ then 0
    else if x = 0 then 0
    else (smoothGrad w i x * φ x) • ρ' x +
      (rhoPos r x ^ (σ + 1) * φ x) • fderiv ℝ (smoothGrad w i) x +
      (rhoPos r x ^ (σ + 1) * smoothGrad w i x) • fderiv ℝ φ x
  have hF_cont : ∀ i : Fin d, Continuous (F i) := fun i =>
    ((continuous_rhoPos_rpow r hσ1_pos.le).mul (hdw i).continuous).mul hφ.continuous
  have hF_supp : ∀ i x, r ≤ ‖x‖ → F i x = 0 := fun i x hx => by
    simp [F, rhoPos_eq_zero hx, Real.zero_rpow hσ1_pos.ne']
  have hF'_supp : ∀ i x, r ≤ ‖x‖ → F' i x = 0 := fun i x hx => by simp [F', hx]
  have hF_deriv : ∀ x : Eucl d, x ≠ 0 → ∀ i : Fin d, HasFDerivAt (F i) (F' i x) x := by
    intro x hx i
    have h1 : HasFDerivAt (fun y : Eucl d => rhoPos r y ^ (σ + 1)) (ρ' x) x := by
      simpa [ρ', if_neg hx, add_sub_cancel_right] using hasFDerivAt_rhoPos_rpow r hσ1 hx
    have h2 : HasFDerivAt (smoothGrad w i) (fderiv ℝ (smoothGrad w i) x) x :=
      ((hdw i).differentiable (by simp)).differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt φ (fderiv ℝ φ x) x :=
      (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h123 := (h1.mul h2).mul h3
    have hlin : F' i x = (smoothGrad w i x * φ x) • ρ' x +
        (rhoPos r x ^ (σ + 1) * φ x) • fderiv ℝ (smoothGrad w i) x +
        (rhoPos r x ^ (σ + 1) * smoothGrad w i x) • fderiv ℝ φ x := by
      by_cases hrx : r ≤ ‖x‖
      · simp [F', hrx, ρ', if_neg hx, rhoPos_eq_zero hrx, Real.zero_rpow hσ.ne',
          Real.zero_rpow hσ1_pos.ne']
      · simp [F', hrx, hx]
    rw [hlin]
    refine h123.congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hsum_eq : ∀ x ∈ ball (0 : Eucl d) r, x ≠ 0 →
      (∑ i : Fin d, F' i x (eBasis i)) =
        (∑ i : Fin d, smoothGrad w i x * smoothGrad φ i x) * rhoPos r x ^ (σ + 1) +
          explicitDiv r σ (smoothGrad w) (smoothHess w) x * φ x := by
    intro x hx hx0
    have hrx : ¬(r ≤ ‖x‖) := not_le.mpr (by simpa using hx)
    simp only [F', if_neg hrx, if_neg hx0, explicitDiv, ρ', add_apply,
      smul_apply, innerSL_eBasis, smul_eq_mul]
    change (∑ i : Fin d, (smoothGrad w i x * φ x * (-(σ + 1) * rhoPos r x ^ σ * ‖x‖⁻¹ * x i) +
        rhoPos r x ^ (σ + 1) * φ x * smoothHess w i i x +
        rhoPos r x ^ (σ + 1) * smoothGrad w i x * smoothGrad φ i x)) = _
    simp only [sub_mul, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint_lhs : IntegrableOn
      (fun x : Eucl d => (∑ i : Fin d, smoothGrad w i x * smoothGrad φ i x) *
        rhoPos r x ^ (σ + 1)) (ball 0 r) volume := by
    have hc : Continuous (fun x : Eucl d =>
        (∑ i : Fin d, smoothGrad w i x * smoothGrad φ i x) * rhoPos r x ^ (σ + 1)) :=
      (continuous_finsetSum _ fun i _ => (hdw i).continuous.mul
        ((hφ.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
          1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const).continuous).mul
        (continuous_rhoPos_rpow r hσ1_pos.le)
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hint_rhs : IntegrableOn
      (fun x : Eucl d => explicitDiv r σ (smoothGrad w) (smoothHess w) x * φ x)
      (ball 0 r) volume := by
    have hc1 : Continuous (fun x : Eucl d =>
        rhoPos r x ^ (σ + 1) * ∑ i : Fin d, smoothHess w i i x) :=
      (continuous_rhoPos_rpow r hσ1_pos.le).mul
        (continuous_finsetSum _ fun i _ =>
          (((hdw i).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
            1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const).continuous)
    have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall (0 : Eucl d) r,
        |explicitDiv r σ (smoothGrad w) (smoothHess w) x * φ x| ≤ M := by
      rcases (isCompact_closedBall (0 : Eucl d) r).exists_bound_of_continuousOn hc1.continuousOn
        with ⟨M1, hM1⟩
      rcases (isCompact_closedBall (0 : Eucl d) r).exists_bound_of_continuousOn
        (continuous_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
          (hdw i).continuous.norm).continuousOn with ⟨M2, hM2⟩
      rcases (isCompact_closedBall (0 : Eucl d) r).exists_bound_of_continuousOn
        hφ.continuous.continuousOn
        with ⟨M3, hM3⟩
      set B1 := max M1 0
      set B2 := max M2 0
      set B3 := max M3 0
      refine ⟨(B1 + (σ + 1) * r ^ σ * B2) * B3, by positivity, fun x hx => ?_⟩
      rw [abs_mul]
      have h3 : |φ x| ≤ B3 := (by simpa using hM3 x hx : |φ x| ≤ M3).trans (le_max_left _ _)
      refine mul_le_mul ?_ h3 (abs_nonneg _) (by positivity)
      unfold explicitDiv
      split_ifs with hx0
      · simp; positivity
      · have h1 : |rhoPos r x ^ (σ + 1) * ∑ i : Fin d, smoothHess w i i x| ≤ B1 :=
          (by simpa using hM1 x hx : _ ≤ M1).trans (le_max_left _ _)
        have hrr : rhoPos r x ^ σ ≤ r ^ σ :=
          Real.rpow_le_rpow (rhoPos_nonneg r x)
            (max_le (by linarith [norm_nonneg x]) hr0.le) hσ.le
        have hsum2 : |∑ i : Fin d, (x i * ‖x‖⁻¹) * smoothGrad w i x| ≤ B2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hle : (∑ i : Fin d, |(x i * ‖x‖⁻¹) * smoothGrad w i x|) ≤
              ∑ i : Fin d, ‖smoothGrad w i x‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, Real.norm_eq_abs]
            have hxi : |x i * ‖x‖⁻¹| ≤ 1 := by
              rw [abs_mul, abs_inv, abs_norm]
              have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
              refine (mul_inv_le_iff₀ hpos).mpr ?_
              have hsqi : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                exact (Finset.single_le_sum (f := fun j : Fin d => ‖x j‖ ^ 2)
                  (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq'
                  (by simp [Real.norm_eq_abs, sq_abs])
              simpa using abs_le_of_sq_le_sq hsqi hpos.le
            exact mul_le_of_le_one_left (abs_nonneg _) hxi
          refine hle.trans ?_
          have h2raw : |∑ i : Fin d, ‖smoothGrad w i x‖| ≤ M2 := by simpa using hM2 x hx
          exact (le_abs_self _).trans (h2raw.trans (le_max_left _ _))
        have h2 : |(σ + 1) * rhoPos r x ^ σ * ∑ i : Fin d, (x i * ‖x‖⁻¹) * smoothGrad w i x| ≤
            (σ + 1) * r ^ σ * B2 := by
          rw [abs_mul, abs_mul, abs_of_pos hσ1_pos,
            abs_of_nonneg (Real.rpow_nonneg (rhoPos_nonneg r x) _)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrr hσ1_pos.le) hsum2
            (abs_nonneg _) (by positivity)
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    rcases hbdd with ⟨M, _, hM⟩
    have hmeas : Measurable (fun x : Eucl d =>
        explicitDiv r σ (smoothGrad w) (smoothHess w) x * φ x) := by
      refine (Measurable.ite (measurableSet_singleton 0) measurable_const ?_).mul
        hφ.continuous.measurable
      exact hc1.measurable.sub
        (((measurable_const.mul (continuous_rhoPos_rpow r hσ.le).measurable)).mul
          (Finset.measurable_fun_sum _ fun i _ =>
            (((EuclideanSpace.proj i : Eucl d →L[ℝ] ℝ).continuous.measurable.mul
              continuous_norm.measurable.inv)).mul (hdw i).continuous.measurable))
    refine (integrableOn_const (C := M) measure_ball_lt_top.ne).mono'
      hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs]; exact hM x (ball_subset_closedBall hx)
  have hae : (fun x : Eucl d => ∑ i : Fin d, F' i x (eBasis i)) =ᵐ[volume.restrict (ball 0 r)]
      fun x => (∑ i : Fin d, smoothGrad w i x * smoothGrad φ i x) * rhoPos r x ^ (σ + 1) +
        explicitDiv r σ (smoothGrad w) (smoothHess w) x * φ x := by
    have h0_null : ∀ᵐ x ∂volume.restrict (ball (0 : Eucl d) r), x ≠ 0 := by
      have : Nontrivial (Eucl d) := ⟨0, eBasis ⟨0, by omega⟩, fun h => by
        have := congrArg (fun z : Eucl d => z ⟨0, by omega⟩) h
        simp [eBasis] at this⟩
      refine ae_restrict_of_ae ?_
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_ball, h0_null] with x hx hx0
    exact hsum_eq x hx hx0
  have hint_div : IntegrableOn (fun x : Eucl d => ∑ i : Fin d, F' i x (eBasis i))
      (ball 0 r) volume := (hint_lhs.add hint_rhs).congr_fun_ae hae.symm
  have hzero := integral_ball_div_eq_zero hd hr0 hr2 F F'
    hF_cont hF_supp hF'_supp hF_deriv hint_div
  rw [integral_congr_ae hae, integral_add hint_lhs hint_rhs] at hzero
  linarith

/-- Pointwise bound and `L²_{-σ}` membership of `explicitDiv 1 σ du d2u`. -/
private lemma inWeightedL2_explicitDiv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {du : Fin d → Eucl d → ℝ} {d2u : Fin d → Fin d → Eucl d → ℝ}
    (hdu : ∀ i : Fin d, InWeightedL2 σ (du i))
    (hd2u : ∀ i : Fin d, InWeightedL2 (σ + 2) (d2u i i)) :
    InWeightedL2 (-σ) (explicitDiv 1 σ du d2u) ∧
      (∫ x in unitBall d, rho x ^ (-σ) * (explicitDiv 1 σ du d2u x) ^ 2) ≤
        2 * (d : ℝ) * (∑ i : Fin d, ∫ x in unitBall d, rho x ^ (σ + 2) * (d2u i i x) ^ 2) +
          2 * (σ + 1) ^ 2 * (d : ℝ) *
            (∑ i : Fin d, ∫ x in unitBall d, rho x ^ σ * (du i x) ^ 2) := by
  have hmeas : AEStronglyMeasurable (explicitDiv 1 σ du d2u)
      (volume.restrict (unitBall d)) := by
    let s1 : Eucl d → ℝ := fun x => rhoPos 1 x ^ (σ + 1) * ∑ i : Fin d, d2u i i x
    let s2 : Eucl d → ℝ := fun x =>
      (σ + 1) * rhoPos 1 x ^ σ * ∑ i : Fin d, (x i * ‖x‖⁻¹) * du i x
    have hm1 : AEStronglyMeasurable s1 (volume.restrict (unitBall d)) :=
      (continuous_rhoPos_rpow 1 (by linarith)).aestronglyMeasurable.restrict.mul
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hd2u i).1)
    have hm2 : AEStronglyMeasurable s2 (volume.restrict (unitBall d)) :=
      ((continuous_const.mul (continuous_rhoPos_rpow 1 hσ.le)).aestronglyMeasurable.restrict).mul
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          ((((EuclideanSpace.proj i : Eucl d →L[ℝ] ℝ).continuous.measurable.mul
            continuous_norm.measurable.inv)).aestronglyMeasurable.restrict).mul (hdu i).1)
    exact (hm1.sub hm2).indicator (measurableSet_singleton (0 : Eucl d)).compl |>.congr
      (Eventually.of_forall fun x => by
        unfold explicitDiv; by_cases hx : x = 0 <;> simp [hx, s1, s2])
  have hsum_sq : ∀ a : Fin d → ℝ, (∑ i : Fin d, a i) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (a i) ^ 2 := by
    intro a
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := a)
    simpa using this
  have hpt : ∀ x ∈ unitBall d,
      rho x ^ (-σ) * (explicitDiv 1 σ du d2u x) ^ 2 ≤
        (2 * (d : ℝ)) * (∑ i : Fin d, rho x ^ (σ + 2) * (d2u i i x) ^ 2) +
          (2 * (σ + 1) ^ 2 * (d : ℝ)) * (∑ i : Fin d, rho x ^ σ * (du i x) ^ 2) := by
    intro x hx
    have hrp := rho_pos hx
    have hrnn := Real.rpow_nonneg hrp.le (-σ)
    have hrhs_nn : 0 ≤ (2 * (d : ℝ)) * (∑ i : Fin d, rho x ^ (σ + 2) * (d2u i i x) ^ 2) +
        (2 * (σ + 1) ^ 2 * (d : ℝ)) * (∑ i : Fin d, rho x ^ σ * (du i x) ^ 2) :=
      add_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (Real.rpow_nonneg hrp.le _) (sq_nonneg _)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (Real.rpow_nonneg hrp.le _) (sq_nonneg _)))
    unfold explicitDiv
    split_ifs with hx0
    · simpa using hrhs_nn
    · rw [rhoPos_one_eq_rho hx]
      set A := rho x ^ (σ + 1) * ∑ i : Fin d, d2u i i x
      set B := (σ + 1) * rho x ^ σ * ∑ i : Fin d, (x i * ‖x‖⁻¹) * du i x
      have h2 : (A - B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A + B)]
      have hA : rho x ^ (-σ) * A ^ 2 ≤
          (d : ℝ) * ∑ i : Fin d, rho x ^ (σ + 2) * (d2u i i x) ^ 2 := by
        dsimp [A]; rw [mul_pow, ← mul_assoc]
        have hexp : rho x ^ (-σ) * (rho x ^ (σ + 1)) ^ 2 = rho x ^ (σ + 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le, ← Real.rpow_add hrp]
          congr 1; push_cast; ring
        rw [hexp]
        calc rho x ^ (σ + 2) * (∑ i : Fin d, d2u i i x) ^ 2
            ≤ rho x ^ (σ + 2) * ((d : ℝ) * ∑ i : Fin d, (d2u i i x) ^ 2) :=
              mul_le_mul_of_nonneg_left (hsum_sq _) (Real.rpow_nonneg hrp.le _)
          _ = (d : ℝ) * ∑ i : Fin d, rho x ^ (σ + 2) * (d2u i i x) ^ 2 := by
              rw [← mul_assoc, mul_comm (rho x ^ (σ + 2)) (d : ℝ), mul_assoc, Finset.mul_sum]
      have hB : rho x ^ (-σ) * B ^ 2 ≤
          (σ + 1) ^ 2 * (d : ℝ) * ∑ i : Fin d, rho x ^ σ * (du i x) ^ 2 := by
        dsimp [B]; rw [mul_pow, mul_pow]
        have hexp : rho x ^ (-σ) * (rho x ^ σ) ^ 2 = rho x ^ σ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le, ← Real.rpow_add hrp]
          congr 1; push_cast; ring
        have hrew : rho x ^ (-σ) * ((σ + 1) ^ 2 * (rho x ^ σ) ^ 2 *
            (∑ i : Fin d, (x i * ‖x‖⁻¹) * du i x) ^ 2) =
            (σ + 1) ^ 2 * rho x ^ σ * (∑ i : Fin d, (x i * ‖x‖⁻¹) * du i x) ^ 2 := by
          calc _ = (σ + 1) ^ 2 * (rho x ^ (-σ) * (rho x ^ σ) ^ 2) *
                (∑ i : Fin d, (x i * ‖x‖⁻¹) * du i x) ^ 2 := by ring
            _ = _ := by rw [hexp]
        rw [hrew]
        have hsq_u : (∑ i : Fin d, ((x i * ‖x‖⁻¹) * du i x) ^ 2) ≤
            ∑ i : Fin d, (du i x) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_pow]
          have hxi : (x i * ‖x‖⁻¹) ^ 2 ≤ 1 := by
            rw [mul_pow, inv_pow]
            have hpos2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
            refine (mul_inv_le_iff₀ hpos2).mpr ?_
            rw [one_mul, EuclideanSpace.norm_sq_eq]
            exact (Finset.single_le_sum (f := fun j : Fin d => ‖x j‖ ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq'
              (by simp [Real.norm_eq_abs, sq_abs])
          exact mul_le_of_le_one_left (sq_nonneg _) hxi
        have htot : (∑ i : Fin d, (x i * ‖x‖⁻¹) * du i x) ^ 2 ≤
            (d : ℝ) * ∑ i : Fin d, (du i x) ^ 2 :=
          (hsum_sq _).trans (mul_le_mul_of_nonneg_left hsq_u (Nat.cast_nonneg d))
        calc (σ + 1) ^ 2 * rho x ^ σ * (∑ i : Fin d, (x i * ‖x‖⁻¹) * du i x) ^ 2
            ≤ (σ + 1) ^ 2 * rho x ^ σ * ((d : ℝ) * ∑ i : Fin d, (du i x) ^ 2) :=
              mul_le_mul_of_nonneg_left htot (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hrp.le _))
          _ = (σ + 1) ^ 2 * (d : ℝ) * ∑ i : Fin d, rho x ^ σ * (du i x) ^ 2 := by
              rw [← mul_assoc, mul_assoc ((σ + 1) ^ 2), mul_comm (rho x ^ σ) (d : ℝ),
                ← mul_assoc ((σ + 1) ^ 2), mul_assoc ((σ + 1) ^ 2 * (d : ℝ)), Finset.mul_sum]
      nlinarith
  have hrhs_int : IntegrableOn
      (fun x : Eucl d =>
        (2 * (d : ℝ)) * (∑ i : Fin d, rho x ^ (σ + 2) * (d2u i i x) ^ 2) +
          (2 * (σ + 1) ^ 2 * (d : ℝ)) * (∑ i : Fin d, rho x ^ σ * (du i x) ^ 2))
      (unitBall d) volume :=
    ((integrable_finsetSum _ fun i _ => (hd2u i).2).const_mul _).add
      ((integrable_finsetSum _ fun i _ => (hdu i).2).const_mul _)
  have hlhs_int : IntegrableOn (fun x => rho x ^ (-σ) * (explicitDiv 1 σ du d2u x) ^ 2)
      (unitBall d) volume := by
    refine hrhs_int.mono'
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun x hx =>
        Or.inl (rho_pos (by simpa [unitBall] using hx)).ne').aestronglyMeasurable
        measurableSet_ball).mul (hmeas.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _)
      (sq_nonneg _))]
    exact hpt x hx
  refine ⟨⟨hmeas, hlhs_int⟩, ?_⟩
  refine (setIntegral_mono_on hlhs_int hrhs_int measurableSet_ball hpt).trans_eq ?_
  rw [integral_add ((integrable_finsetSum _ fun i _ => (hd2u i).2).const_mul _)
        ((integrable_finsetSum _ fun i _ => (hdu i).2).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => (hd2u i).2,
      integral_finsetSum _ fun i _ => (hdu i).2]

/-! ## Section 5: Vanishing normal trace `ρ^{σ+1} ∇u ∈ H_0(div; B_1)` and main proof -/

/-- Smooth weighted gradient `ρ^{σ+1} ∇w` (for `w ∈ C^∞(ℝ^d)`) can be approximated arbitrarily
closely in `H(div; B_1)` by `C^∞_c(B_1; ℝ^d)` test vector fields, via truncated weights `rhoPos r`
(`r → 1⁻`) followed by mollification. -/
private lemma exists_test_approx_smooth_weightedGrad {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ)
    (w : Eucl d → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : Fin d → Eucl d → ℝ,
      (∀ i : Fin d, IsTestFunction (Φ i)) ∧
      (∑ i : Fin d, ∫ x in unitBall d, (rho x ^ (σ + 1) * smoothGrad w i x - Φ i x) ^ 2) +
        (∫ x in unitBall d,
          (explicitDiv 1 σ (smoothGrad w) (smoothHess w) x - smoothDiv Φ x) ^ 2) < ε := by
  have hσ1_pos : 0 < σ + 1 := by linarith
  have hdw : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (smoothGrad w i) := fun i =>
    (hw.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
  let F : ℝ → Fin d → Eucl d → ℝ := fun r i x => rhoPos r x ^ (σ + 1) * smoothGrad w i x
  let D : ℝ → Eucl d → ℝ := fun r x => explicitDiv r σ (smoothGrad w) (smoothHess w) x
  -- Step 1: as `r = 1 - 1/(m+3) → 1⁻`, `F r → F 1` and `D r → D 1` in `L²(unitBall d)` by DCT.
  let rm : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 3)
  have hrm_pos : ∀ m, 1 / 2 < rm m := fun m => by
    have : 1 / ((m : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    dsimp [rm]; linarith
  have hrm_lt1 : ∀ m, rm m < 1 := fun m => by
    dsimp [rm]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 3) by positivity]
  have hrm_lim : Tendsto rm atTop (nhds 1) := by
    have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 3)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rm] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  -- Uniform bounds on `closedBall 0 1` for `|smoothGrad w i|` and `|smoothHess w i i|`.
  rcases (isCompact_closedBall (0 : Eucl d) 1).exists_bound_of_continuousOn
    (continuous_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      (hdw i).continuous.norm).continuousOn with ⟨Mg, hMg⟩
  rcases (isCompact_closedBall (0 : Eucl d) 1).exists_bound_of_continuousOn
    (continuous_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      (((hdw i).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
        1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const).continuous.norm).continuousOn
    with ⟨Mh, hMh⟩
  set Bg : ℝ := max Mg 0 + 1
  set Bh : ℝ := max Mh 0 + 1
  have hF_bound : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ i : Fin d, ∀ x ∈ unitBall d, |F r i x| ≤ Bg := by
    intro r hr0 hr1 i x hx
    have hcb : x ∈ closedBall (0 : Eucl d) 1 := ball_subset_closedBall hx
    have hrp : rhoPos r x ^ (σ + 1) ≤ 1 :=
      Real.rpow_le_one (rhoPos_nonneg r x)
        (max_le (by linarith [norm_nonneg x]) zero_le_one) hσ1_pos.le
    have hgi : |smoothGrad w i x| ≤ Bg := by
      have h1 : ‖smoothGrad w i x‖ ≤ ∑ j : Fin d, ‖smoothGrad w j x‖ :=
        Finset.single_le_sum (f := fun j : Fin d => ‖smoothGrad w j x‖) (fun j _ =>
          norm_nonneg _) (Finset.mem_univ i)
      have h2 : |∑ j : Fin d, ‖smoothGrad w j x‖| ≤ Mg := by simpa using hMg x hcb
      rw [Real.norm_eq_abs] at h1
      linarith [le_abs_self (∑ j : Fin d, ‖smoothGrad w j x‖), le_max_left Mg 0]
    dsimp [F]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (rhoPos_nonneg r x) _)]
    exact (mul_le_mul hrp hgi (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hD_bound : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ unitBall d,
      |D r x| ≤ Bh + (σ + 1) * Bg := by
    intro r hr0 hr1 x hx
    have hcb : x ∈ closedBall (0 : Eucl d) 1 := ball_subset_closedBall hx
    dsimp [D, explicitDiv]
    split_ifs with hx0
    · simp; positivity
    · have hrp1 : rhoPos r x ^ (σ + 1) ≤ 1 :=
        Real.rpow_le_one (rhoPos_nonneg r x)
          (max_le (by linarith [norm_nonneg x]) zero_le_one) hσ1_pos.le
      have hrp0 : rhoPos r x ^ σ ≤ 1 :=
        Real.rpow_le_one (rhoPos_nonneg r x)
          (max_le (by linarith [norm_nonneg x]) zero_le_one) hσ.le
      have hs1 : |∑ i : Fin d, smoothHess w i i x| ≤ Bh := by
        have h1 := Finset.abs_sum_le_sum_abs (fun i : Fin d => smoothHess w i i x) Finset.univ
        have h2 : |∑ i : Fin d, ‖smoothHess w i i x‖| ≤ Mh := by
          have hraw := hMh x hcb
          simp only [Real.norm_eq_abs] at hraw ⊢
          exact hraw
        simp only [Real.norm_eq_abs] at h2
        linarith [le_abs_self (∑ i : Fin d, |smoothHess w i i x|), le_max_left Mh 0]
      have hs2 : |∑ i : Fin d, (x i * ‖x‖⁻¹) * smoothGrad w i x| ≤ Bg := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : (∑ i : Fin d, |(x i * ‖x‖⁻¹) * smoothGrad w i x|) ≤
            ∑ i : Fin d, |smoothGrad w i x| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          have hxi : |x i * ‖x‖⁻¹| ≤ 1 := by
            rw [abs_mul, abs_inv, abs_norm]
            refine (mul_inv_le_iff₀ (norm_pos_iff.mpr hx0)).mpr ?_
            have hsqi : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact (Finset.single_le_sum (f := fun j : Fin d => ‖x j‖ ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq'
                (by simp [Real.norm_eq_abs, sq_abs])
            simpa using abs_le_of_sq_le_sq hsqi (norm_nonneg x)
          exact mul_le_of_le_one_left (abs_nonneg _) hxi
        have h2 : |∑ i : Fin d, ‖smoothGrad w i x‖| ≤ Mg := by simpa using hMg x hcb
        simp only [Real.norm_eq_abs] at h2
        linarith [le_abs_self (∑ i : Fin d, |smoothGrad w i x|), le_max_left Mg 0]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (rhoPos_nonneg r x) _)]
        exact (mul_le_mul hrp1 hs1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [abs_mul, abs_mul, abs_of_pos hσ1_pos,
          abs_of_nonneg (Real.rpow_nonneg (rhoPos_nonneg r x) _)]
        calc (σ + 1) * rhoPos r x ^ σ * |∑ i : Fin d, (x i * ‖x‖⁻¹) * smoothGrad w i x|
            ≤ (σ + 1) * 1 * Bg :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrp0 hσ1_pos.le) hs2
                (abs_nonneg _) (by positivity)
          _ = (σ + 1) * Bg := by ring
  have hD_meas : ∀ r : ℝ, Measurable (D r) := fun r =>
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (((continuous_rhoPos_rpow r hσ1_pos.le).measurable.mul
        (Finset.measurable_fun_sum _ fun i _ =>
          (((hdw i).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
            1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const).continuous.measurable)).sub
        ((measurable_const.mul (continuous_rhoPos_rpow r hσ.le).measurable).mul
          (Finset.measurable_fun_sum _ fun i _ =>
            (((EuclideanSpace.proj i : Eucl d →L[ℝ] ℝ).continuous.measurable.mul
              continuous_norm.measurable.inv)).mul (hdw i).continuous.measurable)))
  have hF_tend : ∀ i : Fin d, Tendsto
      (fun m => ∫ x in unitBall d, (F 1 i x - F (rm m) i x) ^ 2) atTop (nhds 0) := by
    intro i
    have h0 : (0 : ℝ) = ∫ _ in unitBall d, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => (2 * Bg) ^ 2) ?_ ?_ (integrableOn_const measure_ball_lt_top.ne) ?_
    · exact Eventually.of_forall fun m =>
        ((((continuous_rhoPos_rpow 1 hσ1_pos.le).mul (hdw i).continuous).sub
          ((continuous_rhoPos_rpow (rm m) hσ1_pos.le).mul (hdw i).continuous)).pow
          2).aestronglyMeasurable.restrict
    · refine Eventually.of_forall fun m => ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hF_bound 1 zero_lt_one le_rfl i x hx
      have h2 := hF_bound (rm m) (by linarith [hrm_pos m]) (hrm_lt1 m).le i x hx
      have h3 : |F 1 i x - F (rm m) i x| ≤ 2 * Bg :=
        (abs_sub _ _).trans (by linarith)
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h3 2)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      have hrp : Tendsto (fun m => (max (rm m - ‖x‖) 0) ^ (σ + 1)) atTop
          (nhds ((max (1 - ‖x‖) 0) ^ (σ + 1))) :=
        (((hrm_lim.sub tendsto_const_nhds).max tendsto_const_nhds).rpow_const
          (Or.inr hσ1_pos.le))
      have hmul := hrp.mul (tendsto_const_nhds (x := smoothGrad w i x))
      have hsub := (tendsto_const_nhds (x := (max (1 - ‖x‖) 0) ^ (σ +
        1) * smoothGrad w i x)).sub hmul
      simpa [F, rhoPos] using hsub.pow 2
  have hD_tend : Tendsto (fun m => ∫ x in unitBall d, (D 1 x - D (rm m) x) ^ 2) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ in unitBall d, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => (2 * (Bh + (σ + 1) * Bg)) ^ 2) ?_ ?_
      (integrableOn_const measure_ball_lt_top.ne) ?_
    · exact Eventually.of_forall fun m =>
        ((Measurable.sub (hD_meas 1) (hD_meas (rm m))).pow_const 2).aestronglyMeasurable.restrict
    · refine Eventually.of_forall fun m => ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hD_bound 1 zero_lt_one le_rfl x hx
      have h2 := hD_bound (rm m) (by linarith [hrm_pos m]) (hrm_lt1 m).le x hx
      have h3 : |D 1 x - D (rm m) x| ≤ 2 * (Bh + (σ + 1) * Bg) :=
        (abs_sub _ _).trans (by linarith)
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h3 2)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      by_cases hx0 : x = 0
      · simp [D, explicitDiv, hx0]
      · have hr1 : Tendsto (fun m => rhoPos (rm m) x ^ (σ + 1)) atTop
            (nhds (rhoPos 1 x ^ (σ + 1))) :=
          ((hrm_lim.sub tendsto_const_nhds).max tendsto_const_nhds).rpow_const (Or.inr hσ1_pos.le)
        have hr0 : Tendsto (fun m => rhoPos (rm m) x ^ σ) atTop (nhds (rhoPos 1 x ^ σ)) :=
          ((hrm_lim.sub tendsto_const_nhds).max tendsto_const_nhds).rpow_const (Or.inr hσ.le)
        have hd_lim : Tendsto (fun m => D (rm m) x) atTop (nhds (D 1 x)) := by
          simp only [D, explicitDiv, if_neg hx0]
          exact (hr1.mul tendsto_const_nhds).sub
            ((tendsto_const_nhds.mul hr0).mul tendsto_const_nhds)
        simpa using ((tendsto_const_nhds (x := D 1 x)).sub hd_lim).pow 2
  have htot_r : Tendsto (fun m =>
      (∑ i : Fin d, ∫ x in unitBall d, (F 1 i x - F (rm m) i x) ^ 2) +
        ∫ x in unitBall d, (D 1 x - D (rm m) x) ^ 2) atTop (nhds 0) := by
    have hs : Tendsto (fun m => ∑ i : Fin d, ∫ x in unitBall d, (F 1 i x - F (rm m) i x) ^ 2)
        atTop (nhds 0) := by
      simpa using tendsto_finsetSum (s := (Finset.univ : Finset (Fin d))) fun i _ => hF_tend i
    simpa using hs.add hD_tend
  obtain ⟨m, hm⟩ := ((tendsto_order.mp htot_r).2 (ε / 4) (by positivity)).exists
  set r : ℝ := rm m
  have hr_pos : 0 < r := by linarith [hrm_pos m]
  have hr_lt1 : r < 1 := hrm_lt1 m
  -- Step 2: mollify `F r i` with `0 < η < (1 - r)/2`; then `smoothDiv (mollify η (F r)) = mollify η
  -- (D r)`.
  have hFr_supp : ∀ i x, r ≤ ‖x‖ → F r i x = 0 := fun i x hx => by
    simp [F, rhoPos_eq_zero hx, Real.zero_rpow hσ1_pos.ne']
  have hDr_supp : ∀ x, r ≤ ‖x‖ → D r x = 0 := fun x hx => by
    unfold D explicitDiv
    split_ifs <;> simp [rhoPos_eq_zero hx, Real.zero_rpow hσ1_pos.ne', Real.zero_rpow hσ.ne']
  have hFr_int : ∀ i : Fin d, Integrable (F r i) volume ∧
      Integrable (fun x => (F r i x) ^ 2) volume := by
    intro i
    have hc : Continuous (F r i) :=
      (continuous_rhoPos_rpow r hσ1_pos.le).mul (hdw i).continuous
    have hcs : HasCompactSupport (F r i) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) fun x hx => by
        simp only [mem_closedBall, dist_zero_right]
        exact le_of_lt (not_le.mp fun hrx => hx (hFr_supp i x hrx))
    exact ⟨hc.integrable_of_hasCompactSupport hcs,
      (hc.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) fun x hx => by
          simp only [mem_closedBall, dist_zero_right]
          exact le_of_lt (not_le.mp fun hrx => hx (by simp [hFr_supp i x hrx])))⟩
  have hDr_int : Integrable (D r) volume ∧ Integrable (fun x => (D r x) ^ 2) volume := by
    have heq1 : D r = (unitBall d).indicator (D r) := by
      ext x
      by_cases hx : x ∈ unitBall d
      · simp [hx]
      · have hrx : r ≤ ‖x‖ := hr_lt1.le.trans (by simpa [unitBall, not_lt] using hx)
        simp [hx, hDr_supp x hrx]
    have h1 : IntegrableOn (D r) (unitBall d) volume :=
      (integrableOn_const (C := Bh + (σ + 1) * Bg) measure_ball_lt_top.ne).mono'
        (hD_meas r).aestronglyMeasurable.restrict
        ((ae_restrict_mem measurableSet_ball).mono fun x hx => by
          rw [Real.norm_eq_abs]; exact hD_bound r hr_pos hr_lt1.le x hx)
    have heq2 : (fun x => (D r x) ^ 2) = (unitBall d).indicator (fun x => (D r x) ^ 2) := by
      ext x; rw [heq1]; by_cases hx : x ∈ unitBall d <;> simp [hx]
    have h2 : IntegrableOn (fun x => (D r x) ^ 2) (unitBall d) volume :=
      (integrableOn_const (C := (Bh + (σ + 1) * Bg) ^ 2) measure_ball_lt_top.ne).mono'
        ((hD_meas r).pow_const 2).aestronglyMeasurable.restrict
        ((ae_restrict_mem measurableSet_ball).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD_bound r hr_pos hr_lt1.le x hx) 2)
    exact ⟨heq1 ▸ (integrable_indicator_iff measurableSet_ball).mpr h1,
      heq2 ▸ (integrable_indicator_iff measurableSet_ball).mpr h2⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  choose δF hδF hcloseF using fun i : Fin d =>
    exists_mollify_l2_close (hFr_int i).1 (hFr_int i).2
      (show 0 < ε / (8 * (d : ℝ)) by positivity)
  rcases exists_mollify_l2_close hDr_int.1 hDr_int.2 (show 0 < ε / 8 by positivity)
    with ⟨δD, hδD, hcloseD⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  set Δ : ℝ := min (min δD ((1 - r) / 2)) (Finset.univ.inf' hne δF)
  have hΔ : 0 < Δ := lt_min (lt_min hδD (by linarith))
    ((Finset.lt_inf'_iff _).mpr fun i _ => hδF i)
  set η : ℝ := Δ / 2
  have hη : 0 < η := half_pos hΔ
  have hη_lt : η < Δ := half_lt_self hΔ
  have hrη : r + η < 1 := by
    have : η < (1 - r) / 2 := hη_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  let Φ : Fin d → Eucl d → ℝ := fun i => mollify η hη (F r i)
  have hΦ_test : ∀ i : Fin d, IsTestFunction (Φ i) := fun i =>
    isTestFunction_mollify hη hrη (hFr_int i).1.locallyIntegrable (hFr_supp i)
  have hΦ_div : ∀ x : Eucl d, smoothDiv Φ x = mollify η hη (D r) x := by
    intro x
    let ψ : Eucl d → ℝ := (stdBump (d := d) η hη).normed (volume : Measure (Eucl d))
    let φ : Eucl d → ℝ := fun y => ψ (x - y)
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
      (stdBump η hη).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hφ_d : ∀ i y, smoothGrad φ i y = -fderiv ℝ ψ (x - y) (eBasis i) := by
      intro i y
      have h1 : HasFDerivAt ψ (fderiv ℝ ψ (x - y)) (x - y) :=
        ((((stdBump (d := d) η hη).contDiff_normed (n := 1) (μ :=
          (volume : Measure (Eucl d)))).differentiable one_ne_zero).differentiableAt).hasFDerivAt
      have h2 : HasFDerivAt (fun z : Eucl d => x - z) (-ContinuousLinearMap.id ℝ (Eucl d)) y := by
        have hs := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
        rw [zero_sub] at hs; exact hs
      change (fderiv ℝ (ψ ∘ fun z : Eucl d => x - z) y) (eBasis i) = _
      rw [(h1.comp y h2).fderiv]; simp
    have hterm : ∀ i : Fin d, fderiv ℝ (Φ i) x (eBasis i) =
        -∫ y in ball 0 r, smoothGrad w i y * smoothGrad φ i y * rhoPos r y ^ (σ + 1) := by
      intro i
      have hfd := (((stdBump (d := d) η hη).hasCompactSupport_normed (μ :=
        volume)).hasFDerivAt_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ)
        ((stdBump η hη).contDiff_normed (n := 1))
        (hFr_int i).1.locallyIntegrable x).fderiv
      change (fderiv ℝ (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F r i) x) (eBasis i) = _
      rw [hfd, convolution_eq_swap]
      have hint_clm : Integrable (fun y : Eucl d =>
          (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Eucl d)
            (fderiv ℝ ψ (x - y)) (F r i y)) volume := by
        have hce := (((stdBump (d := d) η hη).hasCompactSupport_normed (μ :=
          (volume : Measure (Eucl d)))).fderiv ℝ).convolutionExists_left
          ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Eucl d)) ((((stdBump (d :=
            d) η hη).contDiff_normed (μ :=
            (volume : Measure (Eucl d)))).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
            1 ≤ (⊤ : ℕ∞))).continuous) (hFr_int i).1.locallyIntegrable x
        rwa [convolutionExistsAt_iff_integrable_swap] at hce
      let ev : (Eucl d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eBasis i)
      change ev (∫ y : Eucl d,
        (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Eucl d) (fderiv ℝ ψ (x - y)) (F r i y)) = _
      rw [← ev.integral_comp_comm hint_clm]
      have hneg_ind : -(∫ y in ball (0 : Eucl d) r,
        smoothGrad w i y * smoothGrad φ i y * rhoPos r y ^ (σ + 1)) =
          ∫ y : Eucl d, -((ball (0 : Eucl d) r).indicator (fun z =>
            smoothGrad w i z * smoothGrad φ i z * rhoPos r z ^ (σ + 1)) y) := by
        rw [integral_neg, integral_indicator measurableSet_ball]
      rw [hneg_ind]
      congr 1; ext y
      by_cases hy : y ∈ ball (0 : Eucl d) r
      · rw [indicator_of_mem hy, hφ_d i y]
        change (fderiv ℝ ψ (x - y) (eBasis i)) * (rhoPos r y ^ (σ + 1) * smoothGrad w i y) =
          -(smoothGrad w i y * -(fderiv ℝ ψ (x - y) (eBasis i)) * rhoPos r y ^ (σ + 1))
        ring
      · have hry : r ≤ ‖y‖ := by simpa [not_lt] using hy
        simp [hy, ev, hFr_supp i y hry]
    unfold smoothDiv
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib]
    have hint_i : ∀ i : Fin d, IntegrableOn
        (fun y : Eucl d => smoothGrad w i y * smoothGrad φ i y * rhoPos r y ^ (σ + 1))
        (ball 0 r) volume := fun i =>
      ((((hdw i).continuous.mul
        ((hφ.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
          1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const).continuous).mul
        (continuous_rhoPos_rpow r hσ1_pos.le)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    rw [← integral_finsetSum _ fun i _ => hint_i i]
    have hsum_rew : (∫ y in ball 0 r,
        ∑ i : Fin d, smoothGrad w i y * smoothGrad φ i y * rhoPos r y ^ (σ + 1)) =
        ∫ y in ball 0 r, (∑ i : Fin d, smoothGrad w i y * smoothGrad φ i y) *
          rhoPos r y ^ (σ + 1) :=
      setIntegral_congr_fun measurableSet_ball fun y _ => (Finset.sum_mul _ _ _).symm
    rw [hsum_rew, smooth_weighted_green hd hr_pos (by linarith) hσ w φ hw hφ, neg_neg]
    change (∫ y in ball 0 r, D r y * φ y) =
      (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D r) x
    rw [convolution_eq_swap, ← integral_indicator measurableSet_ball]
    congr 1; ext y
    by_cases hy : y ∈ ball (0 : Eucl d) r
    · simp [hy, φ, mul_comm]
    · have hry : r ≤ ‖y‖ := by simpa [not_lt] using hy
      simp [hy, hDr_supp y hry]
  -- Step 3: combine `(F 1 - F r)` and `(F r - Φ)` via `(a - c)² ≤ 2(a - b)² + 2(b - c)²`.
  refine ⟨Φ, hΦ_test, ?_⟩
  have hF_err : ∀ i : Fin d,
      (∫ x in unitBall d, (rho x ^ (σ + 1) * smoothGrad w i x - Φ i x) ^ 2) ≤
        2 * (∫ x in unitBall d, (F 1 i x - F r i x) ^ 2) +
          2 * (∫ x, (Φ i x - F r i x) ^ 2) := by
    intro i
    have h1 : IntegrableOn (fun x => (F 1 i x - F r i x) ^ 2) (unitBall d) volume :=
      (((((continuous_rhoPos_rpow 1 hσ1_pos.le).mul (hdw i).continuous).sub
        ((continuous_rhoPos_rpow r hσ1_pos.le).mul (hdw i).continuous)).pow
        2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    have h2_all : Integrable (fun x => (Φ i x - F r i x) ^ 2) volume :=
      ((((hΦ_test i).1.continuous.sub
        ((continuous_rhoPos_rpow r hσ1_pos.le).mul (hdw i).continuous)).pow
        2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx => by
          simp only [mem_closedBall, dist_zero_right]
          by_contra hlt; push Not at hlt
          have hφ0 : Φ i x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
            hlt.not_ge (le_of_lt (by simpa [unitBall] using (hΦ_test i).2.2 h))
          have hf0 : F r i x = 0 := hFr_supp i x (hr_lt1.le.trans hlt.le)
          exact hx (by change (Φ i x - F r i x) ^ 2 = 0; rw [hφ0, hf0]; norm_num)))
    have hlhs : IntegrableOn (fun x => (F 1 i x - Φ i x) ^ 2) (unitBall d) volume :=
      (((((continuous_rhoPos_rpow 1 hσ1_pos.le).mul (hdw i).continuous).sub
        (hΦ_test i).1.continuous).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hcongr : (∫ x in unitBall d, (rho x ^ (σ + 1) * smoothGrad w i x - Φ i x) ^ 2) =
        ∫ x in unitBall d, (F 1 i x - Φ i x) ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun x hx => by simp [F, rhoPos_one_eq_rho hx]
    rw [hcongr]
    have hm1 := setIntegral_mono_on hlhs ((h1.const_mul 2).add (h2_all.integrableOn.const_mul 2))
      measurableSet_ball fun x _ => by
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ((F 1 i x - F r i x) + (Φ i x - F r i x))]
    dsimp only [Pi.add_apply] at hm1
    rw [integral_add (h1.const_mul 2) (h2_all.integrableOn.const_mul 2),
      integral_const_mul, integral_const_mul] at hm1
    have hle_all := setIntegral_le_integral (s := unitBall d) h2_all (Eventually.of_forall fun _ =>
      sq_nonneg _)
    linarith
  have hD_err : (∫ x in unitBall d, (D 1 x - smoothDiv Φ x) ^ 2) ≤
      2 * (∫ x in unitBall d, (D 1 x - D r x) ^ 2) +
        2 * (∫ x, (mollify η hη (D r) x - D r x) ^ 2) := by
    have h1 : IntegrableOn (fun x => (D 1 x - D r x) ^ 2) (unitBall d) volume :=
      (integrableOn_const (C := (2 * (Bh + (σ + 1) * Bg)) ^ 2) measure_ball_lt_top.ne).mono'
        (((hD_meas (1 : ℝ)).sub (hD_meas r)).pow_const 2).aestronglyMeasurable.restrict
        ((ae_restrict_mem measurableSet_ball).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have ha := hD_bound 1 zero_lt_one le_rfl x hx
          have hb := hD_bound r hr_pos hr_lt1.le x hx
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
    have h2_all : Integrable (fun x => (mollify η hη (D r) x - D r x) ^ 2) volume := by
      refine (((integral_sq_mollify_le hη hDr_int.1 hDr_int.2).1.add hDr_int.2).const_mul 2).mono'
        (((Measurable.sub (contDiff_mollify hη hDr_int.1.locallyIntegrable).continuous.measurable
          (hD_meas r)).pow_const 2).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply, Pi.sub_apply]
      nlinarith [sq_nonneg (mollify η hη (D r) x + D r x)]
    have hlhs : IntegrableOn (fun x => (D 1 x - mollify η hη (D r) x) ^ 2) (unitBall d) volume := by
      refine ((h1.add h2_all.integrableOn).const_mul 2).mono'
        (((Measurable.sub (hD_meas 1)
          (contDiff_mollify hη hDr_int.1.locallyIntegrable).continuous.measurable).pow_const
          2).aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x => ?_)
      dsimp only [Pi.add_apply, Pi.sub_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ((D 1 x - D r x) + (mollify η hη (D r) x - D r x))]
    simp_rw [hΦ_div]
    have hm1 := setIntegral_mono_on hlhs ((h1.const_mul 2).add (h2_all.integrableOn.const_mul 2))
      measurableSet_ball fun x _ => by
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg ((D 1 x - D r x) + (mollify η hη (D r) x - D r x))]
    dsimp only [Pi.add_apply] at hm1
    rw [integral_add (h1.const_mul 2) (h2_all.integrableOn.const_mul 2),
      integral_const_mul, integral_const_mul] at hm1
    have hle_all := setIntegral_le_integral (s := unitBall d) h2_all (Eventually.of_forall fun _ =>
      sq_nonneg _)
    linarith
  have hsum_F := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun i _ => hF_err i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_F
  have hmolF : (∑ i : Fin d, ∫ x, (Φ i x - F r i x) ^ 2) < ε / 8 := by
    have hlt : ∀ i : Fin d, (∫ x, (Φ i x - F r i x) ^ 2) < ε / (8 * (d : ℝ)) := fun i =>
      hcloseF i η hη (hη_lt.trans_le
        ((min_le_right _ _).trans (Finset.inf'_le δF (Finset.mem_univ i))))
    refine (Finset.sum_lt_sum_of_nonempty hne fun i _ => hlt i).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp
  have hmolD : (∫ x, (mollify η hη (D r) x - D r x) ^ 2) < ε / 8 :=
    hcloseD η hη (hη_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  dsimp [D] at hD_err hm
  linarith

/-- Full proof of the weighted Green's formula and vanishing normal trace for all `d ≥ 1`, `σ > 0`,
`u ∈ H²`, and `v ∈ H¹`. -/
private theorem main_proof : type_of% @OMA.S_mo_324403.main := by
  intro d hd σ hσ u du d2u hu
  have hσ1_pos : 0 < σ + 1 := by linarith
  -- Choose a smooth approximating sequence `w_n ∈ C^∞(ℝ^d)` for `(u, du, d2u)` in `H²`.
  choose w hw_smooth hw_u hw_du hw_d2u using fun n : ℕ =>
    exists_smooth_approx_H2 hd hσ hu (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have h1n_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_du : ∀ i : Fin d, Tendsto
      (fun n => ∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (w n) i x - du i x) ^ 2)
      atTop (nhds 0) := fun i =>
    squeeze_zero (fun _ => setIntegral_nonneg measurableSet_ball fun x hx =>
      mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
      (fun n => (hw_du n i).le) h1n_lim
  have htend_d2u : ∀ i j : Fin d, Tendsto
      (fun n => ∫ x in unitBall d, rho x ^ (σ + 2) * (smoothHess (w n) i j x - d2u i j x) ^ 2)
      atTop (nhds 0) := fun i j =>
    squeeze_zero (fun _ => setIntegral_nonneg measurableSet_ball fun x hx =>
      mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
      (fun n => (hw_d2u n i j).le) h1n_lim
  -- Apply the extended weighted Hardy inequality to obtain `du i ∈ L²_σ` and `∇w_n → du` in `L²_σ`.
  have hhardy := inWeightedL2_grad_of_H2 hd hσ hu w hw_smooth htend_du htend_d2u
  have hdu_σ : ∀ i : Fin d, InWeightedL2 σ (du i) := fun i => (hhardy i).1
  have htend_du_σ : ∀ i : Fin d, Tendsto
      (fun n => ∫ x in unitBall d, rho x ^ σ * (smoothGrad (w n) i x - du i x) ^ 2)
      atTop (nhds 0) := fun i => (hhardy i).2
  -- Define the explicit weak divergence `divF ∈ L²_{-σ}`.
  let divF : Eucl d → ℝ := explicitDiv 1 σ du d2u
  let divFn : ℕ → Eucl d → ℝ := fun n => explicitDiv 1 σ (smoothGrad (w n)) (smoothHess (w n))
  have hdivF_w : InWeightedL2 (-σ) divF :=
    (inWeightedL2_explicitDiv hσ hdu_σ fun i => hu.2.2.2 i i).1
  have hdiff_du_w : ∀ n i, InWeightedL2 σ (fun x => smoothGrad (w n) i x - du i x) := by
    intro n i
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (smoothGrad (w n) i) :=
      ((hw_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
        1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
    have h1 : IntegrableOn (fun x => rho x ^ σ * (smoothGrad (w n) i x) ^ 2) (unitBall d) volume :=
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hσ.le).mul (hcd.continuous.pow 2).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    refine ⟨hcd.continuous.aestronglyMeasurable.restrict.sub (hdu_σ i).1, ?_⟩
    refine (((h1.add (hdu_σ i).2).const_mul 2).mono'
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hσ.le).aestronglyMeasurable measurableSet_ball).mul
        ((hcd.continuous.aestronglyMeasurable.restrict.sub (hdu_σ i).1).pow 2)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hrnn := Real.rpow_nonneg (rho_pos hx).le σ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (smoothGrad (w n) i x + du i x)]
  have hdiff_d2u_w : ∀ n i, InWeightedL2 (σ + 2) (fun x => smoothHess (w n) i i x - d2u i i x) := by
    intro n i
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (smoothHess (w n) i i) :=
      ((((hw_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
        1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const).fderiv_right
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
    have h1 : IntegrableOn (fun x => rho x ^ (σ + 2) * (smoothHess (w n) i i x) ^ 2)
        (unitBall d) volume :=
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr (by linarith)).mul (hcd.continuous.pow 2).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    refine ⟨hcd.continuous.aestronglyMeasurable.restrict.sub (hu.2.2.2 i i).1, ?_⟩
    refine (((h1.add (hu.2.2.2 i i).2).const_mul 2).mono'
      ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr (by linarith)).aestronglyMeasurable measurableSet_ball).mul
        ((hcd.continuous.aestronglyMeasurable.restrict.sub (hu.2.2.2 i i).1).pow 2)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hrnn := Real.rpow_nonneg (rho_pos hx).le (σ + 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (smoothHess (w n) i i x + d2u i i x)]
  have hdiv_sub_eq : ∀ n x, divFn n x - divF x =
      explicitDiv 1 σ (fun i y => smoothGrad (w n) i y - du i y)
        (fun i j y => smoothHess (w n) i j y - d2u i j y) x := by
    intro n x
    simp only [divFn, divF, explicitDiv]
    split_ifs with hx0
    · ring
    · simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have hdiv_diff_w : ∀ n, InWeightedL2 (-σ) (fun x => divFn n x - divF x) := fun n => by
    have := (inWeightedL2_explicitDiv (d2u := fun i j y => smoothHess (w n) i j y - d2u i j y)
      hσ (hdiff_du_w n) (hdiff_d2u_w n)).1
    exact ⟨this.1.congr (Eventually.of_forall fun x => (hdiv_sub_eq n x).symm),
      this.2.congr_fun (fun x _ => by dsimp only; rw [hdiv_sub_eq n x]) measurableSet_ball⟩
  have htend_div : Tendsto
      (fun n => ∫ x in unitBall d, rho x ^ (-σ) * (divFn n x - divF x) ^ 2) atTop (nhds 0) := by
    refine squeeze_zero
      (fun _ => setIntegral_nonneg measurableSet_ball fun x hx =>
        mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
      (fun n => by
        simpa only [← hdiv_sub_eq n] using
          (inWeightedL2_explicitDiv (d2u := fun i j y => smoothHess (w n) i j y - d2u i j y)
          hσ (hdiff_du_w n) (hdiff_d2u_w n)).2) ?_
    have hs1 : Tendsto (fun n => ∑ i : Fin d, ∫ x in unitBall d,
        rho x ^ (σ + 2) * (smoothHess (w n) i i x - d2u i i x) ^ 2) atTop (nhds 0) := by
      simpa using tendsto_finsetSum (s := (Finset.univ : Finset (Fin d)))
        fun i _ => htend_d2u i i
    have hs2 : Tendsto (fun n => ∑ i : Fin d, ∫ x in unitBall d,
        rho x ^ σ * (smoothGrad (w n) i x - du i x) ^ 2) atTop (nhds 0) := by
      simpa using tendsto_finsetSum (s := (Finset.univ : Finset (Fin d)))
        fun i _ => htend_du_σ i
    simpa using (hs1.const_mul (2 * (d : ℝ))).add (hs2.const_mul (2 * (σ + 1) ^ 2 * (d : ℝ)))
  -- Core Green's formula for all `(v, dv)` with `InWeightedH1 σ v dv`!
  have hgreen_all : ∀ (v : Eucl d → ℝ) (dv : Fin d → Eucl d → ℝ),
      InWeightedH1 σ v dv →
      IntegrableOn (fun x => (∑ i : Fin d, du i x * dv i x) * rho x ^ (σ + 1))
        (unitBall d) volume ∧
      IntegrableOn (fun x => divF x * v x) (unitBall d) volume ∧
      (∫ x in unitBall d, (∑ i : Fin d, du i x * dv i x) * rho x ^ (σ + 1)) =
        -∫ x in unitBall d, divF x * v x := by
    intro v dv hv
    have hint_lhs_i : ∀ i : Fin d,
        IntegrableOn (fun x => rho x ^ (σ + 1) * (du i x * dv i x)) (unitBall d) volume := by
      intro i
      refine (((hu.2.2.1 i).2.add (hv.2.2 i).2).mono'
        ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
          Or.inr hσ1_pos.le).aestronglyMeasurable measurableSet_ball).mul
          ((hu.2.2.1 i).1.mul (hv.2.2 i).1)) ?_)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hrnn := Real.rpow_nonneg (rho_pos hx).le (σ + 1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrnn]
      have : |du i x * dv i x| ≤ (du i x) ^ 2 + (dv i x) ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|du i x| - |dv i x|), sq_abs (du i x), sq_abs (dv i x),
          abs_nonneg (du i x), abs_nonneg (dv i x)]
      dsimp only [Pi.add_apply]; nlinarith
    have hint_lhs : IntegrableOn
        (fun x => (∑ i : Fin d, du i x * dv i x) * rho x ^ (σ + 1)) (unitBall d) volume := by
      have hsum_i : IntegrableOn (fun x => ∑ i : Fin d, rho x ^ (σ + 1) * (du i x * dv i x))
          (unitBall d) volume :=
        integrable_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hint_lhs_i i
      refine hsum_i.congr_fun (fun x _ => ?_) measurableSet_ball
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    have hv_neg : InWeightedL2 (-(-σ)) v := by simpa using hv.2.1
    have hint_rhs : IntegrableOn (fun x => divF x * v x) (unitBall d) volume :=
      (weighted_cauchy_schwarz (-σ) hdivF_w hv_neg).1
    refine ⟨hint_lhs, hint_rhs, ?_⟩
    -- Approximate `(v, dv)` by smooth `z_n ∈ C^∞(ℝ^d)` in `H¹` and pass smooth Green's to limit.
    choose z hz_smooth hz_v hz_dv using fun n : ℕ =>
      exists_smooth_approx_H1 hd hσ hv (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    have htend_v : Tendsto (fun n => ∫ x in unitBall d, rho x ^ σ * (z n x - v x) ^ 2)
        atTop (nhds 0) :=
      squeeze_zero (fun _ => setIntegral_nonneg measurableSet_ball fun x hx =>
        mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
        (fun n => (hz_v n).le) h1n_lim
    have htend_dv : ∀ i : Fin d, Tendsto
        (fun n => ∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (z n) i x - dv i x) ^ 2)
        atTop (nhds 0) := fun i =>
      squeeze_zero (fun _ => setIntegral_nonneg measurableSet_ball fun x hx =>
        mul_nonneg (Real.rpow_nonneg (rho_pos hx).le _) (sq_nonneg _))
        (fun n => (hz_dv n i).le) h1n_lim
    have hzn_green : ∀ n : ℕ,
        (∫ x in unitBall d, (∑ i : Fin d, smoothGrad (w n) i x * smoothGrad (z n) i x) *
          rho x ^ (σ + 1)) = -∫ x in unitBall d, divFn n x * z n x := fun n => by
      have h := smooth_weighted_green hd zero_lt_one (by norm_num) hσ (w n) (z n)
        (hw_smooth n) (hz_smooth n)
      have hcongr : (∫ x in unitBall d,
          (∑ i : Fin d, smoothGrad (w n) i x * smoothGrad (z n) i x) * rho x ^ (σ + 1)) =
          ∫ x in ball 0 1,
            (∑ i : Fin d, smoothGrad (w n) i x * smoothGrad (z n) i x) * rhoPos 1 x ^ (σ + 1) :=
        setIntegral_congr_fun measurableSet_ball fun x hx => by rw [rhoPos_one_eq_rho hx]
      exact hcongr.trans h
    have hlhs_lim : Tendsto (fun n => ∫ x in unitBall d,
        (∑ i : Fin d, smoothGrad (w n) i x * smoothGrad (z n) i x) * rho x ^ (σ + 1))
        atTop (nhds (∫ x in unitBall d, (∑ i : Fin d, du i x * dv i x) * rho x ^ (σ + 1))) := by
      have hterm_lim : ∀ i : Fin d, Tendsto (fun n =>
          (∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (w n) i x * smoothGrad (z n) i x)) -
            ∫ x in unitBall d, rho x ^ (σ + 1) * (du i x * dv i x)) atTop (nhds 0) := by
        intro i
        have hhalf : ∀ (f : Eucl d → ℝ), InWeightedL2 (σ + 1) f →
            InWeightedL2 0 (fun x => rho x ^ ((σ + 1) / 2) * f x) ∧
              (∫ x in unitBall d, rho x ^ (0 : ℝ) * (rho x ^ ((σ + 1) / 2) * f x) ^ 2) =
                ∫ x in unitBall d, rho x ^ (σ + 1) * (f x) ^ 2 := by
          intro f hf
          have heq : Set.EqOn (fun x => rho x ^ (0 : ℝ) * (rho x ^ ((σ + 1) / 2) * f x) ^ 2)
              (fun x => rho x ^ (σ + 1) * (f x) ^ 2) (unitBall d) := fun x hx => by
            dsimp only; rw [Real.rpow_zero, one_mul, mul_pow, ← Real.rpow_natCast,
              ← Real.rpow_mul (rho_pos hx).le]
            congr 1; push_cast; ring
          exact ⟨⟨(((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr (by positivity)).aestronglyMeasurable measurableSet_ball).mul hf.1,
            hf.2.congr_fun heq.symm measurableSet_ball⟩,
            setIntegral_congr_fun measurableSet_ball heq⟩
        have hsw_diff : ∀ n, InWeightedL2 (σ + 1) (fun x => smoothGrad (w n) i x - du i x) := by
          intro n
          have hcd : ContDiff ℝ (⊤ : ℕ∞) (smoothGrad (w n) i) :=
            ((hw_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
              1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
          have h1 : IntegrableOn (fun x => rho x ^ (σ + 1) * (smoothGrad (w n) i x) ^ 2)
              (unitBall d) volume :=
            ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
              Or.inr hσ1_pos.le).mul (hcd.continuous.pow 2).continuousOn).integrableOn_compact
              (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
          refine ⟨hcd.continuous.aestronglyMeasurable.restrict.sub (hu.2.2.1 i).1,
            ((h1.add (hu.2.2.1 i).2).const_mul 2).mono'
              ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
                Or.inr hσ1_pos.le).aestronglyMeasurable measurableSet_ball).mul
                ((hcd.continuous.aestronglyMeasurable.restrict.sub (hu.2.2.1 i).1).pow 2)) ?_⟩
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          have hrnn := Real.rpow_nonneg (rho_pos hx).le (σ + 1)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
          dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (smoothGrad (w n) i x + du i x)]
        have hsz_diff : ∀ n, InWeightedL2 (σ + 1) (fun x => smoothGrad (z n) i x - dv i x) := by
          intro n
          have hcd : ContDiff ℝ (⊤ : ℕ∞) (smoothGrad (z n) i) :=
            ((hz_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
              1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
          have h1 : IntegrableOn (fun x => rho x ^ (σ + 1) * (smoothGrad (z n) i x) ^ 2)
              (unitBall d) volume :=
            ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
              Or.inr hσ1_pos.le).mul (hcd.continuous.pow 2).continuousOn).integrableOn_compact
              (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
          refine ⟨hcd.continuous.aestronglyMeasurable.restrict.sub (hv.2.2 i).1,
            ((h1.add (hv.2.2 i).2).const_mul 2).mono'
              ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
                Or.inr hσ1_pos.le).aestronglyMeasurable measurableSet_ball).mul
                ((hcd.continuous.aestronglyMeasurable.restrict.sub (hv.2.2 i).1).pow 2)) ?_⟩
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          have hrnn := Real.rpow_nonneg (rho_pos hx).le (σ + 1)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
          dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (smoothGrad (z n) i x + dv i x)]
        refine squeeze_zero_norm (fun n => ?_) (a := fun n =>
          Real.sqrt (∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (w n) i x - du i x) ^ 2) *
            Real.sqrt (∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (z n) i x - dv i x) ^ 2) +
          Real.sqrt (∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (w n) i x - du i x) ^ 2) *
            Real.sqrt (∫ x in unitBall d, rho x ^ (σ + 1) * (dv i x) ^ 2) +
          Real.sqrt (∫ x in unitBall d, rho x ^ (σ + 1) * (du i x) ^ 2) *
            Real.sqrt (∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (z n) i x - dv i x) ^ 2))
          ?_
        · have hint_n : IntegrableOn
              (fun x => rho x ^ (σ + 1) * (smoothGrad (w n) i x * smoothGrad (z n) i x))
              (unitBall d) volume :=
            ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
              Or.inr hσ1_pos.le).mul
              ((((hw_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
                1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const).continuous.mul
                (((hz_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
                  1 ≤ (⊤ : ℕ∞))).clm_apply
                  contDiff_const).continuous).continuousOn).integrableOn_compact
              (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
          rw [← integral_sub hint_n (hint_lhs_i i), Real.norm_eq_abs]
          refine abs_integral_le_integral_abs.trans ?_
          have hcs1 := weighted_cauchy_schwarz 0 (hhalf _ (hsw_diff n)).1
            (by simpa only [neg_zero] using (hhalf _ (hsz_diff n)).1)
          have hcs2 := weighted_cauchy_schwarz 0 (hhalf _ (hsw_diff n)).1
            (by simpa only [neg_zero] using (hhalf _ (hv.2.2 i)).1)
          have hcs3 := weighted_cauchy_schwarz 0 (hhalf _ (hu.2.2.1 i)).1
            (by simpa only [neg_zero] using (hhalf _ (hsz_diff n)).1)
          have hpt : ∀ x ∈ unitBall d,
              |rho x ^ (σ + 1) * (smoothGrad (w n) i x * smoothGrad (z n) i x) -
                rho x ^ (σ + 1) * (du i x * dv i x)| ≤
              |(rho x ^ ((σ + 1) / 2) * (smoothGrad (w n) i x - du i x)) *
                (rho x ^ ((σ + 1) / 2) * (smoothGrad (z n) i x - dv i x))| +
              |(rho x ^ ((σ + 1) / 2) * (smoothGrad (w n) i x - du i x)) *
                (rho x ^ ((σ + 1) / 2) * dv i x)| +
              |(rho x ^ ((σ + 1) / 2) * du i x) *
                (rho x ^ ((σ + 1) / 2) * (smoothGrad (z n) i x - dv i x))| := by
            intro x hx
            have hr : rho x ^ ((σ + 1) / 2) * rho x ^ ((σ + 1) / 2) = rho x ^ (σ + 1) := by
              rw [← Real.rpow_add (rho_pos hx)]; congr 1; ring
            have hid : rho x ^ (σ + 1) * (smoothGrad (w n) i x * smoothGrad (z n) i x) -
                rho x ^ (σ + 1) * (du i x * dv i x) =
                (rho x ^ ((σ + 1) / 2) * (smoothGrad (w n) i x - du i x)) *
                  (rho x ^ ((σ + 1) / 2) * (smoothGrad (z n) i x - dv i x)) +
                (rho x ^ ((σ + 1) / 2) * (smoothGrad (w n) i x - du i x)) *
                  (rho x ^ ((σ + 1) / 2) * dv i x) +
                (rho x ^ ((σ + 1) / 2) * du i x) *
                  (rho x ^ ((σ + 1) / 2) * (smoothGrad (z n) i x - dv i x)) := by
              rw [← hr]; ring
            rw [hid]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          have hm1 := setIntegral_mono_on (hint_n.sub (hint_lhs_i i)).abs
            ((hcs1.1.abs.add hcs2.1.abs).add hcs3.1.abs) measurableSet_ball hpt
          dsimp only [Pi.sub_apply] at hm1
          rw [setIntegral_add3 hcs1.1.abs hcs2.1.abs hcs3.1.abs] at hm1
          have hb1 := hcs1.2; simp only [neg_zero] at hb1
          rw [(hhalf _ (hsw_diff n)).2, (hhalf _ (hsz_diff n)).2] at hb1
          have hb2 := hcs2.2; simp only [neg_zero] at hb2
          rw [(hhalf _ (hsw_diff n)).2, (hhalf _ (hv.2.2 i)).2] at hb2
          have hb3 := hcs3.2; simp only [neg_zero] at hb3
          rw [(hhalf _ (hu.2.2.1 i)).2, (hhalf _ (hsz_diff n)).2] at hb3
          linarith
        · have hs_w : Tendsto (fun n => Real.sqrt
              (∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (w n) i x - du i x) ^ 2))
              atTop (nhds 0) := by
            simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp (htend_du i)
          have hs_z : Tendsto (fun n => Real.sqrt
              (∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (z n) i x - dv i x) ^ 2))
              atTop (nhds 0) := by
            simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp (htend_dv i)
          simpa using ((hs_w.mul hs_z).add (hs_w.mul_const _)).add (hs_z.const_mul _)
      have hsum_lim : Tendsto (fun n => ∑ i : Fin d,
          ∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (w n) i x * smoothGrad (z n) i x))
          atTop (nhds (∑ i : Fin d, ∫ x in unitBall d, rho x ^ (σ + 1) * (du i x * dv i x))) :=
        tendsto_finsetSum _ fun i _ => by
          simpa using (hterm_lim i).add_const
            (∫ x in unitBall d, rho x ^ (σ + 1) * (du i x * dv i x))
      have heq_n : ∀ n, (∑ i : Fin d, ∫ x in unitBall d,
          rho x ^ (σ + 1) * (smoothGrad (w n) i x * smoothGrad (z n) i x)) =
          ∫ x in unitBall d,
            (∑ i : Fin d, smoothGrad (w n) i x * smoothGrad (z n) i x) * rho x ^ (σ + 1) := by
        intro n
        have hint_wn : ∀ i : Fin d, IntegrableOn
            (fun x : Eucl d => rho x ^ (σ + 1) * (smoothGrad (w n) i x * smoothGrad (z n) i x))
            (unitBall d) volume := fun i =>
          ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr hσ1_pos.le).mul
            ((((hw_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
              1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const).continuous.mul
              (((hz_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
                1 ≤ (⊤ : ℕ∞))).clm_apply
                contDiff_const).continuous).continuousOn).integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
        rw [← integral_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hint_wn i]
        refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      have heq_lim : (∑ i : Fin d, ∫ x in unitBall d, rho x ^ (σ + 1) * (du i x * dv i x)) =
          ∫ x in unitBall d, (∑ i : Fin d, du i x * dv i x) * rho x ^ (σ + 1) := by
        rw [← integral_finsetSum _ fun i _ => hint_lhs_i i]
        refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      simpa only [heq_n, heq_lim] using hsum_lim
    have hrhs_lim : Tendsto (fun n => ∫ x in unitBall d, divFn n x * z n x)
        atTop (nhds (∫ x in unitBall d, divF x * v x)) := by
      have hz_diff_w : ∀ n, InWeightedL2 (-(-σ)) (fun x => z n x - v x) := by
        intro n; simp only [neg_neg]
        have h1 : IntegrableOn (fun x => rho x ^ σ * (z n x) ^ 2) (unitBall d) volume :=
          ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr hσ.le).mul (((hz_smooth n).continuous.pow 2).continuousOn)).integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
        refine ⟨(hz_smooth n).continuous.aestronglyMeasurable.restrict.sub hv.2.1.1,
          ((h1.add hv.2.1.2).const_mul 2).mono'
            ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
              Or.inr hσ.le).aestronglyMeasurable measurableSet_ball).mul
              (((hz_smooth n).continuous.aestronglyMeasurable.restrict.sub hv.2.1.1).pow 2)) ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hrnn := Real.rpow_nonneg (rho_pos hx).le σ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (z n x + v x)]
      have hsub_lim : Tendsto (fun n =>
          (∫ x in unitBall d, divFn n x * z n x) - ∫ x in unitBall d, divF x * v x)
          atTop (nhds 0) := by
        refine squeeze_zero_norm (fun n => ?_) (a := fun n =>
          Real.sqrt (∫ x in unitBall d, rho x ^ (-σ) * (divFn n x - divF x) ^ 2) *
            Real.sqrt (∫ x in unitBall d, rho x ^ σ * (z n x - v x) ^ 2) +
          Real.sqrt (∫ x in unitBall d, rho x ^ (-σ) * (divFn n x - divF x) ^ 2) *
            Real.sqrt (∫ x in unitBall d, rho x ^ σ * (v x) ^ 2) +
          Real.sqrt (∫ x in unitBall d, rho x ^ (-σ) * (divF x) ^ 2) *
            Real.sqrt (∫ x in unitBall d, rho x ^ σ * (z n x - v x) ^ 2)) ?_
        · have hcs1 := weighted_cauchy_schwarz (-σ) (hdiv_diff_w n) (hz_diff_w n)
          have hcs2 := weighted_cauchy_schwarz (-σ) (hdiv_diff_w n) hv_neg
          have hcs3 := weighted_cauchy_schwarz (-σ) hdivF_w (hz_diff_w n)
          have hint_n : IntegrableOn (fun x => divFn n x * z n x) (unitBall d) volume := by
            have h4 := ((hcs1.1.add hcs2.1).add hcs3.1).add hint_rhs
            refine h4.congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_ball
          rw [← integral_sub hint_n hint_rhs, Real.norm_eq_abs]
          refine abs_integral_le_integral_abs.trans ?_
          have hm1 := setIntegral_mono_on (hint_n.sub hint_rhs).abs
            ((hcs1.1.abs.add hcs2.1.abs).add hcs3.1.abs) measurableSet_ball fun x _ => by
              have hid : divFn n x * z n x - divF x * v x =
                  (divFn n x - divF x) * (z n x - v x) + (divFn n x - divF x) * v x +
                    divF x * (z n x - v x) := by ring
              dsimp only [Pi.sub_apply, Pi.add_apply]
              rw [hid]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          dsimp only [Pi.sub_apply] at hm1
          rw [setIntegral_add3 hcs1.1.abs hcs2.1.abs hcs3.1.abs] at hm1
          have hb1 := hcs1.2; have hb2 := hcs2.2; have hb3 := hcs3.2
          simp only [neg_neg] at hb1 hb2 hb3
          linarith
        · have hs_d : Tendsto (fun n => Real.sqrt
              (∫ x in unitBall d, rho x ^ (-σ) * (divFn n x - divF x) ^ 2)) atTop (nhds 0) := by
            simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htend_div
          have hs_v : Tendsto (fun n => Real.sqrt
              (∫ x in unitBall d, rho x ^ σ * (z n x - v x) ^ 2)) atTop (nhds 0) := by
            simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htend_v
          simpa using ((hs_d.mul hs_v).add (hs_d.mul_const _)).add (hs_v.const_mul _)
      simpa using hsub_lim.add_const (∫ x in unitBall d, divF x * v x)
    exact tendsto_nhds_unique hlhs_lim (by simpa only [hzn_green] using hrhs_lim.neg)
  -- `weightedGrad σ du` and `divF` both lie in unweighted `L²(unitBall d)` (hence `L¹_loc(B_1)`).
  have hF_l2 : ∀ i : Fin d,
      AEStronglyMeasurable (weightedGrad σ du i) (volume.restrict (unitBall d)) ∧
        IntegrableOn (fun x => (weightedGrad σ du i x) ^ 2) (unitBall d) volume := by
    intro i
    have hm : AEStronglyMeasurable (weightedGrad σ du i) (volume.restrict (unitBall d)) :=
      (((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
        Or.inr hσ1_pos.le).aestronglyMeasurable measurableSet_ball).mul (hu.2.2.1 i).1
    refine ⟨hm, (hu.2.2.1 i).2.mono' (hm.pow 2) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp [weightedGrad]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (rho_pos hx).le]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_ge_ball hx (by push_cast; linarith)) (sq_nonneg _)
  have hdivF_l2 : AEStronglyMeasurable divF (volume.restrict (unitBall d)) ∧
      IntegrableOn (fun x => (divF x) ^ 2) (unitBall d) volume := by
    refine ⟨hdivF_w.1, hdivF_w.2.mono' (hdivF_w.1.pow 2) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : (1 : ℝ) ≤ rho x ^ (-σ) := by
      simpa using rpow_le_rpow_of_exponent_ge_ball hx (by linarith : -σ ≤ 0)
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  have hloc_of_l2 : ∀ g : Eucl d → ℝ,
      AEStronglyMeasurable g (volume.restrict (unitBall d)) →
      IntegrableOn (fun x => (g x) ^ 2) (unitBall d) volume →
      LocallyIntegrableOn g (unitBall d) volume := by
    intro g hgm hg2
    have hg1 : IntegrableOn g (unitBall d) volume := by
      refine (hg2.add (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne)).mono' hgm ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      rw [Real.norm_eq_abs]
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|g x| - 1), sq_abs (g x), abs_nonneg (g x)]
    exact hg1.locallyIntegrableOn
  -- Deduce `HasWeakDiv (weightedGrad σ du) divF` immediately since every `φ ∈ C^∞_c(B_1)` is in
  -- `H¹`!
  have hweak_div : HasWeakDiv (weightedGrad σ du) divF := by
    refine ⟨fun i => hloc_of_l2 _ (hF_l2 i).1 (hF_l2 i).2,
      hloc_of_l2 _ hdivF_l2.1 hdivF_l2.2, fun φ hφ => ?_⟩
    have hφ_H1 : InWeightedH1 σ φ (smoothGrad φ) := by
      have hdφ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (smoothGrad φ i) := fun i =>
        (hφ.1.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
          1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
      refine ⟨fun i => ?_, ?_, fun i => ?_⟩
      · refine ⟨hφ.1.continuous.continuousOn.locallyIntegrableOn measurableSet_ball,
          (hdφ i).continuous.continuousOn.locallyIntegrableOn measurableSet_ball, fun ψ hψ => ?_⟩
        -- Apply 1-coordinate divergence theorem on `ball 0 1` to `F_j = δ_{ij} φ ψ`.
        let G : Fin d → Eucl d → ℝ := fun j x => if j = i then φ x * ψ x else 0
        let G' : Fin d → Eucl d → Eucl d →L[ℝ] ℝ := fun j x =>
          if 1 ≤ ‖x‖ then 0
          else if j = i then ψ x • fderiv ℝ φ x + φ x • fderiv ℝ ψ x else 0
        have hsupp_ψ : ∀ x : Eucl d, 1 ≤ ‖x‖ → ψ x = 0 ∧ fderiv ℝ ψ x = 0 := by
          intro x hx
          have hnot : x ∉ tsupport ψ := fun h =>
            (not_lt.mpr hx) (by simpa [unitBall] using hψ.2.2 h)
          have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
          have heq : ψ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact ⟨h0, ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq heq).fderiv⟩
        have hG_d : ∀ x : Eucl d, x ≠ 0 → ∀ j : Fin d, HasFDerivAt (G j) (G' j x) x := by
          intro x _ j
          by_cases hji : j = i
          · have h1 := (hφ.1.differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt
            have h2 := (hψ.1.differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt
            have hm := h1.mul h2
            have hlin : G' j x = ψ x • fderiv ℝ φ x + φ x • fderiv ℝ ψ x := by
              by_cases hx1 : 1 ≤ ‖x‖
              · simp [G', hji, hx1, (hsupp_ψ x hx1).1, (hsupp_ψ x hx1).2]
              · simp [G', hji, hx1]
            simp only [G, if_pos hji]; rw [hlin]
            refine hm.congr_fderiv ?_; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
          · have hlin : G' j x = 0 := by by_cases hx1 : 1 ≤ ‖x‖ <;> simp [G', hji, hx1]
            simp only [G, if_neg hji, hlin]; exact hasFDerivAt_const (0 : ℝ) x
        have hint_a : IntegrableOn (fun x => smoothGrad φ i x * ψ x) (unitBall d) volume :=
          (((hdφ i).continuous.mul hψ.1.continuous).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
        have hint_b : IntegrableOn (fun x => φ x * fderiv ℝ ψ x (eBasis i)) (unitBall d) volume :=
          ((hφ.1.continuous.mul
            (((hψ.1.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply
              contDiff_const).continuous)).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
        have hsum_G : Set.EqOn (fun x => ∑ j : Fin d, G' j x (eBasis j))
            (fun x => smoothGrad φ i x * ψ x + φ x * fderiv ℝ ψ x (eBasis i)) (unitBall d) := by
          intro x hx
          have hnx : ¬(1 ≤ ‖x‖) := not_le.mpr (by simpa [unitBall] using hx)
          dsimp only
          rw [Finset.sum_eq_single i]
          · simp only [G', if_neg hnx, if_true, add_apply, smul_apply, smul_eq_mul, smoothGrad]
            ring
          · intro j _ hji; simp [G', hnx, hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hz := integral_ball_div_eq_zero hd zero_lt_one (by norm_num) G G'
          (fun j => by
            by_cases hji : j = i
            · simp only [G, if_pos hji]; exact hφ.1.continuous.mul hψ.1.continuous
            · simp only [G, if_neg hji]; exact continuous_const)
          (fun j x hx => by simp [G, (hsupp_ψ x hx).1])
          (fun j x hx => by simp [G', hx])
          hG_d ((hint_a.add hint_b).congr_fun hsum_G.symm measurableSet_ball)
        have hcongr_G : (∫ x in unitBall d, ∑ j : Fin d, G' j x (eBasis j)) =
            ∫ x in unitBall d, (smoothGrad φ i x * ψ x + φ x * fderiv ℝ ψ x (eBasis i)) :=
          setIntegral_congr_fun measurableSet_ball hsum_G
        change (∫ x in unitBall d, ∑ j : Fin d, G' j x (eBasis j)) = 0 at hz
        rw [hcongr_G, integral_add hint_a hint_b] at hz
        linarith
      · exact ⟨hφ.1.continuous.aestronglyMeasurable.restrict,
          ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr hσ.le).mul (hφ.1.continuous.pow 2).continuousOn).integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall⟩
      · exact ⟨(hdφ i).continuous.aestronglyMeasurable.restrict,
          ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr hσ1_pos.le).mul ((hdφ i).continuous.pow 2).continuousOn).integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall⟩
    have hg := (hgreen_all φ (smoothGrad φ) hφ_H1).2.2
    refine (setIntegral_congr_fun measurableSet_ball fun x _ => ?_).trans hg
    simp only [weightedGrad, smoothGrad, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Finally, establish `HasZeroNormalTrace (weightedGrad σ du) divF` (`ρ^{σ+1} ∇u ∈ H_0(div;
  -- B_1)`).
  have htrace : HasZeroNormalTrace (weightedGrad σ du) divF := by
    refine ⟨hweak_div, hF_l2, hdivF_l2.1, hdivF_l2.2, ?_⟩
    have hex : ∀ m : ℕ, ∃ Φ : Fin d → Eucl d → ℝ,
        (∀ i : Fin d, IsTestFunction (Φ i)) ∧
        (∑ i : Fin d, ∫ x in unitBall d, (weightedGrad σ du i x - Φ i x) ^ 2) +
          (∫ x in unitBall d, (divF x - smoothDiv Φ x) ^ 2) < 1 / ((m : ℝ) + 1) := by
      intro m
      set ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hev1 : ∀ᶠ n in atTop, ∀ i : Fin d,
          (∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (w n) i x - du i x) ^ 2) <
            ε / (8 * (d : ℝ)) :=
        eventually_all.mpr fun i =>
          (tendsto_order.mp (htend_du i)).2 (ε / (8 * (d : ℝ))) (by positivity)
      have hev2 : ∀ᶠ n in atTop,
          (∫ x in unitBall d, rho x ^ (-σ) * (divFn n x - divF x) ^ 2) < ε / 8 :=
        (tendsto_order.mp htend_div).2 (ε / 8) (by positivity)
      obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
      rcases exists_test_approx_smooth_weightedGrad hd hσ (w n) (hw_smooth n)
        (show 0 < ε / 4 by positivity) with ⟨Φ, hΦ_test, hΦ_close⟩
      refine ⟨Φ, hΦ_test, ?_⟩
      have hF_i : ∀ i : Fin d,
          (∫ x in unitBall d, (weightedGrad σ du i x - Φ i x) ^ 2) ≤
            2 * (∫ x in unitBall d, rho x ^ (σ + 1) * (smoothGrad (w n) i x - du i x) ^ 2) +
              2 * (∫ x in unitBall d, (rho x ^ (σ + 1) * smoothGrad (w n) i x - Φ i x) ^ 2) := by
        intro i
        have hcd : ContDiff ℝ (⊤ : ℕ∞) (smoothGrad (w n) i) :=
          ((hw_smooth n).fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
            1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
        have hwn2 : IntegrableOn (fun x => rho x ^ (σ + 1) * (smoothGrad (w n) i x) ^ 2)
            (unitBall d) volume :=
          ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr hσ1_pos.le).mul (hcd.continuous.pow 2).continuousOn).integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
        have hi1 : IntegrableOn
            (fun x => rho x ^ (σ + 1) * (smoothGrad (w n) i x - du i x) ^ 2)
            (unitBall d) volume := by
          refine ((hwn2.add (hu.2.2.1 i).2).const_mul 2).mono'
            ((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
              Or.inr hσ1_pos.le).aestronglyMeasurable measurableSet_ball).mul
              ((hcd.continuous.aestronglyMeasurable.restrict.sub (hu.2.2.1 i).1).pow 2)) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          have hrnn := Real.rpow_nonneg (rho_pos hx).le (σ + 1)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn (sq_nonneg _))]
          dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (smoothGrad (w n) i x + du i x)]
        have hi2 : IntegrableOn
            (fun x => (rho x ^ (σ + 1) * smoothGrad (w n) i x - Φ i x) ^ 2)
            (unitBall d) volume :=
          ((((((continuous_const.sub continuous_norm).continuousOn.rpow_const fun _ _ =>
            Or.inr hσ1_pos.le).mul hcd.continuous.continuousOn).sub
            (hΦ_test i).1.continuous.continuousOn).pow 2).integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
        have hpt : ∀ x ∈ unitBall d,
            (weightedGrad σ du i x - Φ i x) ^ 2 ≤
              2 * (rho x ^ (σ + 1) * (smoothGrad (w n) i x - du i x) ^ 2) +
                2 * (rho x ^ (σ + 1) * smoothGrad (w n) i x - Φ i x) ^ 2 := by
          intro x hx
          dsimp [weightedGrad]
          have h2 : (rho x ^ (σ + 1) * du i x - Φ i x) ^ 2 ≤
              2 * (rho x ^ (σ + 1)) ^ 2 * (smoothGrad (w n) i x - du i x) ^ 2 +
                2 * (rho x ^ (σ + 1) * smoothGrad (w n) i x - Φ i x) ^ 2 := by
            set a := rho x ^ (σ + 1) * (du i x - smoothGrad (w n) i x)
            set b := rho x ^ (σ + 1) * smoothGrad (w n) i x - Φ i x
            have hid : rho x ^ (σ + 1) * du i x - Φ i x = a + b := by simp [a, b]; ring
            have ha : a ^ 2 = (rho x ^ (σ + 1)) ^ 2 * (smoothGrad (w n) i x - du i x) ^ 2 := by
              simp [a]; ring
            rw [hid]; nlinarith [sq_nonneg (a - b)]
          have hr : (rho x ^ (σ + 1)) ^ 2 ≤ rho x ^ (σ + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (rho_pos hx).le]
            exact rpow_le_rpow_of_exponent_ge_ball hx (by push_cast; linarith)
          nlinarith [sq_nonneg (smoothGrad (w n) i x - du i x)]
        have hlhs : IntegrableOn (fun x => (weightedGrad σ du i x - Φ i x) ^ 2)
            (unitBall d) volume :=
          (((hi1.const_mul 2).add (hi2.const_mul 2)).mono'
            (((hF_l2 i).1.sub (hΦ_test i).1.continuous.aestronglyMeasurable.restrict).pow 2)
            ((ae_restrict_mem measurableSet_ball).mono fun x hx => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact hpt x hx))
        have hm1 := setIntegral_mono_on hlhs ((hi1.const_mul 2).add (hi2.const_mul 2))
          measurableSet_ball hpt
        dsimp only [Pi.add_apply] at hm1
        rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2),
          integral_const_mul, integral_const_mul] at hm1
        exact hm1
      have hD : (∫ x in unitBall d, (divF x - smoothDiv Φ x) ^ 2) ≤
          2 * (∫ x in unitBall d, rho x ^ (-σ) * (divFn n x - divF x) ^ 2) +
            2 * (∫ x in unitBall d, (divFn n x - smoothDiv Φ x) ^ 2) := by
        have hi1 := (hdiv_diff_w n).2
        have hΦd_cont : Continuous (smoothDiv Φ) :=
          continuous_finsetSum _ fun i _ =>
            (((hΦ_test i).1.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) +
              1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const).continuous
        have hΦd2 : IntegrableOn (fun x => (smoothDiv Φ x) ^ 2) (unitBall d) volume :=
          ((hΦd_cont.pow 2).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
        have hlhs : IntegrableOn (fun x => (divF x - smoothDiv Φ x) ^ 2) (unitBall d) volume :=
          (((hdivF_l2.2.add hΦd2).const_mul 2).mono'
            ((hdivF_l2.1.sub hΦd_cont.aestronglyMeasurable.restrict).pow 2)
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (divF x + smoothDiv Φ x)]))
        have hi1_unw : IntegrableOn (fun x => (divFn n x - divF x) ^ 2) (unitBall d) volume :=
          hi1.mono' ((hdiv_diff_w n).1.pow 2)
            ((ae_restrict_mem measurableSet_ball).mono fun x hx => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 : (1 : ℝ) ≤ rho x ^ (-σ) := by
                simpa using rpow_le_rpow_of_exponent_ge_ball hx (by linarith : -σ ≤ 0)
              exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)))
        have hi2 : IntegrableOn (fun x => (divFn n x - smoothDiv Φ x) ^ 2) (unitBall d) volume :=
          (((hi1_unw.add hlhs).const_mul 2).mono'
            ((((hdiv_diff_w n).1.add hdivF_l2.1).sub
              hΦd_cont.aestronglyMeasurable.restrict).congr
              (Eventually.of_forall fun x => by simp) |>.pow 2)
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ((divFn n x - divF x) - (divF x -
                smoothDiv Φ x))]))
        have hpt : ∀ x ∈ unitBall d,
            (divF x - smoothDiv Φ x) ^ 2 ≤
              2 * (rho x ^ (-σ) * (divFn n x - divF x) ^ 2) +
                2 * (divFn n x - smoothDiv Φ x) ^ 2 := by
          intro x hx
          have h1 : (1 : ℝ) ≤ rho x ^ (-σ) := by
            simpa using rpow_le_rpow_of_exponent_ge_ball hx (by linarith : -σ ≤ 0)
          have h2 : (divF x - smoothDiv Φ x) ^ 2 ≤
              2 * (divFn n x - divF x) ^ 2 + 2 * (divFn n x - smoothDiv Φ x) ^ 2 := by
            nlinarith [sq_nonneg ((divFn n x - divF x) + (divFn n x - smoothDiv Φ x))]
          have h3 : (divFn n x - divF x) ^ 2 ≤ rho x ^ (-σ) * (divFn n x - divF x) ^ 2 :=
            (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
          linarith
        have hm1 := setIntegral_mono_on hlhs ((hi1.const_mul 2).add (hi2.const_mul 2))
          measurableSet_ball hpt
        dsimp only [Pi.add_apply] at hm1
        rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2),
          integral_const_mul, integral_const_mul] at hm1
        exact hm1
      have hsumF := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun i _ => hF_i i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsumF
      have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      have h1sum : (∑ i : Fin d, ∫ x in unitBall d,
          rho x ^ (σ + 1) * (smoothGrad (w n) i x - du i x) ^ 2) < ε / 8 := by
        refine (Finset.sum_lt_sum_of_nonempty hne fun i _ => hn1 i).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
        field_simp
      dsimp [divFn] at hD hn2
      linarith
    choose Φ hΦ_test hΦ_lt using hex
    refine ⟨Φ, hΦ_test, squeeze_zero (fun n => add_nonneg
      (Finset.sum_nonneg fun i _ => setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
      (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _))
      (fun n => (hΦ_lt n).le) h1n_lim⟩
  exact ⟨divF, hweak_div, htrace, hgreen_all⟩

end

end OMA.Mo324403Proof

/-- Solution to the weighted Sobolev Green's formula and boundary trace problem on `B_1 ⊂ ℝ^d`. -/
theorem OMA.solution : type_of% @OMA.S_mo_324403.main :=
  OMA.Mo324403Proof.main_proof
