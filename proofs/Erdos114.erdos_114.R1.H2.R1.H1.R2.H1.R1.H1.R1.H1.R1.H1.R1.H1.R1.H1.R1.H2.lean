import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 (the finite-radius mass balance).

This ports Zhang's Lean development `EHP` (arXiv:2611.12830, written for Lean 4.35.0) to Lean 4.33.1
and the pinned Mathlib. Only the declarations in the dependency closure of the cited theorems are
kept, in the import order of `EHP`, with comments removed. The cited theorems are
`mass_balance_before_boundary` (Parseval for the normalized Möbius lengths and the coefficient
energy split), `sourceCoefficientExcess_zero`, `sourceCoefficientExcess_one_eq`,
`length_lt_top` and `aemeasurable_normalizedLengthDeficit`. The coefficient mass is a sum of
nonnegative terms, so it is at least its terms of index 0 and 1; the term of index 0 is
length(F 0) - 2π. `hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le` (not in the pinned
Mathlib) is backported from Mathlib. The final theorem `OMA.solution` restates the result with
Mathlib notions only.
-/
noncomputable section

section CircleIntegralBackport
/- Backport of `hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le`
(Mathlib.Analysis.Calculus.ParametricCircleIntegral, J. Loreaux, 2026), absent from the pinned Mathlib. -/
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
  {c : ℂ} {R : ℝ} {bound : ℂ → ℝ}

private theorem aestronglyMeasurable_deriv_circleMap_smul {f : ℂ → E}
    (hf : AEStronglyMeasurable (f <| circleMap c R ·) (volume.restrict (Ι 0 (2 * π)))) :
    AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))) := by
  have : Continuous (deriv (circleMap c R) ·) := by simp only [deriv_circleMap]; fun_prop
  exact this.aestronglyMeasurable.smul hf

private theorem norm_deriv_circleMap_smul_le {v : E} {θ b : ℝ} (h : ‖v‖ ≤ b) :
    ‖deriv (circleMap c R) θ • v‖ ≤ |R| * b := by
  grw [norm_smul_le, h]; simp

theorem hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    {F : 𝕜 → ℂ → E} {F' : 𝕜 → ℂ → E} {x₀ : 𝕜} {s : Set 𝕜} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun θ : ℝ ↦ F x (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (hF_int : CircleIntegrable (F x₀) c R)
    (hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' x₀ (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (h_bound : ∀ z ∈ sphere c |R|, ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : CircleIntegrable bound c R)
    (h_diff : ∀ z ∈ sphere c |R|, ∀ x ∈ s, HasDerivAt (fun x ↦ F x z) (F' x z) x) :
    CircleIntegrable (F' x₀) c R ∧
      HasDerivAt (fun x ↦ ∮ z in C(c, R), F x z) (∮ z in C(c, R), F' x₀ z) x₀ := by
  rw [circleIntegrable_iff]
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun θ ↦ |R| * bound (circleMap c R θ)) hs
    (hF_meas.mono fun _ hx ↦ aestronglyMeasurable_deriv_circleMap_smul hx)
    ((circleIntegrable_iff R).mp hF_int) (aestronglyMeasurable_deriv_circleMap_smul hF'_meas)
    (.of_forall fun θ _ x hx ↦
      norm_deriv_circleMap_smul_le (h_bound _ (circleMap_mem_sphere' c R θ) x hx))
    (bound_integrable.const_mul _)
    (.of_forall fun θ _ x hx ↦ (h_diff _ (circleMap_mem_sphere' c R θ) x hx).const_smul _)

end CircleIntegralBackport
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
def model (n : ℕ) : ℂ[X] := X ^ n - 1
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
end EHP
end
section
open Polynomial
open MeasureTheory
namespace EHP
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl
end EHP
end
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply Multiset.ext.mpr
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [Multiset.count_add, count_roots, Multiset.count_dedup,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0 < p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHP
end
section
open Polynomial
namespace EHP
theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn
end EHP
end
section
open Polynomial
open scoped MeasureTheory
namespace EHP
theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]
theorem length_extremalPolynomial (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]
theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)
theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0 : ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
  have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
    (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
  have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => Complex.exp (θ * Complex.I) := by
    funext θ
    simp [circleMap]
  rw [hf, Complex.image_exp_Ioc_eq_sphere] at h
  simpa [hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, two_mul] using h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S < ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [ENNReal.rpow_one]
    exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)
end EHP
end
section
open Polynomial Topology Filter
open scoped Topology
end
section
open Polynomial
namespace EHP
theorem exists_local_power_coordinate (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    ∃ (m : ℕ) (φ : ℂ → ℂ) (b : ℂ),
      0 < m ∧ b ≠ 0 ∧ φ ζ = 0 ∧ HasStrictDerivAt φ b ζ ∧
      ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
  classical
  let q : ℂ[X] := p - C (p.eval ζ)
  have hq : q ≠ 0 := by
    intro hq
    have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
    have hdeg := congrArg Polynomial.natDegree hp
    rw [natDegree_C] at hdeg
    omega
  let m : ℕ := q.rootMultiplicity ζ
  have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
  obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
  have hgv : g.eval ζ ≠ 0 := by
    intro hz
    exact hgn (dvd_iff_isRoot.mpr hz)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
  have hbne : b ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hb
    exact hgv hb.symm
  let φ : ℂ → ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
  have hroot := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
    (c := (m : ℂ)⁻¹) (by simp [hgv, Complex.slitPlane])
  have hlinear : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
    simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
  have hd : HasStrictDerivAt φ b ζ := by
    convert (hlinear.mul_const b).mul hroot using 1
    all_goals try with_reducible_and_instances rfl
    all_goals first | rfl | simp [hgv]
  refine ⟨m, φ, b, hm, hbne, by simp [φ], hd, ?_⟩
  intro z
  have he := congrArg (fun r : ℂ[X] => r.eval z) hg
  simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X] at he
  have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
    dsimp [φ]
    rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne', hb]
    field_simp [hgv]
  rw [hp]
  exact sub_eq_iff_eq_add.mp he
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S < ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S) < ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hfinite
theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  norm_num
def radialBase (m : ℕ) (σ z : ℂ) : ℂ :=
  -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)
def radialArm (m : ℕ) (σ z : ℂ) : ℂ :=
  z * radialBase m σ z ^ ((m : ℂ)⁻¹)
theorem radialBase_real (m : ℕ) (σ : ℂ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r = -(r : ℂ) ^ m / 2 +
      σ * (Real.sqrt (1 - r ^ (2 * m) / 4) : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
  unfold radialBase
  rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
    ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
    complex_sqrt_of_nonneg _ hs]
theorem radialBase_mem_slitPlane (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r ∈ Complex.slitPlane := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 < Real.sqrt (1 - r ^ (2 * m) / 4) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [radialBase_real m σ r hr, Complex.mem_slitPlane_iff]
  right
  rcases hσ with rfl | rfl <;> simpa [← Complex.ofReal_pow] using hs.ne'
theorem radialArm_hasStrictDerivAt (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d, HasStrictDerivAt (radialArm m σ) d (r : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hinner : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ Complex.slitPlane := by
    left
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hpow := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
  have hroot := (hpow.div_const (4 : ℂ)).const_sub (1 : ℂ)
  have hroot' := hroot.cpow_const (c := (2⁻¹ : ℂ)) hinner
  have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
    (hroot'.const_mul σ)
  have hb' : ∃ d, HasStrictDerivAt (radialBase m σ) d (r : ℂ) := by
    exact ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hb'
  have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (radialBase_mem_slitPlane m σ hσ r hr)
  exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩
theorem radialArm_image_finite (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    μH[1] ((radialArm m σ) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
  apply hausdorffMeasure_image_lt_top_of_strictDerivAt
  · exact isCompact_Icc.image Complex.continuous_ofReal
  · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  · rintro z ⟨r, hr, rfl⟩
    exact radialArm_hasStrictDerivAt m σ hσ r hr
theorem exists_radialArm_representation (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
    ∃ σ u : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧ u ^ m = 1 ∧
      z = u * radialArm m σ (‖z‖ : ℂ) := by
  let r : ℝ := ‖z‖
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hsq : (Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 =
      1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
  have hnorm := Complex.normSq_eq_norm_sq (z ^ m)
  have hcircle := Complex.normSq_eq_norm_sq (z ^ m + 1)
  rw [hz] at hcircle
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im] at hcircle hnorm
  rw [norm_pow] at hnorm
  change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at hnorm
  have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
  have hpow : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have him : (z ^ m).im ^ 2 =
      (r ^ m * Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 := by
    rw [mul_pow, hsq, hpow]
    rw [hre] at hnorm
    nlinarith
  obtain ⟨σ, hσ, hbase⟩ : ∃ σ : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧
      z ^ m = (r : ℂ) ^ m * radialBase m σ r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
    · refine ⟨Complex.I, Or.inl rfl, ?_⟩
      rw [radialBase_real m Complex.I r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
    · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
      rw [radialBase_real m (-Complex.I) r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
  have ha : (radialArm m σ r) ^ m = z ^ m := by
    rw [radialArm, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne']
    exact hbase.symm
  by_cases hz0 : z = 0
  · refine ⟨σ, 1, hσ, by simp, ?_⟩
    simp [hz0, radialArm]
  · have hane : radialArm m σ r ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact pow_ne_zero _ hz0 ha.symm
    refine ⟨σ, z / radialArm m σ r, hσ, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
    · exact (div_mul_cancel₀ z hane).symm
theorem hausdorffMeasure_mul_image_lt_top (u : ℂ) (S : Set ℂ)
    (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
  have hLip : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub]
  apply (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hS
theorem power_curve_in_unitDisk_finite (m : ℕ) (hm : 0 < m) :
    μH[1] {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1} < ⊤ := by
  let A : Set ℂ := (radialArm m Complex.I '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ∪
    (radialArm m (-Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))
  have hA : μH[1] A < ⊤ := measure_union_lt_top
    (radialArm_image_finite m Complex.I (Or.inl rfl))
    (radialArm_image_finite m (-Complex.I) (Or.inr rfl))
  have hroots : Set.Finite {u : ℂ | u ^ m = 1} := by
    have hpoly : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      simpa only [← C_1, natDegree_X_pow_sub_C] using hm
    simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hpoly
  have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
    measure_biUnion_lt_top hroots (fun u _ => hausdorffMeasure_mul_image_lt_top u A hA)
  apply lt_of_le_of_lt (measure_mono ?_) hU
  rintro z ⟨hzbound, hz⟩
  obtain ⟨σ, u, hσ, hu, heq⟩ := exists_radialArm_representation m hm z hz hzbound
  refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
  refine ⟨radialArm m σ (‖z‖ : ℂ), ?_, heq.symm⟩
  have hmem : (‖z‖ : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
    ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨_, hmem, rfl⟩
  · exact Or.inr ⟨_, hmem, rfl⟩
theorem length_power_add_one_lt_top (m : ℕ) (hm : 0 < m) :
    length (X ^ m + 1 : ℂ[X]) < ⊤ := by
  have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, natDegree_X_pow]; exact hm),
      natDegree_X_pow]
    exact hm
  apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    refine ⟨{z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}, ?_,
      power_curve_in_unitDisk_finite m hm⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
    intro hzcurve
    exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
  · have hderiv : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
      simpa [derivative_pow] using mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
        (pow_ne_zero (m - 1) hz0)
    have h := finiteAtFilter_preimage_of_nonzero_derivative
      (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
      ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) hderiv (Metric.sphere 0 1)
      (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
    rwa [← lemniscate_eq_preimage_sphere] at h
theorem length_model_lt_top (m : ℕ) (hm : 0 < m) : length (model m) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-1) (by norm_num)
  have heq : length (X ^ m + 1 : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [← heq]
  exact length_power_add_one_lt_top m hm
theorem length_power_add_unit_lt_top (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
    length (X ^ m + C v : ℂ[X]) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-v) (by simpa using hv)
  have heq : length (X ^ m + C v : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [heq]
  exact length_model_lt_top m hm
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  have hv : ‖p.eval ζ‖ = 1 := hζ
  have hfinite := length_power_add_unit_lt_top m hm (p.eval ζ) hv
  have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
    ext z
    simp only [Set.mem_preimage, lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow,
      eval_X, eval_C]
    rw [hnormal z]
  have h := finiteAtFilter_preimage_of_nonzero_derivative φ ζ b hφ hb
    (lemniscate (X ^ m + C (p.eval ζ))) hfinite
  rwa [heq] at h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))
theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩
theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
    (d := 1) (by norm_num)
theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b < K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using ENNReal.recTopCoe with
  | top => exact le_top
  | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [ENNReal.div_le_iff (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (Set.inter_subset_left.trans hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (ENNReal.le_div_iff_mul_le (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (Set.inter_subset_left.trans hrU)
    simpa using ENNReal.inv_le_inv.mpr hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (ENNReal.inv_le_inv.mp hlower)
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S) < ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S Set.univ < ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm
theorem hausdorffMeasure_image_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ Set.univ)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter] at hmass
  exact hmass.symm
theorem lemniscate_image_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f df : ℂ → ℂ) (hinj : Set.InjOn f (lemniscate p))
    (hderiv : ∀ z ∈ lemniscate p, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ lemniscate p, df z ≠ 0) :
    μH[1] (f '' lemniscate p) =
      ∫⁻ z in lemniscate p, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) :=
  hausdorffMeasure_image_eq_lintegral_deriv f df (lemniscate p)
    (isCompact_lemniscate p hn) (length_lt_top p hn) hinj hderiv hdf
end EHP
end
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
end
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
end
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
end
section
open MeasureTheory
open scoped ENNReal NNReal
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHP
end
section
open Polynomial Filter Metric
open scoped Topology
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
structure AnalyticArc where
  map : ℂ → ℂ
  left : ℝ
  right : ℝ
  injective : Set.InjOn map (Complex.ofReal '' Set.Icc left right)
  analytic : ∀ z ∈ Complex.ofReal '' Set.Icc left right, AnalyticAt ℂ map z
  derivative_ne_zero : ∀ z ∈ Complex.ofReal '' Set.Icc left right, deriv map z ≠ 0
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def realPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.re (by simp)⟩
@[simp] theorem realPart_coeff (p : ℂ[X]) (j : ℕ) :
    (realPart p).coeff j = (p.coeff j).re := rfl
end EHP
end
section
open Polynomial Complex
end
section
open Polynomial
namespace EHP
theorem single_critical_value_centered (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
    (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg Polynomial.nextCoeff hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem exists_tendsto_roots_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hP : ∀ k, (P k).Monic)
    (hdeg : ∀ k, (P k).natDegree = p.natDegree)
    (hcoeff : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ z : ℕ → ℂ, (∀ k, (P k).eval (z k) = 0) ∧ Tendsto z atTop (𝓝 a) := by
  classical
  let e : ℕ → (Fin (p.natDegree + 1) → ℂ) :=
    fun k j => (P k).coeff j - p.coeff j
  let δ : ℕ → ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [e] using (hcoeff j).sub (tendsto_const_nhds (x := p.coeff j))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
    intro k j
    by_cases hj : j < p.natDegree + 1
    · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
        norm_le_pi_norm (e k) ⟨j, hj⟩
      exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have hlt : p.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact hlt),
        coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
      exact hδpos k
  have hx : ∀ k, ∃ z ∈ (P k).roots,
      ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
    intro k
    exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
      (hdeg k) (hclose k) (IsAlgClosed.splits _)
  choose z hz hb using hx
  refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
  have hn : p.natDegree ≠ 0 := by
    intro h
    have hp1 := (hp.natDegree_eq_zero).mp h
    simp [hp1] at ha
  have hpow : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
  have hbzero : Tendsto
      (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
    have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
      (Or.inr hpow.le)).tendsto.comp hm
    simpa [Real.zero_rpow hpow.ne'] using h.mul_const (max ‖a‖ 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
    hbzero
theorem tendsto_eval_of_coeff_tendsto (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (z : ℕ → ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (z k) =
      ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)
def normalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem normalizedDerivative_monic (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem normalizedDerivative_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem normalizedDerivative_eval_zero_iff (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    (normalizedDerivative p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, IsCriticalPoint, hnz]
theorem exists_tendsto_criticalPoints_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
    ∃ z : ℕ → ℂ, (∀ k, IsCriticalPoint (P k) (z k)) ∧ Tendsto z atTop (𝓝 ζ) := by
  have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_roots_of_coeff_tendsto
    (normalizedDerivative p) (fun k => normalizedDerivative (P k))
    (normalizedDerivative_monic p hp hn)
    (fun k => normalizedDerivative_monic (P k) (hP k) (hkn k))
    (fun k => by rw [normalizedDerivative_natDegree _ (hkn k),
      normalizedDerivative_natDegree _ hn, hd k])
    (fun j => by
      simp only [normalizedDerivative, coeff_C_mul, coeff_derivative, hd]
      exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
    ((normalizedDerivative_eval_zero_iff p hn ζ).mpr hζ)
  exact ⟨z, fun k => (normalizedDerivative_eval_zero_iff (P k) (hkn k) (z k)).mp (hz k),
    hlim⟩
theorem critical_value_bound_of_coeff_tendsto_variable (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto_of_tendsto he.norm hlimM
    (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem eq_power_of_critical_values_vanish (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (critical_value_bound_of_coeff_tendsto_variable p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using single_critical_value_centered p hp hn hcenter 0 hcrit
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + Polynomial.ofFn n a
theorem monicFromCoefficients_monic (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_natDegree (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).natDegree = n := by
  rw [monicFromCoefficients, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_coeff_low (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (monicFromCoefficients n a).coeff j = a j := by
  simp [monicFromCoefficients, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]
theorem monicFromCoefficients_coeff_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j := by omega) :
    (monicFromCoefficients n a).coeff j = if j = n then 1 else 0 := by
  simp [monicFromCoefficients, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]
theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
    Continuous (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) := by
  by_cases hj : j < n
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun a => a ⟨j, hj⟩ := by
      funext a
      exact monicFromCoefficients_coeff_low n a ⟨j, hj⟩
    rw [he]
    exact continuous_apply _
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun _ => if j = n then 1 else 0 := by
      funext a
      exact monicFromCoefficients_coeff_high n a j
    rw [he]
    exact continuous_const
theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff
theorem monicFromCoefficients_eq_power_iff (n : ℕ) (a : Fin n → ℂ) :
    monicFromCoefficients n a = X ^ n ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
    rw [monicFromCoefficients_coeff_low] at hc
    simpa [coeff_X_pow, j.isLt.ne] using hc
  · rintro rfl
    simp [monicFromCoefficients]
theorem monicFromCoefficients_toFn (p : ℂ[X]) (hp : p.Monic) :
    monicFromCoefficients p.natDegree (Polynomial.toFn p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [monicFromCoefficients_coeff_low _ _ ⟨j, hj⟩]
    rfl
  · rw [monicFromCoefficients_coeff_high _ _ j]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]
def criticalBoundedCoefficients (n : ℕ) (M : ℝ) : Set (Fin n → ℂ) :=
  {a | IsCentered (monicFromCoefficients n a) ∧
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M}
theorem exists_critical_value_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, IsCriticalPoint (monicFromCoefficients n a) ζ ∧
        ε < ‖(monicFromCoefficients n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
        ‖(monicFromCoefficients n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  have hcenter : IsCentered (monicFromCoefficients n v) := by
    change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : monicFromCoefficients n v = X ^ n := by
    have hvanish := eq_power_of_critical_values_vanish
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a (φ k)))
      (monicFromCoefficients_monic n v) (by simpa only [monicFromCoefficients_natDegree])
      hcenter (fun k => monicFromCoefficients_monic n (a (φ k)))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [monicFromCoefficients_natDegree] using hvanish
  have hvzero := (monicFromCoefficients_eq_power_iff n v).mp heq
  simp [hvzero] at hv
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def scaledCoefficients (n : ℕ) (s : ℝ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (s : ℂ) ^ (n - j.val) * a j
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 0 a = 0 := by
  funext j
  simp [scaledCoefficients, show n - j.val ≠ 0 by omega]
@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 1 a = a := by
  funext j
  simp [scaledCoefficients]
theorem continuous_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Continuous (fun s : ℝ => scaledCoefficients n s a) := by
  apply continuous_pi
  intro j
  exact (Complex.continuous_ofReal.pow _).mul continuous_const
theorem scaledCoefficients_centered (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n → ℂ)
    (hc : IsCentered (monicFromCoefficients n a)) :
    IsCentered (monicFromCoefficients n (scaledCoefficients n s a)) := by
  rw [monicFromCoefficients_centered n hn] at hc ⊢
  simp [scaledCoefficients, hc]
theorem monicFromCoefficients_scaled (n : ℕ) (s : ℝ) (hs : s ≠ 0)
    (a : Fin n → ℂ) :
    monicFromCoefficients n (scaledCoefficients n s a) =
      C ((s : ℂ) ^ n) * (monicFromCoefficients n a).comp (C (s : ℂ)⁻¹ * X) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  by_cases hj : j < n
  · rw [monicFromCoefficients_coeff_low n (scaledCoefficients n s a) ⟨j, hj⟩,
      monicFromCoefficients_coeff_low n a ⟨j, hj⟩]
    simp only [scaledCoefficients, pow_sub₀ _ hsc hj.le, inv_pow]
    ring
  · rw [monicFromCoefficients_coeff_high n _ j,
      monicFromCoefficients_coeff_high n _ j]
    split_ifs with h
    · subst j
      simp [inv_pow, pow_ne_zero n hsc]
    · simp
theorem scaledCoefficients_critical_bound (n : ℕ) (s : ℝ) (hs : 0 < s)
    (a : Fin n → ℂ) (M : ℝ)
    (hM : ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M) :
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n (scaledCoefficients n s a)) ζ →
      ‖(monicFromCoefficients n (scaledCoefficients n s a)).eval ζ‖ ≤ s ^ n * M := by
  intro ζ hζ
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [IsCriticalPoint, monicFromCoefficients_scaled n s hs.ne',
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
  have hcrit : IsCriticalPoint (monicFromCoefficients n a) ((s : ℂ)⁻¹ * ζ) := by
    simpa [IsCriticalPoint, hsc] using hζ
  rw [monicFromCoefficients_scaled n s hs.ne', eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (hM _ hcrit) (pow_nonneg hs.le n)
theorem exists_normalized_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) (ha : 1 < ‖a‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ‖scaledCoefficients n s a‖ = 1 := by
  have hcont := (continuous_scaledCoefficients n a).norm
  have hm : (1 : ℝ) ∈ Set.Icc (‖scaledCoefficients n 0 a‖) (‖scaledCoefficients n 1 a‖) := by
    simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
    exact ⟨by norm_num, ha.le⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn hm
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
  intro hz
  simp [← hz] at he
theorem norm_le_inv_pow_of_scaled_norm_one (n : ℕ) (s : ℝ) (hs : 0 < s)
    (hs1 : s ≤ 1) (a : Fin n → ℂ) (hnorm : ‖scaledCoefficients n s a‖ = 1) :
    ‖a‖ ≤ (s ^ n)⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hle := norm_le_pi_norm (scaledCoefficients n s a) j
  rw [hnorm] at hle
  have hc : s ^ (n - j.val) * ‖a j‖ ≤ 1 := by
    simpa [scaledCoefficients, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] using hle
  have hp : s ^ n ≤ s ^ (n - j.val) := pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _)
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (pow_pos hs n)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (a j))]
theorem exists_norm_bound_of_critical_values (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
    ∃ B : ℝ, ∀ a ∈ criticalBoundedCoefficients n M, ‖a‖ ≤ B := by
  obtain ⟨ε, hε, hgap⟩ := exists_critical_value_lower_bound n hn
  refine ⟨max 1 (M / ε), ?_⟩
  intro a ha
  by_cases ha1 : ‖a‖ ≤ 1
  · exact ha1.trans (le_max_left _ _)
  · obtain ⟨s, hs, hs1, hnorm⟩ := exists_normalized_scaledCoefficients n a (lt_of_not_ge ha1)
    obtain ⟨ζ, hζ, hζgap⟩ := hgap (scaledCoefficients n s a)
      (scaledCoefficients_centered n (by omega) s a ha.1) hnorm
    have hb := scaledCoefficients_critical_bound n s hs a M ha.2 ζ hζ
    have hεM : ε < s ^ n * M := hζgap.trans_le hb
    have hinv : (s ^ n)⁻¹ ≤ M / ε := by
      apply (le_div_iff₀ hε).mpr
      apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
      simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
    exact (norm_le_inv_pow_of_scaled_norm_one n s hs hs1 a hnorm).trans
      (hinv.trans (le_max_right _ _))
end EHP
end
section
open Polynomial
namespace EHP
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def deformationRemainder (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem deformation_division (p : ℂ[X]) :
    p ^ 2 = p.derivative * deformationQuotient p + deformationRemainder p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem deformationRemainder_natDegree_lt (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (deformationRemainder p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [deformationRemainder, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHP
end
section
open Polynomial
namespace EHP
def universalMonic (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)
theorem universalMonic_monic (n : ℕ) : (universalMonic n).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
    (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_natDegree (n : ℕ) : (universalMonic n).natDegree = n := by
  rw [universalMonic, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
      (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalMonic n).map (MvPolynomial.eval a) = monicFromCoefficients n a := by
  ext j
  by_cases hj : j < n
  · simp [universalMonic, monicFromCoefficients, coeff_X_pow, hj.ne,
      Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · simp [universalMonic, monicFromCoefficients,
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]
def universalNormalizedDerivative (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) * (universalMonic n).derivative
theorem universalNormalizedDerivative_monic (n : ℕ) (hn : 0 < n) :
    (universalNormalizedDerivative n).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, (universalMonic_monic n).leadingCoeff,
    universalMonic_natDegree, one_mul]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
    ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem universalNormalizedDerivative_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalNormalizedDerivative n).map (MvPolynomial.eval a) =
      C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative := by
  simp only [universalNormalizedDerivative, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, ← derivative_map, universalMonic_specialize]
theorem polynomial_mod_C_mul (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    p % (C a * q) = p % q := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
  congr 1
  rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def universalTargetRemainder (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  (G.map MvPolynomial.C).comp (universalMonic n) %ₘ universalNormalizedDerivative n
theorem universalTargetRemainder_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetRemainder n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative := by
  rw [universalTargetRemainder, map_modByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [modByMonic_eq_mod _ hmon]
  exact polynomial_mod_C_mul _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
theorem analytic_targetRemainder_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative).coeff j)
      Set.univ := by
  have h := AnalyticOnNhd.eval_mvPolynomial ((universalTargetRemainder n G).coeff j)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetRemainder_specialize n hn G a)
  simpa only [coeff_map] using he.symm
end EHP
end
section
open Polynomial
namespace EHP
def universalTargetQuotient (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) *
    ((G.map MvPolynomial.C).comp (universalMonic n) /ₘ universalNormalizedDerivative n)
theorem universalTargetQuotient_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetQuotient n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative := by
  rw [universalTargetQuotient, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, map_divByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [divByMonic_eq_div _ hmon, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]
theorem analytic_universal_eval (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
      Set.univ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
  | monomial j a =>
      have ha := AnalyticOnNhd.eval_continuousLinearMap
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) a
      have hz : AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => x.2) Set.univ :=
        fun x _ => (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt x
      simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)
theorem analytic_targetQuotient_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).eval x.2) Set.univ := by
  simpa only [universalTargetQuotient_specialize n hn G] using
    analytic_universal_eval n (universalTargetQuotient n G)
end EHP
end
section
open MvPolynomial
open scoped BigOperators
end
section
open Polynomial Filter Set
open scoped Topology NNReal
end
section
open Polynomial Filter Set
open scoped Topology NNReal
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem exists_entire_picard_iterates (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z
theorem picard_iterates_range (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)
theorem picard_iterates_difference (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := picard_iterates_range V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
    calc
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (M * r) * (L * r) ^ (k + 1) := by ring
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem uniform_limit_of_geometric_differences (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  case e'_6 => funext z; rfl
  funext k z
  simp only [Pi.add_apply]
  rw [Finset.sum_range_sub (fun i => F i z), hinit]
  abel
theorem exists_holomorphic_ode_of_bounds (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := exists_entire_picard_iterates V hV a
  have hdiff := picard_iterates_difference V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := uniform_limit_of_geometric_differences F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      picard_iterates_range V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))
theorem exists_holomorphic_ode (V : E → E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := exists_holomorphic_ode_of_bounds V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_on_closedBall (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    Set.EqOn f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))
theorem holomorphic_ode_eventually_unique (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
    hf.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (f 0)
      rw [hf0]
      exact hU)
  have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
    hg.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (g 0)
      rw [hg0]
      exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := holomorphic_ode_unique_on_closedBall (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H
theorem holomorphic_ode_unique (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact holomorphic_ode_eventually_unique V a hV f g
    (Filter.mem_of_superset (hU.mem_nhds h0) hf)
    (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0
end EHP
end
section
open Metric
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem exists_uniform_holomorphic_ode_radius_with_bounds (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
  have hK := isCompact_closedBall (0 : E) (B + 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (hV.continuousOn.mono (Set.subset_univ _))
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (Set.subset_univ _))
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := exists_holomorphic_ode_of_bounds V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H
theorem exists_uniform_holomorphic_ode_radius (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨f, h0, hf, _, _⟩ := H a ha
  exact ⟨f, h0, hf⟩
end EHP
end
section
open Metric Filter Set
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_at (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := holomorphic_ode_eventually_unique V (f c) (hV (f c) (mem_univ _))
    (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
    (by simp) (by simpa using hfg.symm)
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z - c) := by fun_prop
    simpa only [sub_self] using H.tendsto c
  have H' : f =ᶠ[𝓝 c] g := by
    filter_upwards [H.comp_tendsto ht] with z hz
    change f (c + (z - c)) = g (c + (z - c)) at hz
    have he : c + (z - c) = z := by ring
    simpa only [he] using hz
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'
theorem glue_holomorphic_ode {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H
theorem extend_holomorphic_ode_ball (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, Function.comp_apply] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    holomorphic_ode_unique_at V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
      have := dist_triangle (c : ℂ) z (d : ℂ)
      rw [dist_comm (c : ℂ) z] at this
      simp only [mem_ball] at hc hd
      linarith
    have hmc : m ∈ ball (c : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmd : m ∈ ball (d : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
    have he := holomorphic_ode_unique_at V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := glue_holomorphic_ode V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
  · intro z hz
    apply hg z
    obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
      simpa only [mem_ball, dist_comm, add_comm] using hz)
    exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
      by simpa only [mem_ball, dist_comm] using hcz⟩
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem exists_holomorphic_ode_on_ball_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := exists_holomorphic_ode V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
    induction k with
    | zero =>
      obtain ⟨f, hf0, hf⟩ := hex a hab
      refine ⟨f, hf0, fun z hz => hf z ?_⟩
      apply ball_subset_ball (min_le_left δ R)
      simpa only [Nat.cast_zero, zero_add, one_mul] using hz
    | succ k ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let r : ℝ := min (((k : ℝ) + 1) * δ) R
      have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
      obtain ⟨g, hgf, hg⟩ := extend_holomorphic_ode_ball V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
      refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
      apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
      dsimp [r]
      by_cases hk : ((k : ℝ) + 1) * δ ≤ R
      · rw [min_eq_left hk]
        have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
        push_cast at H ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge hk)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hkR : R ≤ ((k : ℝ) + 1) * δ := by
    have H := (div_lt_iff₀ hδ).mp hk
    nlinarith
  simpa only [min_eq_right hkR] using H k
end EHP
end
section
namespace EHP
theorem holomorphic_linear_ode_zero (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := holomorphic_ode_unique V (0, 0) hV
    (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
    (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
    (fun z _ => by simpa only [V, mul_zero] using!
      (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
    (by simp only [hf0]) rfl
  intro z hz
  exact congrArg Prod.snd (H hz)
end EHP
end
section
open MvPolynomial Metric Set
open scoped Topology
end
section
open MvPolynomial Metric Set Filter
open scoped Topology
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
end
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology
end
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real
namespace EHP
theorem parameter_derivative_of_spatial_derivative
    (f g : ℂ → ℂ → ℂ) (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ β ∈ U, AnalyticOnNhd ℂ (f β) V)
    (hg : ∀ β ∈ U, AnalyticOnNhd ℂ (g β) V)
    (hder : ∀ β ∈ U, ∀ z ∈ V, HasDerivAt (fun t => f t z) (g β z) β)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ B : ℝ, ∀ t ∈ s, ∀ z ∈ V, ‖g t z‖ ≤ B)
    (β z : ℂ) (hβ : β ∈ U) (hz : z ∈ V) :
    HasDerivAt (fun t => deriv (f t) z) (deriv (g β) z) β := by
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hz)
  obtain ⟨s, hs, B, hB⟩ := hbound β hβ
  let k : ℂ → ℂ := fun w => 1 / (w - z) ^ 2
  have hks : ContinuousOn k (sphere z |ρ|) := by
    apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
    intro w hw
    apply pow_ne_zero _
    apply sub_ne_zero.mpr
    intro he
    change w = z at he
    subst w
    have hh : (0 : ℝ) = ρ := by
      simpa only [mem_sphere, dist_self, abs_of_pos hρ] using hw
    linarith
  have hsV : sphere z |ρ| ⊆ V := by
    rw [abs_of_pos hρ]
    exact sphere_subset_closedBall.trans hρV
  have hcf (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * f t w) (sphere z |ρ|) :=
    hks.mul ((hf t ht).continuousOn.mono hsV)
  have hcg (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * g t w) (sphere z |ρ|) :=
    hks.mul ((hg t ht).continuousOn.mono hsV)
  have hI := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := fun t w => k w * f t w) (F' := fun t w => k w * g t w)
    (c := z) (R := ρ) (bound := fun _ => (1 / ρ ^ 2) * B)
    (s := s ∩ U) (inter_mem hs (hU.mem_nhds hβ)) (by
      filter_upwards [hU.mem_nhds hβ] with t ht
      exact ((hcf t ht).comp_continuous (continuous_circleMap z ρ)
        (circleMap_mem_sphere' z ρ)).aestronglyMeasurable)
    (hcf β hβ).circleIntegrable'
    (((hcg β hβ).comp_continuous (continuous_circleMap z ρ)
      (circleMap_mem_sphere' z ρ)).aestronglyMeasurable) (by
      intro w hw t ht
      have hdist : ‖w - z‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
      simp only [norm_mul, k, norm_div, norm_one, norm_pow, hdist]
      exact mul_le_mul_of_nonneg_left (hB t ht.1 w (hsV hw)) (by positivity))
    (circleIntegrable_const _ z ρ) (by
      intro w hw t ht
      exact (hder t ht.2 w (hsV hw)).const_mul (k w))
  let C : ℂ := 2 * (Real.pi : ℂ) * I
  have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
  have hIf (t : ℂ) (ht : t ∈ U) :
      (∮ w in C(z, ρ), k w * f t w) = C * deriv (f t) z := by
    simpa only [k, C, smul_eq_mul] using
      ((hf t ht).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
  have hIg : (∮ w in C(z, ρ), k w * g β w) = C * deriv (g β) z := by
    simpa only [k, C, smul_eq_mul] using
      ((hg β hβ).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
  have H := hI.2.const_mul C⁻¹
  rw [hIg, ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hβ] with t ht
  rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
end EHP
end
section
open Polynomial Metric
namespace EHP
def targetRemainder (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def targetVectorField (n : ℕ) (G : ℂ[X]) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (targetRemainder G (monicFromCoefficients n a)).coeff j
theorem analytic_targetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (targetVectorField n G) Set.univ :=
  AnalyticOnNhd.pi (fun j : Fin n => analytic_targetRemainder_coeff n hn G j)
theorem targetRemainder_natDegree_lt (G p : ℂ[X]) (hn : 2 ≤ p.natDegree := by simpa only [monicFromCoefficients_natDegree]) :
    (targetRemainder G p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa only [targetRemainder, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem targetVectorField_top (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n → ℂ) :
    targetVectorField n G a ⟨n - 1, by omega⟩ = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa only [monicFromCoefficients_natDegree] using targetRemainder_natDegree_lt G
    (monicFromCoefficients n a)
theorem exists_local_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r →
        HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p := by
    subst n
    exact monicFromCoefficients_toFn p hp
  obtain ⟨r, hr, a, ha0, ha⟩ := exists_holomorphic_ode (targetVectorField n G)
    (analytic_targetVectorField n (by omega) G) a₀
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β := by
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  have htop (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
    have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
    rw [ha0] at H
    have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
      change p.coeff (n - 1) = 0
      simpa only [IsCentered, hd] using hc
    exact H.trans hc0
  refine ⟨r, hr, (fun β => monicFromCoefficients n (a β)), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _,
      (monicFromCoefficients_centered n (by omega) _).mpr (htop β hβ)⟩
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j, hR]
      exact hasDerivAt_const β _
end EHP
end
section
open Polynomial
namespace EHP
theorem toFn_monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Polynomial.toFn n (monicFromCoefficients n a) = a := by
  funext j
  exact monicFromCoefficients_coeff_low n a j
theorem coefficient_trajectory_properties (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (a : ℂ → Fin n → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (h0 : 0 ∈ U) (hcenter : IsCentered (monicFromCoefficients n (a 0)))
    (ha : ∀ β ∈ U, HasDerivAt a (targetVectorField n G (a β)) β) :
    (∀ β ∈ U, IsCentered (monicFromCoefficients n (a β))) ∧
    (∀ j β, β ∈ U → HasDerivAt (fun t => (monicFromCoefficients n (a t)).coeff j)
      ((targetRemainder G (monicFromCoefficients n (a β))).coeff j) β) := by
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β :=
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  constructor
  · intro β hβ
    apply (monicFromCoefficients_centered n (by omega) _).mpr
    have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ h0
    exact H.trans ((monicFromCoefficients_centered n (by omega) _).mp hcenter)
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j, hR]
      exact hasDerivAt_const β _
end EHP
end
section
open Polynomial Metric
namespace EHP
def coupledTargetVectorField (n : ℕ) (G : ℂ[X]) (x : (Fin n → ℂ) × ℂ) :
    (Fin n → ℂ) × ℂ :=
  (targetVectorField n G x.1,
    (G.comp (monicFromCoefficients n x.1) /
      (monicFromCoefficients n x.1).derivative).eval x.2)
theorem analytic_coupledTargetVectorField (n : ℕ) (G : ℂ[X]) (hn : 0 < n := by omega) :
    AnalyticOnNhd ℂ (coupledTargetVectorField n G) Set.univ := by
  have ha : AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => targetVectorField n G x.1) Set.univ :=
    (analytic_targetVectorField n hn G).comp
      (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt x)
      (Set.mapsTo_univ _ _)
  exact ha.prod (analytic_targetQuotient_eval n hn G)
theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n) :
    monicFromCoefficients n (Polynomial.toFn n p) = p := by
  subst n
  exact monicFromCoefficients_toFn p hp
theorem exists_local_source_trajectory (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (r : ℝ) (hr : 0 < r)
    (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β)
    (z : ℂ) :
    ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
      ∀ β ∈ ball (0 : ℂ) ρ,
        HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hder j β hβ
  obtain ⟨s, hs, γ, hγ0, hγ⟩ := exists_holomorphic_ode (coupledTargetVectorField n G)
    (analytic_coupledTargetVectorField n G) (a 0, z)
  let ρ : ℝ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := min_le_right _ _
  have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
    apply holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
      a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    · intro β hβ
      exact ha β (ball_subset_ball hρr hβ)
    · intro β hβ
      exact (hγ β (ball_subset_ball hρs hβ)).fst
    · rfl
    · simpa only [hγ0]
  refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
  · simpa only [hγ0]
  · intro β hβ
    have H := (hγ β (ball_subset_ball hρs hβ)).snd
    change HasDerivAt (fun β => (γ β).2)
      ((G.comp (monicFromCoefficients n (γ β).1) /
        (monicFromCoefficients n (γ β).1).derivative).eval (γ β).2) β at H
    have he : a β = (γ β).1 := heq hβ
    rwa [← he, haeq β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem polynomial_family_eval_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (F t).eval (φ t))
      (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
  have H := HasDerivAt.fun_sum (u := Finset.range N)
    (fun j hj => (hF j (Finset.mem_range.mp hj)).mul (hφ.pow j))
  simp only [Pi.mul_apply, Pi.pow_apply] at H
  have he : (∑ j ∈ Finset.range N,
      (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
      R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
    rw [Finset.sum_add_distrib, ← eval_eq_sum_range' hR,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N hN.self_of_nhds,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hN] with t ht
  exact eval_eq_sum_range' ht (φ t)
theorem polynomial_source_flow_eval (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X])
    (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    omega
  have H := polynomial_family_eval_hasDerivAt F (targetRemainder G (F β)) φ _ β (n + 1)
    (hdegree.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
    (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
  simpa only [eval_add, eval_mul, eval_comp, targetRemainder, add_comm] using he.symm
end EHP
end
section
namespace EHP
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
theorem mobius_parameter_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
  have h := (hasDerivAt_const β w).div
    ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals first | rfl | (simp only [mobius, Pi.sub_apply, Pi.div_apply, id]; field_simp [hw]; ring)
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem riccati_solution_eq_mobius (f : ℂ → ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
    (hf0 : f 0 = w) (hpole : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
    Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
  apply holomorphic_ode_unique (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
    f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
  · intro β hβ
    exact mobius_parameter_hasDerivAt (hpole β hβ)
  · exact hf0
  · simp [mobius]
theorem mobius_denominator_ne_zero_of_norm_lt (β w : ℂ)
    (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
  have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
  have hnorm : ‖β * w‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β]
  intro he
  have hm : β * w = 1 := (sub_eq_zero.mp he).symm
  rw [hm, norm_one] at hnorm
  exact lt_irrefl _ hnorm
theorem exists_local_mobius_lift (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
        (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
        (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
  obtain ⟨r, hr, F, hF0, hF, hder⟩ := exists_local_polynomial_flow n hn (X ^ 2) p hp hd hc
  refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro z
    obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := exists_local_source_trajectory n hn (X ^ 2) F r hr
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hder z
    let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρs : ρ ≤ s := min_le_left _ _
    have hρr : ρ ≤ r := hρs.trans hsr
    have heval (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
        HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
      have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
      have hdeg : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
      simpa only [eval_pow, eval_X] using polynomial_source_flow_eval F φ (X ^ 2) β n hn
        hdeg (fun j => hder j β hb) (hφ β (ball_subset_ball hρs hβ))
    refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
    · intro β hβ
      simpa only [pow_comp, X_comp, deformationQuotient] using
        hφ β (ball_subset_ball hρs hβ)
    · apply riccati_solution_eq_mobius (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ heval
      · simp only [hF0, hφ0]
      · intro β hβ
        apply mobius_denominator_ne_zero_of_norm_lt
        have H : ‖β‖ < ρ := by simpa using hβ
        exact H.trans_le (min_le_right _ _)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem analytic_targetQuotient_derivative_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).derivative.eval x.2) Set.univ := by
  have H := analytic_universal_eval n (universalTargetQuotient n G).derivative
  simpa only [← derivative_map, universalTargetQuotient_specialize n hn G] using H
end EHP
end
section
open Polynomial
namespace EHP
theorem polynomial_iterate_derivative_add (m : ℕ) (p q : ℂ[X]) :
    Polynomial.derivative^[m] (p + q) =
      Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
theorem iterate_derivative_mul_eval_two (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p * q)).eval z =
      (Polynomial.derivative^[m] p).eval z * q.eval z +
        (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
  classical
  rw [iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hs]
  · simp [Function.iterate_zero_apply, Function.iterate_one, mul_assoc]
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj2 : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    rw [hp (m - j) (by omega)]
    simp
theorem iterate_derivative_sq_eval (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p ^ 2)).eval z =
      2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
  classical
  rw [pow_two, iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp
  rw [← Finset.sum_subset hs]
  · simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ m), Nat.choose_zero_right,
      Nat.sub_zero, Function.iterate_zero_apply, Nat.cast_one, one_mul,
      Nat.choose_self, Nat.sub_self, eval_one]
    ring
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj0 : j ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.1
    have hjne : j ≠ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.2
    rw [hp j (by omega) (by omega)]
    simp
theorem deformation_jet_algebra (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (deformationRemainder p)).eval z +
        (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
      (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
        (Polynomial.derivative^[m] p).eval z := by
  have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
    (deformation_division p)
  rw [polynomial_iterate_derivative_add, eval_add,
    iterate_derivative_sq_eval p z m hm hp,
    iterate_derivative_mul_eval_two p.derivative (deformationQuotient p) z m hm] at H
  · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
    linear_combination -H
  · intro j hj
    have he : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he]
    exact hp (j + 1) (by omega) (by omega)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem polynomial_family_jet_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N m : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((Polynomial.derivative^[m] R).eval (φ β) +
        (Polynomial.derivative^[m + 1] (F β)).eval (φ β) * φ') β := by
  have hN' : ∀ᶠ t in 𝓝 β, (Polynomial.derivative^[m] (F t)).natDegree < N := by
    filter_upwards [hN] with t ht
    exact (natDegree_iterate_derivative (F t) m).trans_lt ((Nat.sub_le _ _).trans_lt ht)
  have hR' : (Polynomial.derivative^[m] R).natDegree < N :=
    (natDegree_iterate_derivative R m).trans_lt ((Nat.sub_le _ _).trans_lt hR)
  have hcoeff (j : ℕ) : HasDerivAt
      (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
      ((Polynomial.derivative^[m] R).coeff j) β := by
    simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
      (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => Polynomial.derivative^[m] (F t))
    (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => hcoeff j) hφ
  simpa only [Function.iterate_succ_apply'] using H
theorem deformation_jet_hasDerivAt (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hlower : ∀ j, 1 ≤ j → j < m →
      (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
        (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (deformationRemainder (F β)).natDegree < n + 1 := by
    have H := deformationRemainder_natDegree_lt (F β) (by omega)
    omega
  have H := polynomial_family_jet_hasDerivAt F (deformationRemainder (F β)) φ _ β (n + 1) m
    (hdegree.mono (fun t ht => by omega)) hR hF hφ
  rwa [deformation_jet_algebra (F β) (φ β) m hm hlower] at H
theorem critical_jets_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (M : ℕ) (hinit : ∀ j, 1 ≤ j → j ≤ M →
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
    ∀ m, 1 ≤ m → m ≤ M → ∀ β ∈ U,
      (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) (X ^ 2)).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change ((X ^ 2).comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    simp only [haeq β hβ, pow_comp, X_comp, deformationQuotient]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hMm
    have hA : AnalyticAt ℂ
        (fun β => 2 * (F β).eval (φ β) -
          (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
      ((analyticOnNhd_const.mul heval).sub (analyticOnNhd_const.mul hQ)) 0 h0
    apply holomorphic_linear_ode_zero _ _ U hU hUc h0 hA _ (hinit m hm hMm)
    intro β hβ
    exact deformation_jet_hasDerivAt n hn F φ β m hm
      (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
      (fun j => hder j β hβ) (hφ β hβ)
      (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
theorem critical_multiplicity_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
      (F β).derivative.rootMultiplicity (φ β) := by
  let M := (F 0).derivative.rootMultiplicity (φ 0)
  have hinit (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
    have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
    change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
    exact H
  have H := critical_jets_along_source_trajectory n hn F φ U hU hUc h0 hF hder hφ M hinit
  intro β hβ
  by_cases hM : M = 0
  · change M ≤ _
    simp only [hM, Nat.zero_le]
  · have hneq : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
      rw [(hF β hβ).2]
      omega)
    have Hmult := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (p := (F β).derivative) (t := φ β) (n := M - 1) hneq (fun j hj => by
        change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
        rw [← Function.iterate_succ_apply]
        exact H (j + 1) (by omega) (by omega) β hβ)
    change M ≤ _
    omega
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem roots_map_of_multiplicity_bounds (p q : ℂ[X]) (f : ℂ → ℂ)
    (hd : p.natDegree = q.natDegree)
    (hinj : Set.InjOn f {z | z ∈ p.roots})
    (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
    p.roots.map f = q.roots := by
  classical
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro w
    by_cases hw : w ∈ p.roots.map f
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      rw [Multiset.count_map_eq_count f p.roots hinj z hz, count_roots, count_roots]
      exact hm z hz
    · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
  · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]
theorem finite_trajectories_eventually_injective (S : Finset ℂ) (φ : ℂ → ℂ → ℂ)
    (hinit : ∀ z ∈ S, φ z 0 = z) (hcont : ∀ z ∈ S, ContinuousAt (φ z) 0) :
    ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
  classical
  have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β → z = w := by
    apply (eventually_all_finset S).mpr
    intro z hz
    apply (eventually_all_finset S).mpr
    intro w hw
    by_cases hzw : z = w
    · exact Eventually.of_forall (fun _ _ => hzw)
    · have Hne := ((hcont z hz).ne_iff_eventually_ne (hcont w hw)).mp
        (by simpa only [hinit z hz, hinit w hw] using hzw)
      filter_upwards [Hne] with β hβ
      exact fun h => False.elim (hβ h)
  exact H
theorem exists_local_mobius_critical_values (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ᶠ β in 𝓝 (0 : ℂ),
        (F β).derivative.roots.map (F β).eval =
          p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
  classical
  obtain ⟨r, hr, F, hF0, hF, hder, hsource⟩ := exists_local_mobius_lift n hn p hp hd hc
  choose ρ hρ hρr φ hφ0 hφ hcomp using hsource
  let S := p.derivative.roots.toFinset
  have hcont (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
  have hinj := finite_trajectories_eventually_injective S φ
    (fun z _ => hφ0 z) (fun z _ => hcont z)
  have hballs : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
    (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
  refine ⟨r, hr, F, hF0, hF, hder, ?_⟩
  filter_upwards [hinj, hballs, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
  have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
      p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
    have H := critical_multiplicity_along_source_trajectory n hn F (φ z)
      (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
      (mem_ball_self (hρ z))
      (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
        (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
      (fun j t ht => hder j t (ball_subset_ball (hρr z) ht)) (hφ z)
      β (hballsβ z (by simpa [S] using hz))
    simpa only [hF0, hφ0 z] using H
  have hmap := roots_map_of_multiplicity_bounds p.derivative (F β).derivative
    (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
    (fun x hx y hy hxy => hinjβ (by simpa [S] using hx) (by simpa [S] using hy) hxy) hm
  rw [← hmap, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro z hz
  exact hcomp z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial
namespace EHP
def universalCriticalResultant (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
  Polynomial.resultant (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n
def criticalResultant (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
  Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n
theorem universalCriticalResultant_specialize (n : ℕ) (a : Fin n → ℂ) (w : ℂ) :
    MvPolynomial.eval a (universalCriticalResultant n w) =
      criticalResultant n (monicFromCoefficients n a) w := by
  have h₁ := universalNormalizedDerivative_specialize n a
  have h₂ : (universalMonic n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
      monicFromCoefficients n a - C w := by
    rw [Polynomial.map_sub, universalMonic_specialize, Polynomial.map_C, MvPolynomial.eval_C]
  exact (resultant_map_map (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
      (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)
theorem analytic_criticalResultant (n : ℕ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun a : Fin n → ℂ => criticalResultant n (monicFromCoefficients n a) w)
      Set.univ := by
  simpa only [universalCriticalResultant_specialize] using
    AnalyticOnNhd.eval_mvPolynomial (universalCriticalResultant n w)
theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    criticalResultant n p w =
      (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
  have hn0 : 0 < p.natDegree := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm : C (n : ℂ)⁻¹ * p.derivative = normalizedDerivative p := by
    simp only [normalizedDerivative, hd]
  have hdegree : (p - C w).natDegree ≤ n := by
    simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
  have H := resultant_eq_prod_eval (normalizedDerivative p) (p - C w) n hdegree
    (IsAlgClosed.splits _)
  rw [normalizedDerivative_natDegree p hn0, hd,
    (normalizedDerivative_monic p hp hn0).leadingCoeff, one_pow, one_mul] at H
  change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
  rw [hnorm, H]
  simp only [normalizedDerivative, hd, roots_C_mul _ (inv_ne_zero hnc),
    eval_sub, eval_C]
theorem criticalResultant_eq_zero_of_critical (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
    criticalResultant n p (p.eval z) = 0 := by
  rw [criticalResultant_eq_product n (by omega) p hp hd]
  apply Multiset.prod_eq_zero
  apply Multiset.mem_map.mpr
  exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩
end EHP
end
section
open Polynomial
namespace EHP
theorem polynomial_flows_unique (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
    (F H : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ U, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ U → HasDerivAt (fun t => (H t).coeff j)
      ((targetRemainder G (H β)).coeff j) β)
    (hinit : F 0 = H 0) : Set.EqOn F H U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  let b : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (H β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have hbeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (b β) = H β :=
    monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hdF j β hβ
  have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (targetVectorField n G (b β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, hbeq β hβ] using! hdH j β hβ
  have hba : b 0 = a 0 := by simp only [a, b, hinit]
  have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
    (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
    a b U hU hUc h0 ha hb rfl hba
  intro β hβ
  rw [← haeq β hβ, ← hbeq β hβ, heq hβ]
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem analytic_multiset_product (s : Multiset ℂ) (f : ℂ → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
    AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
  | @cons z s ih =>
    have hz := hf z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
    simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs
theorem mobius_flow_local_critical_values (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β) :
    ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
      (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
  obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := exists_local_mobius_critical_values n hn
    (F 0) (hF 0 h0).1 (hF 0 h0).2 hcenter
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let ρ : ℝ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  have hsubr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsubU : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H
    (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    (fun β hβ => hF β (hsubU hβ))
    (fun β hβ => ⟨(hH β (hsubr hβ)).1, (hH β (hsubr hβ)).2.1⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hder j β (hsubU hβ)))
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hdH j β (hsubr hβ))) hH0.symm
  filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
  rw [heq hβ]
  exact hcvβ
theorem mobius_flow_critical_resultant (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (w : ℂ) :
    ∀ β ∈ U, criticalResultant n (F β) w =
      ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hl : AnalyticOnNhd ℂ (fun β => criticalResultant n (F β) w) U := by
    have H := (analytic_criticalResultant n w).comp ha (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change criticalResultant n (monicFromCoefficients n (a β)) w = _
    rw [haeq β hβ]
  have hr : AnalyticOnNhd ℂ
      (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
    apply analytic_multiset_product
    intro z hz
    apply AnalyticOnNhd.sub _ analyticOnNhd_const
    exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
      fun β hβ => (mobius_parameter_hasDerivAt (hpole β hβ z hz)).differentiableAt.differentiableWithinAt
      ).analyticOnNhd hU
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
  have hcv := mobius_flow_local_critical_values n hn F U hU h0 hF hcenter hder
  filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
  rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
  have H := congrArg (fun s : Multiset ℂ => (s.map (fun v => v - w)).prod) hcvβ
  simpa only [Multiset.map_map, Function.comp_apply] using H
theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
    ∃ z, IsCriticalPoint (F 0) z ∧ (F β).eval ζ = mobius β ((F 0).eval z) := by
  have H := mobius_flow_critical_resultant n hn F U hU hUc h0 hF hcenter hder hpole
    ((F β).eval ζ) β hβ
  rw [criticalResultant_eq_zero_of_critical n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
  obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
  exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Polynomial Metric
namespace EHP
theorem mobius_denominator_norm_lower (β v : ℂ) (r : ℝ)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    1 - r ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg β)).trans (by simpa using hβ)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith
theorem mobius_norm_bound (β v : ℂ) (r : ℝ) (hr : r < 1)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    ‖mobius β v‖ ≤ 1 / (1 - r) := by
  have hd := mobius_denominator_norm_lower β v r hβ hv
  have hp : 0 < 1 - r := by linarith
  have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
  simp only [mobius, norm_div]
  exact div_le_div₀ zero_le_one hv hp hd
theorem mobius_flow_critical_value_bound (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hinit : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
    ∀ β ∈ U, ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
  have hpole (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
      1 - β * (F 0).eval z ≠ 0 := by
    have hcv := hinit z ((mem_roots (derivative_ne_zero.mpr
      (by rw [(hF 0 h0).2]; omega))).mp hz)
    have H := mobius_denominator_norm_lower β ((F 0).eval z) r
      (by simpa using hUr hβ) hcv
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
  intro β hβ ζ hζ
  obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow n hn F U hU hUc h0 hF
    hcenter hder hpole β hβ ζ hζ
  rw [he]
  exact mobius_norm_bound β ((F 0).eval z) r hr (by simpa using hUr hβ) (hinit z hz)
theorem exists_mobius_flow_coefficient_bound (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : r < 1) :
    ∃ B : ℝ, ∀ (F : ℂ → ℂ[X]) (U : Set ℂ),
      IsOpen U → IsPreconnected U → 0 ∈ U →
      (∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1) →
      U ⊆ closedBall (0 : ℂ) r → ∀ β ∈ U, ‖Polynomial.toFn n (F β)‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_norm_bound_of_critical_values n hn (1 / (1 - r))
  refine ⟨B, ?_⟩
  intro F U hU hUc h0 hF hder hinit hUr β hβ
  apply hB
  have heq := monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
  change IsCentered (monicFromCoefficients n (Polynomial.toFn n (F β))) ∧ _
  rw [heq]
  exact ⟨(hF β hβ).2.2, mobius_flow_critical_value_bound n hn F U hU hUc h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder hinit r hr hUr β hβ⟩
end EHP
end
section
open Polynomial
namespace EHP
theorem norm_source_le_coefficients_eval (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) (z : ℂ) :
    ‖z‖ ≤ ‖a‖ + ‖(monicFromCoefficients n a).eval z‖ + 1 := by
  let p := monicFromCoefficients n a
  let w := p.eval z
  let q := p - C w
  have hp : p.Monic := monicFromCoefficients_monic n a
  have hd : p.natDegree = n := monicFromCoefficients_natDegree n a
  have hq : q.Monic := hp.sub_of_left (degree_lt_degree (by simpa only [natDegree_C, hd]))
  have hqd : q.natDegree = n := by simp only [q, natDegree_sub_C, hd]
  have hroot : q.IsRoot z := by simp [q, w]
  have hc (j : ℕ) (hj : j ∈ Finset.range q.natDegree) :
      ‖q.coeff j‖₊ ≤ ‖a‖₊ + ‖w‖₊ := by
    have hjn : j < n := by simpa only [Finset.mem_range, hqd] using hj
    have hlow : p.coeff j = a ⟨j, hjn⟩ := monicFromCoefficients_coeff_low n a ⟨j, hjn⟩
    have H : ‖q.coeff j‖ ≤ ‖a‖ + ‖w‖ := by
      calc
        ‖q.coeff j‖ = ‖a ⟨j, hjn⟩ - (C w).coeff j‖ := by simp only [q, coeff_sub, hlow]
        _ ≤ ‖a ⟨j, hjn⟩‖ + ‖(C w).coeff j‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + ‖w‖ := add_le_add (norm_le_pi_norm a ⟨j, hjn⟩) (by
          by_cases hj0 : j = 0
          · simp only [hj0, coeff_C_zero, le_refl]
          · simp only [coeff_C_of_ne_zero hj0, norm_zero, norm_nonneg])
    exact_mod_cast H
  have H : q.cauchyBound ≤ ‖a‖₊ + ‖w‖₊ + 1 := by
    simp only [Polynomial.cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le hc) le_rfl
  have H' := hroot.norm_lt_cauchyBound hq.ne_zero
  exact_mod_cast H'.le.trans H
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem coupled_mobius_flow_properties (n : ℕ) (hn : 2 ≤ n)
    (γ : ℂ → (Fin n → ℂ) × ℂ) (r : ℝ) (hr : 0 < r)
    (hγ : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt γ (coupledTargetVectorField n (X ^ 2) (γ β)) β)
    (hc : IsCentered (monicFromCoefficients n (γ 0).1)) :
    (∀ β ∈ ball (0 : ℂ) r, IsCentered (monicFromCoefficients n (γ β).1)) ∧
    (∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (monicFromCoefficients n (γ t).1).coeff j)
        ((deformationRemainder (monicFromCoefficients n (γ β).1)).coeff j) β) ∧
    (∀ β ∈ ball (0 : ℂ) r,
      HasDerivAt (fun t => (monicFromCoefficients n (γ t).1).eval (γ t).2)
        (((monicFromCoefficients n (γ β).1).eval (γ β).2) ^ 2) β) := by
  obtain ⟨hcen, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) (fun t => (γ t).1)
    (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hc
    (fun β hβ => (hγ β hβ).fst)
  refine ⟨hcen, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro β hβ
    simpa only [eval_pow, eval_X] using
      polynomial_source_flow_eval (fun t => monicFromCoefficients n (γ t).1)
        (fun t => (γ t).2) (X ^ 2) β n hn
        (Eventually.of_forall (fun _ => monicFromCoefficients_natDegree n _))
        (fun j => hder j β hβ) (hγ β hβ).snd
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem source_trajectories_eq_of_eq_at (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ ψ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hψ : ∀ β ∈ U, HasDerivAt ψ ((deformationQuotient (F β)).eval (ψ β)) β)
    (β₀ : ℂ) (hβ₀ : β₀ ∈ U) (heq : φ β₀ = ψ β₀) : EqOn φ ψ U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n (X ^ 2) (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      haeq β hβ, deformationRemainder] using! hder j β hβ
  have hφpair (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => (a t, φ t))
        (coupledTargetVectorField n (X ^ 2) (a β, φ β)) β := by
    simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq β hβ, deformationQuotient]
      using! (ha β hβ).prodMk (hφ β hβ)
  have hψpair (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => (a t, ψ t))
        (coupledTargetVectorField n (X ^ 2) (a β, ψ β)) β := by
    simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq β hβ, deformationQuotient]
      using! (ha β hβ).prodMk (hψ β hβ)
  have H := holomorphic_ode_unique_at (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (X ^ 2))
    (fun t => (a t, φ t)) (fun t => (a t, ψ t)) U hU hUc β₀ hβ₀ hφpair hψpair
    (by rw [heq])
  intro β hβ
  exact congrArg Prod.snd (H hβ)
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem mobius_denominator_norm_lower_general (β v : ℂ) (r : ℝ) (hβ : ‖β‖ ≤ r) :
    1 - r * ‖v‖ ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hβ (norm_nonneg v)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith
theorem mobius_norm_bound_general (β v : ℂ) (r : ℝ) (hr : r * ‖v‖ < 1)
    (hβ : ‖β‖ ≤ r) : ‖mobius β v‖ ≤ ‖v‖ / (1 - r * ‖v‖) := by
  have hd := mobius_denominator_norm_lower_general β v r hβ
  simp only [mobius, norm_div]
  exact div_le_div₀ (norm_nonneg v) le_rfl (by linarith) hd
theorem exists_coupled_mobius_flow_on_ball (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖p.eval z‖ < 1) :
    ∃ γ : ℂ → (Fin n → ℂ) × ℂ, γ 0 = (Polynomial.toFn n p, z) ∧
      ∀ β ∈ ball (0 : ℂ) R, HasDerivAt γ (coupledTargetVectorField n (X ^ 2) (γ β)) β := by
  have hpcoeff := monicFromCoefficients_toFn_of_degree p n hp hd
  obtain ⟨B, hB⟩ := exists_mobius_flow_coefficient_bound n hn R hR1
  let C : ℝ := ‖p.eval z‖ / (1 - R * ‖p.eval z‖)
  apply exists_holomorphic_ode_on_ball_of_bound (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (X ^ 2)) (Polynomial.toFn n p, z)
    R (max B (B + C + 1)) hR
  intro r hr hrR γ hγ0 hγ
  let F : ℂ → ℂ[X] := fun β => monicFromCoefficients n (γ β).1
  have hF0 : F 0 = p := by simp only [F, hγ0, hpcoeff]
  have hφ0 : (γ 0).2 = z := by simp only [hγ0]
  obtain ⟨hcen, hder, heval⟩ := coupled_mobius_flow_properties n hn γ r hr hγ
    (by simpa only [hγ0, hpcoeff])
  have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) :=
    ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcen β hβ⟩
  have hcoef := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (mem_ball_self hr) hF hder (by simpa only [hF0])
    ((ball_subset_ball hrR).trans ball_subset_closedBall)
  have hid := riccati_solution_eq_mobius (fun t => (F t).eval (γ t).2) (p.eval z) r hr
    heval (by simp only [hF0, hφ0]) (by
      intro β hβ
      have hb : ‖β‖ ≤ R := (show ‖β‖ < r by simpa using hβ).le.trans hrR
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖p.eval z‖)
        (mobius_denominator_norm_lower_general β (p.eval z) R hb)))
  intro β hβ
  have haB : ‖(γ β).1‖ ≤ B := by simpa only [F, toFn_monicFromCoefficients] using hcoef β hβ
  have hvB : ‖(F β).eval (γ β).2‖ ≤ C := by
    have he : (F β).eval (γ β).2 = mobius β (p.eval z) := hid hβ
    rw [he]
    exact mobius_norm_bound_general β (p.eval z) R hz
      ((show ‖β‖ < r by simpa using hβ).le.trans hrR)
  apply norm_prod_le_iff.mpr
  refine ⟨haB.trans (le_max_left _ _), ?_⟩
  exact (norm_source_le_coefficients_eval n (by omega) (γ β).1 (γ β).2).trans
    ((add_le_add (add_le_add haB hvB) le_rfl).trans (le_max_right _ _))
theorem mobius_source_trajectory_on_ball (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    ∃ φ : ℂ → ℂ, φ 0 = z ∧
      (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
      (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  obtain ⟨γ, hγ0, hγ⟩ := exists_coupled_mobius_flow_on_ball n hn (F 0)
    (hF 0 h0).1 (hF 0 h0).2.1 (hF 0 h0).2.2 hcv R hR hR1 z hz
  let H : ℂ → ℂ[X] := fun β => monicFromCoefficients n (γ β).1
  have hH0 : H 0 = F 0 := by
    simp only [H, hγ0]
    exact monicFromCoefficients_toFn_of_degree (F 0) n (hF 0 h0).1 (hF 0 h0).2.1
  obtain ⟨_, hdH, hval⟩ := coupled_mobius_flow_properties n hn γ R hR hγ
    (by change IsCentered (H 0); rw [hH0]; exact (hF 0 h0).2.2)
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H (ball (0 : ℂ) R)
    isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
    (fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩)
    (fun _ _ => ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder j β (hsub hβ))
    (by simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder, H] using hdH) hH0.symm
  have hid := riccati_solution_eq_mobius (fun t => (H t).eval (γ t).2) ((F 0).eval z) R
    hR hval (by simp only [hH0, hγ0]) (by
      intro β hβ
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
        (mobius_denominator_norm_lower_general β ((F 0).eval z) R
          (show ‖β‖ < R by simpa using hβ).le)))
  refine ⟨fun β => (γ β).2, by simp only [hγ0], ?_, ?_⟩
  · intro β hβ
    have Hder : HasDerivAt (fun t => (γ t).2)
        ((deformationQuotient (H β)).eval (γ β).2) β := by
      simpa only [coupledTargetVectorField, pow_comp, X_comp, deformationQuotient, H]
        using (show HasDerivAt (fun t => (γ t).2)
          (coupledTargetVectorField n (X ^ 2) (γ β)).2 β from (hγ β hβ).snd)
    rwa [← heq hβ] at Hder
  · intro β hβ
    rw [heq hβ]
    exact hid hβ
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
theorem holomorphic_ode_stability (V : E → E) (f g : ℂ → E)
    (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
    (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ‖f β - g β‖ ≤ ‖f 0 - g 0‖ * Real.exp (‖β‖ * L) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * β ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right] at hβ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg β) ht.2).trans_lt hβ
  let u : ℝ → E := fun t => f ((t : ℂ) * β) - g ((t : ℂ) * β)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u (β • (V (f ((t : ℂ) * β)) - V (g ((t : ℂ) * β)))) t := by
    have htder : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
        using Complex.ofRealCLM.hasDerivAt.mul_const β
    simpa only [Function.comp_def, u] using!
      ((hf _ (hpath t ht)).sub (hg _ (hpath t ht))).scomp t htder
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (δ := ‖f 0 - g 0‖) (K := ‖β‖ * L) (ε := 0)
    (by simp [u]) (by
      intro t ht
      rw [norm_smul]
      have H := mul_le_mul_of_nonneg_left (hL _ (hpath t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
      simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
  simpa only [u, Complex.ofReal_one, one_mul, sub_zero, mul_one, gronwallBound_ε0] using H
theorem holomorphic_ode_reverse_stability (V : E → E) (f g : ℂ → E)
    (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
    (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ‖f 0 - g 0‖ ≤ ‖f β - g β‖ * Real.exp (‖β‖ * L) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - (t : ℂ)) * β ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right] at hβ ⊢
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
    exact (mul_le_of_le_one_left (norm_nonneg β) (by linarith [ht.1] : 1 - t ≤ 1)).trans_lt hβ
  let u : ℝ → E := fun t => f ((1 - (t : ℂ)) * β) - g ((1 - (t : ℂ)) * β)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u ((-β) •
        (V (f ((1 - (t : ℂ)) * β)) - V (g ((1 - (t : ℂ)) * β)))) t := by
    have htder : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) * β) (-β) t := by
      simpa only [Pi.sub_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
        zero_sub, neg_mul, one_mul]
        using! ((hasDerivAt_const t (1 : ℂ)).sub Complex.ofRealCLM.hasDerivAt).mul_const β
    simpa only [Function.comp_def, u] using!
      ((hf _ (hpath t ht)).sub (hg _ (hpath t ht))).scomp t htder
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (δ := ‖f β - g β‖) (K := ‖β‖ * L) (ε := 0)
    (by simp [u]) (by
      intro t ht
      rw [norm_smul, norm_neg]
      have H := mul_le_mul_of_nonneg_left (hL _ (hpath t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
      simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
  simpa only [u, Complex.ofReal_one, sub_self, zero_mul, sub_zero, mul_one,
    gronwallBound_ε0] using H
variable [CompleteSpace E] [ProperSpace E]
theorem exists_lipschitz_bound_on_bounded_states (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (B : ℝ) :
    ∃ L ≥ (0 : ℝ), ∀ x y : E, ‖x‖ ≤ B → ‖y‖ ≤ B →
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (subset_univ _))
  refine ⟨max L₀ 0, le_max_right _ _, ?_⟩
  intro x y hx hy
  exact (convex_closedBall (0 : E) B).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hV z (mem_univ _)).differentiableAt)
    (fun z hz => (hL₀ z hz).trans (le_max_left _ _))
    (by simpa using hy) (by simpa using hx)
end EHP
end
section
open Polynomial Metric Set
open scoped NNReal
namespace EHP
theorem coupled_of_polynomial_source_flows (n : ℕ) (F : ℂ → ℂ[X])
    (φ : ℂ → ℂ) (β : ℂ) (hF : (F β).Monic) (hd : (F β).natDegree = n)
    (hder : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    HasDerivAt (fun t => (Polynomial.toFn n (F t), φ t))
      (coupledTargetVectorField n (X ^ 2) (Polynomial.toFn n (F β), φ β)) β := by
  have haeq := monicFromCoefficients_toFn_of_degree (F β) n hF hd
  have ha : HasDerivAt (fun t => Polynomial.toFn n (F t))
      (targetVectorField n (X ^ 2) (Polynomial.toFn n (F β))) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      haeq, deformationRemainder] using! hder j
  simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq, deformationQuotient]
    using! ha.prodMk hφ
theorem source_family_bilipschitz (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (Φ β) {z | R * ‖(F 0).eval z‖ < 1} ∧
      ∀ z w : ℂ, R * ‖(F 0).eval z‖ < 1 → R * ‖(F 0).eval w‖ < 1 →
        ‖z - w‖ ≤ K * ‖Φ β z - Φ β w‖ := by
  obtain ⟨r, hβr, hrR⟩ := exists_between (show ‖β‖ < R by simpa using hβ)
  have hr : 0 < r := (norm_nonneg β).trans_lt hβr
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  let a : ℂ → Fin n → ℂ := fun t => Polynomial.toFn n (F t)
  have ha (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      ContinuousAt a t := by
    apply continuousAt_pi.mpr
    intro j
    exact (hder j t ht).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (fun t ht => (ha t (hsub ht)).continuousWithinAt)
  let C : ℝ := 1 / (R - r)
  let D : ℝ := max B (B + C + 1)
  let γ : ℂ → ℂ → (Fin n → ℂ) × ℂ := fun z t => (a t, Φ t z)
  have hγ (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) r) :
      HasDerivAt (γ z) (coupledTargetVectorField n (X ^ 2) (γ z t)) t := by
    have htR := (ball_subset_ball hrR.le) ht
    exact coupled_of_polynomial_source_flows n F (fun t => Φ t z) t
      (hF t htR).1 (hF t htR).2 (fun j => hder j t htR) (hΦ z hz t htR)
  have hbound (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) r) : ‖γ z t‖ ≤ D := by
    have htR := (ball_subset_ball hrR.le) ht
    have haB : ‖a t‖ ≤ B := hB t (ball_subset_closedBall ht)
    have hv : r * ‖(F 0).eval z‖ < 1 :=
      (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
    have hval : ‖(F t).eval (Φ t z)‖ ≤ C := by
      rw [hcomp z hz t htR]
      refine (mobius_norm_bound_general t ((F 0).eval z) r hv
        (show ‖t‖ < r by simpa using ht).le).trans ?_
      dsimp [C]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    have hrecon := monicFromCoefficients_toFn_of_degree (F t) n (hF t htR).1 (hF t htR).2
    have hzB : ‖Φ t z‖ ≤ B + C + 1 := by
      have H := norm_source_le_coefficients_eval n (by omega) (a t) (Φ t z)
      change ‖Φ t z‖ ≤ ‖a t‖ + ‖(monicFromCoefficients n (a t)).eval (Φ t z)‖ + 1 at H
      rw [show monicFromCoefficients n (a t) = F t from hrecon] at H
      exact H.trans (add_le_add (add_le_add haB hval) le_rfl)
    exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states
    (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (X ^ 2)) D
  have Hnorm (z w t : ℂ) : ‖γ z t - γ w t‖ = ‖Φ t z - Φ t w‖ := by
    simp only [γ, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  refine ⟨⟨Real.exp (‖β‖ * L), (Real.exp_pos _).le⟩, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have H := holomorphic_ode_stability (coupledTargetVectorField n (X ^ 2))
      (γ z) (γ w) r L (hγ z hz) (hγ w hw)
      (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β (by simpa using hβr)
    rw [Hnorm z w β, Hnorm z w 0, hΦ0 z hz, hΦ0 w hw] at H
    simp only [dist_eq_norm]
    change ‖Φ β z - Φ β w‖ ≤ Real.exp (‖β‖ * L) * ‖z - w‖
    simpa only [mul_comm] using H
  · intro z w hz hw
    have H := holomorphic_ode_reverse_stability (coupledTargetVectorField n (X ^ 2))
      (γ z) (γ w) r L (hγ z hz) (hγ w hw)
      (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β (by simpa using hβr)
    rw [Hnorm z w β, Hnorm z w 0, hΦ0 z hz, hΦ0 w hw] at H
    change ‖z - w‖ ≤ Real.exp (‖β‖ * L) * ‖Φ β z - Φ β w‖
    simpa only [mul_comm] using H
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem source_family_uniform_state_bound (n : ℕ) (hn : 1 ≤ n)
    (F : ℂ → ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hcoeff : ContinuousOn (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) R))
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
    ∃ D : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 →
      ‖(Polynomial.toFn n (F β), Φ β z)‖ ≤ D := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hcoeff.mono hsub)
  let C : ℝ := 1 / (R - r)
  refine ⟨max B (B + C + 1), ?_⟩
  intro β hβ z hz
  have hβR := hsub hβ
  have haB := hB β hβ
  have hv : r * ‖(F 0).eval z‖ < 1 :=
    (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
  have hval : ‖(F β).eval (Φ β z)‖ ≤ C := by
    rw [hcomp z hz β hβR]
    refine (mobius_norm_bound_general β ((F 0).eval z) r hv
      (by simpa using hβ)).trans ?_
    dsimp [C]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hzB : ‖Φ β z‖ ≤ B + C + 1 := by
    have H := norm_source_le_coefficients_eval n (by omega) (Polynomial.toFn n (F β)) (Φ β z)
    rw [monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] at H
    exact H.trans (add_le_add (add_le_add haB hval) le_rfl)
  exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
theorem source_velocity_uniform_bound (n : ℕ) (hn : 1 ≤ n)
    (F : ℂ → ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hcoeff : ContinuousOn (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) R))
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
    ∃ B : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 →
      ‖(deformationQuotient (F β)).eval (Φ β z)‖ ≤ B := by
  obtain ⟨D, hD⟩ := source_family_uniform_state_bound n hn F R r hrR Φ hF hcoeff hcomp
  have ha := analytic_targetQuotient_eval n (by omega) (X ^ 2)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : (Fin n → ℂ) × ℂ) D).exists_bound_of_continuousOn
    (ha.continuousOn.mono (subset_univ _))
  refine ⟨B, ?_⟩
  intro β hβ z hz
  have hβR := closedBall_subset_ball hrR hβ
  have H := hB (Polynomial.toFn n (F β), Φ β z) (by simpa using hD β hβ z hz)
  simpa only [pow_comp, X_comp, deformationQuotient,
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] using H
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology NNReal
namespace EHP
theorem analyticOnNhd_of_continuous_differentiable_off_countable
    (f : ℂ → ℂ) (U S : Set ℂ) (hU : IsOpen U) (hS : S.Countable)
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U \ S, DifferentiableAt ℂ f z) :
    AnalyticOnNhd ℂ f U := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (R := ⟨r, hr.le⟩) hS (hc.mono hsub)
    (fun w hw => hd w ⟨hsub (ball_subset_closedBall hw.1), hw.2⟩) hr).analyticAt
theorem analytic_polynomial_lift (P : ℂ[X]) (hn : 0 < P.natDegree)
    (f g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) (hg : AnalyticOnNhd ℂ g U)
    (hcomp : ∀ z ∈ U, P.eval (f z) = g z) : AnalyticOnNhd ℂ f U := by
  let S : Set ℂ := {z | z ∈ U ∧ P.derivative.eval (f z) = 0}
  have hcrit : {w : ℂ | P.derivative.eval w = 0}.Finite := by
    simpa only [IsRoot] using
      finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : P.derivative ≠ 0)
  have hS : S.Finite := hcrit.of_injOn (fun z hz => hz.2)
    (hinj.mono (fun z hz => hz.1))
  apply analyticOnNhd_of_continuous_differentiable_off_countable f U S hU hS.countable hf
  intro z hz
  have hne : P.derivative.eval (f z) ≠ 0 := fun H => hz.2 ⟨hz.1, H⟩
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) hne
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz.1]
    exact (hp.to_localInverse hne).hasDerivAt.differentiableAt
  have hce : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz.1)).tendsto.eventually
      (hp.eventually_left_inverse hne)
    filter_upwards [H, hU.mem_nhds hz.1] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact (hinv.comp z (hg z hz.1).differentiableAt).congr_of_eventuallyEq hce
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem exists_univalent_source_flow_on_ball (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ Φ : ℂ → ℂ → ℂ,
      (∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z) ∧
      (∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β) ∧
      (∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        (F β).eval (Φ β z) = mobius β ((F 0).eval z)) ∧
      (∀ β ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) ∧
      (∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) := by
  classical
  have hex (z : ℂ) : ∃ φ : ℂ → ℂ, R * ‖(F 0).eval z‖ < 1 →
      φ 0 = z ∧
      (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
      (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
    by_cases hz : R * ‖(F 0).eval z‖ < 1
    · obtain ⟨φ, hφ⟩ := mobius_source_trajectory_on_ball n hn F hF hder hcv R hR hR1 z hz
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ => z, fun H => (hz H).elim⟩
  choose φ hφ using hex
  let Φ : ℂ → ℂ → ℂ := fun β z => φ z β
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩
  have hder' := fun j β hβ => hder j β (hsub hβ)
  have hinj (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
      InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1} := by
    intro z hz w hw heq
    have H := source_trajectories_eq_of_eq_at n hn F (φ z) (φ w) (ball (0 : ℂ) R)
      isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hF' hder'
      (hφ z hz).2.1 (hφ w hw).2.1 β hβ heq
    simpa only [(hφ z hz).1, (hφ w hw).1] using H (mem_ball_self hR)
  refine ⟨Φ, fun z hz => (hφ z hz).1, fun z hz => (hφ z hz).2.1,
    fun z hz => (hφ z hz).2.2, ?_, hinj⟩
  intro β hβ
  obtain ⟨K, hK, _⟩ := source_family_bilipschitz n hn F R hR Φ hF' hder'
    (fun z hz => (hφ z hz).1) (fun z hz => (hφ z hz).2.1)
    (fun z hz => (hφ z hz).2.2) β hβ
  have hU : IsOpen {z : ℂ | R * ‖(F 0).eval z‖ < 1} :=
    isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
  apply analytic_polynomial_lift (F β) (by rw [(hF' β hβ).2]; omega)
    (Φ β) (fun z => mobius β ((F 0).eval z)) _ hU hK.continuousOn (hinj β hβ)
    ?_ (fun z hz => (hφ z hz).2.2 β hβ)
  intro z hz
  change R * ‖(F 0).eval z‖ < 1 at hz
  have hpole : 1 - β * (F 0).eval z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
      (mobius_denominator_norm_lower_general β ((F 0).eval z) R
        (show ‖β‖ < R by simpa using hβ).le))
  exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)).div
    (analyticAt_const.sub (analyticAt_const.mul
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)))) hpole
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem fiber_rootMultiplicity_eq (p : ℂ[X]) (hn : 0 < p.natDegree) (z v : ℂ)
    (hz : p.eval z = v) :
    (p - C v).rootMultiplicity z = p.derivative.rootMultiplicity z + 1 := by
  have hroot : (p - C v).IsRoot z := by simp only [IsRoot, eval_sub, eval_C, hz, sub_self]
  have hpos := (rootMultiplicity_pos (fiber_polynomial_ne_zero p hn v)).mpr hroot
  have H := derivative_rootMultiplicity_of_root hroot
  simp only [derivative_sub, derivative_C, sub_zero] at H
  omega
theorem mobius_source_fiber_roots (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (v : ℂ) (hv : R * ‖v‖ < 1) :
    (F 0 - C v).roots.map (Φ β) = (F β - C (mobius β v)).roots := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hdeg₀ : 0 < (F 0).natDegree := by rw [(hF 0 h0).2]; omega
  have hdegβ : 0 < (F β).natDegree := by rw [(hF β hβ).2]; omega
  have hroot (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : (F 0).eval z = v := by
    have H := (mem_roots (fiber_polynomial_ne_zero (F 0) hdeg₀ v)).mp hz
    simpa only [IsRoot, eval_sub, eval_C, sub_eq_zero] using H
  have hdom (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : R * ‖(F 0).eval z‖ < 1 := by
    rw [hroot z hz]
    exact hv
  apply roots_map_of_multiplicity_bounds
  · rw [natDegree_sub_C, natDegree_sub_C, (hF 0 h0).2, (hF β hβ).2]
  · exact (hinj β hβ).mono (fun z hz => hdom z hz)
  · intro z hz
    have heval : (F β).eval (Φ β z) = mobius β v := by
      rw [hcomp z (hdom z hz) β hβ, hroot z hz]
    rw [fiber_rootMultiplicity_eq (F 0) hdeg₀ z v (hroot z hz),
      fiber_rootMultiplicity_eq (F β) hdegβ (Φ β z) (mobius β v) heval]
    have H := critical_multiplicity_along_source_trajectory n hn F (fun t => Φ t z)
      (ball (0 : ℂ) R) isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected h0
      hF hder (hΦ z (hdom z hz)) β hβ
    rw [hΦ0 z (hdom z hz)] at H
    omega
theorem image_fiber_of_roots_map (p q : ℂ[X]) (hp : 0 < p.natDegree)
    (hq : 0 < q.natDegree) (φ : ℂ → ℂ) (v w : ℂ)
    (hmap : (p - C v).roots.map φ = (q - C w).roots) :
    φ '' {z | p.eval z = v} = {z | q.eval z = w} := by
  ext y
  have hp' := fiber_polynomial_ne_zero p hp v
  have hq' := fiber_polynomial_ne_zero q hq w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzroot : z ∈ (p - C v).roots := (mem_roots hp').mpr (by simpa [IsRoot, sub_eq_zero] using hz)
    have hyroot : φ z ∈ (q - C w).roots := hmap ▸ Multiset.mem_map_of_mem φ hzroot
    simpa only [mem_setOf_eq, IsRoot, eval_sub, eval_C, sub_eq_zero] using (mem_roots hq').mp hyroot
  · intro hy
    have hyroot : y ∈ (q - C w).roots := (mem_roots hq').mpr (by simpa [IsRoot, sub_eq_zero] using hy)
    rw [← hmap] at hyroot
    obtain ⟨z, hz, hzy⟩ := Multiset.mem_map.mp hyroot
    refine ⟨z, ?_, hzy⟩
    simpa only [mem_setOf_eq, IsRoot, eval_sub, eval_C, sub_eq_zero] using (mem_roots hp').mp hz
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology NNReal
namespace EHP
theorem derivative_ne_zero_of_lower_lipschitz (f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (K : ℝ) (z d : ℂ) (hz : z ∈ U) (hd : HasDerivAt f d z)
    (hlower : ∀ w ∈ U, ‖w - z‖ ≤ K * ‖f w - f z‖) : d ≠ 0 := by
  have H : 1 ≤ K * ‖d‖ := by
    apply ge_of_tendsto (hd.tendsto_slope.norm.const_mul K)
    filter_upwards [show U ∈ 𝓝[≠] z from nhdsWithin_le_nhds (hU.mem_nhds hz),
      self_mem_nhdsWithin] with w hw hwz
    have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    rw [slope_def_field, norm_div, ← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    simpa only [one_mul] using hlower w hw
  intro hd0
  simp only [hd0, norm_zero, mul_zero] at H
  linarith
theorem source_family_derivative_ne_zero (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
    deriv (Φ β) z ≠ 0 := by
  obtain ⟨K, _, hlow⟩ := source_family_bilipschitz n hn F R hR Φ hF hder hΦ0 hΦ hcomp β hβ
  apply derivative_ne_zero_of_lower_lipschitz (Φ β) {z | R * ‖(F 0).eval z‖ < 1}
    (isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const)
    K z (deriv (Φ β) z) hz (hanalytic β hβ z hz).differentiableAt.hasDerivAt
  exact fun w hw => hlow w z hw hz
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem source_jacobian_hasDerivAt (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
    HasDerivAt (fun t => deriv (Φ t) z)
      ((deformationQuotient (F β)).derivative.eval (Φ β z) * deriv (Φ β) z) β := by
  let U := ball (0 : ℂ) R
  let V := {z | R * ‖(F 0).eval z‖ < 1}
  let g : ℂ → ℂ → ℂ := fun t w => (deformationQuotient (F t)).eval (Φ t w)
  have hU : IsOpen U := isOpen_ball
  have hV : IsOpen V := isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
  have hg (t : ℂ) (ht : t ∈ U) : AnalyticOnNhd ℂ (g t) V := by
    exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (deformationQuotient (F t))).comp
      (han t ht) (mapsTo_univ _ _)
  have hcoeff : ContinuousOn (fun t => Polynomial.toFn n (F t)) U := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hder j t ht).continuousAt
  have hb (t : ℂ) (ht : t ∈ U) :
      ∃ s ∈ 𝓝 t, ∃ B : ℝ, ∀ u ∈ s, ∀ w ∈ V, ‖g u w‖ ≤ B := by
    obtain ⟨r, htr, hrR⟩ := exists_between (show ‖t‖ < R by simpa [U] using ht)
    obtain ⟨B, hB⟩ := source_velocity_uniform_bound n (by omega) F R r hrR Φ hF hcoeff hcomp
    refine ⟨ball (0 : ℂ) r, isOpen_ball.mem_nhds (by simpa using htr), B, ?_⟩
    exact fun u hu w hw => hB u (ball_subset_closedBall hu) w hw
  have H := parameter_derivative_of_spatial_derivative Φ g U V hU hV han hg
    (fun t ht w hw => hΦ w hw t ht) hb β z hβ hz
  have hgder := ((deformationQuotient (F β)).hasDerivAt (Φ β z)).comp z
    (han β hβ z hz).differentiableAt.hasDerivAt
  simpa only [show deriv (g β) z =
    (deformationQuotient (F β)).derivative.eval (Φ β z) * deriv (Φ β) z from hgder.deriv] using H
theorem source_jacobian_analyticOnNhd (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    AnalyticOnNhd ℂ (fun t => deriv (Φ t) z) (ball (0 : ℂ) R) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro β hβ
  exact (source_jacobian_hasDerivAt n hn F R Φ hF hder hΦ hcomp han β z hβ hz
    ).differentiableAt.differentiableWithinAt
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]
theorem exists_source_jacobian_square_root (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R,
        H β ^ 2 = deriv (Φ β) z ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖deriv (Φ β) z‖ := by
  apply exists_normalized_analytic_square_root (fun β => deriv (Φ β) z) R hR
    (source_jacobian_analyticOnNhd n hn F R Φ hF hder hΦ hcomp han z hz)
    (fun β hβ => source_family_derivative_ne_zero n hn F R hR Φ hF hder hΦ0 hΦ hcomp han β z hβ hz)
  have hV : IsOpen {w | R * ‖(F 0).eval w‖ < 1} :=
    isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
  have he : Φ 0 =ᶠ[𝓝 z] fun w => w := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact hΦ0 w hw
  simpa only [deriv_id''] using he.deriv_eq
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators
end
section
open Polynomial Metric Set Filter
open scoped Topology Real BigOperators
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real
end
section
open Polynomial Filter Set
open scoped Topology
end
section
open Polynomial Filter Set Metric
open scoped Topology Classical
end
section
open Metric Set Filter
open scoped Topology
end
section
open Polynomial Metric Set Filter Complex
open scoped Topology
end
section
open Polynomial Metric Set Filter Complex
open scoped Topology
end
section
open Polynomial MeasureTheory Set Metric Filter Complex
open scoped Topology ENNReal
end
section
open Polynomial Filter Set Metric
open scoped Topology
end
section
open Polynomial Filter
open scoped Topology
end
section
open Polynomial MeasureTheory Set Filter Complex
open scoped Topology ENNReal
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
end
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal
end
section
open MeasureTheory Filter
open scoped ENNReal
end
section
open Polynomial MeasureTheory Set Filter Metric
open scoped Topology ENNReal
end
section
open Polynomial Filter Set MeasureTheory
open scoped Topology ENNReal Classical
end
section
open Polynomial
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Pointwise
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology
end
section
open Set MeasureTheory
open scoped ENNReal NNReal Classical
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal Classical
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal NNReal
end
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical
end
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction
end
section
open Filter MeasureTheory
open scoped Topology ENNReal
end
section
open Polynomial Filter Finset
open scoped Topology BigOperators
end
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical
end
section
open Filter Set
open scoped Topology BigOperators ENNReal
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real BigOperators
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem deformationQuotient_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (deformationQuotient p).natDegree = p.natDegree + 1 := by
  have hpd : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  have hl : p.derivative.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpd
  rw [deformationQuotient, div_def, natDegree_C_mul (inv_ne_zero hl),
    natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hpd),
    natDegree_mul_C (inv_ne_zero hl), natDegree_pow, natDegree_derivative]
  omega
theorem deformationQuotient_leadingCoeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    (deformationQuotient p).leadingCoeff = (p.natDegree : ℂ)⁻¹ := by
  have hd : p.derivative.degree ≤ (p ^ 2).degree := by
    apply (degree_lt_degree ?_).le
    rw [natDegree_derivative, natDegree_pow]
    omega
  rw [deformationQuotient, leadingCoeff_div hd, leadingCoeff_pow, hp.leadingCoeff,
    leadingCoeff_derivative, hp.leadingCoeff, one_pow, one_mul, one_div]
end EHP
end
section
open Polynomial Set
namespace EHP
theorem analytic_targetQuotient_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative).coeff j)
      univ := by
  have H := AnalyticOnNhd.eval_mvPolynomial ((universalTargetQuotient n G).coeff j)
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetQuotient_specialize n hn G a)
  simpa only [coeff_map] using he.symm
theorem deformationQuotient_coeff_analytic (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n)
    (hFa : ∀ j, AnalyticOnNhd ℂ (fun t => (F t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (deformationQuotient (F t)).coeff j) U := by
  let a : ℂ → Fin n → ℂ := fun t => Polynomial.toFn n (F t)
  have ha : AnalyticOnNhd ℂ a U := AnalyticOnNhd.pi (fun i => hFa i)
  have H := (analytic_targetQuotient_coeff n hn (X ^ 2) j).comp ha (mapsTo_univ _ _)
  apply AnalyticOnNhd.congr hU H
  intro t ht
  have he := monicFromCoefficients_toFn_of_degree (F t) n (hF t ht).1 (hF t ht).2
  change (((X ^ 2).comp (monicFromCoefficients n (Polynomial.toFn n (F t)))) /
    (monicFromCoefficients n (Polynomial.toFn n (F t))).derivative).coeff j = _
  simp only [he, pow_comp, X_comp, deformationQuotient]
theorem deformationQuotient_family_degree (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
    (deformationQuotient (F t)).natDegree = n + 1 := by
  rw [deformationQuotient_natDegree _ (by rw [(hF t ht).2]; exact hn), (hF t ht).2]
theorem deformationQuotient_family_top_coeff (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
    (deformationQuotient (F t)).coeff (n + 1) = (n : ℂ)⁻¹ := by
  rw [← deformationQuotient_family_degree n hn F U hF t ht, coeff_natDegree,
    deformationQuotient_leadingCoeff _ (hF t ht).1 (by rw [(hF t ht).2]; exact hn),
    (hF t ht).2]
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
def polynomialFamilyDeriv (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (N + 1), monomial j (deriv (fun u => (P u).coeff j) t)
theorem polynomialFamilyDeriv_coeff (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) (j : ℕ) :
    (polynomialFamilyDeriv N P t).coeff j =
      if j ≤ N then deriv (fun u => (P u).coeff j) t else 0 := by
  classical
  simp [polynomialFamilyDeriv, coeff_sum, coeff_monomial, Nat.lt_succ_iff]
theorem polynomialFamilyDeriv_natDegree (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) :
    (polynomialFamilyDeriv N P t).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by simpa only [Finset.mem_range,
    Nat.lt_succ_iff] using hj)
theorem polynomialFamilyDeriv_analytic (N : ℕ) (P : ℂ → ℂ[X]) (U : Set ℂ)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (polynomialFamilyDeriv N P t).coeff j) U := by
  simp only [polynomialFamilyDeriv_coeff]
  split_ifs
  · exact (hP j).deriv
  · exact analyticOnNhd_const
theorem polynomialFamilyDeriv_hasDerivAt (N : ℕ) (P : ℂ → ℂ[X])
    (U : Set ℂ) (hU : IsOpen U)
    (hdeg : ∀ t ∈ U, (P t).natDegree ≤ N)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (t : ℂ) (ht : t ∈ U) (j : ℕ) :
    HasDerivAt (fun u => (P u).coeff j) (polynomialFamilyDeriv N P t |>.coeff j) t := by
  rw [polynomialFamilyDeriv_coeff]
  split_ifs with hj
  · exact (hP j t ht).differentiableAt.hasDerivAt
  · apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds ht] with u hu
    exact coeff_eq_zero_of_natDegree_lt ((hdeg u hu).trans_lt (by omega))
theorem polynomialFamilyDeriv_eval_hasDerivAt (N : ℕ) (P : ℂ → ℂ[X])
    (U : Set ℂ) (hU : IsOpen U)
    (hdeg : ∀ t ∈ U, (P t).natDegree ≤ N)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (φ : ℂ → ℂ) (φ' t : ℂ) (ht : t ∈ U) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun u => (P u).eval (φ u))
      ((polynomialFamilyDeriv N P t).eval (φ t) +
        (P t).derivative.eval (φ t) * φ') t := by
  apply polynomial_family_eval_hasDerivAt P (polynomialFamilyDeriv N P t)
    φ φ' t (N + 1)
  · filter_upwards [hU.mem_nhds ht] with u hu
    exact Nat.lt_succ_of_le (hdeg u hu)
  · exact Nat.lt_succ_of_le (polynomialFamilyDeriv_natDegree N P t)
  · intro j _
    exact polynomialFamilyDeriv_hasDerivAt N P U hU hdeg hP t ht j
  · exact hφ
end EHP
end
section
open Polynomial Set
namespace EHP
def sourceSqrtTransport (Q P : ℂ[X]) : ℂ[X] :=
  Q * P.derivative + C (1 / 2 : ℂ) * Q.derivative * P
theorem sourceSqrtTransport_natDegree (Q P : ℂ[X]) (n m : ℕ)
    (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
    (sourceSqrtTransport Q P).natDegree ≤ n + m := by
  have hQ' : Q.derivative.natDegree ≤ n := by
    have H := natDegree_derivative_le Q
    omega
  apply natDegree_add_le_of_degree_le
  · by_cases hm : m = 0
    · subst m
      rw [eq_C_of_natDegree_le_zero hP, derivative_C, mul_zero, natDegree_zero]
      omega
    · have H := natDegree_mul_le (p := Q) (q := P.derivative)
      have H' := natDegree_derivative_le P
      omega
  · exact (natDegree_mul_le (p := C (1 / 2 : ℂ) * Q.derivative) (q := P)).trans
      (by simpa only [natDegree_C_mul (by norm_num : (1 / 2 : ℂ) ≠ 0)] using
        Nat.add_le_add hQ' hP)
theorem sourceSqrtTransport_coeff (Q P : ℂ[X]) (n m : ℕ)
    (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
    (sourceSqrtTransport Q P).coeff (n + m) =
      Q.coeff (n + 1) * P.coeff m * ((m : ℂ) + ((n : ℂ) + 1) / 2) := by
  have hfirst : (Q * P.derivative).coeff (n + m) =
      Q.coeff (n + 1) * (P.coeff m * (m : ℂ)) := by
    by_cases hm : m = 0
    · subst m
      rw [eq_C_of_natDegree_le_zero hP, derivative_C]
      simp
    · have hPd : P.derivative.natDegree ≤ m - 1 :=
        (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
      rw [show n + m = (n + 1) + (m - 1) by omega,
        coeff_mul_add_eq_of_natDegree_le hQ hPd, coeff_derivative,
        Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have hmcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      rw [hmcast]
  have hQ' : Q.derivative.natDegree ≤ n := by
    have H := natDegree_derivative_le Q
    omega
  rw [sourceSqrtTransport, coeff_add, hfirst, mul_assoc, coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le hQ' hP, coeff_derivative]
  push_cast
  ring
theorem polynomialFamily_mul_analytic (P Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (P t * Q t).coeff j) U := by
  simp only [coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ (fun k _ => (hP k.1).mul (hQ k.2))
theorem polynomialFamily_derivative_analytic (P : ℂ → ℂ[X]) (U : Set ℂ)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (P t).derivative.coeff j) U := by
  simp only [coeff_derivative]
  exact (hP (j + 1)).mul analyticOnNhd_const
theorem sourceSqrtTransport_analytic (Q P : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (sourceSqrtTransport (Q t) (P t)).coeff j) U := by
  have hPd := polynomialFamily_derivative_analytic P U hP
  have hQd := polynomialFamily_derivative_analytic Q U hQ
  simp only [sourceSqrtTransport, coeff_add, mul_assoc, coeff_C_mul]
  exact (polynomialFamily_mul_analytic Q (fun t => (P t).derivative) U hQ hPd j).add
    (analyticOnNhd_const.mul
      (polynomialFamily_mul_analytic (fun t => (Q t).derivative) P U hQd hP j))
def sourceSqrtJet (n : ℕ) (Q : ℂ → ℂ[X]) : ℕ → ℂ → ℂ[X]
  | 0, _ => 1
  | k + 1, t => polynomialFamilyDeriv (n * k) (sourceSqrtJet n Q k) t +
      sourceSqrtTransport (Q t) (sourceSqrtJet n Q k t)
theorem sourceSqrtJet_natDegree (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1) (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    (sourceSqrtJet n Q k t).natDegree ≤ n * k := by
  induction k with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    apply natDegree_add_le_of_degree_le
    · exact (polynomialFamilyDeriv_natDegree (n * k) _ t).trans
        (by simp only [Nat.mul_succ]; omega)
    · simpa only [Nat.mul_succ, Nat.add_comm] using
        sourceSqrtTransport_natDegree (Q t) (sourceSqrtJet n Q k t) n (n * k) (hQ t ht) ih
theorem sourceSqrtJet_analytic (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U) (k j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (sourceSqrtJet n Q k t).coeff j) U := by
  induction k generalizing j with
  | zero => exact analyticOnNhd_const
  | succ k ih =>
    simp only [sourceSqrtJet, coeff_add]
    exact (polynomialFamilyDeriv_analytic (n * k) _ U ih j).add
      (sourceSqrtTransport_analytic Q (sourceSqrtJet n Q k) U hQ ih j)
theorem sourceSqrtJet_top_coeff (n : ℕ) (hn : 0 < n) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹)
    (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    (sourceSqrtJet n Q k t).coeff (n * k) =
      (ascPochhammer ℂ k).eval (((n : ℂ) + 1) / (2 * n)) := by
  induction k with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    have hd : (sourceSqrtJet n Q k t).natDegree ≤ n * k :=
      sourceSqrtJet_natDegree n Q U hQ k t ht
    rw [sourceSqrtJet, coeff_add,
      coeff_eq_zero_of_natDegree_lt
        ((polynomialFamilyDeriv_natDegree (n * k) _ t).trans_lt
          (by nlinarith : n * k < n * (k + 1))), zero_add,
      show n * (k + 1) = n + n * k by ring,
      sourceSqrtTransport_coeff _ _ n (n * k) (hQ t ht) hd,
      hlead t ht, ih, ascPochhammer_succ_eval]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp
    <;> ring
end EHP
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem sourceSqrtJet_iteratedDeriv (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hU : IsOpen U) (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
    (φ H : ℂ → ℂ)
    (hφ : ∀ t ∈ U, HasDerivAt φ ((Q t).eval (φ t)) t)
    (hH : ∀ t ∈ U, HasDerivAt H ((Q t).derivative.eval (φ t) / 2 * H t) t)
    (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    iteratedDeriv k H t = (sourceSqrtJet n Q k t).eval (φ t) * H t := by
  induction k generalizing t with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    have he : iteratedDeriv k H =ᶠ[𝓝 t]
        fun u => (sourceSqrtJet n Q k u).eval (φ u) * H u := by
      filter_upwards [hU.mem_nhds ht] with u hu
      exact ih u hu
    have hp := polynomialFamilyDeriv_eval_hasDerivAt (n * k) (sourceSqrtJet n Q k)
      U hU (sourceSqrtJet_natDegree n Q U hdeg k)
      (sourceSqrtJet_analytic n Q U hQ k) φ ((Q t).eval (φ t)) t ht (hφ t ht)
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (hp.mul (hH t ht)).deriv.trans (by
      simp only [sourceSqrtJet, sourceSqrtTransport, eval_add, eval_mul, eval_C]
      ring)
def sourceSqrtCoefficient (n : ℕ) (Q : ℂ → ℂ[X]) (k : ℕ) : ℂ[X] :=
  C ((k.factorial : ℂ)⁻¹) * sourceSqrtJet n Q k 0
theorem sourceSqrtCoefficient_eval (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hU : IsOpen U) (h0 : 0 ∈ U) (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
    (φ H : ℂ → ℂ) (z : ℂ) (hφ0 : φ 0 = z) (hH0 : H 0 = 1)
    (hφ : ∀ t ∈ U, HasDerivAt φ ((Q t).eval (φ t)) t)
    (hH : ∀ t ∈ U, HasDerivAt H ((Q t).derivative.eval (φ t) / 2 * H t) t)
    (k : ℕ) :
    iteratedDeriv k H 0 / (k.factorial : ℂ) = (sourceSqrtCoefficient n Q k).eval z := by
  rw [sourceSqrtJet_iteratedDeriv n Q U hU hdeg hQ φ H hφ hH k 0 h0, hφ0, hH0, mul_one]
  simp only [sourceSqrtCoefficient, eval_mul, eval_C, div_eq_mul_inv, mul_comm]
theorem ascPochhammer_complex_ofReal (k : ℕ) (a : ℝ) :
    (ascPochhammer ℂ k).eval (a : ℂ) = Complex.ofReal ((ascPochhammer ℝ k).eval a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    rfl
def modelSourceCoefficient (n k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / (2 * n)) / (k.factorial : ℝ)
theorem modelSourceCoefficient_pos (n k : ℕ) (hn : 0 < n) :
    0 < modelSourceCoefficient n k := by
  unfold modelSourceCoefficient
  exact div_pos (ascPochhammer_pos k _ (by positivity)) (by positivity)
theorem sourceSqrtCoefficient_top_coeff (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).coeff (n * k) = (modelSourceCoefficient n k : ℂ) := by
  rw [sourceSqrtCoefficient, coeff_C_mul, sourceSqrtJet_top_coeff n hn Q U hdeg hlead k 0 h0]
  have ha : ((n : ℂ) + 1) / (2 * n) = ((((n : ℝ) + 1) / (2 * n) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [ha, ascPochhammer_complex_ofReal]
  unfold modelSourceCoefficient
  push_cast
  ring
theorem sourceSqrtCoefficient_natDegree (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).natDegree = n * k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_C_mul_le _ _).trans (sourceSqrtJet_natDegree n Q U hdeg k 0 h0)
  · rw [sourceSqrtCoefficient_top_coeff n hn Q U h0 hdeg hlead k]
    exact Complex.ofReal_ne_zero.mpr (modelSourceCoefficient_pos n k hn).ne'
theorem sourceSqrtCoefficient_leadingCoeff (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).leadingCoeff = (modelSourceCoefficient n k : ℂ) := by
  rw [← coeff_natDegree, sourceSqrtCoefficient_natDegree n hn Q U h0 hdeg hlead k]
  exact sourceSqrtCoefficient_top_coeff n hn Q U h0 hdeg hlead k
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem square_root_linear_ode (J H A : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hHa : AnalyticOnNhd ℂ H U) (hpow : ∀ t ∈ U, H t ^ 2 = J t)
    (hne : ∀ t ∈ U, H t ≠ 0)
    (hJ : ∀ t ∈ U, HasDerivAt J (A t * J t) t) (t : ℂ) (ht : t ∈ U) :
    HasDerivAt H (A t / 2 * H t) t := by
  have hD := (hHa t ht).differentiableAt.hasDerivAt
  have he : (fun u => H u ^ 2) =ᶠ[𝓝 t] J := by
    filter_upwards [hU.mem_nhds ht] with u hu
    exact hpow u hu
  have hid := ((hD.pow 2).congr_of_eventuallyEq he.symm).unique (hJ t ht)
  rw [← hpow t ht] at hid
  simp only [Nat.cast_ofNat, pow_one] at hid
  have hder : deriv H t = A t / 2 * H t := by
    apply mul_left_cancel₀ (hne t ht)
    linear_combination (1 / 2 : ℂ) * hid
  rwa [hder] at hD
theorem source_square_root_coefficient (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1)
    (H : ℂ → ℂ) (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = deriv (Φ β) z) (k : ℕ) :
    iteratedDeriv k H 0 / (k.factorial : ℂ) =
      (sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z := by
  have hn0 : 0 < n := by omega
  have hFa (j : ℕ) : AnalyticOnNhd ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) from
      fun t ht => (hder j t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hQa := deformationQuotient_coeff_analytic n hn0 F _ isOpen_ball hF hFa
  have hQd (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      (deformationQuotient (F t)).natDegree ≤ n + 1 :=
    (deformationQuotient_family_degree n hn0 F _ hF t ht).le
  have hHne (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : H t ≠ 0 := by
    intro he
    have hJne := source_family_derivative_ne_zero n hn F R hR Φ
      hF hder hΦ0 hΦ hcomp han t z ht hz
    rw [← hpow t ht, he, zero_pow (by norm_num : 2 ≠ 0)] at hJne
    exact hJne rfl
  have hHd := square_root_linear_ode (fun t => deriv (Φ t) z) H
    (fun t => (deformationQuotient (F t)).derivative.eval (Φ t z)) _
    isOpen_ball hHa hpow hHne
    (fun t ht => source_jacobian_hasDerivAt n hn F R Φ hF hder hΦ hcomp han t z ht hz)
  exact sourceSqrtCoefficient_eval n (fun β => deformationQuotient (F β)) _ isOpen_ball
    (mem_ball_self hR) hQd hQa (fun t => Φ t z) H z (hΦ0 z hz) hH0
    (hΦ z hz) hHd k
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem source_flow_lemniscate_image (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    Φ β '' lemniscate (F 0) = (F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1) := by
  have hfib (v : ℂ) (hv : ‖v‖ = 1) :
      Φ β '' {z | (F 0).eval z = v} = {z | (F β).eval z = mobius β v} := by
    apply image_fiber_of_roots_map
    · rw [(hF 0 (mem_ball_self hR)).2]; omega
    · rw [(hF β hβ).2]; omega
    · exact mobius_source_fiber_roots n hn F R hR Φ hF hder hΦ0 hΦ hcomp hinj β hβ v
        (by simpa only [hv, mul_one] using hR1)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hv : ‖(F 0).eval z‖ = 1 := hz
    refine ⟨(F 0).eval z, by simpa only [mem_sphere, dist_zero_right] using hv, ?_⟩
    exact (hcomp z (by simpa only [hv, mul_one] using hR1) β hβ).symm
  · rintro ⟨v, hv, heq⟩
    have hv' : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hv
    have hw : w ∈ {z | (F β).eval z = mobius β v} := heq.symm
    rw [← hfib v hv'] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    refine ⟨z, ?_, rfl⟩
    change ‖(F 0).eval z‖ = 1
    rw [show (F 0).eval z = v from hz, hv']
theorem source_flow_length_formula (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
      ∫⁻ z in lemniscate (F 0), (‖deriv (Φ β) z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  rw [← source_flow_lemniscate_image n hn F R hR hR1 Φ hF hder hΦ0 hΦ hcomp hinj β hβ]
  have hdom (z : ℂ) (hz : z ∈ lemniscate (F 0)) : R * ‖(F 0).eval z‖ < 1 := by
    rw [show ‖(F 0).eval z‖ = 1 from hz, mul_one]
    exact hR1
  apply lemniscate_image_length (F 0) (by rw [(hF 0 (mem_ball_self hR)).2]; omega)
    (Φ β) (deriv (Φ β)) ((hinj β hβ).mono hdom)
  · intro z hz
    exact (hanalytic β hβ z (hdom z hz)).hasStrictDerivAt
  · intro z hz
    exact source_family_derivative_ne_zero n hn F R hR Φ hF hder hΦ0 hΦ hcomp
      hanalytic β z hβ (hdom z hz)
end EHP
end

section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators
namespace EHP

theorem sourceSqrtCoefficient_one (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceSqrtCoefficient n Q 1 = C (1 / 2 : ℂ) * (Q 0).derivative := by
  simp [sourceSqrtCoefficient, sourceSqrtJet, polynomialFamilyDeriv, sourceSqrtTransport]

theorem sourceSqrtCoefficient_zero (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceSqrtCoefficient n Q 0 = 1 := by
  simp [sourceSqrtCoefficient,sourceSqrtJet]

theorem comp_divByMonic_translate (f g : ℂ[X]) (hg : g.Monic) (c : ℂ) :
    (f.comp (X + C c)) /ₘ (g.comp (X + C c)) = (f /ₘ g).comp (X + C c) := by
  have hg' : (g.comp (X + C c)).Monic := by
    change (g.comp (X + C c)).leadingCoeff = 1
    rw [← taylor_apply, leadingCoeff_taylor]
    exact hg
  apply (div_modByMonic_unique ((f /ₘ g).comp (X + C c))
    ((f %ₘ g).comp (X + C c)) hg' ?_).1
  refine ⟨?_,?_⟩
  · simpa only [add_comp,mul_comp] using congrArg (fun P : ℂ[X] => P.comp (X + C c))
      (modByMonic_add_div f g)
  · rw [←taylor_apply, ←taylor_apply, degree_taylor, degree_taylor]
    exact degree_modByMonic_lt _ hg

theorem translate_quotient (q : ℂ[X]) (n : ℕ) (hq : q.Monic) (hd : q.natDegree = n)
    (hn : 0 < n) (c : ℂ) :
    deformationQuotient (q.comp (X + C c)) =
      (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).comp (X + C c) := by
  let p := q.comp (X + C c)
  let d := C ((n : ℂ)⁻¹) * q.derivative
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdm : d.Monic := by
    change (C ((n : ℂ)⁻¹) * q.derivative).Monic
    rw [←hd]
    exact normalizedDerivative_monic q hq (by omega)
  have hdm' : (d.comp (X + C c)).Monic := by
    change (d.comp (X + C c)).leadingCoeff = 1
    rw [←taylor_apply,leadingCoeff_taylor]
    exact hdm
  have hdp : d.comp (X + C c) = C ((n : ℂ)⁻¹) * p.derivative := by
    simp [p,d,derivative_comp,mul_comp]
  have H := comp_divByMonic_translate (q^2) d hdm c
  rw [pow_comp,hdp,divByMonic_eq_div _ (hdp ▸ hdm'),
    div_C_mul,inv_inv] at H
  change C (n : ℂ) * (p^2 / p.derivative) = _ at H
  apply_fun (fun f : ℂ[X] => C ((n : ℂ)⁻¹) * f) at H
  change C ((n : ℂ)⁻¹) * (C (n : ℂ) * (p^2 / p.derivative)) =
    C ((n : ℂ)⁻¹) * ((q^2 /ₘ d).comp (X+C c)) at H
  rw [←mul_assoc,←C_mul,inv_mul_cancel₀ hn',C_1,one_mul] at H
  simpa only [p,d,deformationQuotient,mul_comp,C_comp] using H

theorem modelSourceCoefficient_prod (n k : ℕ) (hn : 0 < n) :
    modelSourceCoefficient n k =
      (∏ i ∈ Finset.range k, ((1 + 1 / (n : ℝ)) / 2 + (i : ℝ))) / (k.factorial : ℝ) := by
  unfold modelSourceCoefficient
  have he : (((n : ℝ) + 1) / (2 * n)) = (1 + 1 / (n : ℝ)) / 2 := by
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
    <;> ring
  rw [he]
  congr 1
  generalize (1 + 1 / (n : ℝ)) / 2 = a
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval,Finset.prod_range_succ,ih]

end EHP

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro n hn q hq hd hc c G hG0 hG hder
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hG' (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) :
      (G β).Monic ∧ (G β).natDegree = n ∧ EHP.IsCentered (G β) := by
    exact ⟨(hG β hb).1,(hG β hb).2.1,by
      simpa only [EHP.IsCentered,(hG β hb).2.1] using (hG β hb).2.2⟩
  have hGcv (z : ℂ) (hz : EHP.IsCriticalPoint (G 0) z) : ‖(G 0).eval z‖ ≤ 1 := by
    have hz' : q.derivative.IsRoot (z+c) := by
      simpa [EHP.IsCriticalPoint,hG0,derivative_comp,IsRoot,eval_comp] using hz
    simpa [hG0,eval_comp] using (hc _ hz').le
  let E := {z : ℂ | ‖q.eval z‖ = 1}
  let E₀ := EHP.lemniscate (G 0)
  have hE (z : ℂ) : z ∈ E₀ ↔ z+c ∈ E := by
    simp [E,E₀,EHP.lemniscate,hG0,eval_comp]
  have hE' (z : ℂ) : z ∈ E ↔ z-c ∈ E₀ := by
    rw [hE]
    simp
  have hEc : IsClosed E := isClosed_eq q.continuous.norm continuous_const
  have hE₀c : IsCompact E₀ := EHP.isCompact_lemniscate (G 0)
    (by rw [(hG 0 (mem_ball_self zero_lt_one)).2.1]; exact hn0)
  let Q : ℂ → ℂ[X] := fun β => EHP.deformationQuotient (G β)
  let D : ℕ → ℂ[X] := EHP.sourceSqrtCoefficient n Q
  let A : ℕ → ℂ[X] := fun k => (D k).comp (X + C (-c))
  let u : ℂ → ℂ → ℂ := fun β z => ∑' k : ℕ, (A k).eval z * β^k
  have hAe (k : ℕ) (z : ℂ) : (A k).eval z = (D k).eval (z-c) := by
    simp [A,eval_comp,sub_eq_add_neg]
  have hG'' (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) :
      (G β).Monic ∧ (G β).natDegree = n := ⟨(hG β hb).1,(hG β hb).2.1⟩
  have hQd (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) : (Q β).natDegree ≤ n+1 :=
    (EHP.deformationQuotient_family_degree n hn0 G _ hG'' β hb).le
  have hQl (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) : (Q β).coeff (n+1) = (n : ℂ)⁻¹ :=
    EHP.deformationQuotient_family_top_coeff n hn0 G _ hG'' β hb
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hlocal : ∀ s : ℝ, 0 < s → s < 1 →
      (∀ β ∈ ball (0 : ℂ) s,
        (μH[1] ((G β).eval ⁻¹' ((fun v : ℂ => v / (1 - β * v)) '' sphere (0 : ℂ) 1))).toReal =
          ∫ z in E, ‖u β z‖ ^ 2 ∂(μH[1])) ∧
      ContinuousOn (Function.uncurry u) (ball (0 : ℂ) s ×ˢ E) ∧
      (∀ z ∈ E, DifferentiableOn ℂ (fun β => u β z) (ball (0 : ℂ) s) ∧
        ∀ k, iteratedDeriv k (fun β => u β z) 0 / (k.factorial : ℂ) = (A k).eval z) := by
    intro s hs hs1
    obtain ⟨r,hsr,hr1⟩ := exists_between hs1
    obtain ⟨R,hrR,hR1⟩ := exists_between hr1
    have hr : 0 < r := hs.trans hsr
    have hR : 0 < R := hr.trans hrR
    have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
    have hsR : ball (0 : ℂ) s ⊆ ball 0 R := ball_subset_ball (hsr.trans hrR).le
    have hG_R (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) := hG'' β (hsub hβ)
    have hd_R (j : ℕ) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) := hder j β (hsub hβ)
    obtain ⟨Φ,hΦ0,hΦ,hcomp,han,hinj⟩ := EHP.exists_univalent_source_flow_on_ball
      n hn2 G hG' hder hGcv R hR hR1
    have hdom (z : ℂ) (hz : z ∈ E) : R * ‖(G 0).eval (z-c)‖ < 1 := by
      rw [show ‖(G 0).eval (z-c)‖ = 1 from (hE' z).mp hz,mul_one]
      exact hR1
    choose H hH0 hHa hpow using (fun z : E =>
      EHP.exists_source_jacobian_square_root n hn2 G R hR Φ hG_R hd_R hΦ0 hΦ hcomp han
        ((z : ℂ)-c) (hdom z z.property))
    have hcoef (z : E) (k : ℕ) :
        iteratedDeriv k (H z) 0 / (k.factorial : ℂ) = (A k).eval (z : ℂ) := by
      rw [hAe]
      exact EHP.source_square_root_coefficient n hn2 G R hR Φ hG_R hd_R hΦ0 hΦ hcomp han
        _ (hdom z z.property) (H z) (hH0 z) (hHa z) (fun b hb => (hpow z b hb).1) k
    have hU (β : ℂ) (hb : β ∈ ball (0 : ℂ) R) (z : E) :
        u β z = H z β := by
      rw [← Complex.taylorSeries_eq_on_ball' hb (hHa z).differentiableOn]
      apply tsum_congr
      intro k
      rw [←hcoef z k,sub_zero,div_eq_mul_inv,mul_comm ((k.factorial : ℂ)⁻¹)]
    have hcoeff_cont : ContinuousOn (fun b => Polynomial.toFn n (G b)) (ball (0 : ℂ) R) := by
      apply continuousOn_pi.mpr
      intro j
      exact fun b hb => (hd_R j b hb).continuousAt.continuousWithinAt
    obtain ⟨M,hM⟩ := EHP.source_family_uniform_state_bound n (by omega) G R r hrR Φ hG_R hcoeff_cont hcomp
    let V := {w : ℂ | R * ‖(G 0).eval w‖ < 1}
    have hV : IsOpen V := isOpen_lt (continuous_const.mul (G 0).continuous.norm) continuous_const
    have hEV : E₀ ⊆ V := by
      intro w hw
      change R * ‖(G 0).eval w‖ < 1
      rw [show ‖(G 0).eval w‖ = 1 from hw,mul_one]
      exact hR1
    obtain ⟨δ,hδ,hbuf⟩ := hE₀c.exists_cthickening_subset_open hV hEV
    have hbound (b : ℂ) (hb : b ∈ sphere (0 : ℂ) r) (z : E) : ‖H z b‖ ≤ max 1 (M / δ) := by
      have hzb : (z : ℂ)-c ∈ E₀ := (hE' z).mp z.property
      have hball : closedBall ((z : ℂ)-c) δ ⊆ V :=
        (closedBall_subset_cthickening hzb δ).trans hbuf
      have hbR : b ∈ ball (0 : ℂ) R := closedBall_subset_ball hrR (sphere_subset_closedBall hb)
      have hf : DifferentiableOn ℂ (Φ b) (closure (ball ((z : ℂ)-c) δ)) := by
        rw [closure_ball _ hδ.ne']
        exact (han b hbR).differentiableOn.mono hball
      have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
        hf.diffContOnCl (fun w hw =>
          (norm_prod_le_iff.mp (hM b (sphere_subset_closedBall hb) w
            (hball (sphere_subset_closedBall hw)))).2)
      have hnorm := (hpow z b hbR).2.2
      have hle : ‖H z b‖ ^ 2 ≤ M / δ := hnorm.trans_le hderiv
      by_contra! hn
      have h1 : 1 < ‖H z b‖ := (le_max_left _ _).trans_lt hn
      have h2 : M / δ < ‖H z b‖ := (le_max_right _ _).trans_lt hn
      nlinarith [mul_pos (sub_pos.mpr h1) (lt_trans zero_lt_one h1)]
    let Cc : ℝ := max 1 (M / δ)
    have hA_bound (z : E) (k : ℕ) : ‖(A k).eval (z : ℂ)‖ ≤ Cc / r^k := by
      rw [←hcoef z k,norm_div,Complex.norm_natCast]
      have hf : DifferentiableOn ℂ (H z) (closure (ball (0 : ℂ) r)) := by
        rw [closure_ball _ hr.ne']
        exact (hHa z).differentiableOn.mono (closedBall_subset_ball hrR)
      have hD := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
        hf.diffContOnCl
        (fun b hb => hbound b hb z)
      apply (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mpr
      calc
        _ ≤ (k.factorial : ℝ) * Cc / r^k := hD
        _ = Cc / r^k * (k.factorial : ℝ) := by ring
    have hu_cont : ContinuousOn (Function.uncurry u) (ball (0 : ℂ) s ×ˢ E) := by
      change ContinuousOn (fun w : ℂ × ℂ => ∑' k : ℕ, (A k).eval w.2 * w.1^k) _
      apply continuousOn_tsum (u := fun k : ℕ => Cc * (s/r)^k)
      · intro k
        exact (((A k).continuous.comp continuous_snd).mul (continuous_fst.pow k)).continuousOn
      · apply Summable.mul_left
        apply summable_geometric_of_lt_one (by positivity)
        exact (div_lt_one hr).mpr hsr
      · intro k w hw
        rw [norm_mul,norm_pow]
        have hws : ‖w.1‖ ≤ s := (show ‖w.1‖ < s from by simpa using hw.1).le
        calc
          _ ≤ (Cc / r^k) * s^k := mul_le_mul (hA_bound ⟨w.2,hw.2⟩ k)
            (pow_le_pow_left₀ (norm_nonneg _) hws _) (pow_nonneg (norm_nonneg _) _) (by positivity)
          _ = _ := by rw [div_pow]; ring
    refine ⟨?_,hu_cont,?_⟩
    · intro b hb
      have hbR := hsR hb
      have hlen := EHP.source_flow_length_formula n hn2 G R hR hR1 Φ hG_R hd_R hΦ0 hΦ hcomp han hinj b hbR
      have hiso : Isometry (fun z : ℂ => z-c) := by
        intro x y
        rw [edist_dist,edist_dist]
        congr 1
        simp [dist_eq_norm]
      have hsurj : Function.Surjective (fun z : ℂ => z-c) := by
        intro w
        exact ⟨w+c,by ring⟩
      have himage : (fun z : ℂ => z-c) '' E = E₀ := by
        ext w
        constructor
        · rintro ⟨z,hz,rfl⟩
          exact (hE' z).mp hz
        · intro hw
          exact ⟨w+c,(hE w).mp hw,by ring⟩
      have hpres : MeasurePreserving (fun z : ℂ => z-c) (μH[1] : Measure ℂ) μH[1] :=
        ⟨hiso.continuous.measurable, by
          simpa only [hsurj.range_eq,Measure.restrict_univ] using
            (hiso.map_hausdorffMeasure (d := 1) (Or.inr hsurj))⟩
      have hm : MeasurableEmbedding (fun z : ℂ => z-c) :=
        hiso.isClosedEmbedding.measurableEmbedding
      let f : ℂ → ℝ := fun w => ‖u b (w+c)‖^2
      have htrans := hpres.setIntegral_image_emb hm f E
      rw [himage] at htrans
      have htrans' : ∫ w in E₀, f w ∂(μH[1]) = ∫ z in E, ‖u b z‖^2 ∂(μH[1]) := by
        simpa only [f,sub_add_cancel] using htrans
      rw [←htrans']
      have hfcont : ContinuousOn f E₀ := by
        apply ContinuousOn.pow
        apply ContinuousOn.norm
        change ContinuousOn (Function.uncurry u ∘ (fun x : ℂ => (b,x+c))) E₀
        apply hu_cont.comp
        · exact (continuous_const.prodMk (continuous_id.add continuous_const)).continuousOn
        · intro w hw
          exact ⟨hb,(hE w).mp hw⟩
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun w => sq_nonneg ‖u b (w+c)‖))
        (hfcont.aestronglyMeasurable hE₀c.measurableSet)]
      change (μH[1] ((G b).eval ⁻¹' (EHP.mobius b '' sphere (0 : ℂ) 1))).toReal = _
      rw [hlen]
      congr 1
      apply setLIntegral_congr_fun hE₀c.measurableSet
      intro w hw
      have hzw : w+c ∈ E := (hE w).mp hw
      have hnorm := (hpow ⟨w+c,hzw⟩ b hbR).2.2
      dsimp only [f]
      rw [hU b hbR ⟨w+c,hzw⟩,hnorm,add_sub_cancel_right,←coe_nnnorm,ENNReal.ofReal_coe_nnreal]
    · intro z hz
      have heq : EqOn (fun b => u b z) (H ⟨z,hz⟩) (ball (0 : ℂ) R) :=
        fun b hb => hU b hb ⟨z,hz⟩
      refine ⟨((hHa ⟨z,hz⟩).differentiableOn.congr (fun b hb => heq hb)).mono hsR,?_⟩
      intro k
      have heq' : (fun b => u b z) =ᶠ[𝓝 0] H ⟨z,hz⟩ :=
        eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) (fun b hb => heq hb)
      rw [heq'.iteratedDeriv_eq]
      exact hcoef ⟨z,hz⟩ k
  refine ⟨u,A,?_,?_,?_,?_,?_,?_⟩
  · intro b hb
    obtain ⟨s,hbs,hs1⟩ := exists_between (show ‖b‖<1 by simpa using hb)
    exact (hlocal s ((norm_nonneg _).trans_lt hbs) hs1).1 b (by simpa using hbs)
  · intro w hw
    obtain ⟨s,hbs,hs1⟩ := exists_between (show ‖w.1‖<1 by simpa using hw.1)
    have hs := (norm_nonneg _).trans_lt hbs
    apply ((hlocal s hs hs1).2.1 w ⟨by simpa using hbs,hw.2⟩).mono_of_mem_nhdsWithin
    have hmem : ball (0 : ℂ) s ×ˢ (univ : Set ℂ) ∈ 𝓝 w :=
      (isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hbs,mem_univ _⟩
    filter_upwards [nhdsWithin_le_nhds hmem,self_mem_nhdsWithin] with x hx hx'
    exact ⟨hx.1,hx'.2⟩
  · intro z hz
    refine ⟨?_, (hlocal (1/2) (by norm_num) (by norm_num)).2.2 z hz |>.2⟩
    intro b hb
    obtain ⟨s,hbs,hs1⟩ := exists_between (show ‖b‖<1 by simpa using hb)
    have H := ((hlocal s ((norm_nonneg _).trans_lt hbs) hs1).2.2 z hz).1
    exact (H.differentiableAt (isOpen_ball.mem_nhds (by simpa using hbs))).differentiableWithinAt
  · simp [A,D,EHP.sourceSqrtCoefficient_zero]
  · dsimp only [A,D,Q]
    rw [EHP.sourceSqrtCoefficient_one,hG0,EHP.translate_quotient q n hq hd hn0 c]
    rw [derivative_comp]
    simp only [derivative_add, derivative_X, derivative_C,add_zero,mul_one]
    simp only [mul_comp,C_comp,comp_assoc]
    have hX : (X + C c : ℂ[X]).comp (X + C (-c)) = X := by simp
    rw [hX,comp_X,one_comp,one_mul]
  · intro k
    have hdeg := EHP.sourceSqrtCoefficient_natDegree n hn0 Q _ h0 hQd hQl k
    have hlc := EHP.sourceSqrtCoefficient_leadingCoeff n hn0 Q _ h0 hQd hQl k
    change ((D k).comp (X + C (-c))).natDegree = n*k ∧
      ((D k).comp (X + C (-c))).leadingCoeff = _
    rw [←taylor_apply,natDegree_taylor,leadingCoeff_taylor]
    exact ⟨hdeg,hlc.trans (congrArg Complex.ofReal (EHP.modelSourceCoefficient_prod n k hn0))⟩
end
end
