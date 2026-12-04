import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R1

-- Reduction riemannZeta.distinct_prop_one_hundred.R1.H1.R1

/-!
Two-Sided Montgomery Kernel Bounds, Coarse-Tolerance Proof, and Bandwidth Split

Proves unconditionally:
1. Two-Sided Montgomery Pair-Correlation Kernel Bounds (`montgomery_kernel_eq`,
   `montgomery_kernel_bounds`): for every `u > 0`, the integrated GUE pair-correlation density
   `∫ v in 0..u, (1 - Real.sinc (Real.pi * v) ^ 2)` equals `u - ∫ v in 0..u, Real.sinc (π v)²` and
   satisfies the sharp two-sided bounds `u - 1 / 2 ≤ ∫ v in 0..u, (1 - sinc (π v)²) ≤ u` (combining
   `OMA.R_riemannZeta_distinct_prop_one_hundred_R1.sinc_mass` with nonnegativity of `sinc²`).
2. Complete Unconditional Proof for Coarse Tolerance `B ≤ ε` (`pair_corr_of_le_eps`): whenever
   `B ≤ ε`, every threshold `u ∈ [1 / 2, B]` satisfies `(∫ v in 0..u, 1 - sinc (π v)²) - ε ≤ 0`, so
   nonnegativity of `N riemannZeta 0 T` and of the multiplicity weights `m z * m w` establishes the
   pair-correlation lower bound for all `T : ℝ` (`Filter.Eventually.of_forall`).

Splits the remaining fine-tolerance regime (`0 < ε < B`, with `montgomery_kernel_bounds` supplied)
by bandwidth `B ≥ 1`:
* `H1`: Unit bandwidth (`B = 1`, `u ∈ [1 / 2, 1]` — sub-unit spacing up to Montgomery's 1973
  Fourier-support barrier `1`).
* `H2`: Super-unit bandwidth (`1 < B`, `u ∈ [1 / 2, B]` — extended-range pair correlation beyond
  bandwidth `1`).
-/

namespace OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1

open ZetaZeros Filter MeasureTheory Set
open scoped BigOperators Topology

/-- Exact decomposition `∫ v in 0..u, (1 - sinc(π v)²) = u - ∫ v in 0..u, sinc(π v)²`. -/
private lemma montgomery_kernel_eq (u : ℝ) :
    (∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) =
      u - ∫ v in (0 : ℝ)..u, Real.sinc (Real.pi * v) ^ 2 := by
  have hcont : Continuous (fun v : ℝ => Real.sinc (Real.pi * v) ^ 2) :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable 0 u),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Two-sided bounds `u - 1 / 2 ≤ ∫ v in 0..u, (1 - sinc(π v)²) ≤ u` for every `u > 0`. -/
private lemma montgomery_kernel_bounds {u : ℝ} (hu : 0 < u) :
    u - 1 / 2 ≤ (∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) ∧
      (∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) ≤ u := by
  rw [montgomery_kernel_eq u]
  have hupper := OMA.R_riemannZeta_distinct_prop_one_hundred_R1.sinc_mass hu
  have hnn : 0 ≤ ∫ v in (0 : ℝ)..u, Real.sinc (Real.pi * v) ^ 2 :=
    intervalIntegral.integral_nonneg hu.le fun v _ => sq_nonneg (Real.sinc (Real.pi * v))
  exact ⟨by linarith, by linarith⟩

/-- Decidability-instance irrelevance for double `Finset` sums of conditional weights. -/
private lemma sum_ite_congr (Z : Finset ℂ) (P : ℂ → ℂ → Prop)
    (inst₁ inst₂ : ∀ z w, Decidable (P z w)) (f : ℂ → ℂ → ℝ) :
    (∑ z ∈ Z, ∑ w ∈ Z, @ite ℝ (P z w) (inst₁ z w) (f z w) 0) =
      ∑ z ∈ Z, ∑ w ∈ Z, @ite ℝ (P z w) (inst₂ z w) (f z w) 0 := by
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Subsingleton.elim (inst₁ z w) (inst₂ z w)]

/-- Unconditional proof of the pair-correlation lower bound for all `T : ℝ` whenever `B ≤ ε`. -/
private lemma pair_corr_of_le_eps {B ε : ℝ} (hBε : B ≤ ε) (T : ℝ) (Z : Finset ℂ)
    {u : ℝ} (hu : u ∈ Icc (1 / 2 : ℝ) B)
    (inst : ∀ z w : ℂ, Decidable (z.im < w.im ∧ (w.im - z.im) * (Real.log T / (2 * Real.pi)) ≤ u)) :
    ((∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) - ε) * N riemannZeta 0 T ≤
      ∑ z ∈ Z, ∑ w ∈ Z,
        @ite ℝ (z.im < w.im ∧ (w.im - z.im) * (Real.log T / (2 * Real.pi)) ≤ u) (inst z w)
          ((analyticOrderNatAt riemannZeta z : ℝ) * analyticOrderNatAt riemannZeta w) 0 := by
  have hu_pos : 0 < u := by linarith [hu.1]
  have hk_le : (∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) ≤ u :=
    (montgomery_kernel_bounds hu_pos).2
  have hlhs_nonpos :
      ((∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) - ε) * N riemannZeta 0 T ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.2])
      (Nat.cast_nonneg (α := ℝ) (N riemannZeta 0 T))
  have hrhs_nonneg :
      0 ≤ ∑ z ∈ Z, ∑ w ∈ Z,
        @ite ℝ (z.im < w.im ∧ (w.im - z.im) * (Real.log T / (2 * Real.pi)) ≤ u) (inst z w)
          ((analyticOrderNatAt riemannZeta z : ℝ) * analyticOrderNatAt riemannZeta w) 0 := by
    refine Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ => ?_
    by_cases hcond : z.im < w.im ∧ (w.im - z.im) * (Real.log T / (2 * Real.pi)) ≤ u
    · rw [@if_pos _ (inst z w) hcond]
      positivity
    · rw [@if_neg _ (inst z w) hcond]
  exact hlhs_nonpos.trans hrhs_nonneg

/-- Unit-bandwidth pair-correlation lower bound (`B = 1`, `0 < ε < 1`, `u ∈ [1 / 2, 1]`). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    (∀ u : ℝ, 0 < u →
      u - 1 / 2 ≤ (∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) ∧
        (∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) ≤ u) →
    ∀ᶠ T : ℝ in atTop,
      ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta 0 T →
      ∀ u ∈ Icc (1 / 2 : ℝ) 1,
      let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
      let L := Real.log T / (2 * Real.pi)
      ((∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) - ε) * N riemannZeta 0 T ≤
        ∑ z ∈ Z, ∑ w ∈ Z, if z.im < w.im ∧ (w.im - z.im) * L ≤ u then m z * m w else 0

/-- Super-unit-bandwidth pair-correlation lower bound (`1 < B`, `0 < ε < B`, `u ∈ [1 / 2, B]`). -/
def H2 : Prop :=
  ∀ B : ℝ, 1 < B → ∀ ε : ℝ, 0 < ε → ε < B →
    (∀ u : ℝ, 0 < u →
      u - 1 / 2 ≤ (∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) ∧
        (∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) ≤ u) →
    ∀ᶠ T : ℝ in atTop,
      ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta 0 T →
      ∀ u ∈ Icc (1 / 2 : ℝ) B,
      let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
      let L := Real.log T / (2 * Real.pi)
      ((∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) - ε) * N riemannZeta 0 T ≤
        ∑ z ∈ Z, ∑ w ∈ Z, if z.im < w.im ∧ (w.im - z.im) * L ≤ u then m z * m w else 0

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_one_hundred_R1.H1 := by
  intro h1 h2 B hB ε hε
  by_cases hBε : B ≤ ε
  · exact Eventually.of_forall fun T Z _ u hu => pair_corr_of_le_eps hBε T Z hu _
  · have hεB : ε < B := lt_of_not_ge hBε
    rcases eq_or_lt_of_le hB with rfl | hB_gt
    · filter_upwards [h1 ε hε hεB fun u hu => montgomery_kernel_bounds hu] with T hT Z hZ u hu
      exact (hT Z hZ u hu).trans_eq (sum_ite_congr Z _ _ _ _)
    · filter_upwards [h2 B hB_gt ε hε hεB fun u hu => montgomery_kernel_bounds hu] with
        T hT Z hZ u hu
      exact (hT Z hZ u hu).trans_eq (sum_ite_congr Z _ _ _ _)

end OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1
