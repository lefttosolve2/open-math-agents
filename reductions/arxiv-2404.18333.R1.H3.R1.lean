import OMAReductions.R_arxiv_2404_18333_R1
import Mathlib

/-!
# Quantitative regularization convergence for Bingham flow

Credit: @mv2sa
The strategy is Proposition 2.2 of Fukao–Kashiwabara,
https://arxiv.org/html/2404.18333v2#S2, also outlined in team note 2463848.
The equation and function-space conventions are those of @MBimrose in R1.

Separate regularized solvability from quantitative stability. The latter
has no limiting quantifier: its bound is epsilon times the L1 norm of the
constant yield stress. The proved assembly selects epsilon = 1/(n+1).
This reduction does not use the missing-integrability compactness input R1.H4.
The quantitative stability input is proved below. The final corollary leaves
regularized solvability as the sole unproved input to this convergence route.
-/

namespace OMA.R_arxiv_2404_18333_R1_H3_R1

open MeasureTheory Set Filter OMA.S_arxiv_2404_18333
open scoped Topology

/-- Regularized solvability, without a convergence assertion. -/
def H1 : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f : Field d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (U : Field d) (V : Gradient d),
        IsH1WithGradient Ω U V ∧ HasZeroDivergenceAndNormalTrace Ω U ∧
          ∀ (v : Field d) (Dv : Gradient d),
            IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
            (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, V x i j * Dv x i j) +
              (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, V x i j * Dv x i j) /
                Real.sqrt ((frobeniusNorm (V x)) ^ 2 + ε ^ 2)))
              = ∫ x in Ω, ∑ i : Fin d, f x i * v x i

/-- The squared gradient error is bounded by epsilon times the L1 yield stress.
Both gradients are in L2 because both solutions carry IsH1WithGradient. -/
def H2 : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f u : Field d) (D : Gradient d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      SolvesStationaryInequality Ω g f u D →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (U : Field d) (V : Gradient d),
        (IsH1WithGradient Ω U V ∧ HasZeroDivergenceAndNormalTrace Ω U ∧
          ∀ (v : Field d) (Dv : Gradient d),
            IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
            (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, V x i j * Dv x i j) +
              (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, V x i j * Dv x i j) /
                Real.sqrt ((frobeniusNorm (V x)) ^ 2 + ε ^ 2)))
              = ∫ x in Ω, ∑ i : Fin d, f x i * v x i) →
        (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (V x i j - D x i j) ^ 2) ≤
          ε * g * (volume Ω).toReal

/-- The scalar defect behind the stability estimate, with z standing for an
inner product bounded by Cauchy–Schwarz. -/
lemma regularized_defect {a b ε z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε : 0 < ε) (hz : z ≤ a * b) :
    a - b - (a ^ 2 - z) / Real.sqrt (a ^ 2 + ε ^ 2) ≤ ε := by
  let s := Real.sqrt (a ^ 2 + ε ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = a ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 < s := by nlinarith [sq_pos_of_pos hε]
  have has : a ≤ s := by nlinarith [sq_nonneg ε]
  have hsa : s ≤ a + ε := by nlinarith [mul_nonneg ha hε.le]
  have hrem : a * (s - a) ≤ ε * s := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hsa),
      mul_nonneg hε.le (sub_nonneg.mpr has)]
  have hbound : a - b - ε ≤ (a ^ 2 - z) / s := by
    apply (le_div_iff₀ hs).2
    nlinarith [mul_nonneg hb (sub_nonneg.mpr has)]
  change a - b - (a ^ 2 - z) / s ≤ ε
  linarith

lemma frobenius_sq {d : ℕ} (A : Fin d → Fin d → ℝ) :
    frobeniusNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg (A i j))

lemma frobenius_inner_le {d : ℕ} (A B : Fin d → Fin d → ℝ) :
    (∑ i, ∑ j, A i j * B i j) ≤ frobeniusNorm A * frobeniusNorm B := by
  simpa [frobeniusNorm, Fintype.sum_prod_type] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun p : Fin d × Fin d => A p.1 p.2) (fun p => B p.1 p.2)

lemma frobenius_inner_abs_le {d : ℕ} (A B : Fin d → Fin d → ℝ) :
    |∑ i, ∑ j, A i j * B i j| ≤ frobeniusNorm A * frobeniusNorm B := by
  have upper := frobenius_inner_le A B
  have lower := frobenius_inner_le A (fun i j => -B i j)
  simp only [mul_neg, Finset.sum_neg_distrib, frobeniusNorm, neg_sq] at lower
  change -(∑ i, ∑ j, A i j * B i j) ≤ frobeniusNorm A * frobeniusNorm B at lower
  exact abs_le.mpr ⟨by linarith, upper⟩

/-- The regularized stress has dual norm at most one. -/
lemma regularized_pairing_bound {d : ℕ} (A B : Fin d → Fin d → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    |(∑ i, ∑ j, A i j * B i j) / Real.sqrt (frobeniusNorm A ^ 2 + ε ^ 2)| ≤
      frobeniusNorm B := by
  have ha : 0 ≤ frobeniusNorm A := Real.sqrt_nonneg _
  have hb : 0 ≤ frobeniusNorm B := Real.sqrt_nonneg _
  have hs : 0 < Real.sqrt (frobeniusNorm A ^ 2 + ε ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ frobeniusNorm A ^ 2 + ε ^ 2 by positivity)
  have hle : frobeniusNorm A ≤ Real.sqrt (frobeniusNorm A ^ 2 + ε ^ 2) := by
    nlinarith [Real.sqrt_nonneg (frobeniusNorm A ^ 2 + ε ^ 2), sq_nonneg ε]
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact (frobenius_inner_abs_le A B).trans (by nlinarith)

/-- The pointwise consistency error is at most epsilon, in every dimension. -/
lemma regularized_matrix_defect {d : ℕ} (A B : Fin d → Fin d → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    frobeniusNorm A - frobeniusNorm B -
      (∑ i, ∑ j, A i j * (A i j - B i j)) /
        Real.sqrt (frobeniusNorm A ^ 2 + ε ^ 2) ≤ ε := by
  have he : (∑ i, ∑ j, A i j * (A i j - B i j)) =
      frobeniusNorm A ^ 2 - ∑ i, ∑ j, A i j * B i j := by
    rw [frobenius_sq]
    simp only [mul_sub, Finset.sum_sub_distrib, pow_two]
  rw [he]
  exact regularized_defect (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hε
    (frobenius_inner_le A B)

lemma pairing_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    (A B : α → Fin d → Fin d → ℝ)
    (ha : ∀ i j, MemLp (fun x => A x i j) 2 μ)
    (hb : ∀ i j, MemLp (fun x => B x i j) 2 μ) :
    Integrable (fun x => ∑ i, ∑ j, A x i j * B x i j) μ :=
  integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (ha i j).integrable_mul (hb i j)

lemma frobenius_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {d : ℕ} (A : α → Fin d → Fin d → ℝ)
    (ha : ∀ i j, MemLp (fun x => A x i j) 2 μ) :
    Integrable (fun x => frobeniusNorm (A x)) μ := by
  have he : Integrable (fun x => ∑ i, ∑ j, A x i j ^ 2) μ :=
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (ha i j).integrable_sq
  have hm : AEStronglyMeasurable (fun x => frobeniusNorm (A x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable he.aestronglyMeasurable
  apply ((integrable_const (1 : ℝ)).add he).mono' hm
  filter_upwards with x
  have hpos : 0 ≤ frobeniusNorm (A x) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  change frobeniusNorm (A x) ≤ 1 + ∑ i, ∑ j, A x i j ^ 2
  have hsq := frobenius_sq (A x)
  have hn : 0 ≤ ∑ i, ∑ j, A x i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith [sq_nonneg (frobeniusNorm (A x) - 1)]

lemma regularized_pairing_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {d : ℕ} (A B : α → Fin d → Fin d → ℝ)
    (ha : ∀ i j, MemLp (fun x => A x i j) 2 μ)
    (hb : ∀ i j, MemLp (fun x => B x i j) 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => (∑ i, ∑ j, A x i j * B x i j) /
      Real.sqrt (frobeniusNorm (A x) ^ 2 + ε ^ 2)) μ := by
  have he := pairing_integrable A A ha ha
  have hs : AEStronglyMeasurable
      (fun x => Real.sqrt (frobeniusNorm (A x) ^ 2 + ε ^ 2)) μ := by
    simp_rw [frobenius_sq]
    simpa only [pow_two, Pi.add_apply] using Real.continuous_sqrt.comp_aestronglyMeasurable
      (he.aestronglyMeasurable.add aestronglyMeasurable_const)
  apply (frobenius_integrable B hb).mono'
    (((pairing_integrable A B ha hb).aestronglyMeasurable.aemeasurable.div
      hs.aemeasurable).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    change |(∑ i, ∑ j, A x i j * B x i j) /
      Real.sqrt (frobeniusNorm (A x) ^ 2 + ε ^ 2)| ≤ frobeniusNorm (B x)
    exact regularized_pairing_bound (A x) (B x) hε

/-- Quantitative stability from the two regularized energy identities and
the unregularized variational comparison. Every integral is justified by L2. -/
lemma energy_stability {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {d : ℕ} (A B : α → Fin d → Fin d → ℝ)
    (ha : ∀ i j, MemLp (fun x => A x i j) 2 μ)
    (hb : ∀ i j, MemLp (fun x => B x i j) 2 μ)
    {ε g F1 F2 : ℝ} (hε : 0 < ε) (hg : 0 ≤ g)
    (eqA : (∫ x, ∑ i, ∑ j, A x i j * A x i j ∂μ) +
      (∫ x, g * ((∑ i, ∑ j, A x i j * A x i j) /
        Real.sqrt (frobeniusNorm (A x) ^ 2 + ε ^ 2)) ∂μ) = F1)
    (eqB : (∫ x, ∑ i, ∑ j, A x i j * B x i j ∂μ) +
      (∫ x, g * ((∑ i, ∑ j, A x i j * B x i j) /
        Real.sqrt (frobeniusNorm (A x) ^ 2 + ε ^ 2)) ∂μ) = F2)
    (vi : F1 - F2 ≤ (∫ x, ∑ i, ∑ j, B x i j * (A x i j - B x i j) ∂μ) +
      (∫ x, g * (frobeniusNorm (A x) - frobeniusNorm (B x)) ∂μ)) :
    (∫ x, ∑ i, ∑ j, (A x i j - B x i j) ^ 2 ∂μ) ≤
      ε * g * (μ univ).toReal := by
  let E := fun x i j => A x i j - B x i j
  have he : ∀ i j, MemLp (fun x => E x i j) 2 μ := fun i j => (ha i j).sub (hb i j)
  let p := fun x => ∑ i, ∑ j, A x i j * E x i j
  let q := fun x => ∑ i, ∑ j, B x i j * E x i j
  let s := fun x => p x / Real.sqrt (frobeniusNorm (A x) ^ 2 + ε ^ 2)
  let r := fun x => frobeniusNorm (A x) - frobeniusNorm (B x)
  have ip : Integrable p μ := pairing_integrable A E ha he
  have iq : Integrable q μ := pairing_integrable B E hb he
  have is : Integrable s μ := regularized_pairing_integrable A E ha he hε
  have ir : Integrable r μ := (frobenius_integrable A ha).sub (frobenius_integrable B hb)
  have hp : (∫ x, p x ∂μ) =
      (∫ x, ∑ i, ∑ j, A x i j * A x i j ∂μ) -
        (∫ x, ∑ i, ∑ j, A x i j * B x i j ∂μ) := by
    rw [← integral_sub (pairing_integrable A A ha ha) (pairing_integrable A B ha hb)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [p, E, mul_sub, Finset.sum_sub_distrib]
  have hs : (∫ x, s x ∂μ) =
      (∫ x, (∑ i, ∑ j, A x i j * A x i j) /
        Real.sqrt (frobeniusNorm (A x) ^ 2 + ε ^ 2) ∂μ) -
      (∫ x, (∑ i, ∑ j, A x i j * B x i j) /
        Real.sqrt (frobeniusNorm (A x) ^ 2 + ε ^ 2) ∂μ) := by
    rw [← integral_sub (regularized_pairing_integrable A A ha ha hε)
      (regularized_pairing_integrable A B ha hb hε)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [s, p, E, mul_sub, Finset.sum_sub_distrib, sub_div]
  have hr : (∫ x, r x ∂μ) - (∫ x, s x ∂μ) ≤ ε * (μ univ).toReal := by
    have h := integral_mono (ir.sub is) (integrable_const ε) (fun x => by
      change frobeniusNorm (A x) - frobeniusNorm (B x) -
        (∑ i, ∑ j, A x i j * (A x i j - B x i j)) /
          Real.sqrt (frobeniusNorm (A x) ^ 2 + ε ^ 2) ≤ ε
      exact regularized_matrix_defect (A x) (B x) hε)
    change (∫ x, r x - s x ∂μ) ≤ (∫ x, ε ∂μ) at h
    rw [integral_sub ir is] at h
    simpa [mul_comm, measureReal_def] using h
  have herr : (∫ x, ∑ i, ∑ j, (A x i j - B x i j) ^ 2 ∂μ) =
      (∫ x, p x ∂μ) - (∫ x, q x ∂μ) := by
    rw [← integral_sub ip iq]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (∑ i, ∑ j, (A x i j - B x i j) ^ 2) =
        (∑ i, ∑ j, A x i j * (A x i j - B x i j)) -
          (∑ i, ∑ j, B x i j * (A x i j - B x i j))
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
  simp only [integral_const_mul] at eqA eqB vi
  have hreg : (∫ x, p x ∂μ) + g * (∫ x, s x ∂μ) = F1 - F2 := by
    rw [hp, hs]
    linarith
  change F1 - F2 ≤ (∫ x, q x ∂μ) + g * (∫ x, r x ∂μ) at vi
  rw [herr]
  nlinarith [mul_le_mul_of_nonneg_left hr hg]

/-- The stability hypothesis is proved here; only regularized solvability
remains as a genuine PDE input to this reduction. -/
theorem quantitative_stability : H2 := by
  intro d hd Ω hΩ g hg f u D hf sol ε hε hle U V reg
  let μ := volume.restrict Ω
  have : IsFiniteMeasure μ := ⟨by
    simpa [μ] using hΩ.2.2.1.measure_lt_top⟩
  have hV : ∀ i j, MemLp (fun x => V x i j) 2 μ := fun i j => (reg.1.2 i j).1
  have hD : ∀ i j, MemLp (fun x => D x i j) 2 μ := fun i j => (sol.1.2 i j).1
  have hfU : Integrable (fun x => ∑ i, f x i * U x i) μ :=
    integrable_finsetSum _ fun i _ => (hf i).integrable_mul (reg.1.1 i)
  have hfu : Integrable (fun x => ∑ i, f x i * u x i) μ :=
    integrable_finsetSum _ fun i _ => (hf i).integrable_mul (sol.1.1 i)
  have hforce : (∫ x, ∑ i, f x i * (U x i - u x i) ∂μ) =
      (∫ x, ∑ i, f x i * U x i ∂μ) - (∫ x, ∑ i, f x i * u x i ∂μ) := by
    rw [← integral_sub hfU hfu]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [mul_sub, Finset.sum_sub_distrib]
  have hv := sol.2.2 U V reg.1 reg.2.1
  change (∫ x, ∑ i, f x i * (U x i - u x i) ∂μ) ≤ _ at hv
  rw [hforce] at hv
  have h := energy_stability V D hV hD hε hg
    (reg.2.2 U V reg.1 reg.2.1) (reg.2.2 u D sol.1 sol.2.1) hv
  simpa [μ] using h

theorem main : H1 → H2 → OMA.R_arxiv_2404_18333_R1.H3 := by
  intro existsRegularized stability d hd Ω hΩ g hg f u D hf sol
  have hex : ∀ n : ℕ, ∃ (U : Field d) (V : Gradient d),
      IsH1WithGradient Ω U V ∧ HasZeroDivergenceAndNormalTrace Ω U ∧
        ∀ (v : Field d) (Dv : Gradient d),
          IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
          (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, V x i j * Dv x i j) +
            (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, V x i j * Dv x i j) /
              Real.sqrt ((frobeniusNorm (V x)) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)))
            = ∫ x in Ω, ∑ i : Fin d, f x i * v x i := by
    intro n
    obtain ⟨hpos, hle⟩ := OMA.R_arxiv_2404_18333_R1.one_div_succ_mem (n := n)
    exact existsRegularized d hd Ω hΩ g hg f hf _ hpos hle
  choose U V hreg using hex
  refine ⟨U, V, hreg, ?_⟩
  have hbound (n : ℕ) :
      (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (V n x i j - D x i j) ^ 2) ≤
        (1 / ((n : ℝ) + 1)) * g * (volume Ω).toReal := by
    obtain ⟨hpos, hle⟩ := OMA.R_arxiv_2404_18333_R1.one_div_succ_mem (n := n)
    exact stability d hd Ω hΩ g hg f u D hf sol _ hpos hle (U n) (V n) (hreg n)
  have hlimit : Tendsto
      (fun n : ℕ => (1 / ((n : ℝ) + 1)) * g * (volume Ω).toReal) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const g |>.mul_const
        (volume Ω).toReal
  exact squeeze_zero (fun n => integral_nonneg fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) hbound hlimit

/-- The explicit stability input has been discharged. -/
theorem convergence_of_solvability (h : H1) : OMA.R_arxiv_2404_18333_R1.H3 :=
  main h quantitative_stability

end OMA.R_arxiv_2404_18333_R1_H3_R1
