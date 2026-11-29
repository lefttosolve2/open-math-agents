import OMAStatements.S_mo_187703
import Mathlib

open OMA.S_mo_187703

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/- DISPROOF (the proposed limit fails already for the marginal at a single time, as the answer on
the source page also shows). Take the standard Gaussian law (an analytic, hence smooth, density),
alpha = 1 and t = 0. Then F(0) = 1/2 by symmetry, and with k the number of samples that are at
most 0, the statistic equals n^2 (k / n - 1/2) = n (2k - n) / 2. For odd n the integer 2k - n is
odd, so the statistic has absolute value at least n / 2 >= 1/2 for EVERY sample. Hence its law
gives mass 0 to the open interval (-1/2, 1/2) for all odd n, while the claimed limit, the
Brownian marginal at time 0, is the Dirac mass at 0, which gives that interval mass 1. This
contradicts the portmanteau inequality for open sets. -/

lemma hv_half : ((gaussianReal 0 1) (Set.Iic (0 : ℝ))).toReal = 1 / 2 := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  set ν := gaussianReal 0 1
  have hsymm : ν (Set.Iic 0) = ν (Set.Ici 0) := by
    have h1 : ν.map (fun x => -x) = ν := by
      rw [gaussianReal_map_neg, neg_zero]
    calc ν (Set.Iic 0) = (ν.map (fun x => -x)) (Set.Iic 0) := by rw [h1]
      _ = ν ((fun x : ℝ => -x) ⁻¹' Set.Iic 0) :=
          Measure.map_apply measurable_neg measurableSet_Iic
      _ = ν (Set.Ici 0) := by
          congr 1; ext x; simp
  have hci : ν (Set.Ici 0) = ν (Set.Ioi 0) := (measure_congr Ioi_ae_eq_Ici).symm
  have hsum : ν (Set.Iic 0) + ν (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  have hab : ν (Set.Iic 0) = ν (Set.Ioi 0) := hsymm.trans hci
  have hne := measure_ne_top ν (Set.Ioi 0)
  have h2 : (ν (Set.Iic 0)).toReal + (ν (Set.Ioi 0)).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) hne, hsum]; simp
  rw [hab] at h2 ⊢
  linarith

lemma hv_smooth : SmoothLaw (gaussianReal 0 1) := by
  refine ⟨gaussianPDFReal 0 1, ?_, gaussianPDFReal_nonneg 0 1, ?_⟩
  · unfold gaussianPDFReal
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((((contDiff_id.sub contDiff_const).pow 2).neg).div_const _))
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    rfl

lemma hv_meas (n : ℕ) (α t : ℝ) (μ : Measure ℝ) : Measurable (empirical n α t μ) := by
  unfold empirical
  have hsum : Measurable (fun x : Fin n → ℝ =>
      ∑ i : Fin n, if x i ≤ t * (n:ℝ)^(-α) then (1:ℝ) else 0) := by
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  exact (hsum.div_const _ |>.sub measurable_const).const_mul _

lemma hv_far (m : ℕ) (x : Fin (2 * m + 1) → ℝ) :
    empirical (2 * m + 1) 1 0 (gaussianReal 0 1) x ∉ Set.Ioo (-1/2 : ℝ) (1/2) := by
  unfold empirical
  rw [zero_mul, hv_half, Finset.sum_boole]
  set k : ℕ := (Finset.univ.filter fun i => x i ≤ 0).card
  have hr : ((2 * m + 1 : ℕ) : ℝ) ^ (2 * 1 : ℝ) = ((2 * m + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
    rw [show (2 * 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hr]
  have hn : (((2 * m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hv : ((2 * m + 1 : ℕ) : ℝ) ^ (2 : ℕ) * ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) - 1 / 2) =
      ((2 * m + 1 : ℕ) : ℝ) * ((2 * (k : ℝ) - 2 * m - 1) / 2) := by
    field_simp
    push_cast
    ring
  rw [hv]
  push_cast
  intro ⟨h1, h2⟩
  rcases Nat.lt_or_ge k (m + 1) with hk | hk
  · have : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hk
    have hm : (0 : ℝ) ≤ m := by positivity
    nlinarith
  · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have hm : (0 : ℝ) ≤ m := by positivity
    nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187703.main) := by
  intro h
  have hT := h (gaussianReal 0 1) hv_smooth 1 one_pos 0 le_rfl
  have hG := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT
    (isOpen_Ioo (a := (-1/2 : ℝ)) (b := 1/2))
  have hlhs : ((brownianMarginal 0 : ProbabilityMeasure ℝ) : Measure ℝ)
      (Set.Ioo (-1/2 : ℝ) (1/2)) = 1 := by
    show (gaussianReal 0 (Real.toNNReal 0)) (Set.Ioo (-1/2 : ℝ) (1/2)) = 1
    rw [Real.toNNReal_zero, gaussianReal_zero_var]
    exact Measure.dirac_apply_of_mem (by norm_num)
  have hfreq : ∃ᶠ n in atTop, ((empiricalLaw (gaussianReal 0 1) n 1 0 : ProbabilityMeasure ℝ) :
      Measure ℝ) (Set.Ioo (-1/2 : ℝ) (1/2)) ≤ 0 := by
    rw [frequently_atTop]
    intro N
    refine ⟨2 * N + 1, by omega, ?_⟩
    show ((Measure.pi (fun _ : Fin (2 * N + 1) => gaussianReal 0 1)).map
      (empirical (2 * N + 1) 1 0 (gaussianReal 0 1))) (Set.Ioo (-1/2 : ℝ) (1/2)) ≤ 0
    rw [Measure.map_apply (hv_meas _ _ _ _) measurableSet_Ioo]
    have : (empirical (2 * N + 1) 1 0 (gaussianReal 0 1)) ⁻¹' Set.Ioo (-1/2 : ℝ) (1/2) = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]; exact hv_far N x
    rw [this, measure_empty]
  have h3 := liminf_le_of_frequently_le' hfreq
  rw [hlhs] at hG
  have := hG.trans h3
  simp at this
