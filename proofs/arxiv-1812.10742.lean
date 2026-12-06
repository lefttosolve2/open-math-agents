import OMAStatements.S_arxiv_1812_10742
import Mathlib

/-!
# Proof of OMA.S_arxiv_1812_10742.main

We prove that for every diverging sequence `ν : ℕ → ℕ` of positive degrees of freedom,
the normalized row maximum of `k` independent Student-t random variables with `ν k`
degrees of freedom converges in distribution to the Gumbel law `exp (-exp (-x))`.

Strategy:
1. Prove positivity, continuity, integrability, Lipschitz continuity, strict monotonicity,
   and uniform tail estimates for `densityKernel ν` and `kernelTail ν`.
2. For `k ≥ 3`, choose `a k > 0` with `kernelTail (ν k) (a k) = 2 * kernelTail (ν k) 0 / k`
   (i.e. `studentCDF (ν k) (a k) = 1 - 1 / k`), set `b k = (ν k + (a k)^2) / (ν k * a k)`,
   and show `a k → +∞`.
3. Substitute `y = a k + b k * u` in `kernelTail` and apply Lebesgue's dominated convergence
   theorem to prove `k * (1 - studentCDF (ν k) (a k + b k * x)) → exp (-x)`, whence
   `studentCDF (ν k) (a k + b k * x) ^ k → exp (-exp (-x))`.
-/

namespace OMA.P_arxiv_1812_10742

open Filter MeasureTheory Set
open scoped Topology
open OMA.S_arxiv_1812_10742

private lemma densityKernel_pos {ν : ℕ} (hν : 0 < ν) (y : ℝ) :
    0 < densityKernel ν y := by
  unfold densityKernel
  apply Real.rpow_pos_of_pos
  have h1 : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  positivity

private lemma densityKernel_le_one {ν : ℕ} (hν : 0 < ν) (y : ℝ) :
    densityKernel ν y ≤ 1 := by
  unfold densityKernel
  have h1 : (1 : ℝ) ≤ 1 + y ^ 2 / ν := by
    have : (0 : ℝ) ≤ y ^ 2 / ν := by positivity
    linarith
  have hle : (-( (ν : ℝ) + 1) / 2) ≤ 0 := by
    have : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 hle

private lemma densityKernel_continuous {ν : ℕ} (hν : 0 < ν) :
    Continuous (densityKernel ν) := by
  unfold densityKernel
  apply Continuous.rpow_const
  · fun_prop
  · intro y
    left
    have : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
    positivity

private lemma densityKernel_le_mul_rpow {ν : ℕ} (hν : 0 < ν) {y : ℝ} (hy : 0 < y) :
    densityKernel ν y ≤ (ν : ℝ) * y ^ (-2 : ℝ) := by
  unfold densityKernel
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hbase : (1 : ℝ) ≤ 1 + y ^ 2 / ν := by
    have : (0 : ℝ) ≤ y ^ 2 / ν := by positivity
    linarith
  have hexp : (-( (ν : ℝ) + 1) / 2) ≤ (-1 : ℝ) := by
    have : (1 : ℝ) ≤ ν := Nat.one_le_cast.mpr hν
    linarith
  have h1 : (1 + y ^ 2 / ν) ^ (-( (ν : ℝ) + 1) / 2) ≤ (1 + y ^ 2 / ν) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  have h2 : (1 + y ^ 2 / ν) ^ (-1 : ℝ) ≤ (y ^ 2 / ν) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    exact inv_anti₀ (by positivity) (by linarith)
  have h3 : (y ^ 2 / ν) ^ (-1 : ℝ) = (ν : ℝ) * y ^ (-2 : ℝ) := by
    rw [Real.rpow_neg_one, inv_div]
    have hinv : (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hy),
        Real.rpow_natCast]
    rw [← hinv]
    ring
  linarith

private lemma densityKernel_integrableOn_Ioi {ν : ℕ} (hν : 0 < ν) (x : ℝ) :
    IntegrableOn (densityKernel ν) (Ioi x) := by
  let m : ℝ := max x 1
  have hm1 : 1 ≤ m := le_max_right x 1
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hsub : Ioi x ⊆ Icc x m ∪ Ioi m := by
    intro y hy
    rcases le_or_gt y m with h | h
    · exact Or.inl ⟨le_of_lt hy, h⟩
    · exact Or.inr h
  refine IntegrableOn.mono_set ?_ hsub
  refine IntegrableOn.union ?_ ?_
  · exact (densityKernel_continuous hν).continuousOn.integrableOn_Icc
  · have hint_rpow : IntegrableOn (fun y : ℝ => (ν : ℝ) * y ^ (-2 : ℝ)) (Ioi m) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hm0).const_mul (ν : ℝ)
    refine hint_rpow.mono' (densityKernel_continuous hν).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := lt_trans hm0 hy
    rw [Real.norm_of_nonneg (le_of_lt (densityKernel_pos hν y))]
    exact densityKernel_le_mul_rpow hν hy0

private lemma kernelTail_pos {ν : ℕ} (hν : 0 < ν) (x : ℝ) : 0 < kernelTail ν x := by
  unfold kernelTail
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y => le_of_lt (densityKernel_pos hν y))
    (densityKernel_integrableOn_Ioi hν x)).mpr ?_
  have hsup : Function.support (densityKernel ν) = univ :=
    Set.eq_univ_of_forall fun y => ne_of_gt (densityKernel_pos hν y)
  rw [hsup, Set.univ_inter, Real.volume_Ioi]
  simp

private lemma kernelTail_sub_eq_Ioc {ν : ℕ} (hν : 0 < ν) {a b : ℝ} (hab : a ≤ b) :
    kernelTail ν a - kernelTail ν b = ∫ y in Ioc a b, densityKernel ν y := by
  unfold kernelTail
  have hu : Ioc a b ∪ Ioi b = Ioi a := Ioc_union_Ioi_eq_Ioi hab
  have hdisj : Disjoint (Ioc a b) (Ioi b) := Ioc_disjoint_Ioi_same
  have hint1 : IntegrableOn (densityKernel ν) (Ioc a b) :=
    (densityKernel_integrableOn_Ioi hν a).mono_set Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (densityKernel ν) (Ioi b) :=
    densityKernel_integrableOn_Ioi hν b
  have hsum := setIntegral_union hdisj measurableSet_Ioi hint1 hint2
  rw [hu] at hsum
  linarith

private lemma kernelTail_strictAnti {ν : ℕ} (hν : 0 < ν) : StrictAnti (kernelTail ν) := by
  intro a b hab
  have hsub := kernelTail_sub_eq_Ioc hν (le_of_lt hab)
  have hint : IntegrableOn (densityKernel ν) (Ioc a b) :=
    (densityKernel_integrableOn_Ioi hν a).mono_set Ioc_subset_Ioi_self
  have hpos : 0 < ∫ y in Ioc a b, densityKernel ν y := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y => le_of_lt (densityKernel_pos hν y)) hint).mpr ?_
    have hsup : Function.support (densityKernel ν) = univ :=
      Set.eq_univ_of_forall fun y => ne_of_gt (densityKernel_pos hν y)
    rw [hsup, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  linarith

private lemma kernelTail_continuous {ν : ℕ} (hν : 0 < ν) : Continuous (kernelTail ν) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε, hε, fun b hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((kernelTail_strictAnti hν).antitone h)),
      kernelTail_sub_eq_Ioc hν h]
    have hint1 : IntegrableOn (densityKernel ν) (Ioc a b) :=
      (densityKernel_integrableOn_Ioi hν a).mono_set Ioc_subset_Ioi_self
    have hint2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a b) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hle : ∫ y in Ioc a b, densityKernel ν y ≤ ∫ _ in Ioc a b, (1 : ℝ) :=
      setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun y _ => densityKernel_le_one hν y
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le h] at hle
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hab
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr ((kernelTail_strictAnti hν).antitone h)),
      kernelTail_sub_eq_Ioc hν h]
    have hint1 : IntegrableOn (densityKernel ν) (Ioc b a) :=
      (densityKernel_integrableOn_Ioi hν b).mono_set Ioc_subset_Ioi_self
    have hint2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc b a) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hle : ∫ y in Ioc b a, densityKernel ν y ≤ ∫ _ in Ioc b a, (1 : ℝ) :=
      setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun y _ => densityKernel_le_one hν y
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le h] at hle
    rw [abs_sub_comm] at hab
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hab
    linarith

private lemma integral_Ioi_rpow_neg_two {x : ℝ} (hx : 0 < x) :
    ∫ y in Ioi x, y ^ (-2 : ℝ) = x⁻¹ := by
  have hderiv : ∀ y ∈ Ici x, HasDerivAt (fun t : ℝ => -t⁻¹) (y ^ (-2 : ℝ)) y := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le hx hy)
    have hd : HasDerivAt (fun t : ℝ => -t⁻¹) (- (-(y ^ 2)⁻¹)) y := (hasDerivAt_inv hy0).neg
    convert hd using 1
    rw [neg_neg, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (lt_of_lt_of_le hx hy).le, Real.rpow_natCast]
  have htend : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).neg
  have hint : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

private lemma integral_exp_neg_Ioi (x : ℝ) :
    ∫ u in Ioi x, Real.exp (-u) = Real.exp (-x) := by
  have hderiv : ∀ u ∈ Ici x, HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-u)) u := by
    intro u _
    have hd : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-u) * (-1))) u :=
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).neg
    convert hd using 1
    ring
  have htend : Tendsto (fun t : ℝ => -Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi x) :=
    integrableOn_exp_neg_Ioi x
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

private lemma kernelTail_tendsto_zero {ν : ℕ} (hν : 0 < ν) :
    Tendsto (kernelTail ν) atTop (𝓝 0) := by
  have hrhs : Tendsto (fun x : ℝ => (ν : ℝ) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (ν : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun x => le_of_lt (kernelTail_pos hν x)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hint_rpow : IntegrableOn (fun y : ℝ => (ν : ℝ) * y ^ (-2 : ℝ)) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hx0).const_mul (ν : ℝ)
  have hle : kernelTail ν x ≤ ∫ y in Ioi x, (ν : ℝ) * y ^ (-2 : ℝ) :=
    setIntegral_mono_on (densityKernel_integrableOn_Ioi hν x) hint_rpow
      measurableSet_Ioi fun y hy => densityKernel_le_mul_rpow hν (lt_trans hx0 hy)
  rw [integral_const_mul, integral_Ioi_rpow_neg_two hx0] at hle
  exact hle

private lemma exists_quantile {ν k : ℕ} (hν : 0 < ν) (hk : 3 ≤ k) :
    ∃ a : ℝ, 0 < a ∧ kernelTail ν a = 2 * kernelTail ν 0 / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_gt : (2 : ℝ) < k := by exact_mod_cast (by omega : 2 < k)
  have h0_pos : 0 < kernelTail ν 0 := kernelTail_pos hν 0
  let target : ℝ := 2 * kernelTail ν 0 / k
  have ht_lt : target < kernelTail ν 0 := by
    dsimp [target]
    rw [div_lt_iff₀ hk_pos]
    nlinarith
  have ht_pos : 0 < target := by
    dsimp [target]
    positivity
  have hev := (kernelTail_tendsto_zero hν).eventually (gt_mem_nhds ht_pos)
  obtain ⟨R, hR⟩ := hev.exists_forall_of_atTop
  have hR_lt : kernelTail ν (max R 1) < target := hR (max R 1) (le_max_left R 1)
  have hM0 : 0 ≤ max R 1 := le_trans zero_le_one (le_max_right R 1)
  have hivt := intermediate_value_Icc' hM0 (kernelTail_continuous hν).continuousOn
  have hmem : target ∈ Icc (kernelTail ν (max R 1)) (kernelTail ν 0) :=
    ⟨le_of_lt hR_lt, le_of_lt ht_lt⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := hivt hmem
  refine ⟨a, ?_, ha_eq⟩
  rcases eq_or_lt_of_le ha_mem.1 with ha0 | ha0
  · rw [← ha0] at ha_eq
    linarith
  · exact ha0

private lemma kernelTail_zero_le_three {ν : ℕ} (hν : 2 ≤ ν) :
    kernelTail ν 0 ≤ 3 := by
  have hν_pos : 0 < ν := by omega
  have hle_pt : ∀ y : ℝ, densityKernel ν y ≤ 1 / (1 + y ^ 2 / 2) := by
    intro y
    unfold densityKernel
    let n : ℕ := (ν + 1) / 2
    have hn_le : (n : ℝ) ≤ ((ν : ℝ) + 1) / 2 := by
      have h2n : 2 * n ≤ ν + 1 := Nat.mul_div_le (ν + 1) 2
      have h2n_r : ((2 * n : ℕ) : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) := by exact_mod_cast h2n
      push_cast at h2n_r
      linarith
    have hn_ge : (ν : ℝ) ≤ 2 * (n : ℝ) := by
      have hle_n : ν ≤ 2 * n := by dsimp [n]; omega
      exact_mod_cast hle_n
    have hpow_nat : 1 + (n : ℝ) * (y ^ 2 / ν) ≤ (1 + y ^ 2 / ν) ^ n := by
      have hy0 : (0 : ℝ) ≤ y ^ 2 / ν := by positivity
      simpa [nsmul_eq_mul] using one_add_mul_le_pow (show (-2 : ℝ) ≤ y ^ 2 / ν by linarith) n
    have hpow1 : (1 + y ^ 2 / ν) ^ n ≤ (1 + y ^ 2 / ν) ^ (((ν : ℝ) + 1) / 2) := by
      rw [← Real.rpow_natCast (1 + y ^ 2 / ν) n]
      have hy_ge1 : (1 : ℝ) ≤ 1 + y ^ 2 / ν := by
        have : (0 : ℝ) ≤ y ^ 2 / ν := by positivity
        linarith
      exact Real.rpow_le_rpow_of_exponent_le hy_ge1 hn_le
    have hpow2 : 1 + y ^ 2 / 2 ≤ 1 + (n : ℝ) * (y ^ 2 / ν) := by
      have hν_cast : (0 : ℝ) < ν := Nat.cast_pos.mpr hν_pos
      have hge : 1 / 2 ≤ (n : ℝ) / ν := by
        rw [div_le_div_iff₀ (by norm_num) hν_cast]
        linarith
      have hcalc : (n : ℝ) * (y ^ 2 / ν) = ((n : ℝ) / ν) * y ^ 2 := by ring
      rw [hcalc]
      nlinarith [sq_nonneg y]
    have hden_pos : 0 < 1 + y ^ 2 / 2 := by positivity
    rw [show (-( (ν : ℝ) + 1) / 2) = -(((ν : ℝ) + 1) / 2) by ring,
      Real.rpow_neg (by positivity), inv_eq_one_div]
    exact one_div_le_one_div_of_le hden_pos (le_trans hpow2 (le_trans hpow_nat hpow1))
  have hsplit := kernelTail_sub_eq_Ioc hν_pos (show (0 : ℝ) ≤ 1 by norm_num)
  have h1 : ∫ y in Ioc (0 : ℝ) 1, densityKernel ν y ≤ 1 := by
    have hint1 : IntegrableOn (densityKernel ν) (Ioc (0 : ℝ) 1) :=
      (densityKernel_integrableOn_Ioi hν_pos 0).mono_set Ioc_subset_Ioi_self
    have hint2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hle : ∫ y in Ioc (0 : ℝ) 1, densityKernel ν y ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
      setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun y _ => densityKernel_le_one hν_pos y
    simpa [Real.volume_real_Ioc_of_le] using hle
  have h2 : kernelTail ν 1 ≤ 2 := by
    have hint_rpow : IntegrableOn (fun y : ℝ => (2 : ℝ) * y ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 2
    have hle_pt2 : ∀ y ∈ Ioi (1 : ℝ), densityKernel ν y ≤ 2 * y ^ (-2 : ℝ) := by
      intro y hy
      have hy0 : 0 < y := lt_trans zero_lt_one hy
      refine le_trans (hle_pt y) ?_
      have hinv : (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hy0),
          Real.rpow_natCast]
      rw [← hinv, one_div]
      have : 2 * (y ^ 2)⁻¹ = (y ^ 2 / 2)⁻¹ := by field_simp
      rw [this]
      exact inv_anti₀ (by positivity) (by linarith)
    have hle : kernelTail ν 1 ≤ ∫ y in Ioi (1 : ℝ), 2 * y ^ (-2 : ℝ) :=
      setIntegral_mono_on (densityKernel_integrableOn_Ioi hν_pos 1) hint_rpow
        measurableSet_Ioi hle_pt2
    rw [integral_const_mul, integral_Ioi_rpow_neg_two zero_lt_one] at hle
    linarith
  linarith

private lemma kernelTail_lower_bound {ν : ℕ} (hν : 0 < ν) {M : ℝ} (hM : 0 ≤ M) :
    Real.exp (-((M + 1) ^ 2)) ≤ kernelTail ν M := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hle_pt : ∀ y ∈ Ioc M (M + 1), Real.exp (-((M + 1) ^ 2)) ≤ densityKernel ν y := by
    intro y hy
    have hy0 : 0 ≤ y := le_trans hM (le_of_lt hy.1)
    have hy1 : y ≤ M + 1 := hy.2
    have hbase : 1 + y ^ 2 / ν ≤ Real.exp (y ^ 2 / ν) := by
      have := Real.add_one_le_exp (y ^ 2 / ν)
      linarith
    have hpow : (1 + y ^ 2 / ν) ^ (((ν : ℝ) + 1) / 2) ≤
        Real.exp (((ν : ℝ) + 1) / 2 * (y ^ 2 / ν)) := by
      calc (1 + y ^ 2 / ν) ^ (((ν : ℝ) + 1) / 2)
          ≤ (Real.exp (y ^ 2 / ν)) ^ (((ν : ℝ) + 1) / 2) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ = Real.exp (y ^ 2 / ν * (((ν : ℝ) + 1) / 2)) :=
            (Real.exp_mul (y ^ 2 / ν) (((ν : ℝ) + 1) / 2)).symm
        _ = Real.exp (((ν : ℝ) + 1) / 2 * (y ^ 2 / ν)) := by ring_nf
    have hexp_le : ((ν : ℝ) + 1) / 2 * (y ^ 2 / ν) ≤ (M + 1) ^ 2 := by
      have h1 : ((ν : ℝ) + 1) / (2 * ν) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ ν := Nat.one_le_cast.mpr hν
        linarith
      have hsq : y ^ 2 ≤ (M + 1) ^ 2 := sq_le_sq' (by linarith) hy1
      calc ((ν : ℝ) + 1) / 2 * (y ^ 2 / ν)
          = (((ν : ℝ) + 1) / (2 * ν)) * y ^ 2 := by ring
        _ ≤ 1 * (M + 1) ^ 2 :=
            mul_le_mul h1 hsq (sq_nonneg y) zero_le_one
        _ = (M + 1) ^ 2 := one_mul _
    unfold densityKernel
    rw [show (-( (ν : ℝ) + 1) / 2) = -(((ν : ℝ) + 1) / 2) by ring,
      Real.rpow_neg (by positivity), Real.exp_neg]
    exact inv_anti₀ (by positivity) (le_trans hpow (Real.exp_le_exp.mpr hexp_le))
  have hint1 : IntegrableOn (fun _ : ℝ => Real.exp (-((M + 1) ^ 2))) (Ioc M (M + 1)) :=
    continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (densityKernel ν) (Ioc M (M + 1)) :=
    (densityKernel_integrableOn_Ioi hν M).mono_set Ioc_subset_Ioi_self
  have h1 : Real.exp (-((M + 1) ^ 2)) ≤ ∫ y in Ioc M (M + 1), densityKernel ν y := by
    have hle := setIntegral_mono_on hint1 hint2 measurableSet_Ioc hle_pt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at hle
    simpa using hle
  have h2 : ∫ y in Ioc M (M + 1), densityKernel ν y ≤ kernelTail ν M := by
    rw [← kernelTail_sub_eq_Ioc hν (by linarith)]
    linarith [kernelTail_pos hν (M + 1)]
  exact le_trans h1 h2

private lemma kernelTail_comp_affine {ν : ℕ} (hν : 0 < ν) (a b : ℝ) (hb : 0 < b) (x : ℝ) :
    kernelTail ν (a + b * x) = b * ∫ u in Ioi x, densityKernel ν (a + b * u) := by
  have hint_y : IntegrableOn (densityKernel ν) (Ioi (a + b * x)) :=
    densityKernel_integrableOn_Ioi hν (a + b * x)
  have htend_y : Tendsto (fun R : ℝ => ∫ y in (a + b * x)..(a + b * R), densityKernel ν y)
      atTop (𝓝 (kernelTail ν (a + b * x))) := by
    have ht1 : Tendsto (fun R : ℝ => a + b * R) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hb)
    exact (intervalIntegral_tendsto_integral_Ioi (a + b * x) hint_y tendsto_id).comp ht1
  have hint_u : IntegrableOn (fun u : ℝ => densityKernel ν (a + b * u)) (Ioi x) := by
    have hcont : Continuous (fun u : ℝ => densityKernel ν (a + b * u)) :=
      (densityKernel_continuous hν).comp (by fun_prop)
    let m : ℝ := max x ((2 * |a| + 2) / b)
    have hsub : Ioi x ⊆ Icc x m ∪ Ioi m := by
      intro u hu
      rcases le_or_gt u m with h | h
      · exact Or.inl ⟨le_of_lt hu, h⟩
      · exact Or.inr h
    refine IntegrableOn.mono_set (IntegrableOn.union hcont.continuousOn.integrableOn_Icc ?_) hsub
    have hm0 : 0 < m := lt_of_lt_of_le (by positivity) (le_max_right x _)
    have hint_rpow : IntegrableOn (fun u : ℝ => ((ν : ℝ) / (b / 2) ^ 2) * u ^ (-2 : ℝ)) (Ioi m) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hm0).const_mul _
    refine hint_rpow.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans hm0 hu
    have hm_ge : (2 * |a| + 2) / b ≤ m := le_max_right x _
    have hbu : 2 * |a| + 2 ≤ b * u := by
      have : (2 * |a| + 2) / b < u := lt_of_le_of_lt hm_ge hu
      rw [div_lt_iff₀ hb] at this
      linarith
    have harg : (b / 2) * u ≤ a + b * u := by
      have := neg_abs_le a
      linarith
    have harg_pos : 0 < a + b * u := lt_of_lt_of_le (by positivity) harg
    rw [Real.norm_of_nonneg (le_of_lt (densityKernel_pos hν _))]
    refine le_trans (densityKernel_le_mul_rpow hν harg_pos) ?_
    have hsq : ((b / 2) * u) ^ 2 ≤ (a + b * u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) harg 2
    have hrpow : (a + b * u) ^ (-2 : ℝ) ≤ ((b / 2) * u) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (le_of_lt harg_pos), Real.rpow_neg (by positivity),
        Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) hsq
    refine le_trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg ν)) ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_neg (le_of_lt hu_pos), Real.rpow_natCast, Real.rpow_natCast]
    have hring : (ν : ℝ) * (((b / 2) * u) ^ 2)⁻¹ = ((ν : ℝ) / (b / 2) ^ 2) * (u ^ 2)⁻¹ := by
      field_simp
    linarith
  have htend_u : Tendsto (fun R : ℝ => b * ∫ u in x..R, densityKernel ν (a + b * u))
      atTop (𝓝 (b * ∫ u in Ioi x, densityKernel ν (a + b * u))) :=
    (intervalIntegral_tendsto_integral_Ioi x hint_u tendsto_id).const_mul b
  have heq : ∀ R : ℝ, b * ∫ u in x..R, densityKernel ν (a + b * u) =
      ∫ y in (a + b * x)..(a + b * R), densityKernel ν y := by
    intro R
    have hsub : (∫ u in x..R, densityKernel ν (b * u + a)) =
        b⁻¹ • ∫ y in (b * x + a)..(b * R + a), densityKernel ν y :=
      intervalIntegral.integral_comp_mul_add (densityKernel ν) (ne_of_gt hb) a
    have hswap : (∫ u in x..R, densityKernel ν (b * u + a)) =
        ∫ u in x..R, densityKernel ν (a + b * u) := by
      congr 1; ext u; ring_nf
    rw [hswap] at hsub
    rw [hsub, smul_eq_mul]
    have : b * (b⁻¹ * ∫ y in (b * x + a)..(b * R + a), densityKernel ν y) =
        ∫ y in (a + b * x)..(a + b * R), densityKernel ν y := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hb), one_mul]
      congr 1 <;> ring
    exact this
  have htend_u' : Tendsto (fun R : ℝ => ∫ y in (a + b * x)..(a + b * R), densityKernel ν y)
      atTop (𝓝 (b * ∫ u in Ioi x, densityKernel ν (a + b * u))) := by
    simpa [heq] using htend_u
  exact tendsto_nhds_unique htend_y htend_u'

private lemma log_one_add_le {t : ℝ} (ht : 0 < 1 + t) : Real.log (1 + t) ≤ t := by
  have := Real.log_le_sub_one_of_pos ht
  linarith

private lemma div_one_add_le_log {t : ℝ} (ht : 0 < 1 + t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h1
  have h2 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  linarith

private lemma four_choose_bound {ν : ℕ} (hν : 8 ≤ ν) {u : ℝ} (hu : 0 ≤ u) :
    1 + u ^ 4 / 24 ≤ (1 + 2 * u / ν) ^ ν := by
  have hν_pos : (0 : ℝ) < ν := by positivity
  let z : ℝ := 2 * u / ν
  have hz : 0 ≤ z := by positivity
  have hbinom := add_pow z 1 ν
  have hsum : (1 : ℝ) + (ν.choose 4 : ℝ) * z ^ 4 ≤
      ∑ j ∈ Finset.range (ν + 1), z ^ j * (1 : ℝ) ^ (ν - j) * (ν.choose j : ℝ) := by
    have h04 : ({0, 4} : Finset ℕ) ⊆ Finset.range (ν + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [Finset.mem_range] <;> omega
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg h04
      (fun (j : ℕ) _ _ => show (0 : ℝ) ≤ z ^ j * (1 : ℝ) ^ (ν - j) * (ν.choose j : ℝ) by positivity)
    have hne : (0 : ℕ) ≠ 4 := by decide
    rw [Finset.sum_pair hne] at hsub
    simpa [mul_comm] using hsub
  have hpow_eq : (1 + z) ^ ν =
      ∑ j ∈ Finset.range (ν + 1), z ^ j * (1 : ℝ) ^ (ν - j) * (ν.choose j : ℝ) := by
    rw [add_comm 1 z]
    exact hbinom
  have hchoose : (ν : ℝ) ^ 4 ≤ 16 * (24 * (ν.choose 4 : ℝ)) := by
    have hnat : ν * (ν - 1) * (ν - 2) * (ν - 3) = 24 * ν.choose 4 := by
      have h4 := Nat.descFactorial_eq_factorial_mul_choose ν 4
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.factorial] at h4
      have hre : ν * (ν - 1) * (ν - 2) * (ν - 3) =
          (ν - 3) * ((ν - 2) * ((ν - 1) * (ν - 0))) := by
        simp only [Nat.sub_zero]
        ring
      rw [hre, h4]
    have hnat_bound : ν ^ 4 ≤ 16 * (ν * (ν - 1) * (ν - 2) * (ν - 3)) := by
      have h1 : ν ≤ 2 * (ν - 1) := by omega
      have h2 : ν ≤ 2 * (ν - 2) := by omega
      have h3 : ν ≤ 2 * (ν - 3) := by omega
      calc ν ^ 4 = ν * ν * ν * ν := by ring
        _ ≤ ν * (2 * (ν - 1)) * (2 * (ν - 2)) * (2 * (ν - 3)) := by gcongr
        _ = 8 * (ν * (ν - 1) * (ν - 2) * (ν - 3)) := by ring
        _ ≤ 16 * (ν * (ν - 1) * (ν - 2) * (ν - 3)) := by omega
    rw [hnat] at hnat_bound
    exact_mod_cast hnat_bound
  have hterm : u ^ 4 / 24 ≤ (ν.choose 4 : ℝ) * z ^ 4 := by
    have hzu : z ^ 4 = 16 * u ^ 4 / (ν : ℝ) ^ 4 := by dsimp [z]; ring
    rw [hzu, div_le_iff₀ (by norm_num)]
    calc u ^ 4 = (u ^ 4 / (ν : ℝ) ^ 4) * (ν : ℝ) ^ 4 := by field_simp
      _ ≤ (u ^ 4 / (ν : ℝ) ^ 4) * (16 * (24 * (ν.choose 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hchoose (by positivity)
      _ = (ν.choose 4 : ℝ) * (16 * u ^ 4 / (ν : ℝ) ^ 4) * 24 := by ring
  linarith

private lemma tail_integrable_dom (x C : ℝ) :
    IntegrableOn (fun u : ℝ => if u ≤ 0 then C else if u ≤ 1 then 1 else Real.sqrt 24 * u ^ (-2 : ℝ))
      (Ioi x) := by
  let f : ℝ → ℝ := fun u => if u ≤ 0 then C else if u ≤ 1 then 1 else Real.sqrt 24 * u ^ (-2 : ℝ)
  have hsub : Ioi x ⊆ Ioc x 0 ∪ Ioc 0 1 ∪ Ioi 1 := by
    intro u hu
    rcases le_or_gt u 0 with h0 | h0
    · exact Or.inl (Or.inl ⟨hu, h0⟩)
    · rcases le_or_gt u 1 with h1 | h1
      · exact Or.inl (Or.inr ⟨h0, h1⟩)
      · exact Or.inr h1
  refine IntegrableOn.mono_set ?_ hsub
  refine IntegrableOn.union (IntegrableOn.union ?_ ?_) ?_
  · have hcon : IntegrableOn (fun _ : ℝ => C) (Ioc x 0) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hcon.congr_fun (fun u hu => ?_) measurableSet_Ioc
    simp [hu.2]
  · have hcon : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hcon.congr_fun (fun u hu => ?_) measurableSet_Ioc
    simp [not_le.mpr hu.1, hu.2]
  · have hrpow : IntegrableOn (fun u : ℝ => Real.sqrt 24 * u ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul (Real.sqrt 24)
    refine hrpow.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu0 : ¬ u ≤ 0 := not_le.mpr (lt_trans zero_lt_one hu)
    have hu1 : ¬ u ≤ 1 := not_le.mpr hu
    simp [hu0, hu1]

private lemma scaledRatio_eq {ν : ℕ} (hν : 0 < ν) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    let b := (ν + a ^ 2) / (ν * a)
    let c := (ν + a ^ 2) / (ν ^ 2 * a ^ 2)
    densityKernel ν (a + b * u) / densityKernel ν a =
      (1 + 2 * u / ν + c * u ^ 2) ^ (-( (ν : ℝ) + 1) / 2) := by
  intro b c
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hnum_pos : 0 < 1 + (a + b * u) ^ 2 / ν := by positivity
  have hden_pos : 0 < 1 + a ^ 2 / ν := by positivity
  have halg : (1 + (a + b * u) ^ 2 / ν) / (1 + a ^ 2 / ν) =
      1 + 2 * u / ν + c * u ^ 2 := by
    dsimp [b, c]
    field_simp
    ring
  unfold densityKernel
  rw [← Real.div_rpow (le_of_lt hnum_pos) (le_of_lt hden_pos), halg]

private lemma scaledRatio_dom {ν : ℕ} (hν8 : 8 ≤ ν) {a : ℝ} (ha : 0 < a) (x u : ℝ)
    (hx_bound : 4 * |x| + 1 ≤ ν) (hxu : x ≤ u) :
    let b := (ν + a ^ 2) / (ν * a)
    ‖densityKernel ν (a + b * u) / densityKernel ν a‖ ≤
      if u ≤ 0 then Real.exp (4 * |x|) else if u ≤ 1 then 1 else Real.sqrt 24 * u ^ (-2 : ℝ) := by
  intro b
  have hν_pos : 0 < ν := by omega
  have hν_cast : (0 : ℝ) < ν := Nat.cast_pos.mpr hν_pos
  have hratio_pos : 0 < densityKernel ν (a + b * u) / densityKernel ν a :=
    div_pos (densityKernel_pos hν_pos _) (densityKernel_pos hν_pos a)
  rw [Real.norm_of_nonneg (le_of_lt hratio_pos), scaledRatio_eq hν_pos ha u]
  let c : ℝ := (ν + a ^ 2) / (ν ^ 2 * a ^ 2)
  have hc_nonneg : 0 ≤ c := by positivity
  rcases le_or_gt u 0 with hu0 | hu0
  · simp only [hu0, ↓reduceIte]
    let t : ℝ := 2 * |x| / ν
    have ht0 : 0 ≤ t := by positivity
    have ht_half : t ≤ 1 / 2 := by
      dsimp [t]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1t_pos : 0 < 1 - t := by linarith
    have harg_ge : 1 - t ≤ 1 + 2 * u / ν + c * u ^ 2 := by
      have hu_ge : -|x| ≤ u := le_trans (neg_abs_le x) hxu
      have hc0 : 0 ≤ c * u ^ 2 := by positivity
      have hdiv : -t ≤ 2 * u / ν := by
        have ht_eq : -t = 2 * (-|x|) / ν := by dsimp [t]; ring
        rw [ht_eq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu_ge zero_le_two)
          (le_of_lt hν_cast)
      linarith
    have hpow_le : (1 + 2 * u / ν + c * u ^ 2) ^ (-( (ν : ℝ) + 1) / 2) ≤
        (1 - t) ^ (-( (ν : ℝ) + 1) / 2) := by
      rw [show (-( (ν : ℝ) + 1) / 2) = -(((ν : ℝ) + 1) / 2) by ring,
        Real.rpow_neg (by linarith), Real.rpow_neg (le_of_lt h1t_pos)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (le_of_lt h1t_pos) harg_ge (by positivity))
    have hinv_exp : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
      have hprod : 1 ≤ (1 + 2 * t) * (1 - t) := by
        have hsq : 2 * t ^ 2 ≤ t := by nlinarith
        nlinarith
      have h1 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
        rw [inv_eq_one_div, div_le_iff₀ h1t_pos]
        exact hprod
      exact le_trans h1 (by linarith [Real.add_one_le_exp (2 * t)])
    have hexp_pow : (1 - t) ^ (-( (ν : ℝ) + 1) / 2) ≤ Real.exp (4 * |x|) := by
      rw [show (-( (ν : ℝ) + 1) / 2) = -(((ν : ℝ) + 1) / 2) by ring,
        Real.rpow_neg (le_of_lt h1t_pos), ← Real.inv_rpow (le_of_lt h1t_pos)]
      have h1 : ((1 - t)⁻¹) ^ (((ν : ℝ) + 1) / 2) ≤ (Real.exp (2 * t)) ^ (((ν : ℝ) + 1) / 2) :=
        Real.rpow_le_rpow (by positivity) hinv_exp (by positivity)
      rw [← Real.exp_mul] at h1
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have hν1 : (1 : ℝ) ≤ ν := Nat.one_le_cast.mpr (by omega)
      have hmul : 2 * t * (((ν : ℝ) + 1) / 2) = 2 * |x| * ((ν + 1) / ν) := by
        dsimp [t]; field_simp
      rw [hmul]
      have hfrac : ((ν : ℝ) + 1) / ν ≤ 2 := by
        rw [div_le_iff₀ hν_cast]; linarith
      nlinarith [abs_nonneg x]
    exact le_trans hpow_le hexp_pow
  · have hu_nonneg : 0 ≤ u := le_of_lt hu0
    simp only [not_le.mpr hu0, ↓reduceIte]
    have h1u_ge1 : 1 ≤ 1 + 2 * u / ν := by
      have : 0 ≤ 2 * u / ν := by positivity
      linarith
    have harg_ge : 1 + 2 * u / ν ≤ 1 + 2 * u / ν + c * u ^ 2 := by
      have : 0 ≤ c * u ^ 2 := by positivity
      linarith
    have hstep1 : (1 + 2 * u / ν + c * u ^ 2) ^ (-( (ν : ℝ) + 1) / 2) ≤
        (1 + 2 * u / ν) ^ (-( (ν : ℝ) / 2)) := by
      have hexp : -( (ν : ℝ) + 1) / 2 ≤ -((ν : ℝ) / 2) := by linarith
      have h1 : (1 + 2 * u / ν + c * u ^ 2) ^ (-( (ν : ℝ) + 1) / 2) ≤
          (1 + 2 * u / ν) ^ (-( (ν : ℝ) + 1) / 2) := by
        rw [show (-( (ν : ℝ) + 1) / 2) = -(((ν : ℝ) + 1) / 2) by ring,
          Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) harg_ge (by positivity))
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le h1u_ge1 hexp)
    have hstep2 : (1 + 2 * u / ν) ^ (-( (ν : ℝ) / 2)) ≤ (1 + u ^ 4 / 24) ^ (-1 / 2 : ℝ) := by
      have h4 := four_choose_bound hν8 hu_nonneg
      have hrew : (1 + 2 * u / ν) ^ (-( (ν : ℝ) / 2)) =
          ((1 + 2 * u / ν) ^ ν) ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (1 + 2 * u / ν) ν, ← Real.rpow_mul (by linarith)]
        congr 1; ring
      rw [hrew, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h4 (by norm_num))
    rcases le_or_gt u 1 with hu1 | hu1
    · simp only [hu1, ↓reduceIte]
      have hle1 : (1 + u ^ 4 / 24) ^ (-1 / 2 : ℝ) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
        have : 0 ≤ u ^ 4 / 24 := by positivity
        linarith
      exact le_trans (le_trans hstep1 hstep2) hle1
    · simp only [not_le.mpr hu1, ↓reduceIte]
      have hle_u4 : (1 + u ^ 4 / 24) ^ (-1 / 2 : ℝ) ≤ (u ^ 4 / 24) ^ (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
      have heq_u2 : (u ^ 4 / 24) ^ (-1 / 2 : ℝ) = Real.sqrt 24 * u ^ (-2 : ℝ) := by
        have hu_pos : 0 < u := lt_trans zero_lt_one hu1
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
          ← Real.inv_rpow (by positivity), inv_div, div_eq_mul_inv,
          Real.mul_rpow (by norm_num) (by positivity), ← Real.sqrt_eq_rpow]
        have hu4 : (u ^ 4)⁻¹ ^ (1 / 2 : ℝ) = u ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast u 4, ← Real.rpow_neg (le_of_lt hu_pos),
            ← Real.rpow_mul (le_of_lt hu_pos)]
          congr 1; norm_num
        rw [hu4]
      exact le_trans (le_trans hstep1 hstep2) (le_trans hle_u4 (le_of_eq heq_u2))

private lemma scaledRatio_tendsto {ν : ℕ → ℕ} {a : ℕ → ℝ}
    (hν_top : Tendsto ν atTop atTop) (ha_top : Tendsto a atTop atTop) (u : ℝ) :
    Tendsto (fun k : ℕ =>
      let b := (ν k + a k ^ 2) / (ν k * a k)
      densityKernel (ν k) (a k + b * u) / densityKernel (ν k) (a k))
      atTop (𝓝 (Real.exp (-u))) := by
  let t : ℕ → ℝ := fun k => 2 * u / ν k + ((ν k + a k ^ 2) / ((ν k : ℝ) ^ 2 * a k ^ 2)) * u ^ 2
  have hν_real : Tendsto (fun k : ℕ => (ν k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hν_top
  have ht_mul : Tendsto (fun k : ℕ => (ν k : ℝ) * t k) atTop (𝓝 (2 * u)) := by
    have hcoeff : Tendsto (fun k : ℕ => (ν k : ℝ) * ((ν k + a k ^ 2) / ((ν k : ℝ) ^ 2 * a k ^ 2)))
        atTop (𝓝 0) := by
      have h1 : ∀ᶠ k in atTop,
          (ν k : ℝ) * ((ν k + a k ^ 2) / ((ν k : ℝ) ^ 2 * a k ^ 2)) =
            (a k ^ 2)⁻¹ + ((ν k : ℝ))⁻¹ := by
        filter_upwards [hν_real.eventually_gt_atTop 0, ha_top.eventually_gt_atTop 0] with k hνk hak
        field_simp
      rw [tendsto_congr' h1]
      have ha_inv : Tendsto (fun k : ℕ => (a k ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp ha_top)
      have hν_inv : Tendsto (fun k : ℕ => ((ν k : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hν_real
      simpa using ha_inv.add hν_inv
    have hmain : ∀ᶠ k in atTop, (ν k : ℝ) * t k =
        2 * u + ((ν k : ℝ) * ((ν k + a k ^ 2) / ((ν k : ℝ) ^ 2 * a k ^ 2))) * u ^ 2 := by
      filter_upwards [hν_real.eventually_gt_atTop 0] with k hνk
      dsimp [t]
      field_simp
    rw [tendsto_congr' hmain]
    simpa using tendsto_const_nhds.add (hcoeff.mul_const (u ^ 2))
  have ht_zero : Tendsto t atTop (𝓝 0) := by
    have h1 : ∀ᶠ k in atTop, t k = ((ν k : ℝ) * t k) * ((ν k : ℝ))⁻¹ := by
      filter_upwards [hν_real.eventually_gt_atTop 0] with k hνk
      field_simp
    rw [tendsto_congr' h1]
    simpa using ht_mul.mul (tendsto_inv_atTop_zero.comp hν_real)
  have h1t_one : Tendsto (fun k : ℕ => 1 + t k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ht_zero
  have hhalf : Tendsto (fun k : ℕ => ((ν k : ℝ) + 1) / (2 * (ν k : ℝ))) atTop (𝓝 (1 / 2)) := by
    have h1 : ∀ᶠ k in atTop, ((ν k : ℝ) + 1) / (2 * (ν k : ℝ)) = 1 / 2 + ((ν k : ℝ))⁻¹ / 2 := by
      filter_upwards [hν_real.eventually_gt_atTop 0] with k hνk
      field_simp
    rw [tendsto_congr' h1]
    simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hν_real).div_const 2)
  have hpow_arg : Tendsto (fun k : ℕ => (-(((ν k : ℝ) + 1) / 2)) * Real.log (1 + t k))
      atTop (𝓝 (-u)) := by
    have hupper : Tendsto (fun k : ℕ => ((ν k : ℝ) + 1) / 2 * t k) atTop (𝓝 u) := by
      have h1 : ∀ᶠ k in atTop,
          ((ν k : ℝ) + 1) / 2 * t k = (((ν k : ℝ) + 1) / (2 * ν k)) * ((ν k : ℝ) * t k) := by
        filter_upwards [hν_real.eventually_gt_atTop 0] with k hνk
        field_simp
      rw [tendsto_congr' h1]
      simpa [mul_assoc] using (hhalf.mul ht_mul)
    have hlower : Tendsto (fun k : ℕ => ((ν k : ℝ) + 1) / 2 * (t k / (1 + t k))) atTop (𝓝 u) := by
      have h1 : ∀ k, ((ν k : ℝ) + 1) / 2 * (t k / (1 + t k)) =
          (((ν k : ℝ) + 1) / 2 * t k) / (1 + t k) := fun k => by ring
      simp_rw [h1]
      have hdiv := hupper.div h1t_one one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    have hlog_pos : Tendsto (fun k : ℕ => ((ν k : ℝ) + 1) / 2 * Real.log (1 + t k)) atTop (𝓝 u) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
      · filter_upwards [h1t_one.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k h1t
        exact mul_le_mul_of_nonneg_left (div_one_add_le_log (by linarith)) (by positivity)
      · filter_upwards [h1t_one.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k h1t
        exact mul_le_mul_of_nonneg_left (log_one_add_le (by linarith)) (by positivity)
    simpa [neg_mul] using hlog_pos.neg
  have hexp_eq : ∀ᶠ k in atTop,
      (let b := (ν k + a k ^ 2) / (ν k * a k)
      densityKernel (ν k) (a k + b * u) / densityKernel (ν k) (a k)) =
        Real.exp ((-(((ν k : ℝ) + 1) / 2)) * Real.log (1 + t k)) := by
    filter_upwards [hν_top.eventually_ge_atTop 1, ha_top.eventually_gt_atTop 0,
      h1t_one.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hνk hak h1t
    rw [scaledRatio_eq hνk hak u]
    have hexp_rw : -( (ν k : ℝ) + 1) / 2 = -(((ν k : ℝ) + 1) / 2) := by ring
    dsimp [t]
    rw [hexp_rw, Real.rpow_def_of_pos (by linarith), mul_comm, add_assoc]
  rw [tendsto_congr' hexp_eq]
  exact Real.continuous_exp.continuousAt.tendsto.comp hpow_arg

private theorem solve_main : type_of% @OMA.S_arxiv_1812_10742.main := by
  intro ν hν_pos hν_top
  let a : ℕ → ℝ := fun k =>
    if hk : 3 ≤ k then Classical.choose (exists_quantile (hν_pos k) hk) else 1
  have ha_pos : ∀ k, 0 < a k := by
    intro k
    dsimp [a]
    split_ifs with hk
    · exact (Classical.choose_spec (exists_quantile (hν_pos k) hk)).1
    · exact zero_lt_one
  have ha_spec : ∀ k, 3 ≤ k → kernelTail (ν k) (a k) = 2 * kernelTail (ν k) 0 / k := by
    intro k hk
    dsimp [a]
    rw [dif_pos hk]
    exact (Classical.choose_spec (exists_quantile (hν_pos k) hk)).2
  let b : ℕ → ℝ := fun k => (ν k + a k ^ 2) / (ν k * a k)
  have hb_pos : ∀ k, 0 < b k := by
    intro k
    dsimp [b]
    have h1 : (0 : ℝ) < ν k := Nat.cast_pos.mpr (hν_pos k)
    have h2 : 0 < a k := ha_pos k
    positivity
  have ha_top : Tendsto a atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    let M' : ℝ := max M 0
    have hM'0 : 0 ≤ M' := le_max_right M 0
    obtain ⟨K1, hK1⟩ := (hν_top.eventually_ge_atTop 2).exists_forall_of_atTop
    let N : ℕ := max (max K1 3) (Nat.ceil (6 * Real.exp ((M' + 1) ^ 2)) + 1)
    refine ⟨N, fun k hk => ?_⟩
    have hkK1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have hk3 : 3 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have hkN : Nat.ceil (6 * Real.exp ((M' + 1) ^ 2)) + 1 ≤ k :=
      le_trans (le_max_right _ _) hk
    have hν2 : 2 ≤ ν k := hK1 k hkK1
    have htail0 : kernelTail (ν k) 0 ≤ 3 := kernelTail_zero_le_three hν2
    have hk_gt : 6 * Real.exp ((M' + 1) ^ 2) < (k : ℝ) := by
      have hceil : 6 * Real.exp ((M' + 1) ^ 2) ≤ (Nat.ceil (6 * Real.exp ((M' + 1) ^ 2)) : ℝ) :=
        Nat.le_ceil _
      have hcast : (Nat.ceil (6 * Real.exp ((M' + 1) ^ 2)) : ℝ) + 1 ≤ k := by exact_mod_cast hkN
      linarith
    have hlt : kernelTail (ν k) (a k) < kernelTail (ν k) M' := by
      rw [ha_spec k hk3]
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have h1 : 2 * kernelTail (ν k) 0 / k ≤ 6 / k := by
        have : 2 * kernelTail (ν k) 0 ≤ 6 := by linarith
        exact div_le_div_of_nonneg_right this (le_of_lt hk_pos)
      have h2 : 6 / (k : ℝ) < Real.exp (-((M' + 1) ^ 2)) := by
        rw [div_lt_iff₀ hk_pos, Real.exp_neg, ← div_eq_inv_mul, lt_div_iff₀ (Real.exp_pos _)]
        linarith
      exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) (kernelTail_lower_bound (hν_pos k) hM'0)
    have hM'_lt : M' < a k := (kernelTail_strictAnti (hν_pos k)).lt_iff_gt.mp hlt
    exact le_trans (le_max_left M 0) (le_of_lt hM'_lt)
  refine ⟨a, b, hb_pos, fun x => ?_⟩
  have htail_ratio : ∀ y0 : ℝ,
      Tendsto (fun k : ℕ => ∫ u in Ioi y0, densityKernel (ν k) (a k + b k * u) / densityKernel (ν k) (a k))
        atTop (𝓝 (Real.exp (-y0))) := by
    intro y0
    obtain ⟨K, hK⟩ := (hν_top.eventually_ge_atTop (max 8 (Nat.ceil (4 * |y0| + 1)))).exists_forall_of_atTop
    let F : ℕ → ℝ → ℝ := fun n u =>
      densityKernel (ν (n + K)) (a (n + K) + b (n + K) * u) / densityKernel (ν (n + K)) (a (n + K))
    let bound : ℝ → ℝ := fun u =>
      if u ≤ 0 then Real.exp (4 * |y0|) else if u ≤ 1 then 1 else Real.sqrt 24 * u ^ (-2 : ℝ)
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioi y0)) := by
      intro n
      have hcont : Continuous (F n) :=
        ((densityKernel_continuous (hν_pos (n + K))).comp (by fun_prop)).div_const _
      exact hcont.aestronglyMeasurable
    have hbound_int : Integrable bound (volume.restrict (Ioi y0)) :=
      tail_integrable_dom y0 (Real.exp (4 * |y0|))
    have hF_dom : ∀ n, ∀ᵐ u ∂(volume.restrict (Ioi y0)), ‖F n u‖ ≤ bound u := by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hνn := hK (n + K) (Nat.le_add_left K n)
      have hν8 : 8 ≤ ν (n + K) := le_trans (le_max_left _ _) hνn
      have hνy : 4 * |y0| + 1 ≤ (ν (n + K) : ℝ) := by
        have hceil : 4 * |y0| + 1 ≤ (Nat.ceil (4 * |y0| + 1) : ℝ) := Nat.le_ceil _
        have hle : Nat.ceil (4 * |y0| + 1) ≤ ν (n + K) := le_trans (le_max_right _ _) hνn
        exact le_trans hceil (by exact_mod_cast hle)
      exact scaledRatio_dom hν8 (ha_pos (n + K)) y0 u hνy (le_of_lt hu)
    have hF_lim : ∀ᵐ u ∂(volume.restrict (Ioi y0)),
        Tendsto (fun n => F n u) atTop (𝓝 (Real.exp (-u))) := by
      filter_upwards with u
      exact (scaledRatio_tendsto hν_top ha_top u).comp (tendsto_add_atTop_nat K)
    have hdct := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_dom hF_lim
    rw [integral_exp_neg_Ioi y0] at hdct
    exact (tendsto_add_atTop_iff_nat K).mp hdct
  have hkt_lim : Tendsto (fun k : ℕ => (k : ℝ) * (1 - studentCDF (ν k) (a k + b k * x)))
      atTop (𝓝 (Real.exp (-x))) := by
    have heq : ∀ᶠ (k : ℕ) in atTop,
        (k : ℝ) * (1 - studentCDF (ν k) (a k + b k * x)) =
          (∫ u in Ioi x, densityKernel (ν k) (a k + b k * u) / densityKernel (ν k) (a k)) /
            (∫ u in Ioi 0, densityKernel (ν k) (a k + b k * u) / densityKernel (ν k) (a k)) := by
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
      unfold studentCDF
      have h0_pos : 0 < kernelTail (ν k) 0 := kernelTail_pos (hν_pos k) 0
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hx_aff := kernelTail_comp_affine (hν_pos k) (a k) (b k) (hb_pos k) x
      have h0_aff := kernelTail_comp_affine (hν_pos k) (a k) (b k) (hb_pos k) 0
      have ha0_eq : kernelTail (ν k) (a k + b k * 0) = kernelTail (ν k) (a k) := by ring_nf
      rw [ha0_eq, ha_spec k hk] at h0_aff
      have hx_div : kernelTail (ν k) (a k + b k * x) =
          b k * densityKernel (ν k) (a k) *
            ∫ u in Ioi x, densityKernel (ν k) (a k + b k * u) / densityKernel (ν k) (a k) := by
        have hd_ne : densityKernel (ν k) (a k) ≠ 0 := ne_of_gt (densityKernel_pos (hν_pos k) (a k))
        rw [hx_aff, integral_div]
        field_simp
      have h0_div : 2 * kernelTail (ν k) 0 / k =
          b k * densityKernel (ν k) (a k) *
            ∫ u in Ioi 0, densityKernel (ν k) (a k + b k * u) / densityKernel (ν k) (a k) := by
        have hd_ne : densityKernel (ν k) (a k) ≠ 0 := ne_of_gt (densityKernel_pos (hν_pos k) (a k))
        rw [h0_aff, integral_div]
        field_simp
      have h1 : (k : ℝ) * (1 - (1 - kernelTail (ν k) (a k + b k * x) / (2 * kernelTail (ν k) 0))) =
          kernelTail (ν k) (a k + b k * x) / (2 * kernelTail (ν k) 0 / k) := by
        field_simp
        ring
      rw [h1, hx_div, h0_div]
      have hbd_ne : b k * densityKernel (ν k) (a k) ≠ 0 :=
        mul_ne_zero (ne_of_gt (hb_pos k)) (ne_of_gt (densityKernel_pos (hν_pos k) (a k)))
      exact mul_div_mul_left _ _ hbd_ne
    rw [tendsto_congr' heq]
    have hdiv := (htail_ratio x).div (htail_ratio 0) (by rw [neg_zero, Real.exp_zero]; norm_num)
    rw [neg_zero, Real.exp_zero, div_one] at hdiv
    exact hdiv
  let T : ℕ → ℝ := fun k => 1 - studentCDF (ν k) (a k + b k * x)
  have hT_zero : Tendsto T atTop (𝓝 0) := by
    have heq : ∀ᶠ k in atTop, T k = ((k : ℝ) * T k) * (k : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      field_simp
    rw [tendsto_congr' heq]
    simpa using hkt_lim.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hlog_pow : Tendsto (fun k : ℕ => (k : ℝ) * Real.log (1 - T k)) atTop (𝓝 (-Real.exp (-x))) := by
    have hupper : Tendsto (fun k : ℕ => -(k : ℝ) * T k) atTop (𝓝 (-Real.exp (-x))) := by
      simpa [neg_mul] using hkt_lim.neg
    have hlower : Tendsto (fun k : ℕ => (-(k : ℝ) * T k) / (1 - T k)) atTop (𝓝 (-Real.exp (-x))) := by
      have h1T : Tendsto (fun k : ℕ => 1 - T k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hT_zero
      have hdiv := hupper.div h1T one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [hT_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hT
      have h1T_pos : 0 < 1 + (-T k) := by linarith
      have hle := div_one_add_le_log h1T_pos
      have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hmul := mul_le_mul_of_nonneg_left hle hk_nonneg
      have hring1 : (k : ℝ) * (-T k / (1 + -T k)) = (-(k : ℝ) * T k) / (1 - T k) := by ring
      have hring2 : 1 + -T k = 1 - T k := by ring
      rw [hring1, hring2] at hmul
      exact hmul
    · filter_upwards [hT_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hT
      have h1T_pos : 0 < 1 + (-T k) := by linarith
      have hle := log_one_add_le h1T_pos
      have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hmul := mul_le_mul_of_nonneg_left hle hk_nonneg
      have hring2 : 1 + -T k = 1 - T k := by ring
      rw [hring2] at hmul
      linarith
  have hpow_eq : ∀ᶠ k in atTop,
      studentCDF (ν k) (a k + b k * x) ^ k = Real.exp ((k : ℝ) * Real.log (1 - T k)) := by
    filter_upwards [hT_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hT
    have hcdf : studentCDF (ν k) (a k + b k * x) = 1 - T k := by dsimp [T]; ring
    have hpos : 0 < 1 - T k := by linarith
    rw [hcdf, ← Real.rpow_natCast (1 - T k) k, Real.rpow_def_of_pos hpos, mul_comm]
  rw [tendsto_congr' hpow_eq]
  exact Real.continuous_exp.continuousAt.tendsto.comp hlog_pow

end OMA.P_arxiv_1812_10742

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10742.main :=
  OMA.P_arxiv_1812_10742.solve_main
