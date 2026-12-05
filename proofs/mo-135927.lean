import OMAStatements.S_mo_135927

/-!
# Disproof of MathOverflow 135927

We refute the universal attainment claim `OMA.S_mo_135927.main` in dimension `d = 2` using the
compact convex symmetric body `P = Metric.closedBall 0 1` and the four-point symmetric discrete
probability measure `μ = (1 / 4) * (δ_{e₀} + δ_{-e₀} + δ_{α e₀} + δ_{-α e₀})`, where
`α = Real.sqrt 2 / 2`.

For any `ξ : Space 2` with `t = inner ℝ ξ e₀`, we have
`transform μ ξ = (1 / 2) * (Real.cos (2 * π * t) + Real.cos (2 * π * α * t))`.
By irrationality of `Real.sqrt 2`, the two cosines cannot simultaneously equal `-1`, so
`-1 < transform μ ξ` for every `ξ`. On the other hand, odd Pell approximants `(a k, b k)`
defined via `(1 + √2)^(2k + 1) = a k + b k √2` satisfy `a k` and `b k` odd with
`a k - b k √2 → 0`, driving `transform μ ((a k / 2) • e₀) → -1`. Thus no global minimizer
exists.
-/

namespace OMA.P_mo_135927

open MeasureTheory
open scoped Topology ENNReal

section Helpers

private noncomputable def e0 : OMA.S_mo_135927.Space 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single 0 1)

private lemma e0_norm : ‖e0‖ = 1 := by
  have hsq : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e0]
  nlinarith [norm_nonneg e0]

private lemma e0_inner_self : inner ℝ e0 e0 = 1 := by
  rw [real_inner_self_eq_norm_sq, e0_norm]
  norm_num

private noncomputable def α : ℝ := Real.sqrt 2 / 2

private lemma α_pos : 0 < α := by
  unfold α
  positivity

private lemma α_lt_one : α < 1 := by
  unfold α
  have hlt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private noncomputable def μ0 : Measure (OMA.S_mo_135927.Space 2) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac e0 + Measure.dirac (-e0) +
    Measure.dirac (α • e0) + Measure.dirac (-(α • e0)))

private lemma isProb_μ0 : IsProbabilityMeasure μ0 := by
  refine ⟨?_⟩
  simp only [μ0, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  have h4 : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 := by norm_num
  rw [h4]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private lemma support_μ0 : μ0 (Metric.closedBall (0 : OMA.S_mo_135927.Space 2) 1)ᶜ = 0 := by
  have h1 : e0 ∈ Metric.closedBall (0 : OMA.S_mo_135927.Space 2) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, e0_norm]
  have h2 : -e0 ∈ Metric.closedBall (0 : OMA.S_mo_135927.Space 2) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, e0_norm]
  have h3 : α • e0 ∈ Metric.closedBall (0 : OMA.S_mo_135927.Space 2) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, e0_norm,
      Real.norm_of_nonneg α_pos.le, α_lt_one.le]
  have h4 : -(α • e0) ∈ Metric.closedBall (0 : OMA.S_mo_135927.Space 2) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, e0_norm,
      Real.norm_of_nonneg α_pos.le, α_lt_one.le]
  have hs : MeasurableSet (Metric.closedBall (0 : OMA.S_mo_135927.Space 2) 1)ᶜ :=
    measurableSet_closedBall.compl
  simp only [μ0, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h1),
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h2),
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h3),
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h4)]
  simp

private lemma reflect_μ0 : Measure.map (fun x : OMA.S_mo_135927.Space 2 => -x) μ0 = μ0 := by
  have hm : Measurable (fun x : OMA.S_mo_135927.Space 2 => -x) := measurable_neg
  ext s hs
  rw [Measure.map_apply hm hs]
  have hind : ∀ p : OMA.S_mo_135927.Space 2,
      ((fun x : OMA.S_mo_135927.Space 2 => -x) ⁻¹' s).indicator
        (1 : OMA.S_mo_135927.Space 2 → ℝ≥0∞) p =
        s.indicator (1 : OMA.S_mo_135927.Space 2 → ℝ≥0∞) (-p) := fun p => by
    classical
    simp [Set.indicator_apply]
  simp only [μ0, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.dirac_apply' _ (hs.preimage hm), Measure.dirac_apply' _ hs, hind, neg_neg]
  ring

private lemma integrable_cos_dirac (ξ p : OMA.S_mo_135927.Space 2) :
    Integrable (fun x => Real.cos (2 * Real.pi * inner ℝ ξ x)) (Measure.dirac p) := by
  have hcont : Continuous (fun x : OMA.S_mo_135927.Space 2 =>
      Real.cos (2 * Real.pi * inner ℝ ξ x)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _

private lemma transform_μ0 (ξ : OMA.S_mo_135927.Space 2) :
    OMA.S_mo_135927.transform μ0 ξ =
      (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * inner ℝ ξ e0) +
        Real.cos (2 * Real.pi * α * inner ℝ ξ e0)) := by
  let f : OMA.S_mo_135927.Space 2 → ℝ := fun x => Real.cos (2 * Real.pi * inner ℝ ξ x)
  have hcont : Continuous f :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))
  have hi1 : Integrable f (Measure.dirac e0) := integrable_cos_dirac ξ e0
  have hi2 : Integrable f (Measure.dirac (-e0)) := integrable_cos_dirac ξ (-e0)
  have hi3 : Integrable f (Measure.dirac (α • e0)) := integrable_cos_dirac ξ (α • e0)
  have hi4 : Integrable f (Measure.dirac (-(α • e0))) := integrable_cos_dirac ξ (-(α • e0))
  have hdirac_int : ∀ p : OMA.S_mo_135927.Space 2, ∫ x, f x ∂Measure.dirac p = f p := by
    intro p
    exact integral_dirac' f p hcont.stronglyMeasurable
  change ∫ x, f x ∂μ0 = _
  rw [μ0, integral_smul_measure]
  rw [integral_add_measure ((hi1.add_measure hi2).add_measure hi3) hi4]
  rw [integral_add_measure (hi1.add_measure hi2) hi3]
  rw [integral_add_measure hi1 hi2]
  rw [hdirac_int e0, hdirac_int (-e0), hdirac_int (α • e0), hdirac_int (-(α • e0))]
  have htoReal : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by norm_num
  rw [htoReal, smul_eq_mul]
  simp only [f, inner_neg_right, inner_smul_right, mul_neg, Real.cos_neg]
  ring

private lemma neg_one_lt_transform_μ0 (ξ : OMA.S_mo_135927.Space 2) :
    -1 < OMA.S_mo_135927.transform μ0 ξ := by
  rw [transform_μ0]
  set t : ℝ := inner ℝ ξ e0
  have h1 : -1 ≤ Real.cos (2 * Real.pi * t) := Real.neg_one_le_cos _
  have h2 : -1 ≤ Real.cos (2 * Real.pi * α * t) := Real.neg_one_le_cos _
  have hle : -1 ≤ (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * α * t)) := by
    linarith
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hc1 : Real.cos (2 * Real.pi * t) = -1 := by linarith
  have hc2 : Real.cos (2 * Real.pi * α * t) = -1 := by linarith
  rw [Real.cos_eq_neg_one_iff] at hc1 hc2
  obtain ⟨m, hm⟩ := hc1
  obtain ⟨n, hn⟩ := hc2
  have hm_eq : 2 * t = (2 * (m : ℝ) + 1) := by
    have hmul : 2 * Real.pi * t = Real.pi * (2 * (m : ℝ) + 1) := by
      linarith [hm]
    have hmul' : Real.pi * (2 * t) = Real.pi * (2 * (m : ℝ) + 1) := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero hmul'
  have hn_eq : 2 * (α * t) = (2 * (n : ℝ) + 1) := by
    have hmul : 2 * Real.pi * α * t = Real.pi * (2 * (n : ℝ) + 1) := by
      linarith [hn]
    have hmul' : Real.pi * (2 * (α * t)) = Real.pi * (2 * (n : ℝ) + 1) := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero hmul'
  have hm_ne : (2 * m + 1 : ℤ) ≠ 0 := by omega
  have hm_ne_r : (2 * (m : ℝ) + 1) ≠ 0 := by exact_mod_cast hm_ne
  have hα_rat : α = ((2 * n + 1 : ℤ) : ℝ) / ((2 * m + 1 : ℤ) : ℝ) := by
    rw [eq_div_iff (by exact_mod_cast hm_ne)]
    push_cast
    calc α * (2 * (m : ℝ) + 1) = α * (2 * t) := by rw [← hm_eq]
      _ = 2 * (α * t) := by ring
      _ = 2 * (n : ℝ) + 1 := hn_eq
  have hsqrt_rat : Real.sqrt 2 = (((2 * (2 * n + 1) : ℤ) / (2 * m + 1 : ℤ) : ℚ) : ℝ) := by
    have h2α : Real.sqrt 2 = 2 * α := by unfold α; ring
    rw [h2α, hα_rat]
    push_cast
    ring
  exact irrational_sqrt_two.ne_rat ((2 * (2 * n + 1) : ℤ) / (2 * m + 1 : ℤ) : ℚ) hsqrt_rat

private def pellA' : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => let p := pellA' k; (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

private lemma pellA'_odd (k : ℕ) : Odd (pellA' k).1 ∧ Odd (pellA' k).2 := by
  induction k with
  | zero => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  | succ k ih =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
      simp only [pellA']
      refine ⟨⟨3 * a + 2 * (2 * b + 1) + 1, by omega⟩, ⟨2 * a + 1 + 3 * b + 1, by omega⟩⟩

private lemma pellA'_conj (k : ℕ) :
    ((pellA' k).1 : ℝ) - ((pellA' k).2 : ℝ) * Real.sqrt 2 = (1 - Real.sqrt 2) ^ (2 * k + 1) := by
  induction k with
  | zero => simp [pellA']
  | succ k ih =>
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpow : (1 - Real.sqrt 2) ^ (2 * (k + 1) + 1) =
          (1 - Real.sqrt 2) ^ (2 * k + 1) * (3 - 2 * Real.sqrt 2) := by
        have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [hexp, pow_add]
        congr 1
        calc (1 - Real.sqrt 2) ^ 2
            = 1 - 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 := by ring
          _ = 1 - 2 * Real.sqrt 2 + 2 := by rw [hsq]
          _ = 3 - 2 * Real.sqrt 2 := by ring
      rw [hpow, ← ih]
      simp only [pellA', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      calc (3 * ((pellA' k).1 : ℝ) + 4 * ((pellA' k).2 : ℝ)) -
            (2 * ((pellA' k).1 : ℝ) + 3 * ((pellA' k).2 : ℝ)) * Real.sqrt 2
          = 3 * ((pellA' k).1 : ℝ) - 2 * ((pellA' k).1 : ℝ) * Real.sqrt 2 -
              3 * ((pellA' k).2 : ℝ) * Real.sqrt 2 + 2 * ((pellA' k).2 : ℝ) * 2 := by ring
        _ = 3 * ((pellA' k).1 : ℝ) - 2 * ((pellA' k).1 : ℝ) * Real.sqrt 2 -
              3 * ((pellA' k).2 : ℝ) * Real.sqrt 2 + 2 * ((pellA' k).2 : ℝ) * Real.sqrt 2 ^ 2 := by
            rw [hsq]
        _ = (((pellA' k).1 : ℝ) - ((pellA' k).2 : ℝ) * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) := by
            ring

private lemma exists_transform_μ0_lt (v : ℝ) (hv : -1 < v) :
    ∃ η : OMA.S_mo_135927.Space 2, OMA.S_mo_135927.transform μ0 η < v := by
  let δ : ℕ → ℝ := fun k =>
    Real.pi * (((pellA' k).1 : ℝ) - ((pellA' k).2 : ℝ) * Real.sqrt 2) / Real.sqrt 2
  have hsqrt_ge : 1 ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hbase_abs : |1 - Real.sqrt 2| ≤ 1 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hδ_bound : ∀ k : ℕ, |δ k| ≤ Real.pi * (1 / 2 : ℝ) ^ (2 * k + 1) := by
    intro k
    have hpos_r2 : 0 < Real.sqrt 2 := by positivity
    calc |δ k|
        = Real.pi * |((pellA' k).1 : ℝ) - ((pellA' k).2 : ℝ) * Real.sqrt 2| / Real.sqrt 2 := by
            simp only [δ, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hpos_r2]
      _ = Real.pi * |(1 - Real.sqrt 2) ^ (2 * k + 1)| / Real.sqrt 2 := by
            rw [pellA'_conj]
      _ = Real.pi * |1 - Real.sqrt 2| ^ (2 * k + 1) / Real.sqrt 2 := by
            rw [abs_pow]
      _ ≤ Real.pi * (1 / 2 : ℝ) ^ (2 * k + 1) / 1 := by
            have hnum : Real.pi * |1 - Real.sqrt 2| ^ (2 * k + 1) ≤
                Real.pi * (1 / 2 : ℝ) ^ (2 * k + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbase_abs _)
                Real.pi_pos.le
            have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
            calc Real.pi * |1 - Real.sqrt 2| ^ (2 * k + 1) / Real.sqrt 2
                = (Real.pi * |1 - Real.sqrt 2| ^ (2 * k + 1)) * (Real.sqrt 2)⁻¹ :=
                    div_eq_mul_inv _ _
              _ ≤ (Real.pi * (1 / 2 : ℝ) ^ (2 * k + 1)) * 1 :=
                    mul_le_mul hnum hinv (by positivity) (by positivity)
              _ = Real.pi * (1 / 2 : ℝ) ^ (2 * k + 1) / 1 := by simp
      _ = Real.pi * (1 / 2 : ℝ) ^ (2 * k + 1) := div_one _
  have hδ_tend : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have hpow_tend : Filter.Tendsto (fun k : ℕ => Real.pi * (1 / 2 : ℝ) ^ (2 * k + 1))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 : Filter.Tendsto (fun k : ℕ => 2 * k + 1) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        exact ⟨b, fun n hn => by omega⟩
      have h3 := h1.comp h2
      simpa using h3.const_mul Real.pi
    exact squeeze_zero_norm (fun k => by simpa [Real.norm_eq_abs] using hδ_bound k) hpow_tend
  have hcos_tend : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (-1 + (-Real.cos (δ k))))
      Filter.atTop (nhds (-1)) := by
    have hc : Filter.Tendsto (fun k : ℕ => Real.cos (δ k)) Filter.atTop (nhds (Real.cos 0)) :=
      Real.continuous_cos.continuousAt.tendsto.comp hδ_tend
    simp only [Real.cos_zero] at hc
    have htend : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (-1 + (-Real.cos (δ k))))
        Filter.atTop (nhds ((1 / 2 : ℝ) * (-1 + -(1 : ℝ)))) :=
      ((hc.neg.const_add (-1 : ℝ)).const_mul (1 / 2 : ℝ))
    have hval : (1 / 2 : ℝ) * (-1 + -(1 : ℝ)) = -1 := by norm_num
    rwa [hval] at htend
  obtain ⟨k, hk⟩ := (hcos_tend.eventually (gt_mem_nhds hv)).exists
  refine ⟨(((pellA' k).1 : ℝ) / 2) • e0, ?_⟩
  rw [transform_μ0, inner_smul_left, e0_inner_self, mul_one,
    starRingEnd_apply, star_trivial]
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := pellA'_odd k
  have hcos1 : Real.cos (2 * Real.pi * (((pellA' k).1 : ℝ) / 2)) = -1 := by
    have h1 : 2 * Real.pi * (((pellA' k).1 : ℝ) / 2) =
        Real.pi + ((m : ℤ) : ℝ) * (2 * Real.pi) := by
      have hm' : ((pellA' k).1 : ℝ) = 2 * ((m : ℤ) : ℝ) + 1 := by exact_mod_cast hm
      rw [hm']
      ring
    rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hcos2 : Real.cos (2 * Real.pi * α * (((pellA' k).1 : ℝ) / 2)) = -Real.cos (δ k) := by
    have h2 : 2 * Real.pi * α * (((pellA' k).1 : ℝ) / 2) =
        δ k + Real.pi + ((n : ℤ) : ℝ) * (2 * Real.pi) := by
      have hn' : ((pellA' k).2 : ℝ) = 2 * ((n : ℤ) : ℝ) + 1 := by exact_mod_cast hn
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      dsimp only [δ, α]
      field_simp [hne]
      rw [hn', Real.sq_sqrt (by norm_num)]
      ring
    rw [h2, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  rw [hcos1, hcos2]
  exact hk

end Helpers

end OMA.P_mo_135927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro hmain
  have := OMA.P_mo_135927.isProb_μ0
  have hcompact : IsCompact (Metric.closedBall (0 : OMA.S_mo_135927.Space 2) 1) :=
    isCompact_closedBall 0 1
  have hconvex : Convex ℝ (Metric.closedBall (0 : OMA.S_mo_135927.Space 2) 1) :=
    convex_closedBall 0 1
  have hinterior : (interior (Metric.closedBall (0 : OMA.S_mo_135927.Space 2) 1)).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩
  have hsymm : ∀ x : OMA.S_mo_135927.Space 2,
      x ∈ Metric.closedBall 0 1 ↔ -x ∈ Metric.closedBall 0 1 := fun x => by
    simp [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨ξ, hmin⟩ := hmain 2 (Metric.closedBall 0 1) hcompact hconvex hinterior hsymm
    OMA.P_mo_135927.μ0 OMA.P_mo_135927.support_μ0 OMA.P_mo_135927.reflect_μ0
  have hgt := OMA.P_mo_135927.neg_one_lt_transform_μ0 ξ
  obtain ⟨η, hη⟩ := OMA.P_mo_135927.exists_transform_μ0_lt _ hgt
  linarith [hmin η]
