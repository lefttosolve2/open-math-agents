import OMAStatements.S_mo_492695
open OMA.S_mo_492695
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal NNReal

namespace OMA.Mo492695

private lemma halfMoment (k : ℕ) :
    (∫ x : ℝ in Ioi 0, x ^ k * Real.exp (-(x ^ 2))) =
      (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  simpa only [Real.rpow_natCast, Real.rpow_two] using
    (integral_rpow_mul_exp_neg_rpow (p := 2) (q := (k : ℝ)) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]))

private lemma lineMoment (k : ℕ) :
    (∫ x : ℝ, x ^ k * Real.exp (-(x ^ 2))) = gaussianMoment k := by
  let f : ℝ → ℝ := fun x => x ^ k * Real.exp (-(x ^ 2))
  have hf : Integrable f := by
    simpa only [f, neg_one_mul, Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := (k : ℝ)) (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hneg : (∫ x in Iio (0 : ℝ), f x) = (-1 : ℝ) ^ k * ∫ x in Ioi (0 : ℝ), f x := by
    rw [← integral_indicator measurableSet_Iio, ← integral_neg_eq_self _ volume,
      ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : 0 < x
    · have hnx : -x ∈ Iio (0 : ℝ) := neg_lt_zero.mpr hx
      have hpx : x ∈ Ioi (0 : ℝ) := hx
      rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hpx]
      dsimp only [f]
      rw [neg_sq, neg_pow, mul_assoc]
    · have hnx : -x ∉ Iio (0 : ℝ) := fun h => hx (neg_lt_zero.mp h)
      have hpx : x ∉ Ioi (0 : ℝ) := hx
      simp only [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hpx]
  change (∫ x, f x) = _
  rw [← integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hf,
    compl_Iio, integral_Ici_eq_integral_Ioi, hneg]
  change (-1 : ℝ) ^ k * (∫ x : ℝ in Ioi 0, x ^ k * Real.exp (-(x ^ 2))) +
    (∫ x : ℝ in Ioi 0, x ^ k * Real.exp (-(x ^ 2))) = _
  rw [halfMoment, gaussianMoment]
  ring

private def coordMonomial {N : ℕ} (d : Fin N →₀ ℕ) (x : Space N) : ℝ :=
  ∏ i, x i ^ d i

private lemma monomialIntegrable {N : ℕ} (d : Fin N →₀ ℕ) :
    Integrable (fun x : UnitSphere N => coordMonomial d (x : Space N))
      (volume : Measure (Space N)).toSphere := by
  have hc : Continuous (fun x : UnitSphere N => coordMonomial d (x : Space N)) := by
    unfold coordMonomial
    exact continuous_finsetProd _ fun i _ =>
      ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp continuous_subtype_val).pow _
  have : CompactSpace (UnitSphere N) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma ambientMoment {N : ℕ} (d : Fin N →₀ ℕ) :
    (∫ x : Space N, coordMonomial d x * Real.exp (-(‖x‖ ^ 2))) =
      ∏ i, gaussianMoment (d i) := by
  let e := MeasurableEquiv.toLp 2 (Fin N → ℝ)
  let g : (Fin N → ℝ) → ℝ := fun x => ∏ i, x i ^ d i * Real.exp (-(x i ^ 2))
  calc
    _ = ∫ x : Space N, g (e.symm x) := by
      apply integral_congr_ae
      filter_upwards with x
      have hn : ‖x‖ ^ 2 = ∑ i : Fin N, x i ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin N => ℝ) x
      simp only [g, coordMonomial, hn, Finset.prod_mul_distrib, ← Real.exp_sum,
        ← Finset.sum_neg_distrib]
      rfl
    _ = ∫ x : Fin N → ℝ, g x :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).integral_comp' g
    _ = _ := by
      exact (integral_fintype_prod_volume_eq_prod
        (fun i (t : ℝ) => t ^ d i * Real.exp (-(t ^ 2)))).trans
        (Finset.prod_congr rfl fun i _ => lineMoment (d i))

private lemma radialMoment (k j : ℕ) :
    (∫ r : Ioi (0 : ℝ), (r : ℝ) ^ j * Real.exp (-((r : ℝ) ^ 2)) ∂Measure.volumeIoiPow k) =
    (1 / 2) * Real.Gamma ((((k + j : ℕ) : ℝ) + 1) / 2) := by
  let w : Ioi (0 : ℝ) → ℝ≥0 := fun r => Real.toNNReal ((r : ℝ) ^ k)
  have hw : Measurable w := by unfold w; fun_prop
  change (∫ r : Ioi (0 : ℝ), (r : ℝ) ^ j * Real.exp (-((r : ℝ) ^ 2))
    ∂(Measure.comap Subtype.val volume).withDensity (fun r => (w r : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hw, ← halfMoment]
  calc
    _ = ∫ r : Ioi (0 : ℝ), (r : ℝ) ^ (k + j) * Real.exp (-((r : ℝ) ^ 2))
        ∂Measure.comap Subtype.val volume := by
      apply integral_congr_ae
      filter_upwards with r
      have hr : 0 ≤ (r : ℝ) := r.property.le
      simp [w, NNReal.smul_def, Real.toNNReal_of_nonneg (pow_nonneg hr k), pow_add, mul_assoc]
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ (k + j) * Real.exp (-(r ^ 2)))

private lemma sphereMonomial {N : ℕ} (hN : 0 < N) (d : Fin N →₀ ℕ) :
    (∫ x : UnitSphere N, coordMonomial d (x : Space N)
      ∂(volume : Measure (Space N)).toSphere) = sphereMoment d := by
  let μ : Measure (Space N) := volume
  let j : ℕ := ∑ i, d i
  have hdim : Module.finrank ℝ (Space N) = N := by simp [finrank_euclideanSpace]
  have : Nontrivial (Space N) := Module.finrank_pos_iff.mp (hdim.symm ▸ hN)
  let e := (homeomorphUnitSphereProd (Space N)).toMeasurableEquiv
  have he : MeasurePreserving e (μ.comap Subtype.val)
      (μ.toSphere.prod (Measure.volumeIoiPow (N - 1))) := by
    change MeasurePreserving (homeomorphUnitSphereProd (Space N)) (μ.comap Subtype.val)
      (μ.toSphere.prod (Measure.volumeIoiPow (N - 1)))
    simpa only [hdim] using μ.measurePreserving_homeomorphUnitSphereProd
  let f : Space N → ℝ := fun x => coordMonomial d x * Real.exp (-(‖x‖ ^ 2))
  have hpolar : (∫ x, f x ∂μ) =
      (∫ x : UnitSphere N, coordMonomial d (x : Space N) ∂μ.toSphere) *
      (∫ r : Ioi (0 : ℝ), (r : ℝ) ^ j * Real.exp (-((r : ℝ) ^ 2))
        ∂Measure.volumeIoiPow (N - 1)) := by
    calc
      _ = ∫ x : ({(0 : Space N)}ᶜ : Set (Space N)), f (x : Space N)
            ∂Measure.comap Subtype.val μ := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
      _ = ∫ z : UnitSphere N × Ioi (0 : ℝ), f ((e.symm z).val)
            ∂μ.toSphere.prod (Measure.volumeIoiPow (N - 1)) :=
        (he.symm.integral_comp' (fun x => f x.val)).symm
      _ = ∫ z : UnitSphere N × Ioi (0 : ℝ), coordMonomial d (z.1 : Space N) *
            ((z.2 : ℝ) ^ j * Real.exp (-((z.2 : ℝ) ^ 2)))
            ∂μ.toSphere.prod (Measure.volumeIoiPow (N - 1)) := by
        apply integral_congr_ae
        filter_upwards with z
        have hs : ‖(z.1 : Space N)‖ = 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using z.1.property
        have hr : 0 ≤ (z.2 : ℝ) := z.2.property.le
        change f ((z.2 : ℝ) • (z.1 : Space N)) = _
        simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hs, mul_one]
        simp only [coordMonomial, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_pow,
          Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, j]
        ring
      _ = _ := integral_prod_mul (fun x : UnitSphere N => coordMonomial d (x : Space N))
        (fun r : Ioi (0 : ℝ) => (r : ℝ) ^ j * Real.exp (-((r : ℝ) ^ 2)))
  rw [radialMoment] at hpolar
  have hcast : (((N - 1 + j : ℕ) : ℝ) + 1) = (N : ℝ) + ∑ i, (d i : ℝ) := by
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN.ne')]
    simp only [j, Nat.cast_sum]
    ring
  rw [hcast] at hpolar
  have hd : (1 / 2 : ℝ) * Real.Gamma (((N : ℝ) + ∑ i, (d i : ℝ)) / 2) ≠ 0 := by
    apply ne_of_gt
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))
  unfold sphereMoment
  apply (eq_div_iff hd).2
  exact hpolar.symm.trans (ambientMoment d)

end OMA.Mo492695

open OMA.Mo492695

theorem OMA.solution : type_of% @OMA.S_mo_492695.main := by
  classical
  intro N hN u v n m
  let p := integrandPolynomial (u : Space N) (v : Space N) n m
  change _ = ∑ d ∈ p.support, p.coeff d * sphereMoment d
  have heval (x : UnitSphere N) :
      (1 + ⟪(u : Space N), (x : Space N)⟫) ^ n *
        (1 + ⟪(v : Space N), (x : Space N)⟫) ^ m =
      ∑ d ∈ p.support, p.coeff d * coordMonomial d (x : Space N) := by
    calc
      _ = MvPolynomial.eval (fun i => (x : Space N) i) p := by
        simp [p, integrandPolynomial, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      _ = _ := by
        rw [MvPolynomial.eval_eq]
        apply Finset.sum_congr rfl
        intro d _
        congr 1
        exact Finsupp.prod_fintype d (fun i k => (x : Space N) i ^ k) (fun _ => pow_zero _)
  simp_rw [heval]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro d _
    rw [integral_const_mul, sphereMonomial hN]
  · intro d _
    exact (monomialIntegrable d).const_mul _
