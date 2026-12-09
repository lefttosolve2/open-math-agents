import OMAStatements.S_arxiv_2211_14629

/-!
A vector in the kernel gives a quotient of generating functions for every phase.
The equations at the characteristic roots let the quotients extend continuously to
the closed disc. Their Taylor coefficients tend to zero by Parseval's identity.
The phase recurrence propagates a positive maximum of the coefficient norms
to arbitrarily large indices, which contradicts this decay.
-/

open scoped BigOperators Topology
open Filter Finset Set Metric MeasureTheory Complex AddCircle
open OMA.S_arxiv_2211_14629
namespace RuinProof

theorem onlyZeroHarmonic {J : Type*} [Finite J] (next : J → J) (κ : ℕ)
    (hκ : 0 < κ) (p : J → ℕ → ℝ)
    (hp_nonneg : ∀ j n, 0 ≤ p j n) (hp0 : ∀ j, 0 < p j 0)
    (hp_sum : ∀ j, HasSum (p j) 1) (a : J → ℕ → ℂ)
    (ha : ∀ j, Tendsto (a j) atTop (𝓝 0))
    (hrec : ∀ j n, a j n =
      ∑ i ∈ range (n + κ + 1), (p j i : ℂ) * a (next j) (n + κ - i)) :
    ∀ j n, a j n = 0 := by
  by_contra! h
  obtain ⟨j₀, n₀, h₀⟩ := h
  let K := ⋃ j, insert (0 : ℂ) (Set.range (a j))
  have hK : IsCompact K := isCompact_iUnion fun j => (ha j).isCompact_insert_range
  have hmem (j : J) (n : ℕ) : a j n ∈ K :=
    mem_iUnion.mpr ⟨j, Or.inr ⟨n, rfl⟩⟩
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨_, hmem j₀ n₀⟩ continuous_norm.continuousOn
  have hxpos : 0 < ‖x‖ := (norm_pos_iff.mpr h₀).trans_le (hmax (hmem j₀ n₀))
  have hbound : ∀ j n, ‖a j n‖ ≤ ‖x‖ := fun j n => hmax (hmem j n)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  obtain rfl | ⟨n, hn⟩ := Set.mem_insert_iff.mp hj
  · simp at hxpos
  have hstep (j : J) (n : ℕ) (hn : ‖a j n‖ = ‖x‖) :
      ‖a (next j) (n + κ)‖ = ‖x‖ := by
    apply le_antisymm (hbound _ _)
    by_contra! hlt
    have hsum := (hp_sum j).summable.sum_le_tsum (range (n + κ + 1))
      (fun i _ => hp_nonneg j i)
    rw [(hp_sum j).tsum_eq] at hsum
    have hslt : (∑ i ∈ range (n + κ + 1), p j i * ‖a (next j) (n + κ - i)‖) <
        ∑ i ∈ range (n + κ + 1), p j i * ‖x‖ := by
      apply Finset.sum_lt_sum
      · exact fun i _ => mul_le_mul_of_nonneg_left (hbound _ _) (hp_nonneg j i)
      · exact ⟨0, by simp, by simpa using mul_lt_mul_of_pos_left hlt (hp0 j)⟩
    have hnorm : ‖a j n‖ < ‖x‖ := calc
      ‖a j n‖ ≤ ∑ i ∈ range (n + κ + 1), p j i * ‖a (next j) (n + κ - i)‖ := by
        rw [hrec]
        simpa [norm_mul, abs_of_nonneg, hp_nonneg] using
          norm_sum_le (range (n + κ + 1))
            (fun i => (p j i : ℂ) * a (next j) (n + κ - i))
      _ < ∑ i ∈ range (n + κ + 1), p j i * ‖x‖ := hslt
      _ ≤ ‖x‖ := by rw [← Finset.sum_mul]; simpa using
        mul_le_mul_of_nonneg_right hsum (norm_nonneg x)
    exact hnorm.ne hn
  have hiterate (l : ℕ) : ‖a (next^[l] j) (n + l * κ)‖ = ‖x‖ := by
    induction l with
    | zero => simp [hn]
    | succ l ih =>
      rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
      exact hstep _ _ ih
  have hsmall : ∀ᶠ n in atTop, ∀ j, ‖a j n‖ < ‖x‖ := by
    rw [Filter.eventually_all]
    intro j
    exact (tendsto_order.mp (ha j).norm).2 _ (by simpa using hxpos)
  obtain ⟨m, hm⟩ := eventually_atTop.mp hsmall
  have hle : m ≤ n + m * κ := by
    have := Nat.mul_le_mul_left m hκ
    omega
  exact (hm _ hle (next^[m] j)).ne (hiterate m)


abbrev disk : Set ℂ := closedBall 0 1

private theorem pgf_summable (p : ℕ → ℝ) (hp : Summable fun n => |p n|)
    {z : ℂ} (hz : z ∈ disk) : Summable fun n => (p n : ℂ) * z ^ n := by
  apply Summable.of_norm_bounded hp
  intro n
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz))

theorem pgf_differentiableOn (p : ℕ → ℝ) (hp : Summable fun n => |p n|)
    (hfirst : Summable fun n : ℕ => (n : ℝ) * |p n|) :
    DifferentiableOn ℂ (pgf p) disk := by
  intro a ha
  let term (n : ℕ) (z : ℂ) : ℂ :=
    (p n : ℂ) * ∑ k ∈ range n, z ^ k * a ^ (n - 1 - k)
  let divdiff (z : ℂ) : ℂ := ∑' n, term n z
  have hnorm (n : ℕ) (z : ℂ) (hz : z ∈ disk) : ‖term n z‖ ≤ (n : ℝ) * |p n| := by
    dsimp only [term]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (n : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      ‖∑ k ∈ range n, z ^ k * a ^ (n - 1 - k)‖ ≤
          ∑ k ∈ range n, ‖z ^ k * a ^ (n - 1 - k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, norm_pow, norm_pow]
        exact mul_le_one₀
          (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz))
          (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp ha))
      _ = (n : ℝ) := by simp
  have hcont : ContinuousOn divdiff disk := by
    apply continuousOn_tsum (u := fun n : ℕ => (n : ℝ) * |p n|) _ hfirst hnorm
    intro n
    dsimp [term]
    fun_prop
  have hfactor (z : ℂ) (hz : z ∈ disk) : divdiff z * (z - a) = pgf p z - pgf p a := by
    dsimp only [divdiff]
    rw [← tsum_mul_right, pgf, pgf,
      ← Summable.tsum_sub (pgf_summable p hp hz) (pgf_summable p hp ha)]
    apply tsum_congr
    intro n
    dsimp only [term]
    rw [mul_assoc, geom_sum₂_mul, mul_sub]
  suffices HasDerivWithinAt (pgf p) (divdiff a) disk a from this.differentiableWithinAt
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine (((hcont a ha).mono (sdiff_subset : disk \ {a} ⊆ disk)) :
    Tendsto divdiff (𝓝[disk \ {a}] a) (𝓝 (divdiff a))).congr' ?_
  have hdiff := eventually_mem_nhdsWithin (s := disk \ {a}) (a := a)
  filter_upwards [hdiff] with z hz
  have hza : z ≠ a := by simpa using hz.2
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  rw [← hfactor z hz.1]
  field_simp



noncomputable def continuedQuotient (num den : ℂ → ℂ) (z : ℂ) : ℂ :=
  if den z = 0 then derivWithin num disk z / derivWithin den disk z else num z / den z

theorem continuedQuotient_continuous (num den : ℂ → ℂ)
    (hn : DifferentiableOn ℂ num disk) (hd : DifferentiableOn ℂ den disk)
    (hroot : ∀ z ∈ disk, den z = 0 → num z = 0 ∧ derivWithin den disk z ≠ 0) :
    ContinuousOn (continuedQuotient num den) disk := by
  intro a ha
  by_cases hda : den a = 0
  · obtain ⟨hna, hder⟩ := hroot a ha hda
    have hnum := hasDerivWithinAt_iff_tendsto_slope.mp
      (show HasDerivWithinAt num (derivWithin num disk a) disk a from (hn a ha).hasDerivWithinAt)
    have hden := hasDerivWithinAt_iff_tendsto_slope.mp
      (show HasDerivWithinAt den (derivWithin den disk a) disk a from (hd a ha).hasDerivWithinAt)
    have ht := hnum.div hden hder
    let q := fun z => num z / den z
    let v := derivWithin num disk a / derivWithin den disk a
    have hq : ContinuousWithinAt (Function.update q a v) disk a := by
      apply continuousWithinAt_update_same.mpr
      refine ht.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin (s := disk \ {a}) (a := a)] with z hz
      have haz : z ≠ a := by simpa using hz.2
      change slope num a z / slope den a z = num z / den z
      simp only [slope, vsub_eq_sub, smul_eq_mul, hna, hda, sub_zero]
      by_cases hdz : den z = 0
      · simp [hdz]
      · field_simp
    refine hq.congr_of_eventuallyEq ?_ ?_
    · change ∀ᶠ z in 𝓝[disk] a, continuedQuotient num den z = Function.update q a v z
      rw [eventually_nhdsWithin_iff]
      have he : ∀ᶠ z in 𝓝[disk \ {a}] a, slope den a z ≠ 0 := hden.eventually_ne hder
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hz hzd
      by_cases hza : z = a
      · subst z
        simp [continuedQuotient, hda, v]
      · have hdz : den z ≠ 0 := by
          have := hz (⟨hzd, hza⟩ : z ∈ disk \ {a})
          intro h
          exact this (by simp [slope, h, hda])
        simp [continuedQuotient, hdz, q, Function.update_of_ne hza]
    · simp [v, continuedQuotient, hda]
  · have hq := (hn a ha).continuousWithinAt.div (hd a ha).continuousWithinAt hda
    refine hq.congr_of_eventuallyEq ?_ (by simp [continuedQuotient, hda])
    filter_upwards [((hd a ha).continuousWithinAt).eventually_ne hda] with z hz
    simp [continuedQuotient, hz]

theorem continuedQuotient_series (num den : ℂ → ℂ)
    (hn : DifferentiableOn ℂ num disk) (hd : DifferentiableOn ℂ den disk)
    (hroot : ∀ z ∈ disk, den z = 0 → num z = 0 ∧ derivWithin den disk z ≠ 0)
    (hfinite : ({z | z ∈ disk ∧ den z = 0} : Set ℂ).Finite) :
    HasFPowerSeriesOnBall (continuedQuotient num den)
      (cauchyPowerSeries (continuedQuotient num den) 0 1) 0 1 := by
  refine Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (R := 1) (c := 0) hfinite.countable (continuedQuotient_continuous num den hn hd hroot) ?_ (by norm_num)
  intro a ha
  have had : a ∈ ball (0 : ℂ) 1 := ha.1
  have hadd : a ∈ disk := ball_subset_closedBall had
  have hda : den a ≠ 0 := fun h => ha.2 ⟨hadd, h⟩
  have hd' := (hd a hadd).differentiableAt (mem_of_superset (isOpen_ball.mem_nhds had) ball_subset_closedBall)
  have hn' := (hn a hadd).differentiableAt (mem_of_superset (isOpen_ball.mem_nhds had) ball_subset_closedBall)
  apply (hn'.div hd' hda).congr_of_eventuallyEq
  filter_upwards [hd'.continuousAt.eventually_ne hda] with z hz
  simp [continuedQuotient, hz]



noncomputable def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (cauchyPowerSeries f 0 1).coeff n

private theorem coeff_eq_fourierCoeff [Fact (0 < 2 * Real.pi)] (f : ℂ → ℂ) (n : ℕ) :
    coeff f n =
      fourierCoeff (T := 2 * Real.pi) (fun x => f (AddCircle.toCircle x : ℂ)) (n : ℤ) := by
  unfold coeff FormalMultilinearSeries.coeff
  change (cauchyPowerSeries f 0 1 n) (fun _ => (1 : ℂ)) = _
  rw [cauchyPowerSeries_apply, fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [circleIntegral, deriv_circleMap, sub_zero, zero_add, one_div,
    smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  have he : circleMap 0 1 t ≠ 0 := by simp [circleMap]
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [fourier_coe_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have ht : (Complex.exp (2 * (Real.pi : ℂ) * I * (↑(-(n : ℤ)) : ℂ) * (t : ℂ) /
        (2 * Real.pi : ℝ)) : ℂ) = (circleMap 0 1 t)⁻¹ ^ n := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Int.cast_neg, Int.cast_natCast, circleMap,
      Complex.ofReal_one, zero_add, one_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    field_simp
  rw [ht]
  have htc : (Circle.exp (2 * Real.pi / (2 * Real.pi) * t) : ℂ) = circleMap 0 1 t := by
    rw [Circle.coe_exp, div_self Real.two_pi_pos.ne']
    simp [circleMap, mul_comm]
  rw [← Circle.coe_exp, htc]
  field_simp

theorem coeff_tendsto_zero (f : ℂ → ℂ) (hf : ContinuousOn f disk) :
    Tendsto (coeff f) atTop (𝓝 0) := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let g (x : AddCircle (2 * Real.pi)) : ℂ := f (AddCircle.toCircle x : ℂ)
  have hg : Continuous g := hf.comp_continuous
    (continuous_subtype_val.comp AddCircle.continuous_toCircle)
    (fun x => mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)
  have hm : MemLp g 2 haarAddCircle := hg.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hsum := (hasSum_sq_fourierCoeff hm.toLp).summable
  rw [fourierCoeff_congr_ae hm.coeFn_toLp] at hsum
  have ht : Tendsto (fun n : ℕ => ‖coeff f n‖ ^ 2) atTop (𝓝 0) := by
    have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
    have h : Summable (fun n : ℕ => ‖fourierCoeff g (n : ℤ)‖ ^ 2) := hsum.comp_injective hi
    convert h.tendsto_atTop_zero using 1
    funext n
    rw [coeff_eq_fourierCoeff]
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg (‖coeff f n‖))] at h
  rw [dist_zero_right]
  nlinarith [norm_nonneg (coeff f n)]


abbrev openDisk : Set ℂ := ball 0 1

/-- Coefficients of a series which is absolutely convergent on the open unit disc. -/
def DiskSeries (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z ∈ openDisk, (Summable fun n => ‖a n * z ^ n‖) ∧
    HasSum (fun n => a n * z ^ n) (f z)

theorem DiskSeries.powerSeriesAt {f : ℂ → ℂ} {a : ℕ → ℂ} (hf : DiskSeries f a) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [isOpen_ball.mem_nhds (show (0 : ℂ) ∈ openDisk by simp [openDisk])] with z hz
  simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using (hf z hz).2

theorem DiskSeries.unique {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : DiskSeries f a) (hg : DiskSeries g b)
    (he : f =ᶠ[𝓝 0] g) : a = b := by
  have h := hf.powerSeriesAt.eq_formalMultilinearSeries_of_eventually hg.powerSeriesAt he
  funext n
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) h

theorem DiskSeries.sub {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : DiskSeries f a) (hg : DiskSeries g b) :
    DiskSeries (fun z => f z - g z) (fun n => a n - b n) := by
  intro z hz
  obtain ⟨hfa, hfs⟩ := hf z hz
  obtain ⟨hga, hgs⟩ := hg z hz
  constructor
  · simp_rw [sub_mul]
    exact Summable.of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => norm_sub_le _ _) (hfa.add hga)
  · simpa [sub_mul] using hfs.sub hgs

noncomputable def convolution (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range (n + 1), a i * b (n - i)

theorem DiskSeries.mul {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : DiskSeries f a) (hg : DiskSeries g b) :
    DiskSeries (fun z => f z * g z) (convolution a b) := by
  intro z hz
  obtain ⟨hfa, hfs⟩ := hf z hz
  obtain ⟨hga, hgs⟩ := hg z hz
  have hc (n : ℕ) : (∑ i ∈ range (n + 1), (a i * z ^ i) * (b (n - i) * z ^ (n - i))) =
      convolution a b n * z ^ n := by
    rw [convolution, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    calc
      (a i * z ^ i) * (b (n - i) * z ^ (n - i)) =
          a i * b (n - i) * z ^ (i + (n - i)) := by rw [pow_add]; ring
      _ = _ := by rw [Nat.add_sub_of_le hi']
  constructor
  · simpa only [hc] using summable_norm_sum_mul_range_of_summable_norm hfa hga
  · simpa only [hc, hfs.tsum_eq, hgs.tsum_eq] using hasSum_sum_range_mul_of_summable_norm hfa hga

noncomputable def monomial (κ n : ℕ) : ℂ := if n = κ then 1 else 0

theorem monomial_series (κ : ℕ) : DiskSeries (fun z => z ^ κ) (monomial κ) := by
  intro z _
  constructor
  · apply (hasSum_single κ (f := fun n => ‖monomial κ n * z ^ n‖) _).summable
    intro n hn
    simp [monomial, hn]
  · suffices h : HasSum (fun n => monomial κ n * z ^ n) (monomial κ κ * z ^ κ) by
      simpa [monomial] using h
    exact hasSum_single κ (fun n hn => by simp [monomial, hn])

theorem convolution_monomial (κ n : ℕ) (a : ℕ → ℂ) :
    convolution (monomial κ) a n = if κ ≤ n then a (n - κ) else 0 := by
  simp [convolution, monomial, ite_mul, Finset.sum_ite_eq']

theorem DiskSeries.cauchy {f : ℂ → ℂ}
    (h : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 1) 0 1) :
    DiskSeries f (cauchyPowerSeries f 0 1).coeff := by
  intro z hz
  have hze : z ∈ eball (0 : ℂ) (1 : ENNReal) := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    exact hz
  have hs := h.hasSum hze
  rw [zero_add] at hs
  simp_rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm (z ^ _)] at hs
  exact ⟨hs.summable.norm, hs⟩


theorem prod_start (G : ℕ → ℂ) (n j : ℕ) :
    (∏ i ∈ range (n + 1), G (j + i)) = G j * ∏ i ∈ range n, G (j + 1 + i) := by
  rw [prod_range_succ']
  simp [add_comm, add_left_comm, mul_comm]

theorem row_append (G P : ℕ → ℂ) (s : ℂ) (n j : ℕ) :
    rowNumerator G P s (n + 1) j =
      s * rowNumerator G P s n j + (∏ i ∈ range n, G (j + i)) * P (j + n) := by
  induction n generalizing j with
  | zero => simp [rowNumerator]
  | succ n ih =>
    rw [rowNumerator, ih (j + 1), prod_start, rowNumerator, pow_succ]
    rw [show j + 1 + n = j + (n + 1) by omega]
    ring

theorem row_step (G P : ℕ → ℂ) (s : ℂ) (N : ℕ) (hN : 0 < N)
    (hP : Function.Periodic P N) (j : ℕ) :
    G j * rowNumerator G P s N (j + 1) - s * rowNumerator G P s N j =
      ((∏ i ∈ range N, G (j + i)) - s ^ N) * P j := by
  cases N with
  | zero => omega
  | succ n =>
    rw [row_append _ _ _ n (j+1), rowNumerator, prod_start, pow_succ]
    rw [show j + 1 + n = j + (n + 1) by omega, hP j]
    ring

theorem cyclic_prod (G : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hG : Function.Periodic G N) (j : ℕ) :
    (∏ i ∈ range N, G (j+i)) = ∏ i ∈ range N, G i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    cases N with
    | zero => omega
    | succ n =>
      rw [prod_range_succ (f := fun i => G (j + 1 + i)), prod_start]
      rw [show j + 1 + n = j + (n + 1) by omega, hG j]
      ring

theorem phase_of_lt {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j < N) :
    phase hN j = ⟨j, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)

theorem phase_add_period {N : ℕ} (hN : 0 < N) (j : ℕ) :
    phase hN (j + N) = phase hN j := Fin.ext (Nat.add_mod_right _ _)

theorem phase_succ {N : ℕ} (hN : 0 < N) (j : ℕ) :
    phase hN ((phase hN j : ℕ) + 1) = phase hN (j + 1) := by
  apply Fin.ext
  change (j % N + 1) % N = (j + 1) % N
  rw [Nat.mod_add_mod]

theorem row_period {N : ℕ} (hN : 0 < N) (G P : Fin N → ℂ) (s : ℂ) (l j : ℕ) :
    rowNumerator (G ∘ phase hN) (P ∘ phase hN) s l (phase hN j : ℕ) =
      rowNumerator (G ∘ phase hN) (P ∘ phase hN) s l j := by
  induction l generalizing j with
  | zero => simp [rowNumerator]
  | succ l ih =>
    rw [rowNumerator, rowNumerator]
    have h₀ : phase hN (phase hN j : ℕ) = phase hN j := by
      apply Fin.ext
      exact Nat.mod_mod _ _
    simp only [Function.comp_apply, h₀]
    rw [← ih ((phase hN j : ℕ) + 1), phase_succ, ih (j+1)]

theorem pgf_zero (p : ℕ → ℝ) : pgf p 0 = p 0 := by
  rw [pgf, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

theorem cyclic_prod_eq_fin {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) (j : ℕ) :
    (∏ i ∈ range N, f (phase hN (j+i))) = ∏ i : Fin N, f i := by
  rw [cyclic_prod (fun i => f (phase hN i)) N hN (fun i => congrArg f (phase_add_period hN i))]
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  rw [phase_of_lt hN i.isLt]


noncomputable def columnCoeff {κ : ℕ} (p : ℕ → ℝ) (m : Fin κ → ℂ) (n : ℕ) : ℂ :=
  if h : n < κ then
    ∑ i : Fin κ, if i ≤ (⟨n, h⟩ : Fin κ) then
      m i * (∑ r ∈ range (n - i.val + 1), (p r : ℂ))
    else 0
  else 0

theorem column_series {κ : ℕ} (p : ℕ → ℝ) (m : Fin κ → ℂ) :
    DiskSeries (columnPoly p m) (columnCoeff p m) := by
  intro z _
  have hzero (n : ℕ) (hn : n ∉ range κ) : columnCoeff p m n = 0 := by
    rw [columnCoeff, dif_neg (fun h => hn (Finset.mem_range.mpr h))]
  constructor
  · exact (hasSum_sum_of_ne_finset_zero (s := range κ)
      (f := fun n => ‖columnCoeff p m n * z ^ n‖)
      (fun n hn => by simp [hzero n hn])).summable
  · have hpoly : columnPoly p m z = ∑ n ∈ range κ, columnCoeff p m n * z ^ n := by
      rw [columnPoly, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro n _
      simp [columnCoeff, n.isLt]
    rw [hpoly]
    exact hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hzero n hn])

theorem column_injective {κ : ℕ} (p : ℕ → ℝ) (h0 : 0 < p 0) (m : Fin κ → ℂ)
    (hz : ∀ n, columnCoeff p m n = 0) : ∀ i, m i = 0 := by
  have aux (n : ℕ) : ∀ (h : n < κ), m ⟨n, h⟩ = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have h := hz n
      rw [columnCoeff, dif_pos hn] at h
      rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin κ)] at h
      · simp only [le_refl, if_true, Nat.sub_self, zero_add, sum_range_one] at h
        exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast h0.ne')
      · intro i _ hi
        split
        · rename_i hle
          have hlt : i.val < n := by
            exact lt_of_le_of_ne (show i.val ≤ n from hle) (fun heq => hi (Fin.ext heq))
          have := ih i.val hlt i.isLt
          simpa only [Fin.eta, zero_mul] using congrArg
            (fun a => a * ∑ r ∈ range (n - i.val + 1), (p r : ℂ)) this
        · rfl
      · simp
  exact fun i => aux i.val i.isLt

theorem pgf_series (p : ℕ → ℝ) (hp : Summable fun n => |p n|) :
    DiskSeries (pgf p) (fun n => (p n : ℂ)) := by
  intro z hz
  have hnorm : Summable (fun n => ‖(p n : ℂ) * z ^ n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hp
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)
  exact ⟨hnorm, hnorm.of_norm.hasSum⟩

theorem prove :
    type_of% @OMA.S_arxiv_2211_14629.main := by
  intro N κ hN hκ p hp hp_sum hp0 hpfirst _ α hα roots hsimp m hm
  let D := characteristic κ p
  let G (j : Fin N) (z : ℂ) := pgf (p j) z
  let P (j : Fin N) (z : ℂ) := columnPoly (p j) (m j) z
  let R (j : ℕ) (z : ℂ) :=
    rowNumerator ((fun i => G i z) ∘ phase hN) ((fun i => P i z) ∘ phase hN) (z ^ κ) N j
  have hchar : ∀ z, D z = (∏ i : Fin N, G i z) - z ^ (κ * N) := fun _ => rfl
  have hD0 : D 0 ≠ 0 := by
    rw [hchar, zero_pow (Nat.mul_ne_zero hκ.ne' hN.ne'), sub_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    change pgf (p i) 0 ≠ 0
    rw [pgf_zero]
    exact_mod_cast (hp0 i).ne'
  have hRnext (j : ℕ) (z : ℂ) :
      G (phase hN j) z * R (j + 1) z - z ^ κ * R j z = D z * P (phase hN j) z := by
    have he := row_step ((fun i => G i z) ∘ phase hN) ((fun i => P i z) ∘ phase hN)
      (z ^ κ) N hN (fun i => congrArg (fun k => P k z) (phase_add_period hN i)) j
    have hprod := cyclic_prod_eq_fin hN (fun i => G i z) j
    rw [hchar]
    simpa only [R, Function.comp_apply, ← pow_mul, hprod] using he
  have hRroot (z : ℂ) (hz : z ∈ disk) (hdz : D z = 0) : ∀ j, R j z = 0 := by
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      exact hD0 hdz
    have hprod : (∏ i : Fin N, G i z) ≠ 0 := by
      have he := sub_eq_zero.mp ((hchar z).symm.trans hdz)
      rw [he]
      exact pow_ne_zero _ hz0
    have hGne (j : Fin N) : G j z ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod j (mem_univ j)
    have ha : z ∈ Set.range α := roots.symm ▸ (show z ∈ {z | z ∈ disk ∧ D z = 0} from ⟨hz, hdz⟩)
    intro j
    induction j with
    | zero =>
      obtain ⟨i, rfl⟩ := ha
      exact hm i
    | succ j ih =>
      have h := hRnext j z
      rw [hdz, ih, mul_zero, sub_zero, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (hGne _)
  have hpabs (j : Fin N) : Summable fun n => |p j n| := by
    simpa [abs_of_nonneg, hp] using (hp_sum j).summable
  have hG (j : Fin N) : DifferentiableOn ℂ (G j) disk :=
    pgf_differentiableOn _ (hpabs j) (by simpa [abs_of_nonneg, hp] using hpfirst j)
  have hPoly (j : Fin N) : DifferentiableOn ℂ (P j) disk := by
    apply Differentiable.differentiableOn
    unfold P columnPoly
    fun_prop
  have hD : DifferentiableOn ℂ D disk := by
    exact (DifferentiableOn.fun_finsetProd (fun i _ => hG i)).sub (differentiable_id.pow _).differentiableOn
  have hR : ∀ j, DifferentiableOn ℂ (R j) disk := by
    have general (k : ℕ) : ∀ j : ℕ, DifferentiableOn ℂ (fun z =>
        rowNumerator ((fun i => G i z) ∘ phase hN) ((fun i => P i z) ∘ phase hN) (z ^ κ) k j) disk := by
      induction k with
      | zero =>
        intro j
        simp only [rowNumerator]
        exact differentiableOn_const (0 : ℂ)
      | succ k ih =>
        intro j
        simp only [rowNumerator, Function.comp_apply]
        exact (((differentiable_id.pow κ).pow k).differentiableOn.mul (hPoly _)).add
          ((hG _).mul (ih (j + 1)))
    exact general N
  have hroot (j : ℕ) : ∀ z ∈ disk, D z = 0 →
      R j z = 0 ∧ derivWithin D disk z ≠ 0 := by
    intro z hz hdz
    have ha : z ∈ Set.range α := roots.symm ▸ (show z ∈ {z | z ∈ disk ∧ D z = 0} from ⟨hz, hdz⟩)
    obtain ⟨i, rfl⟩ := ha
    exact ⟨hRroot _ hz hdz j, hsimp i⟩
  have hfinite : ({z | z ∈ disk ∧ D z = 0} : Set ℂ).Finite :=
    roots ▸ Set.finite_range α
  let H (j : Fin N) := continuedQuotient (R j.val) D
  let next (j : Fin N) := phase hN (j.val + 1)
  let a (j : Fin N) := coeff (H j)
  have hH (j : Fin N) : ContinuousOn (H j) disk :=
    continuedQuotient_continuous _ _ (hR _) hD (hroot _)
  have hseries (j : Fin N) : DiskSeries (H j) (a j) :=
    DiskSeries.cauchy (continuedQuotient_series _ _ (hR _) hD (hroot _) hfinite)
  have hrelation (j : Fin N) :
      (fun z => G j z * H (next j) z - z ^ κ * H j z) =ᶠ[𝓝 0] P j := by
    have hDcont : ContinuousAt D 0 := (hD 0 (by simp [disk])).continuousWithinAt.continuousAt
      (mem_of_superset (ball_mem_nhds 0 zero_lt_one) ball_subset_closedBall)
    filter_upwards [hDcont.eventually_ne hD0] with z hdz
    have he := hRnext j.val z
    have hw : R (next j).val z = R (j.val + 1) z :=
      row_period hN (fun i => G i z) (fun i => P i z) (z ^ κ) N (j.val + 1)
    have hj : phase hN j.val = j := phase_of_lt hN j.isLt
    rw [hj] at he
    simp only [H, continuedQuotient, hdz, if_false, hw]
    calc
      G j z * (R (j.val + 1) z / D z) - z ^ κ * (R j.val z / D z) =
          (G j z * R (j.val + 1) z - z ^ κ * R j.val z) / D z := by ring
      _ = P j z := by rw [he, mul_comm, mul_div_cancel_right₀ _ hdz]
  have hcoeff (j : Fin N) (n : ℕ) :
      convolution (fun i => (p j i : ℂ)) (a (next j)) n -
      convolution (monomial κ) (a j) n = columnCoeff (p j) (m j) n := by
    have hg := pgf_series (p j) (hpabs j)
    have hh := ((hg.mul (hseries (next j))).sub
      ((monomial_series κ).mul (hseries j))).unique (column_series (p j) (m j)) (hrelation j)
    exact congrFun hh n
  have hrec (j : Fin N) (n : ℕ) : a j n =
      ∑ i ∈ range (n + κ + 1), (p j i : ℂ) * a (next j) (n + κ - i) := by
    have h := hcoeff j (n + κ)
    rw [convolution_monomial, if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel,
      columnCoeff, dif_neg (by omega)] at h
    exact (sub_eq_zero.mp h).symm
  have hzero := onlyZeroHarmonic next κ hκ p hp hp0 hp_sum a
    (fun j => coeff_tendsto_zero _ (hH j)) hrec
  intro j
  apply column_injective _ (hp0 j)
  intro n
  simpa [convolution, hzero] using (hcoeff j n).symm


end RuinProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_14629.main := RuinProof.prove
