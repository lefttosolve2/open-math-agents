import OMAStatements.S_mo_286015

open Set MeasureTheory Filter
open scoped FourierTransform ENNReal Topology

namespace OMA.ZakCounterexample

noncomputable section

/-- The tent is supported inside one period. -/
private def tent (x : ℝ) : ℝ := max 0 (min (x - 1 / 2) (1 - x))

private def weight (n : ℕ) (x : ℝ) : ℝ := tent x * (1 - tent x) ^ n

private def pulse (n : ℕ) (x : ℝ) : ℝ := weight n (x - n)

private def input (x : ℝ) : ℂ := (∑' n : ℕ, pulse n x : ℝ)

private lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

private lemma tent_le (x : ℝ) : tent x ≤ 1 / 4 := by
  unfold tent
  apply max_le (by norm_num)
  rcases le_total x (3 / 4) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

private lemma tent_pos (x : ℝ) : 0 < tent x ↔ 1 / 2 < x ∧ x < 1 := by
  unfold tent
  simp

private lemma weight_nonneg (n : ℕ) (x : ℝ) : 0 ≤ weight n x := by
  unfold weight
  exact mul_nonneg (tent_nonneg x) (pow_nonneg (by linarith [tent_le x]) _)

private lemma weights_sum (x : ℝ) :
    HasSum (fun n : ℕ => weight n x) (if 0 < tent x then 1 else 0) := by
  by_cases h : 0 < tent x
  · rw [if_pos h]
    have ht := tent_le x
    have hg : ‖1 - tent x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have hs := (hasSum_geometric_of_norm_lt_one hg).mul_left (tent x)
    have he : tent x * (1 - (1 - tent x))⁻¹ = 1 := by
      rw [sub_sub_cancel, mul_inv_cancel₀ (ne_of_gt h)]
    rwa [he] at hs
  · rw [if_neg h]
    have ht : tent x = 0 := le_antisymm (le_of_not_gt h) (tent_nonneg x)
    simp [weight, ht]

private lemma pulse_eq (x : ℝ) (n : ℕ) (h : (n : ℤ) ≠ ⌊x⌋) : pulse n x = 0 := by
  have hz : tent (x - n) = 0 := by
    apply le_antisymm _ (tent_nonneg _)
    by_contra! hp
    rcases (tent_pos _).mp hp with ⟨hl, hu⟩
    have he : ⌊x⌋ = (n : ℤ) := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    exact h he.symm
  simp [pulse, weight, hz]

private lemma input_of_floor (x : ℝ) (n : ℕ) (h : (n : ℤ) = ⌊x⌋) :
    input x = (weight n (x - n) : ℂ) := by
  unfold input
  rw [tsum_eq_single n]
  · rfl
  · intro m hm
    exact pulse_eq _ _ (by simpa [← h] using hm)

private lemma input_of_neg_floor (x : ℝ) (h : ⌊x⌋ < 0) : input x = 0 := by
  unfold input
  have eq : (fun n => pulse n x) = (fun _ : ℕ => (0 : ℝ)) := by
    funext n
    exact pulse_eq _ _ (by omega)
  simp [eq]

private lemma continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

private lemma continuous_weight (n : ℕ) : Continuous (weight n) := by
  exact continuous_tent.mul ((continuous_const.sub continuous_tent).pow n)

private lemma continuous_pulse (n : ℕ) : Continuous (pulse n) :=
  (continuous_weight n).comp (continuous_id.sub continuous_const)

private lemma pulse_summable (x : ℝ) : Summable fun n => pulse n x := by
  apply summable_of_ne_finset_zero (s := {⌊x⌋.toNat})
  intro n hn
  exact pulse_eq _ _ (by
    intro h
    exact hn (by simp [← h]))

private lemma weights_le_one (x : ℝ) : (∑' n, weight n x) ≤ 1 := by
  rw [(weights_sum x).tsum_eq]
  split <;> norm_num

private lemma weight_decay (n : ℕ) (x : ℝ) : weight n x ≤ 1 / (n + 1 : ℝ) := by
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    weight n x * (n + 1 : ℝ) = ∑ j ∈ Finset.range (n + 1), weight n x := by
      simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range (n + 1), weight j x := by
      apply Finset.sum_le_sum
      intro j hj
      have h : j ≤ n := by simpa using hj
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by linarith [tent_le x]) (by linarith [tent_nonneg x]) h)
        (tent_nonneg x)
    _ ≤ ∑' j, weight j x :=
      (weights_sum x).summable.sum_le_tsum _ (fun i _ => weight_nonneg i x)
    _ ≤ 1 := weights_le_one x

private lemma input_norm (x : ℝ) : ‖input x‖ = ∑' n : ℕ, pulse n x := by
  rw [input, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact tsum_nonneg fun n => weight_nonneg n _

private lemma input_bound (x : ℝ) : ‖input x‖ ≤ 1 := by
  by_cases hx : 0 ≤ ⌊x⌋
  · let n := ⌊x⌋.toNat
    rw [input_of_floor x n (Int.toNat_of_nonneg hx), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _)]
    exact (weight_decay _ _).trans (by
      apply (div_le_iff₀ (by positivity)).mpr
      simp)
  · simp [input_of_neg_floor x (lt_of_not_ge hx)]

private lemma input_continuous : Continuous input := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
  have he : input =ᶠ[𝓝 x] (fun y => ((∑ n ∈ Finset.range N, pulse n y : ℝ) : ℂ)) := by
    filter_upwards [Iio_mem_nhds (show x < (N : ℝ) by linarith)] with y hy
    unfold input
    congr 1
    apply tsum_eq_sum
    intro n hn
    exact pulse_eq _ _ (by
      intro h
      apply hn
      rw [Finset.mem_range]
      have hn' : (n : ℝ) ≤ y := by
        have hh := Int.floor_le y
        rw [← h] at hh
        exact_mod_cast hh
      exact_mod_cast hn'.trans_lt hy)
  exact ((Complex.continuous_ofReal.comp
    (continuous_finsetSum _ (fun n _ => continuous_pulse n))).continuousAt).congr he.symm

private lemma input_uniform : UniformContinuous input := by
  apply input_continuous.uniformContinuous_of_tendsto_cocompact
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹)
  have hev : ∀ᶠ y : ℝ in cocompact ℝ, y ∉ Icc 0 (N : ℝ) :=
    isCompact_Icc.compl_mem_cocompact
  filter_upwards [hev] with y hy
  rw [dist_zero_right]
  rcases lt_or_ge y 0 with hy0 | hy0
  · rw [input_of_neg_floor y (Int.floor_lt.mpr (by simpa using hy0)), norm_zero]
    exact hε
  · have hyN : (N : ℝ) < y := lt_of_not_ge (fun h => hy ⟨hy0, h⟩)
    have hfloor : (N : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hyN.le)
    have hyfloor : 0 ≤ ⌊y⌋ := by omega
    let n := ⌊y⌋.toNat
    have hn : N ≤ n := by omega
    rw [input_of_floor y n (Int.toNat_of_nonneg hyfloor), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _)]
    refine (weight_decay _ _).trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    rw [← one_div] at hN
    have hmul := (div_lt_iff₀ hε).mp hN
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

private lemma input_lintegral : (∫⁻ x, ENNReal.ofReal ‖input x‖) ≤ 1 := by
  have hp (x : ℝ) : ENNReal.ofReal ‖input x‖ = ∑' n, ENNReal.ofReal (pulse n x) := by
    rw [input_norm]
    exact ENNReal.ofReal_tsum_of_nonneg (fun n => weight_nonneg n _) (pulse_summable x)
  simp_rw [hp]
  rw [lintegral_tsum (fun n => ((continuous_pulse n).measurable.ennreal_ofReal).aemeasurable)]
  have hshift (n : ℕ) : (∫⁻ x, ENNReal.ofReal (pulse n x)) =
      ∫⁻ x, ENNReal.ofReal (weight n x) :=
    lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (weight n x)) (n : ℝ)
  simp_rw [hshift]
  rw [← lintegral_tsum (fun n => ((continuous_weight n).measurable.ennreal_ofReal).aemeasurable)]
  have hw (x : ℝ) : (∑' n, ENNReal.ofReal (weight n x)) =
      ENNReal.ofReal (if 0 < tent x then 1 else 0) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => weight_nonneg n x) (weights_sum x).summable,
      (weights_sum x).tsum_eq]
  simp_rw [hw]
  refine (lintegral_mono (g := (Icc (0 : ℝ) 1).indicator (fun _ => 1)) ?_).trans ?_
  · intro x
    dsimp only
    split_ifs with h
    · have hx := (tent_pos _).mp h
      simp [Set.indicator_of_mem (show x ∈ Icc (0 : ℝ) 1 by constructor <;> linarith)]
    · simp
  · simp [Real.volume_Icc]

private lemma input_integrable : Integrable input :=
  ⟨input_continuous.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr
    (input_lintegral.trans_lt (by simp))⟩

private lemma input_square_integrable : MemLp input 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm input_continuous.aestronglyMeasurable).mpr
  apply input_integrable.norm.mono' (input_continuous.norm.pow 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change |‖input x‖ ^ 2| ≤ ‖input x‖
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [input_bound x, norm_nonneg (input x)]

private lemma fourier_bound (ξ : ℝ) : ‖𝓕 input ξ‖ ≤ 1 := by
  have h : ‖𝓕 input ξ‖ ≤ ∫ x, ‖input x‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerSL ℝ).toLinearMap₁₂ input ξ
  apply h.trans
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => norm_nonneg (input x)) input_integrable.norm.aestronglyMeasurable]
  simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) input_lintegral

private lemma fourier_uniform : UniformContinuous (𝓕 input) := by
  apply Continuous.uniformContinuous_of_tendsto_cocompact _ (Real.zero_at_infty_fourier input)
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ input_integrable

private lemma uniform_vmo {f : ℝ → ℂ} (hf : UniformContinuous f) :
    OMA.S_mo_286015.VMO f := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x r hr hrd => ⟨f x, ?_⟩⟩
  have hmeas : MeasurableSet (OMA.S_mo_286015.segment x r) := measurableSet_Icc
  have hvol : volume (OMA.S_mo_286015.segment x r) = ENNReal.ofReal (2 * r) := by
    rw [OMA.S_mo_286015.segment, Real.volume_Icc]
    congr 1
    ring
  have hi : IntegrableOn (fun y => ‖f y - f x‖) (OMA.S_mo_286015.segment x r) :=
    ((hf.continuous.sub continuous_const).norm.continuousOn.integrableOn_compact isCompact_Icc)
  have hc : IntegrableOn (fun _ : ℝ => ε / 2) (OMA.S_mo_286015.segment x r) :=
    integrableOn_const (hvol ▸ ENNReal.ofReal_ne_top)
  calc
    _ ≤ ∫ _ in OMA.S_mo_286015.segment x r, ε / 2 := by
      refine setIntegral_mono_on hi hc hmeas fun y hy => ?_
      change x - r ≤ y ∧ y ≤ x + r at hy
      rw [← dist_eq_norm]
      refine (h ?_).le
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    _ < _ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol,
        ENNReal.toReal_ofReal (by positivity)]
      nlinarith

private def angle (w : ℝ) : ℂ := (↑(-2 * Real.pi * w) : ℂ) * Complex.I

private def spin (k : ℤ) (w : ℝ) : ℂ := Complex.exp ((k : ℂ) * angle w)

private lemma spin_norm (k : ℤ) (w : ℝ) : ‖spin k w‖ = 1 := by
  have e : (k : ℂ) * angle w = (↑((k : ℝ) * (-2 * Real.pi * w)) : ℂ) * Complex.I := by
    push_cast
    simp [angle, mul_assoc]
  rw [spin, e, Complex.norm_exp_ofReal_mul_I]

private lemma series_at (x w : ℝ) :
    OMA.S_mo_286015.zak input (x,w) =
      if 0 < tent (x - (⌊x⌋ : ℤ)) then
        spin (-⌊x⌋) w * (tent (x - (⌊x⌋ : ℤ)) : ℂ) *
          (1 - (1 - (tent (x - (⌊x⌋ : ℤ)) : ℂ)) * Complex.exp (angle w))⁻¹
      else 0 := by
  let d := ⌊x⌋
  let t := tent (x - (d : ℝ))
  have ht : 0 ≤ t := tent_nonneg _
  have ht' : t ≤ 1 / 4 := tent_le _
  let e : ℕ → ℤ := fun n => (n : ℤ) - d
  have he : Function.Injective e := by
    intro m n h
    simp [e] at h
    exact h
  let f : ℤ → ℂ := fun k => input (x + k) * spin k w
  have hsupport : Function.support f ⊆ range e := by
    intro k hk
    have hfloor : ⌊x + (k : ℝ)⌋ = d + k := Int.floor_add_intCast x k
    have hn : 0 ≤ d + k := by
      by_contra! hh
      exact hk (by simp [f, input_of_neg_floor _ (hfloor.trans_lt hh)])
    exact ⟨(d + k).toNat, by simp [e, Int.toNat_of_nonneg hn]⟩
  have hf (n : ℕ) : f (e n) = (spin (-d) w * (t : ℂ)) *
      (((1 - (t : ℂ)) * Complex.exp (angle w)) ^ n) := by
    have hfloor : (n : ℤ) = ⌊x + (e n : ℝ)⌋ := by
      rw [Int.floor_add_intCast]
      simp [e,d]
    have harg : x + (e n : ℝ) - n = x - (d : ℝ) := by
      simp [e]
      ring
    have hs : spin (e n) w = spin (-d) w * (Complex.exp (angle w)) ^ n := by
      rw [spin, spin, ← Complex.exp_nat_mul, ← Complex.exp_add]
      push_cast [e]
      ring_nf
    dsimp only [f]
    rw [input_of_floor _ n hfloor, harg, hs]
    simp only [weight, t, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one, mul_pow]
    ring
  have hzak : OMA.S_mo_286015.zak input (x,w) = ∑' k, f k := by
    unfold OMA.S_mo_286015.zak
    congr 1
    funext k
    dsimp [f, spin, angle]
    push_cast
    ring_nf
  rw [hzak, ← he.tsum_eq hsupport]
  simp_rw [hf]
  change _ = if 0 < t then _ else _
  split_ifs with hp
  · have hq : ‖(1 - (t : ℂ)) * Complex.exp (angle w)‖ < 1 := by
      rw [norm_mul, angle, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
    exact ((hasSum_geometric_of_norm_lt_one hq).mul_left _).tsum_eq
  · simp [show t = 0 from le_antisymm (le_of_not_gt hp) ht]

private lemma zak_measurable : Measurable (OMA.S_mo_286015.zak input) := by
  unfold OMA.S_mo_286015.zak
  refine Measurable.tsum fun k => Continuous.measurable ?_
  have hx : Continuous (fun p : ℝ × ℝ => input (p.1 + k)) :=
    input_continuous.comp (continuous_fst.add continuous_const)
  exact hx.mul (by fun_prop)

private def denom (t w : ℝ) : ℂ := 1 - (1 - (t : ℂ)) * Complex.exp (angle w)

private lemma denom_lower (t w : ℝ) (ht : t ≤ 1) : t ≤ ‖denom t w‖ := by
  let q : ℂ := (1 - (t : ℂ)) * Complex.exp (angle w)
  have hq : ‖q‖ = 1 - t := by
    simp only [q, norm_mul, angle, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht)]
  have h := norm_add_le (1 - q) q
  rw [sub_add_cancel, norm_one, hq] at h
  change t ≤ ‖1 - q‖
  linarith

private lemma zak_norm (x w : ℝ) :
    ‖OMA.S_mo_286015.zak input (x,w)‖ =
      tent (x - (⌊x⌋ : ℤ)) / ‖denom (tent (x - (⌊x⌋ : ℤ))) w‖ := by
  rw [series_at]
  split_ifs with h
  · rw [norm_mul, norm_mul, spin_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h.le, norm_inv, denom, div_eq_mul_inv]
  · rw [norm_zero, show tent (x - (⌊x⌋ : ℤ)) = 0 from
      le_antisymm (le_of_not_gt h) (tent_nonneg _), zero_div]

private lemma zak_bound (p : ℝ × ℝ) : ‖OMA.S_mo_286015.zak input p‖ ≤ 1 := by
  rcases p with ⟨x,w⟩
  rw [zak_norm]
  have h := denom_lower (tent (x - (⌊x⌋ : ℤ))) w (by linarith [tent_le (x - (⌊x⌋ : ℤ))])
  rcases eq_or_lt_of_le (norm_nonneg (denom (tent (x - (⌊x⌋ : ℤ))) w)) with hd | hd
  · rw [← hd, div_zero]
    norm_num
  · exact (div_le_one hd).mpr h

private lemma floor_zero {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : ⌊x⌋ = 0 := by
  exact Int.floor_eq_iff.mpr (by simpa using And.intro hx hx')

private lemma zak_zero {x w : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    OMA.S_mo_286015.zak input (x,w) = 0 := by
  have hz := floor_zero hx (by linarith)
  have ht : tent x = 0 := by
    apply le_antisymm _ (tent_nonneg _)
    exact le_of_not_gt (fun h => (not_lt_of_ge hx') ((tent_pos x).mp h).1)
  simp [series_at, hz, ht]

private lemma zak_spike {r x w : ℝ} (hr : 0 < r) (hr' : r < 1 / 4)
    (hx : 1 / 2 + r / 2 ≤ x) (hx' : x ≤ 1 / 2 + r) (hw : |w| ≤ r / 64) :
    1 / 2 ≤ ‖OMA.S_mo_286015.zak input (x,w)‖ := by
  have hz := floor_zero (show 0 ≤ x by linarith) (show x < 1 by linarith)
  have ht : tent x = x - 1 / 2 := by
    rw [tent, min_eq_left (by linarith), max_eq_right (by linarith)]
  have ha : ‖angle w‖ ≤ r / 8 := by
    rw [angle, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0),
      abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ Real.pi by positivity),
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le hr.le]
  have hsmall : ‖Complex.exp (angle w) - 1‖ ≤ r / 4 :=
    (Complex.norm_exp_sub_one_le (ha.trans (by linarith))).trans (by linarith)
  have hupper : ‖denom (tent x) w‖ ≤ 2 * tent x := by
    have eq : denom (tent x) w =
        (tent x : ℂ) - (1 - (tent x : ℂ)) * (Complex.exp (angle w) - 1) := by
      unfold denom
      ring
    rw [eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _),
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [tent_le x] : 0 ≤ 1 - tent x)]
    have hm := mul_le_mul_of_nonneg_left hsmall
      (show 0 ≤ 1 - tent x by linarith [tent_le x])
    have hm' := mul_le_mul_of_nonneg_right (show 1 - tent x ≤ 1 by linarith [tent_nonneg x])
      (show 0 ≤ r / 4 by positivity)
    have hprod : (1 - tent x) * ‖Complex.exp (angle w) - 1‖ ≤ r / 4 := by
      simpa only [one_mul] using hm.trans hm'
    have hrt : r / 4 ≤ tent x := by linarith only [ht, hx, hr]
    calc
      _ ≤ tent x + tent x := add_le_add le_rfl (hprod.trans hrt)
      _ = 2 * tent x := by ring
  have hpos : 0 < ‖denom (tent x) w‖ :=
    (show 0 < tent x by linarith).trans_le (denom_lower _ _ (by linarith [tent_le x]))
  rw [zak_norm, hz, Int.cast_zero, sub_zero]
  exact (le_div_iff₀ hpos).mpr (by linarith)

private lemma rect_volume {a b c d : ℝ} :
    volume (Icc a b ×ˢ Icc c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = _
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

private lemma rect_real_volume {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (volume (Icc a b ×ˢ Icc c d)).toReal = (b - a) * (d - c) := by
  rw [rect_volume, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

private lemma zak_integrable_on {s : Set (ℝ × ℝ)} (hs : volume s ≠ ∞) (c : ℂ) :
    IntegrableOn (fun p => ‖OMA.S_mo_286015.zak input p - c‖) s := by
  refine (integrableOn_const (C := 1 + ‖c‖) hs).mono'
    ((zak_measurable.sub measurable_const).norm.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add_left (zak_bound p) _)

private lemma integral_subrect {s u : Set (ℝ × ℝ)} (hu : MeasurableSet u)
    (hus : u ⊆ s) (hs : volume s ≠ ∞) (c : ℂ)
    (h : ∀ p ∈ u, 1 / 4 ≤ ‖OMA.S_mo_286015.zak input p - c‖) :
    (volume u).toReal / 4 ≤ ∫ p in s, ‖OMA.S_mo_286015.zak input p - c‖ := by
  have huvol : volume u ≠ ∞ := ne_top_of_le_ne_top hs (measure_mono hus)
  have hi := zak_integrable_on hs c
  calc
    _ = ∫ _ in u, (1 / 4 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
      ring
    _ ≤ ∫ p in u, ‖OMA.S_mo_286015.zak input p - c‖ :=
      setIntegral_mono_on (integrableOn_const huvol) (hi.mono_set hus) hu h
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall hus)

/-- Every small square centered at the spike contains two rectangles of positive
relative area. The Zak transform vanishes on one and has norm at least half on the other. -/
private lemma zak_not_local_vmo : ¬ OMA.S_mo_286015.LocalVMO (OMA.S_mo_286015.zak input) := by
  intro h
  obtain ⟨δ, hδ, hsmall⟩ := h 1 (by norm_num) (1 / 1024) (by norm_num)
  let r := min (δ / 2) (1 / 8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hr' : r < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨z, hz⟩ := hsmall (1 / 2, 0) (by norm_num) (by norm_num) r hr hrδ
  let s := OMA.S_mo_286015.square (1 / 2, 0) r
  have hsreal : (volume s).toReal = 4 * r ^ 2 := by
    change (volume (Icc (1 / 2 - r) (1 / 2 + r) ×ˢ Icc (0 - r) (0 + r))).toReal = _
    rw [rect_real_volume (by linarith) (by linarith)]
    ring
  have hs : volume s ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at hsreal
    nlinarith
  change (∫ p in s, ‖OMA.S_mo_286015.zak input p - z‖) <
    (1 / 1024) * (volume s).toReal at hz
  rw [hsreal] at hz
  by_cases hlarge : 1 / 4 ≤ ‖z‖
  · let u := Icc (1 / 2 - r) (1 / 2) ×ˢ Icc (-r) r
    have hus : u ⊆ s := by
      rintro ⟨x,w⟩ ⟨hx,hw⟩
      exact ⟨⟨hx.1, by linarith [hx.2]⟩, by simpa [OMA.S_mo_286015.segment] using hw⟩
    have hpoint (p : ℝ × ℝ) (hp : p ∈ u) : 1 / 4 ≤ ‖OMA.S_mo_286015.zak input p - z‖ := by
      rcases p with ⟨x,w⟩
      rcases hp with ⟨⟨hxl,hxu⟩,_⟩
      simpa [zak_zero (show 0 ≤ x by linarith) hxu] using hlarge
    have hlo := integral_subrect (measurableSet_Icc.prod measurableSet_Icc) hus hs z hpoint
    change (volume (Icc (1 / 2 - r) (1 / 2) ×ˢ Icc (-r) r)).toReal / 4 ≤ _ at hlo
    rw [rect_real_volume (by linarith) (by linarith)] at hlo
    nlinarith
  · let u := Icc (1 / 2 + r / 2) (1 / 2 + r) ×ˢ Icc (-r / 64) (r / 64)
    have hus : u ⊆ s := by
      rintro ⟨x,w⟩ ⟨hx,hw⟩
      exact ⟨⟨by linarith [hx.1], hx.2⟩, ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
    have hpoint (p : ℝ × ℝ) (hp : p ∈ u) : 1 / 4 ≤ ‖OMA.S_mo_286015.zak input p - z‖ := by
      rcases p with ⟨x,w⟩
      rcases hp with ⟨⟨hxl,hxu⟩,⟨hwl,hwu⟩⟩
      have hspike := zak_spike hr hr' hxl hxu (abs_le.mpr ⟨by linarith, hwu⟩)
      have ht := norm_add_le (OMA.S_mo_286015.zak input (x,w) - z) z
      rw [sub_add_cancel] at ht
      linarith
    have hlo := integral_subrect (measurableSet_Icc.prod measurableSet_Icc) hus hs z hpoint
    change (volume (Icc (1 / 2 + r / 2) (1 / 2 + r) ×ˢ Icc (-r / 64) (r / 64))).toReal / 4 ≤ _ at hlo
    rw [rect_real_volume (by linarith) (by linarith)] at hlo
    nlinarith

end

end OMA.ZakCounterexample

open OMA.ZakCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_286015.main :=
  ⟨input, input_integrable, input_square_integrable, input_bound, fourier_bound, zak_bound,
    uniform_vmo input_uniform, uniform_vmo fourier_uniform, zak_not_local_vmo⟩
