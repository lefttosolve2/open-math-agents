import OMAStatements.S_arxiv_2405_19881

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
open OMA.S_arxiv_2405_19881

noncomputable section

private abbrev Width (n : ℕ) : ℕ := 2 ^ n
private abbrev Sample := Σ n : ℕ, ZMod (Width n)

private local instance : MeasurableSpace Sample := ⊤
private local instance : MeasurableSingletonClass Sample := ⟨fun _ => trivial⟩

private def A₁ : (Fin 1 → ℝ) ≃ₗ[ℝ] Point 1 := (WithLp.linearEquiv 2 ℝ _).symm

private theorem norm_A₁ (x : Fin 1 → ℝ) : ‖A₁ x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  change Real.sqrt (‖x 0‖ ^ 2) = |x 0|
  simp [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private def residue (w : Sample) (z : ℤ) : ℕ :=
  (w.2 + (z : ZMod (Width w.1))).val

private def perturb (z : Site 1) (w : Sample) : Point 1 :=
  A₁ (fun _ => -(residue w (z 0) : ℝ))

private def weight (n : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹ * (1 / 2)

private def law : Measure Sample :=
  Measure.sum fun w : Sample => weight w.1 • Measure.dirac w

private theorem weight_ne_top (n : ℕ) : weight n ≠ ∞ := by
  unfold weight
  have hne : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp [hne]) (by simp [hne])) (by norm_num)

private theorem weight_width (n : ℕ) :
    (Width n : ℝ≥0∞) * weight n = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  have ht : (2 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hp : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [weight, Width, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel hp ht, one_mul, pow_succ, ENNReal.inv_pow, one_div]

private instance law_prob : IsProbabilityMeasure law := by
  constructor
  simp only [law, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [show (∑' w : Sample, weight w.1) = ∑' n : ℕ, ∑' _ : ZMod (Width n), weight n from
    ENNReal.tsum_sigma (f := fun n _ => weight n)]
  simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, weight_width]
  rw [ENNReal.tsum_geometric_add_one]
  rw [one_div, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def phaseShift (a : ℤ) : Sample ≃ Sample where
  toFun w := ⟨w.1, w.2 + (a : ZMod (Width w.1))⟩
  invFun w := ⟨w.1, w.2 - (a : ZMod (Width w.1))⟩
  left_inv := by rintro ⟨n, b⟩; simp
  right_inv := by rintro ⟨n, b⟩; simp

private theorem phaseShift_preserves (a : ℤ) : Measure.map (phaseShift a) law = law := by
  apply Measure.ext
  intro S hS
  have hm : Measurable (phaseShift a) := fun _ _ => trivial
  rw [Measure.map_apply hm hS]
  simp only [law, Measure.sum_apply _ (hm hS), Measure.sum_apply _ hS, Measure.smul_apply,
    Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS, smul_eq_mul]
  exact (phaseShift a).tsum_eq (fun w => weight w.1 * S.indicator 1 w)

private theorem field_stationary (a : Site 1) :
    Measure.map (fun w z => perturb (z + a) w) law = Measure.map (fun w z => perturb z w) law := by
  have heq : (fun w z => perturb (z + a) w) =
      (fun w z => perturb z w) ∘ phaseShift (a 0) := by
    funext w z
    simp [perturb, residue, phaseShift, add_comm (z 0) (a 0), add_assoc]
  have hm : Measurable (phaseShift (a 0)) := fun _ _ => trivial
  have hp : Measurable (fun w z => perturb z w) := fun _ _ => trivial
  rw [heq, ← Measure.map_map hp hm, phaseShift_preserves]

private theorem count_one (r : ℝ) (w : Sample) (u : Fin 1 → ℝ) :
    count A₁ perturb r (w, u) =
      ∑' z : Site 1, if |(z 0 : ℝ) + u 0 - (residue w (z 0) : ℝ)| ≤ r then 1 else 0 := by
  unfold count perturb
  simp_rw [← map_add, norm_A₁, Pi.add_apply, sub_eq_add_neg]

private theorem count_measurable (r : ℝ) : Measurable (count A₁ perturb r) := by
  unfold count
  apply Measurable.tsum
  intro z
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_le _ measurable_const
  apply Measurable.norm
  have hp : Measurable (perturb z) := fun _ _ => trivial
  apply Measurable.add _ (hp.comp measurable_fst)
  apply (A₁.toContinuousLinearEquiv.continuous.measurable).comp
  exact measurable_pi_lambda _ fun i => measurable_const.add ((measurable_pi_apply i).comp measurable_snd)

private def siteEquiv : Site 1 ≃ ℤ where
  toFun z := z 0
  invFun x := fun _ => x
  left_inv z := by funext i; fin_cases i; rfl
  right_inv _ := rfl

private theorem count_int (r : ℝ) (w : Sample) (u : Fin 1 → ℝ) :
    count A₁ perturb r (w, u) =
      ∑' z : ℤ, if |(z : ℝ) + u 0 - (residue w z : ℝ)| ≤ r then 1 else 0 := by
  rw [count_one]
  exact siteEquiv.tsum_eq
    (fun z : ℤ => if |(z : ℝ) + u 0 - (residue w z : ℝ)| ≤ r then (1 : ℝ≥0∞) else 0)

private theorem count_finite (r : ℝ) (w : Sample) (u : Fin 1 → ℝ) :
    count A₁ perturb r (w, u) < ∞ := by
  rw [count_int]
  let K := ⌈|r| + |u 0| + (Width w.1 : ℝ)⌉
  let s : Finset ℤ := Finset.Icc (-K) K
  rw [tsum_eq_sum (s := s)]
  · exact ENNReal.sum_lt_top.mpr fun i _ => by split_ifs <;> simp
  · intro z hz
    apply if_neg
    intro hr
    have hrz : (residue w z : ℝ) ≤ (Width w.1 : ℝ) := by
      exact_mod_cast (ZMod.val_lt (w.2 + (z : ZMod (Width w.1)))).le
    have hpos : (0 : ℝ) ≤ (residue w z : ℝ) := by positivity
    have hK : |r| + |u 0| + (Width w.1 : ℝ) ≤ (K : ℝ) := Int.le_ceil _
    rw [abs_le] at hr
    apply hz
    apply Finset.mem_Icc.mpr
    have hlo : -(K : ℝ) ≤ (z : ℝ) := by
      linarith [hr.1, le_abs_self r, le_abs_self (u 0), neg_abs_le (u 0)]
    have hhi : (z : ℝ) ≤ (K : ℝ) := by
      linarith [hr.2, le_abs_self r, le_abs_self (u 0), neg_abs_le (u 0)]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private theorem cube_mass : (uniformShift 1) univ = 1 := by
  rw [uniformShift, Measure.restrict_apply_univ]
  unfold cube
  rw [Real.volume_pi_Ico]
  simp

private instance shift_prob : IsProbabilityMeasure (uniformShift 1) := ⟨cube_mass⟩

private theorem cube_ae : ∀ᵐ u ∂(uniformShift 1), u ∈ cube 1 := by
  apply ae_restrict_mem
  exact MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico

private def zeroPhase (n : ℕ) : Sample := ⟨n, 0⟩

private theorem zeroPhase_injective : Function.Injective zeroPhase := by
  intro a b h
  exact congrArg Sigma.fst h

private theorem zeroPhase_residue (n : ℕ) {z : ℤ} (hz₀ : 0 ≤ z) (hz₁ : z < Width n) :
    (residue (zeroPhase n) z : ℤ) = z := by
  unfold residue zeroPhase
  simp only [zero_add]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt hz₀ hz₁]

private theorem count_on_zeroPhase (r : ℝ) (hr : 1 ≤ r) (n : ℕ) (u : Fin 1 → ℝ)
    (hu : u ∈ cube 1) : (Width n : ℝ≥0∞) ≤ count A₁ perturb r (zeroPhase n, u) := by
  rw [count_int]
  let s : Finset ℤ := Finset.Ico 0 (Width n : ℤ)
  have hu' : u 0 ∈ Set.Ico (0 : ℝ) 1 := hu 0 (mem_univ _)
  have hone (z : ℤ) (hz : z ∈ s) :
      (if |(z : ℝ) + u 0 - (residue (zeroPhase n) z : ℝ)| ≤ r then (1 : ℝ≥0∞) else 0) = 1 := by
    obtain ⟨hz₀, hz₁⟩ := Finset.mem_Ico.mp hz
    have heq : (residue (zeroPhase n) z : ℝ) = (z : ℝ) := by
      exact_mod_cast zeroPhase_residue n hz₀ hz₁
    rw [heq, show (z : ℝ) + u 0 - (z : ℝ) = u 0 by ring, abs_of_nonneg hu'.1]
    exact if_pos (hu'.2.le.trans hr)
  calc
    (Width n : ℝ≥0∞) = ∑ _z ∈ s, 1 := by
      rw [Finset.sum_const, nsmul_one]
      change (Width n : ℝ≥0∞) = ((Finset.Ico (0 : ℤ) (Width n : ℤ)).card : ℝ≥0∞)
      rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
    _ = ∑ z ∈ s, if |(z : ℝ) + u 0 - (residue (zeroPhase n) z : ℝ)| ≤ r then 1 else 0 :=
      Finset.sum_congr rfl fun z hz => (hone z hz).symm
    _ ≤ _ := ENNReal.sum_le_tsum _

private theorem weight_square_width (n : ℕ) :
    weight n * (Width n : ℝ≥0∞) ^ 2 = 1 / 2 := by
  have ht : (2 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hp : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [weight, Width, Nat.cast_pow, Nat.cast_ofNat, pow_two]
  calc
    ((2 : ℝ≥0∞) ^ n)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹ * (1 / 2) *
        ((2 : ℝ≥0∞) ^ n * (2 : ℝ≥0∞) ^ n) =
      (((2 : ℝ≥0∞) ^ n)⁻¹ * (2 : ℝ≥0∞) ^ n) *
        (((2 : ℝ≥0∞) ^ n)⁻¹ * (2 : ℝ≥0∞) ^ n) * (1 / 2) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hp ht, one_mul, one_mul]

private theorem second_moment_top (r : ℝ) (hr : 1 ≤ r) :
    (∫⁻ ω, ‖(count A₁ perturb r ω).toReal‖ₑ ^ 2 ∂(law.prod (uniformShift 1))) = ∞ := by
  let f (ω : Sample × (Fin 1 → ℝ)) := ‖(count A₁ perturb r ω).toReal‖ₑ ^ 2
  have hf : Measurable f := ((count_measurable r).ennreal_toReal.enorm).pow_const 2
  change (∫⁻ ω, f ω ∂(law.prod (uniformShift 1))) = ∞
  rw [law, Measure.prod_sum_left, lintegral_sum_measure]
  simp only [Measure.prod_smul_left, lintegral_smul_measure, smul_eq_mul, Measure.dirac_prod]
  have low (n : ℕ) : 1 / 2 ≤ weight n *
      ∫⁻ ω, f ω ∂(Measure.map (Prod.mk (zeroPhase n)) (uniformShift 1)) := by
    have hm : Measurable (Prod.mk (zeroPhase n) : (Fin 1 → ℝ) → _) :=
      measurable_const.prodMk measurable_id
    rw [← weight_square_width n, lintegral_map hf hm]
    gcongr
    have hconst : (∫⁻ _u, (Width n : ℝ≥0∞) ^ 2 ∂(uniformShift 1)) =
        (Width n : ℝ≥0∞) ^ 2 := by rw [lintegral_const, cube_mass, mul_one]
    rw [← hconst]
    apply lintegral_mono_ae
    filter_upwards [cube_ae] with u hu
    have hcount := count_on_zeroPhase r hr n u hu
    have hfin := (count_finite r (zeroPhase n) u).ne
    have heq : ‖(count A₁ perturb r (zeroPhase n, u)).toReal‖ₑ =
        count A₁ perturb r (zeroPhase n, u) := by
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    rw [show f (zeroPhase n, u) = (count A₁ perturb r (zeroPhase n, u)) ^ 2 by
      dsimp [f]; rw [heq]]
    exact pow_le_pow_left' hcount 2
  apply top_unique
  calc
    ∞ = ∑' _ : ℕ, (1 / 2 : ℝ≥0∞) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
    _ ≤ ∑' n : ℕ, weight n *
        ∫⁻ ω, f ω ∂(Measure.map (Prod.mk (zeroPhase n)) (uniformShift 1)) :=
      ENNReal.tsum_le_tsum low
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective zeroPhase_injective _

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_19881.main) := by
  intro h
  have h' : Hyperuniformity := h
  have hlim := h' 1 (by norm_num) A₁ Sample law perturb (fun _ _ _ => trivial)
    field_stationary (fun r => Filter.Eventually.of_forall fun ω => count_finite r ω.1 ω.2)
  have htop : ∀ᶠ r : ℝ in atTop,
      evariance (fun ω => (count A₁ perturb r ω).toReal) (law.prod (uniformShift 1)) /
        ENNReal.ofReal r ^ 1 = ∞ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [evariance_def' (count_measurable r).ennreal_toReal.aestronglyMeasurable,
      second_moment_top r hr, ENNReal.top_sub (ENNReal.ofReal_ne_top), pow_one,
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  have hl : Tendsto (fun _ : ℝ => (∞ : ℝ≥0∞)) atTop (𝓝 0) :=
    hlim.congr' htop
  have : (∞ : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds hl
  exact ENNReal.top_ne_zero this
