import OMAStatements.S_mo_300289

namespace OMA.P_mo_300289

open MeasureTheory OMA.S_mo_300289
open scoped ENNReal

private noncomputable def coinBase : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProb_coinBase : IsProbabilityMeasure coinBase := by
  constructor
  simp only [coinBase, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private noncomputable def muCoin : Measure (ℕ → Bool) :=
  letI : ∀ _ : ℕ, IsProbabilityMeasure coinBase := fun _ => isProb_coinBase
  Measure.infinitePi (fun _ : ℕ => coinBase)

private lemma isProb_muCoin : IsProbabilityMeasure muCoin := by
  letI : ∀ _ : ℕ, IsProbabilityMeasure coinBase := fun _ => isProb_coinBase
  unfold muCoin
  infer_instance

private lemma muCoin_singleton (b : ℕ → Bool) : muCoin {b} = 0 := by
  haveI : IsProbabilityMeasure coinBase := isProb_coinBase
  haveI : ∀ _ : ℕ, IsProbabilityMeasure coinBase := fun _ => isProb_coinBase
  have hle : ∀ n : ℕ, muCoin {b} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    have hsub : ({b} : Set (ℕ → Bool)) ⊆ Set.pi (Finset.range n : Set ℕ) (fun i => {b i}) := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      intro i _; exact Set.mem_singleton _
    calc muCoin {b}
        ≤ muCoin (Set.pi (Finset.range n : Set ℕ) (fun i => {b i})) := measure_mono hsub
      _ = ∏ i ∈ Finset.range n, coinBase {b i} := by
            unfold muCoin
            exact Measure.infinitePi_pi (μ := fun _ : ℕ => coinBase)
              (fun i _ => measurableSet_singleton (b i))
      _ = ∏ _i ∈ Finset.range n, (1 / 2 : ℝ≥0∞) := by
            apply Finset.prod_congr rfl
            intro i _
            cases b i <;> simp [coinBase]
      _ = (1 / 2 : ℝ≥0∞) ^ n := by simp
  have htend : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ n) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num)
  exact le_antisymm (ge_of_tendsto' htend hle) zero_le

private noncomputable def cantorTerm (b : ℕ → Bool) (k : ℕ) : ℝ :=
  (if b k then (2 : ℝ) else 0) / (3 : ℝ) ^ (k + 1)

private lemma summable_cantorBound : Summable (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + 1)) := by
  have h : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + 1)) =
      fun k : ℕ => (2 / 3 : ℝ) * ((1 / 3 : ℝ) ^ k) := by
    ext k; rw [pow_succ', one_div_pow]; ring
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma summable_cantorTerm (b : ℕ → Bool) : Summable (cantorTerm b) := by
  apply Summable.of_nonneg_of_le (fun k => by unfold cantorTerm; split_ifs <;> positivity)
  · intro k; unfold cantorTerm; split_ifs
    · exact le_rfl
    · rw [zero_div]; positivity
  · exact summable_cantorBound

private noncomputable def toCantor (b : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, cantorTerm b k

private lemma continuous_toCantor : Continuous toCantor := by
  apply continuous_tsum (f := fun k b => cantorTerm b k) (u := fun k => (2 : ℝ) / (3 : ℝ) ^ (k + 1))
  · intro k
    have hcomp : (fun b : ℕ → Bool => cantorTerm b k) =
        (fun x : Bool => (if x then (2 : ℝ) else 0) / (3 : ℝ) ^ (k + 1)) ∘ (fun b => b k) := rfl
    rw [hcomp]
    exact continuous_of_discreteTopology.comp (continuous_apply k)
  · exact summable_cantorBound
  · intro k b
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold cantorTerm; split_ifs <;> positivity)]
    unfold cantorTerm; split_ifs
    · exact le_rfl
    · rw [zero_div]; positivity

private lemma tail_sum_bound (b : ℕ → Bool) (n : ℕ) :
    0 ≤ (∑' m : ℕ, cantorTerm b (n + m)) ∧
    (∑' m : ℕ, cantorTerm b (n + m)) ≤ 1 / (3 : ℝ) ^ n := by
  have hsum_b : Summable (fun m : ℕ => cantorTerm b (n + m)) :=
    (summable_cantorTerm b).comp_injective (add_right_injective n)
  have hgeom : Summable (fun m : ℕ => (2 : ℝ) / (3 : ℝ) ^ (n + m + 1)) := by
    have h : (fun m : ℕ => (2 : ℝ) / (3 : ℝ) ^ (n + m + 1)) =
        fun m : ℕ => ((2 : ℝ) / (3 : ℝ) ^ (n + 1)) * ((1 / 3 : ℝ) ^ m) := by
      ext m; rw [pow_add, pow_succ, one_div_pow]; ring
    rw [h]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  constructor
  · exact tsum_nonneg (fun m => by unfold cantorTerm; split_ifs <;> positivity)
  · calc (∑' m : ℕ, cantorTerm b (n + m))
        ≤ ∑' m : ℕ, (2 : ℝ) / (3 : ℝ) ^ (n + m + 1) := by
            apply hsum_b.tsum_le_tsum _ hgeom
            intro m; unfold cantorTerm; split_ifs
            · exact le_rfl
            · rw [zero_div]; positivity
      _ = ((2 : ℝ) / (3 : ℝ) ^ (n + 1)) * ∑' m : ℕ, (1 / 3 : ℝ) ^ m := by
            rw [← tsum_mul_left]
            congr 1; ext m; rw [pow_add, pow_succ, one_div_pow]; ring
      _ = ((2 : ℝ) / (3 : ℝ) ^ (n + 1)) * (1 - 1 / 3)⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1 / (3 : ℝ) ^ n := by
            rw [pow_succ]; field_simp; ring

private lemma toCantor_split (b : ℕ → Bool) (n : ℕ) :
    toCantor b = (∑ k ∈ Finset.range n, cantorTerm b k) + ∑' m : ℕ, cantorTerm b (n + m) := by
  simpa [toCantor, add_comm] using ((summable_cantorTerm b).sum_add_tsum_nat_add n).symm

private lemma toCantor_injective : Function.Injective toCantor := by
  classical
  intro b₁ b₂ heq
  by_contra hne
  have hex : ∃ k : ℕ, b₁ k ≠ b₂ k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let k := Nat.find hex
  have hk_ne : b₁ k ≠ b₂ k := Nat.find_spec hex
  have hk_lt : ∀ j < k, b₁ j = b₂ j := fun j hj => not_not.mp (Nat.find_min hex hj)
  have hpref : ∑ j ∈ Finset.range k, cantorTerm b₁ j = ∑ j ∈ Finset.range k, cantorTerm b₂ j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [cantorTerm, hk_lt j (Finset.mem_range.mp hj)]
  have h1 := toCantor_split b₁ (k + 1)
  have h2 := toCantor_split b₂ (k + 1)
  rw [Finset.sum_range_succ, hpref] at h1
  rw [Finset.sum_range_succ] at h2
  have ht1 := tail_sum_bound b₁ (k + 1)
  have ht2 := tail_sum_bound b₂ (k + 1)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
  cases hb1 : b₁ k <;> cases hb2 : b₂ k
  · exact hk_ne (hb1.trans hb2.symm)
  · have hc1 : cantorTerm b₁ k = 0 := by simp [cantorTerm, hb1]
    have hc2 : cantorTerm b₂ k = 2 / (3 : ℝ) ^ (k + 1) := by simp [cantorTerm, hb2]
    have hsub : 2 / (3 : ℝ) ^ (k + 1) + (∑' m, cantorTerm b₂ (k + 1 + m)) =
        ∑' m, cantorTerm b₁ (k + 1 + m) := by linarith
    have : 2 / (3 : ℝ) ^ (k + 1) ≤ 1 / (3 : ℝ) ^ (k + 1) := by linarith
    have : (2 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right this h3pos.le
      field_simp [h3pos.ne'] at this
      linarith
    linarith
  · have hc1 : cantorTerm b₁ k = 2 / (3 : ℝ) ^ (k + 1) := by simp [cantorTerm, hb1]
    have hc2 : cantorTerm b₂ k = 0 := by simp [cantorTerm, hb2]
    have hsub : 2 / (3 : ℝ) ^ (k + 1) + (∑' m, cantorTerm b₁ (k + 1 + m)) =
        ∑' m, cantorTerm b₂ (k + 1 + m) := by linarith
    have : 2 / (3 : ℝ) ^ (k + 1) ≤ 1 / (3 : ℝ) ^ (k + 1) := by linarith
    have : (2 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right this h3pos.le
      field_simp [h3pos.ne'] at this
      linarith
    linarith
  · exact hk_ne (hb1.trans hb2.symm)

private lemma volume_range_toCantor : volume (Set.range toCantor) = 0 := by
  have hle : ∀ n : ℕ, volume (Set.range toCantor) ≤ (2 / 3 : ℝ≥0∞) ^ n := by
    intro n
    let pref : (Fin n → Bool) → ℝ := fun s =>
      ∑ k : Fin n, (if s k then (2 : ℝ) else 0) / (3 : ℝ) ^ (k.val + 1)
    have hsub : Set.range toCantor ⊆
        ⋃ s : Fin n → Bool, Set.Icc (pref s) (pref s + 1 / (3 : ℝ) ^ n) := by
      rintro _ ⟨b, rfl⟩
      refine Set.mem_iUnion.mpr ⟨fun k : Fin n => b k.val, ?_⟩
      have hsp := toCantor_split b n
      have htb := tail_sum_bound b n
      have hsum_eq : ∑ k ∈ Finset.range n, cantorTerm b k = pref (fun k : Fin n => b k.val) := by
        dsimp [pref, cantorTerm]
        rw [← Fin.sum_univ_eq_sum_range]
      rw [hsp, hsum_eq]
      exact ⟨by linarith, by linarith⟩
    calc volume (Set.range toCantor)
        ≤ volume (⋃ s : Fin n → Bool, Set.Icc (pref s) (pref s + 1 / (3 : ℝ) ^ n)) :=
            measure_mono hsub
      _ ≤ ∑ s : Fin n → Bool, volume (Set.Icc (pref s) (pref s + 1 / (3 : ℝ) ^ n)) :=
            measure_iUnion_fintype_le _ _
      _ = ∑ _s : Fin n → Bool, ENNReal.ofReal (1 / (3 : ℝ) ^ n) := by
            apply Finset.sum_congr rfl
            intro s _
            rw [Real.volume_Icc, add_sub_cancel_left]
      _ = (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (1 / (3 : ℝ) ^ n) := by
            simp [Fintype.card_fun]
      _ = (2 / 3 : ℝ≥0∞) ^ n := by
            have h3 : ENNReal.ofReal (1 / (3 : ℝ) ^ n) = (1 / 3 : ℝ≥0∞) ^ n := by
              rw [← one_div_pow, ENNReal.ofReal_pow (by norm_num)]
              congr 1
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]
              simp
            rw [h3, ← mul_pow]
            congr 1
            rw [mul_one_div]
  have htend : Filter.Tendsto (fun n : ℕ => (2 / 3 : ℝ≥0∞) ^ n) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num)
  exact le_antisymm (ge_of_tendsto' htend hle) zero_le

private noncomputable def muU : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProb_muU : IsProbabilityMeasure muU := by
  constructor
  simp [muU, Real.volume_Icc]

private noncomputable def matOf (x u : ℝ) : SL2R :=
  ⟨Matrix.of ![![u, -1 - u * x], ![1, -x]], by simp [Matrix.det_fin_two]; ring⟩

private lemma continuous_matOf :
    Continuous (fun p : (ℕ → Bool) × ℝ => matOf (toCantor p.1) p.2) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · dsimp [matOf]; exact continuous_snd
  · dsimp [matOf]; exact continuous_const.sub (continuous_snd.mul (continuous_toCantor.comp continuous_fst))
  · dsimp [matOf]; exact continuous_const
  · dsimp [matOf]; exact (continuous_toCantor.comp continuous_fst).neg

private noncomputable def muEx : Measure SL2R :=
  Measure.map (fun p : (ℕ → Bool) × ℝ => matOf (toCantor p.1) p.2) (muCoin.prod muU)

private lemma isProb_muEx : IsProbabilityMeasure muEx := by
  have : BorelSpace SL2R := ⟨rfl⟩
  have : IsProbabilityMeasure muCoin := isProb_muCoin
  have : IsProbabilityMeasure muU := isProb_muU
  unfold muEx
  exact Measure.isProbabilityMeasure_map continuous_matOf.measurable.aemeasurable

private lemma measurable_mobius (α : P1R) : Measurable (fun A : SL2R => mobiusAction A α) := by
  have : BorelSpace SL2R := ⟨rfl⟩
  have : BorelSpace P1R := ⟨rfl⟩
  have hval : Continuous (fun A : SL2R => A.1) := continuous_subtype_val
  have h00 : Measurable (fun A : SL2R => A.1 0 0) := (hval.matrix_elem 0 0).measurable
  have h01 : Measurable (fun A : SL2R => A.1 0 1) := (hval.matrix_elem 0 1).measurable
  have h10 : Measurable (fun A : SL2R => A.1 1 0) := (hval.matrix_elem 1 0).measurable
  have h11 : Measurable (fun A : SL2R => A.1 1 1) := (hval.matrix_elem 1 1).measurable
  cases α with
  | none =>
    unfold mobiusAction
    apply Measurable.ite (measurableSet_eq_fun h10 measurable_const) measurable_const
    exact OnePoint.continuous_coe.measurable.comp (h00.div h10)
  | some x =>
    unfold mobiusAction
    have hden : Measurable (fun A : SL2R => A.1 1 0 * x + A.1 1 1) :=
      (h10.mul measurable_const).add h11
    have hnum : Measurable (fun A : SL2R => A.1 0 0 * x + A.1 0 1) :=
      (h00.mul measurable_const).add h01
    apply Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const
    exact OnePoint.continuous_coe.measurable.comp (hnum.div hden)

private lemma measurable_inv_SL2R : Measurable (Inv.inv : SL2R → SL2R) := by
  have : BorelSpace SL2R := ⟨rfl⟩
  exact continuous_inv.measurable

private lemma matOf_inv_infty (x u : ℝ) :
    mobiusAction (matOf x u)⁻¹ OnePoint.infty = OnePoint.some x := by
  have hinv : ((matOf x u)⁻¹ : SL2R).1 = Matrix.of ![![-x, 1 + u * x], ![-1, u]] := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-x, 1 + u * x], ![-1, u]]
    have hmul : (matOf x u).1 * M = 1 := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [matOf, M] <;> ring
    have h2 : ((matOf x u)⁻¹ : SL2R).1 * (matOf x u).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (matOf x u))
    calc ((matOf x u)⁻¹ : SL2R).1
        = ((matOf x u)⁻¹ : SL2R).1 * ((matOf x u).1 * M) := by
            rw [hmul, Matrix.mul_one]
      _ = (((matOf x u)⁻¹ : SL2R).1 * (matOf x u).1) * M := by
            rw [Matrix.mul_assoc]
      _ = M := by rw [h2, Matrix.one_mul]
  unfold mobiusAction
  rw [hinv]
  simp

private lemma muEx_smoothing : IsSmoothing muEx := by
  haveI : BorelSpace SL2R := ⟨rfl⟩
  haveI : BorelSpace P1R := ⟨rfl⟩
  haveI : IsProbabilityMeasure muCoin := isProb_muCoin
  haveI : IsProbabilityMeasure muU := isProb_muU
  intro α
  apply Measure.AbsolutelyContinuous.mk
  intro E hE_meas hE_null
  have hE'_meas : MeasurableSet (OnePoint.some ⁻¹' E : Set ℝ) :=
    OnePoint.continuous_coe.measurable hE_meas
  have hE'_null : volume (OnePoint.some ⁻¹' E : Set ℝ) = 0 := by
    rwa [lebesgueP1, Measure.map_apply OnePoint.continuous_coe.measurable hE_meas] at hE_null
  unfold convDirac muEx
  rw [Measure.map_apply (measurable_mobius α) hE_meas]
  rw [Measure.map_apply continuous_matOf.measurable ((measurable_mobius α) hE_meas)]
  have hpre_meas : MeasurableSet
      ((fun p : (ℕ → Bool) × ℝ => mobiusAction (matOf (toCantor p.1) p.2) α) ⁻¹' E) :=
    ((measurable_mobius α).comp continuous_matOf.measurable) hE_meas
  rw [show (fun p : (ℕ → Bool) × ℝ => matOf (toCantor p.1) p.2) ⁻¹'
        ((fun A : SL2R => mobiusAction A α) ⁻¹' E) =
      (fun p : (ℕ → Bool) × ℝ => mobiusAction (matOf (toCantor p.1) p.2) α) ⁻¹' E by rfl]
  rw [Measure.prod_apply hpre_meas]
  induction α using OnePoint.rec with
  | infty =>
    have hzero : ∀ b : ℕ → Bool,
        muU (Prod.mk b ⁻¹' ((fun p : (ℕ → Bool) × ℝ =>
          mobiusAction (matOf (toCantor p.1) p.2) OnePoint.infty) ⁻¹' E)) = 0 := by
      intro b
      have hset : Prod.mk b ⁻¹' ((fun p : (ℕ → Bool) × ℝ =>
            mobiusAction (matOf (toCantor p.1) p.2) OnePoint.infty) ⁻¹' E) =
          (OnePoint.some ⁻¹' E : Set ℝ) := by
        ext u; simp [mobiusAction, matOf]
      rw [hset]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans hE'_null.le) zero_le
    simp_rw [hzero]
    simp
  | coe a =>
    have hae : ∀ᵐ b ∂muCoin,
        muU (Prod.mk b ⁻¹' ((fun p : (ℕ → Bool) × ℝ =>
          mobiusAction (matOf (toCantor p.1) p.2) (OnePoint.some a)) ⁻¹' E)) = 0 := by
      have hne_ae : ∀ᵐ b ∂muCoin, toCantor b ≠ a := by
        rw [ae_iff]
        have hsub : {b : ℕ → Bool | ¬ toCantor b ≠ a} = toCantor ⁻¹' {a} := by
          ext b; simp
        rw [hsub]
        by_cases hex : ∃ b₀, toCantor b₀ = a
        · obtain ⟨b₀, hb₀⟩ := hex
          have heq : toCantor ⁻¹' {a} = {b₀} := by
            ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
            exact ⟨fun h => toCantor_injective (h.trans hb₀.symm), fun h => h ▸ hb₀⟩
          rw [heq]; exact muCoin_singleton b₀
        · have hempty : toCantor ⁻¹' {a} = ∅ := by
            ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false]
            exact fun h => hex ⟨b, h⟩
          rw [hempty, measure_empty]
      filter_upwards [hne_ae] with b hb
      have hax : a - toCantor b ≠ 0 := sub_ne_zero.mpr hb.symm
      have hset : Prod.mk b ⁻¹' ((fun p : (ℕ → Bool) × ℝ =>
            mobiusAction (matOf (toCantor p.1) p.2) (OnePoint.some a)) ⁻¹' E) =
          (fun u : ℝ => u + -(1 / (a - toCantor b))) ⁻¹' (OnePoint.some ⁻¹' E : Set ℝ) := by
        ext u
        simp only [Set.mem_preimage, mobiusAction, matOf, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, one_mul]
        have hden : a + -toCantor b ≠ 0 := by simpa [sub_eq_add_neg] using hax
        rw [if_neg hden]
        have hval : (u * a + (-1 - u * toCantor b)) / (a + -toCantor b) =
            u + -(1 / (a - toCantor b)) := by
          field_simp [hax, hden]; ring
        rw [hval]
      rw [hset]
      have hvol : volume ((fun u : ℝ => u + -(1 / (a - toCantor b))) ⁻¹' (OnePoint.some ⁻¹' E : Set ℝ)) = 0 := by
        rw [MeasureTheory.measure_preimage_add_right, hE'_null]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans hvol.le) zero_le
    exact lintegral_eq_zero_iff' (measurable_measure_prodMk_left hpre_meas).aemeasurable |>.mpr hae

end OMA.P_mo_300289

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300289.main) := by
  intro hall
  have : BorelSpace OMA.S_mo_300289.SL2R := ⟨rfl⟩
  have : BorelSpace OMA.S_mo_300289.P1R := ⟨rfl⟩
  have : MeasureTheory.IsProbabilityMeasure OMA.P_mo_300289.muCoin := OMA.P_mo_300289.isProb_muCoin
  have : MeasureTheory.IsProbabilityMeasure OMA.P_mo_300289.muU := OMA.P_mo_300289.isProb_muU
  have : MeasureTheory.IsProbabilityMeasure OMA.P_mo_300289.muEx := OMA.P_mo_300289.isProb_muEx
  have hinv_sm : OMA.S_mo_300289.IsSmoothing (OMA.S_mo_300289.invMeasure OMA.P_mo_300289.muEx) :=
    hall OMA.P_mo_300289.muEx OMA.P_mo_300289.muEx_smoothing
  have hac := hinv_sm OnePoint.infty
  let E : Set OMA.S_mo_300289.P1R := OnePoint.some '' Set.range OMA.P_mo_300289.toCantor
  have hE_compact : IsCompact E :=
    (isCompact_range OMA.P_mo_300289.continuous_toCantor).image OnePoint.continuous_coe
  have hE_meas : MeasurableSet E := hE_compact.isClosed.measurableSet
  have hE_null : OMA.S_mo_300289.lebesgueP1 E = 0 := by
    rw [OMA.S_mo_300289.lebesgueP1, MeasureTheory.Measure.map_apply OnePoint.continuous_coe.measurable hE_meas]
    have hpre : (OnePoint.some : ℝ → OMA.S_mo_300289.P1R) ⁻¹' E = Set.range OMA.P_mo_300289.toCantor :=
      Set.preimage_image_eq _ OnePoint.coe_injective
    rw [hpre]
    exact OMA.P_mo_300289.volume_range_toCantor
  have hE_zero : OMA.S_mo_300289.convDirac
      (OMA.S_mo_300289.invMeasure OMA.P_mo_300289.muEx) OnePoint.infty E = 0 := hac hE_null
  have hE_one : OMA.S_mo_300289.convDirac
      (OMA.S_mo_300289.invMeasure OMA.P_mo_300289.muEx) OnePoint.infty E = 1 := by
    unfold OMA.S_mo_300289.convDirac OMA.S_mo_300289.invMeasure OMA.P_mo_300289.muEx
    rw [MeasureTheory.Measure.map_apply (OMA.P_mo_300289.measurable_mobius OnePoint.infty) hE_meas]
    rw [MeasureTheory.Measure.map_apply OMA.P_mo_300289.measurable_inv_SL2R
      ((OMA.P_mo_300289.measurable_mobius OnePoint.infty) hE_meas)]
    rw [MeasureTheory.Measure.map_apply OMA.P_mo_300289.continuous_matOf.measurable
      (OMA.P_mo_300289.measurable_inv_SL2R ((OMA.P_mo_300289.measurable_mobius OnePoint.infty) hE_meas))]
    have huniv :
        (fun p : (ℕ → Bool) × ℝ => OMA.P_mo_300289.matOf (OMA.P_mo_300289.toCantor p.1) p.2) ⁻¹'
          (Inv.inv ⁻¹' ((fun A : OMA.S_mo_300289.SL2R =>
            OMA.S_mo_300289.mobiusAction A OnePoint.infty) ⁻¹' E)) = Set.univ := by
      ext ⟨b, u⟩
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      rw [OMA.P_mo_300289.matOf_inv_infty]
      exact ⟨OMA.P_mo_300289.toCantor b, ⟨b, rfl⟩, rfl⟩
    rw [huniv, MeasureTheory.measure_univ]
  rw [hE_one] at hE_zero
  exact one_ne_zero hE_zero
