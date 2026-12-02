import OMAStatements.S_mo_448883

-- Credit: @Oceanswave

/-!
# Proof of mo-448883: Almost-Everywhere Derivatives Are Borel Measurable Yet Need Not Be Baire-1

1. For every `f : ℝ → ℝ`, Mathlib's `deriv f` is Borel measurable (`measurable_deriv`).
2. Using a bijection `e : ℕ ≃ ℚ`, define `f(e n) = e n + 4⁻ⁿ` on `ℚ` and `f(x) = x` on `ℝ \ ℚ`.
   - At every rational `q`, `f` is discontinuous (since `f` equals the identity on irrationals), so
     `deriv f q = 0`.
   - By the first Borel–Cantelli lemma applied to `B(e n, 2⁻ⁿ)`, almost every `x ∈ ℝ` is irrational
     and satisfies `|x - e n| ≥ 2⁻ⁿ` for all large `n`, whence `HasDerivAt f 1 x` and `deriv f x = 1`.
   - At every `x ∈ ℝ`, either `f` is not differentiable (`deriv f x = 0`) or `x` is irrational and
     approaching along `x + 1/(k+1) ∉ ℚ` forces `deriv f x = 1`.
   - If `deriv f` were a pointwise limit of continuous functions `u_m`, the closed sets
     `{x | ∀ m ≥ n, u_m x ≤ 1/3}` and `{x | ∀ m ≥ n, 2/3 ≤ u_m x}` would cover `ℝ`. By the Baire
     category theorem one has nonempty interior, contradicting density of `ℚ` (where `deriv f = 0`)
     or full Lebesgue measure of `{x | deriv f x = 1}`.
-/

open Filter MeasureTheory Set OMA.S_mo_448883
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_448883.main := by
  classical
  refine ⟨fun f _ => measurable_deriv f, ?_⟩
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let f : ℝ → ℝ := fun x =>
    if h : ∃ q : ℚ, (q : ℝ) = x then x + (4 : ℝ)⁻¹ ^ (e.symm h.choose) else x
  have hf_rat : ∀ q : ℚ, f (q : ℝ) = (q : ℝ) + (4 : ℝ)⁻¹ ^ (e.symm q) := fun q => by
    have hq : ∃ r : ℚ, (r : ℝ) = (q : ℝ) := ⟨q, rfl⟩
    have hch : hq.choose = q := Rat.cast_injective hq.choose_spec
    simp only [f, dif_pos hq, hch]
  have hf_irr : ∀ x : ℝ, (∀ q : ℚ, (q : ℝ) ≠ x) → f x = x := fun x hx => by
    have hnot : ¬ ∃ q : ℚ, (q : ℝ) = x := fun ⟨q, hq⟩ => hx q hq
    simp only [f, dif_neg hnot]
  let A : ℕ → Set ℝ := fun n => Metric.ball ((e n : ℚ) : ℝ) ((2 : ℝ)⁻¹ ^ n)
  have hA_sum : (∑' n : ℕ, volume (A n)) ≠ ⊤ := by
    have hterm : ∀ n : ℕ, volume (A n) = 2 * ((2 : ENNReal)⁻¹) ^ n := fun n => by
      dsimp only [A]
      rw [Real.volume_ball, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h2 : (1 : ENNReal) < 2 := by exact_mod_cast (by decide : 1 < 2)
    have hlt : (2 : ENNReal)⁻¹ < 1 := ENNReal.inv_lt_one.mpr h2
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top 2)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hlt)))
  have hQ_ae : ∀ᵐ x ∂volume, ∀ q : ℚ, (q : ℝ) ≠ x := by
    have hQ0 : volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
      (Set.countable_range _).measure_zero volume
    rw [ae_iff]
    convert hQ0 using 2
    ext x
    simp
  have hA_ae : ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∉ A n := ae_eventually_notMem hA_sum
  have hdiff_ae : ∀ᵐ x ∂volume, HasDerivAt f 1 x := by
    filter_upwards [hQ_ae, hA_ae] with x hxQ hxA
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    rw [eventually_atTop] at hxA
    obtain ⟨M₀, hM₀⟩ := hxA
    obtain ⟨M₁, hM₁⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    let M : ℕ := max M₀ M₁
    have hδ_aux : ∀ m : ℕ, ∃ δ > 0, ∀ n < m, δ ≤ |(e n : ℝ) - x| := by
      intro m
      induction m with
      | zero => exact ⟨1, one_pos, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ k ih =>
        obtain ⟨δ, hδpos, hδ⟩ := ih
        have hkpos : 0 < |(e k : ℝ) - x| := abs_pos.mpr (sub_ne_zero.mpr (hxQ (e k)))
        refine ⟨min δ |(e k : ℝ) - x|, lt_min hδpos hkpos, fun n hn => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact (min_le_left _ _).trans (hδ n hlt)
        · exact min_le_right _ _
    obtain ⟨δ, hδpos, hδ⟩ := hδ_aux M
    refine ⟨δ, hδpos, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hyQ : ∃ q : ℚ, (q : ℝ) = y
    · rcases hyQ with ⟨q, rfl⟩
      let n : ℕ := e.symm q
      have hen : e n = q := e.apply_symm_apply q
      have hMn : M ≤ n := by
        by_contra hlt
        push Not at hlt
        have := hδ n hlt
        rw [hen] at this
        linarith
      have hnotA : x ∉ A n := hM₀ n ((le_max_left M₀ M₁).trans hMn)
      have hdist_ge : (2 : ℝ)⁻¹ ^ n ≤ |(q : ℝ) - x| := by
        dsimp only [A] at hnotA
        rw [Metric.mem_ball, dist_comm, Real.dist_eq, hen, not_lt] at hnotA
        exact hnotA
      have hfx : f x = x := hf_irr x hxQ
      have hfq : f (q : ℝ) = (q : ℝ) + (4 : ℝ)⁻¹ ^ n := hf_rat q
      have hdiff_eq : f (q : ℝ) - f x - ((q : ℝ) - x) • (1 : ℝ) = (4 : ℝ)⁻¹ ^ n := by
        rw [hfq, hfx, smul_eq_mul, mul_one]
        ring
      rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n)]
      have h4 : (4 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n := by
        rw [← mul_pow]
        norm_num
      have hinv : |(q : ℝ) - x|⁻¹ ≤ ((2 : ℝ)⁻¹ ^ n)⁻¹ := inv_anti₀ (by positivity) hdist_ge
      calc |(q : ℝ) - x|⁻¹ * (4 : ℝ)⁻¹ ^ n
          ≤ ((2 : ℝ)⁻¹ ^ n)⁻¹ * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n) := by
            rw [h4]
            exact mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (2 : ℝ)⁻¹ ^ n := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        _ ≤ (2 : ℝ)⁻¹ ^ M₁ :=
            (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mpr
              ((le_max_right M₀ M₁).trans hMn)
        _ < ε := hM₁
    · have hfx : f x = x := hf_irr x hxQ
      have hfy : f y = y := hf_irr y (fun q hq => hyQ ⟨q, hq⟩)
      have hzero : f y - f x - (y - x) • (1 : ℝ) = 0 := by
        rw [hfy, hfx, smul_eq_mul, mul_one]
        ring
      rw [hzero, norm_zero, mul_zero]
      exact hε
  have hnotdiff : ∀ q : ℚ, ¬ DifferentiableAt ℝ f (q : ℝ) := fun q hd => by
    have hcont : ContinuousAt f (q : ℝ) := hd.continuousAt
    let y : ℕ → ℝ := fun k => (q : ℝ) + Real.sqrt 2 * (1 / ((k : ℝ) + 1))
    have hy_irr : ∀ k : ℕ, ∀ r : ℚ, (r : ℝ) ≠ y k := fun k r hr => by
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hsq : (((r - q) * ((k : ℚ) + 1) : ℚ) : ℝ) = Real.sqrt 2 := by
        push_cast
        have h1 : (r : ℝ) - (q : ℝ) = Real.sqrt 2 * (1 / ((k : ℝ) + 1)) := by
          dsimp only [y] at hr
          linarith
        rw [h1, mul_assoc, one_div_mul_cancel hk_ne, mul_one]
      exact irrational_sqrt_two ⟨(r - q) * ((k : ℚ) + 1), hsq⟩
    have hfy : ∀ k : ℕ, f (y k) = y k := fun k => hf_irr (y k) (hy_irr k)
    have hy_lim : Tendsto y atTop (𝓝 (q : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ => Real.sqrt 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (Real.sqrt 2 * 0)) :=
        tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [y] using tendsto_const_nhds.add h1
    have hfy_lim : Tendsto (fun k => f (y k)) atTop (𝓝 (f (q : ℝ))) := hcont.tendsto.comp hy_lim
    have heq : f (q : ℝ) = (q : ℝ) :=
      tendsto_nhds_unique hfy_lim (by simpa only [hfy] using hy_lim)
    rw [hf_rat q] at heq
    have hpos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (e.symm q) := by positivity
    linarith
  have hval : ∀ x : ℝ, deriv f x = 0 ∨ deriv f x = 1 := fun x => by
    by_cases hd : DifferentiableAt ℝ f x
    · right
      have hxQ : ∀ q : ℚ, (q : ℝ) ≠ x := fun q hq => hnotdiff q (hq ▸ hd)
      let y : ℕ → ℝ := fun k => x + 1 / ((k : ℝ) + 1)
      have hy_irr : ∀ k : ℕ, ∀ r : ℚ, (r : ℝ) ≠ y k := fun k r hr => by
        have hq : ((r - 1 / ((k : ℚ) + 1) : ℚ) : ℝ) = x := by
          push_cast
          dsimp only [y] at hr
          linarith
        exact hxQ (r - 1 / ((k : ℚ) + 1)) hq
      have hslope : ∀ k : ℕ, slope f x (y k) = 1 := fun k => by
        rw [slope_def_field, hf_irr (y k) (hy_irr k), hf_irr x hxQ]
        have hne : y k - x ≠ 0 := by
          dsimp only [y]
          rw [add_sub_cancel_left]
          positivity
        exact div_self hne
      have hy_lim : Tendsto y atTop (𝓝 x) := by
        simpa [y] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hy_within : Tendsto y atTop (𝓝[≠] x) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hy_lim, Eventually.of_forall fun k => ?_⟩
        dsimp only [y, Set.mem_compl_iff, Set.mem_singleton_iff]
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        intro heq
        rw [Set.mem_singleton_iff] at heq
        linarith
      have h1 : Tendsto (fun k => slope f x (y k)) atTop (𝓝 (deriv f x)) :=
        (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp hy_within
      have h2 : Tendsto (fun k => slope f x (y k)) atTop (𝓝 (1 : ℝ)) := by
        simpa only [hslope] using tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    · exact Or.inl (deriv_zero_of_not_differentiableAt hd)
  refine ⟨f, hdiff_ae.mono fun x hx => hx.differentiableAt, ?_⟩
  rintro ⟨u, hu_cont, hu_lim⟩
  let F : ℕ → Set ℝ := fun n => {x | ∀ m ≥ n, u m x ≤ 1 / 3}
  let G : ℕ → Set ℝ := fun n => {x | ∀ m ≥ n, 2 / 3 ≤ u m x}
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n => by
    have h : F n = ⋂ (m : ℕ) (_ : n ≤ m), {x : ℝ | u m x ≤ 1 / 3} := by
      ext x; simp [F]
    rw [h]
    exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le (hu_cont m) continuous_const
  have hG_closed : ∀ n : ℕ, IsClosed (G n) := fun n => by
    have h : G n = ⋂ (m : ℕ) (_ : n ≤ m), {x : ℝ | 2 / 3 ≤ u m x} := by
      ext x; simp [G]
    rw [h]
    exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le continuous_const (hu_cont m)
  let H : ℕ → Set ℝ := fun k => if Even k then F (k / 2) else G (k / 2)
  have hH_closed : ∀ k : ℕ, IsClosed (H k) := fun k => by
    dsimp only [H]
    split_ifs
    · exact hF_closed (k / 2)
    · exact hG_closed (k / 2)
  have hH_cover : (⋃ k : ℕ, H k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hval x with h0 | h1
    · have hlim := hu_lim x
      rw [h0] at hlim
      have hev : ∀ᶠ m in atTop, u m x < 1 / 3 := hlim.eventually (Iio_mem_nhds (by norm_num))
      rw [eventually_atTop] at hev
      obtain ⟨n, hn⟩ := hev
      refine ⟨2 * n, ?_⟩
      have hev2 : Even (2 * n) := ⟨n, two_mul n⟩
      simp only [H, if_pos hev2, show 2 * n / 2 = n by omega]
      exact fun m hm => (hn m hm).le
    · have hlim := hu_lim x
      rw [h1] at hlim
      have hev : ∀ᶠ m in atTop, 2 / 3 < u m x := hlim.eventually (Ioi_mem_nhds (by norm_num))
      rw [eventually_atTop] at hev
      obtain ⟨n, hn⟩ := hev
      refine ⟨2 * n + 1, ?_⟩
      have hodd : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
      simp only [H, if_neg hodd, show (2 * n + 1) / 2 = n by omega]
      exact fun m hm => (hn m hm).le
  obtain ⟨k, hne⟩ := nonempty_interior_of_iUnion_of_closed hH_closed hH_cover
  by_cases hk : Even k
  · simp only [H, if_pos hk] at hne
    have hpos : 0 < volume (interior (F (k / 2))) := isOpen_interior.measure_pos volume hne
    have hae_one : ∀ᵐ x ∂volume, deriv f x = 1 := hdiff_ae.mono fun x hx => hx.deriv
    have hnull : volume {x : ℝ | deriv f x ≠ 1} = 0 := by rwa [← ae_iff]
    have hex : ∃ x ∈ interior (F (k / 2)), deriv f x = 1 := by
      by_contra h
      push Not at h
      have hle : volume (interior (F (k / 2))) ≤ volume {x : ℝ | deriv f x ≠ 1} :=
        measure_mono fun x hx => h x hx
      rw [hnull] at hle
      exact absurd (le_antisymm hle bot_le) (ne_of_gt hpos)
    obtain ⟨x, hxU, hx1⟩ := hex
    have hxF : x ∈ F (k / 2) := interior_subset hxU
    have hle : deriv f x ≤ 1 / 3 :=
      le_of_tendsto (hu_lim x) (eventually_atTop.mpr ⟨k / 2, hxF⟩)
    linarith
  · simp only [H, if_neg hk] at hne
    obtain ⟨_, hxU, q, rfl⟩ :=
      (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty _ isOpen_interior hne
    have hqG : (q : ℝ) ∈ G (k / 2) := interior_subset hxU
    have hge : 2 / 3 ≤ deriv f (q : ℝ) :=
      ge_of_tendsto (hu_lim (q : ℝ)) (eventually_atTop.mpr ⟨k / 2, hqG⟩)
    have hq0 : deriv f (q : ℝ) = 0 := deriv_zero_of_not_differentiableAt (hnotdiff q)
    linarith
