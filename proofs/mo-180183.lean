import OMAStatements.S_mo_180183

open MeasureTheory ProbabilityTheory Set Finset
open OMA.S_mo_180183

private theorem rip_of_bound {d k : ℕ} {δ ε : ℝ} (G : Fin d → Fin d → ℝ)
    (hε : 0 ≤ ε) (hδ : (k : ℝ) * ε ≤ δ)
    (hG : ∀ i j, |G i j - if i = j then 1 else 0| ≤ ε) : rip G k δ := by
  intro s hs x
  have hcard : (s.card : ℝ) ≤ k := by exact_mod_cast hs
  have hx : 0 ≤ ∑ i ∈ s, (x i)^2 := sum_nonneg fun i _ => sq_nonneg _
  calc
    _ ≤ ∑ i ∈ s, |∑ j ∈ s, x i * (G i j - if i = j then 1 else 0) * x j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, |x i| * ε * |x j| := by
      apply sum_le_sum
      intro i _
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      gcongr
      exact hG i j
    _ = ε * (∑ i ∈ s, |x i|)^2 := by
      rw [pow_two, Finset.mul_sum]
      simp only [Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum]
      ring
    _ ≤ ε * ((s.card : ℝ) * ∑ i ∈ s, (x i)^2) := by
      apply mul_le_mul_of_nonneg_left _ hε
      simpa only [sq_abs] using (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |x i|))
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm ε]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcard hε).trans hδ) hx

theorem OMA.solution : type_of% @OMA.S_mo_180183.main := by
  intro Ω _ μ _ m d k p δ A hm hk hp hp1 hδ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let v := p * (1-p)
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  let Z (r : Fin m) (j : Fin d) (ω : Ω) := A.entry r j ω - p
  let C (i j : Fin d) (r : Fin m) (ω : Ω) := Z r i ω * Z r j ω
  let S (i j : Fin d) : Ω → ℝ := ∑ r, C i j r
  let K (i j : Fin d) := if i = j then v else 0
  let b := (m : ℝ) * v * δ / (k : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hZm (r : Fin m) (j : Fin d) : Measurable (Z r j) :=
    (A.measurable_entry r j).sub measurable_const
  have hZbound (r : Fin m) (j : Fin d) (ω : Ω) : |Z r j ω| ≤ 1 := by
    dsimp [Z]
    rcases A.binary r j ω with h | h <;> rw [h] <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hAm (r : Fin m) (j : Fin d) : MemLp (A.entry r j) 2 μ := by
    apply MemLp.of_bound (A.measurable_entry r j).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ω => by
      rcases A.binary r j ω with h | h <;> simp [h]
  have hC (i j : Fin d) (r : Fin m) : MemLp (C i j r) 2 μ := by
    apply MemLp.of_bound ((hZm r i).mul (hZm r j)).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ω => by
      change ‖Z r i ω * Z r j ω‖ ≤ 1
      rw [Real.norm_eq_abs, abs_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (hZbound r i ω) (hZbound r j ω) (abs_nonneg _) zero_le_one
  have hZmean (r : Fin m) (j : Fin d) : ∫ ω, Z r j ω ∂μ = 0 := by
    unfold Z
    rw [integral_sub ((hAm r j).integrable (by norm_num)) (integrable_const p), A.mean]
    simp
  have hmean (i j : Fin d) (r : Fin m) : ∫ ω, C i j r ω ∂μ = K i j := by
    by_cases hij : i = j
    · subst j
      have heq : C i i r = fun ω => (1 - 2*p) * A.entry r i ω + p^2 := by
        funext ω
        change (A.entry r i ω - p) * (A.entry r i ω - p) = _
        rcases A.binary r i ω with h | h <;> rw [h] <;> ring
      rw [heq, integral_add (((hAm r i).integrable (by norm_num)).const_mul _) (integrable_const _),
        integral_const_mul, A.mean]
      simp [K, v]
      ring
    · have hi : IndepFun (Z r i) (Z r j) μ :=
        (A.independent_columns r i j hij).comp
          (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
      change (∫ ω, (Z r i * Z r j) ω ∂μ) = K i j
      rw [hi.integral_mul_eq_mul_integral (hZm r i).aestronglyMeasurable
        (hZm r j).aestronglyMeasurable, hZmean, zero_mul]
      simp [K, hij]
  have hSmean (i j : Fin d) : ∫ ω, S i j ω ∂μ = (m : ℝ) * K i j := by
    unfold S
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun r _ => (hC i j r).integrable (by norm_num))]
    simp [hmean]
  have hS (i j : Fin d) : MemLp (S i j) 2 μ := memLp_finsetSum' univ fun r _ => hC i j r
  have hvar (i j : Fin d) : variance (S i j) μ ≤ m := by
    have hind : ∀ r s : Fin m, r ≠ s → IndepFun (C i j r) (C i j s) μ := by
      intro r s hrs
      let f (y : Fin d → ℝ) := (y i - p) * (y j - p)
      have hf : Measurable f := by
        exact ((measurable_pi_apply i).sub measurable_const).mul
          ((measurable_pi_apply j).sub measurable_const)
      exact (A.independent_rows r s hrs).comp hf hf
    unfold S
    rw [IndepFun.variance_sum (fun r _ => hC i j r) (fun r _ s _ h => hind r s h)]
    calc
      _ ≤ ∑ r : Fin m, (1 : ℝ) := by
        apply sum_le_sum
        intro r _
        have hB : ∀ ω, ‖C i j r ω‖ ≤ 1 := fun ω => by
          change ‖Z r i ω * Z r j ω‖ ≤ 1
          rw [Real.norm_eq_abs, abs_mul, ← one_mul (1 : ℝ)]
          exact mul_le_mul (hZbound r i ω) (hZbound r j ω) (abs_nonneg _) zero_le_one
        have he : ∀ᵐ ω ∂μ, C i j r ω ∈ Set.Icc (-1 : ℝ) 1 :=
          Filter.Eventually.of_forall fun ω => abs_le.mp (by simpa [Real.norm_eq_abs] using hB ω)
        simpa using variance_le_sq_of_bounded he (hC i j r).aemeasurable
      _ = _ := by simp
  let bad (q : Fin d × Fin d) : Set Ω :=
    {ω | b ≤ |S q.1 q.2 ω - (m : ℝ) * K q.1 q.2|}
  have hbad (q : Fin d × Fin d) : μ (bad q) ≤ ENNReal.ofReal ((m : ℝ) / b^2) := by
    have h := meas_ge_le_variance_div_sq (hS q.1 q.2) hb
    rw [hSmean] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hvar q.1 q.2) (sq_nonneg _)))
  have hsub : {ω | ¬ rip (gram A ω) k δ} ⊆ ⋃ q, bad q := by
    intro ω hω
    by_contra ha
    apply hω
    refine rip_of_bound _ (div_pos hδ hkR).le ?_ ?_
    · field_simp
      norm_num
    · intro i j
      have hh : |S i j ω - (m : ℝ) * K i j| ≤ b :=
        le_of_lt (lt_of_not_ge (fun h => ha (mem_iUnion.2 ⟨(i, j), h⟩)))
      have hmV : 0 < (m : ℝ) * v := mul_pos hmR hv
      have hg : gram A ω i j - (if i = j then 1 else 0) =
          (S i j ω - (m : ℝ) * K i j) / ((m : ℝ) * v) := by
        have hG : gram A ω i j = S i j ω / ((m : ℝ) * v) := by
          simp only [gram, S, C, Z, v, Finset.sum_apply]
        rw [hG]
        by_cases hij : i = j
        · simp only [K, if_pos hij]
          rw [sub_div, div_self hmV.ne']
        · simp [K, hij]
      rw [hg, abs_div, abs_of_pos hmV]
      refine (div_le_div_of_nonneg_right hh hmV.le).trans_eq ?_
      dsimp [b]
      field_simp
  calc
    _ ≤ μ (⋃ q, bad q) := measure_mono hsub
    _ ≤ ∑' q, μ (bad q) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin d × Fin d, ENNReal.ofReal ((m : ℝ) / b^2) :=
      ENNReal.tsum_le_tsum hbad
    _ = _ := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      change (d : ℝ) * d * ((m : ℝ) / b ^ 2) = _ / ((m : ℝ) * (v * δ) ^ 2)
      dsimp [b]
      field_simp
