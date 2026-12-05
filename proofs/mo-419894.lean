import OMAStatements.S_mo_419894

namespace OMA.P_mo_419894

open OMA.S_mo_419894 Set MeasureTheory

private lemma radius_continuous : Continuous radius :=
  Continuous.sqrt ((continuous_fst.pow 2).add (continuous_snd.pow 2))

private lemma abs_fst_le_radius (z : ℝ × ℝ) : |z.1| ≤ radius z := by
  have hsq : z.1 ^ 2 ≤ radius z ^ 2 := by
    rw [radius, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg z.2]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))

private lemma abs_snd_le_radius (z : ℝ × ℝ) : |z.2| ≤ radius z := by
  have hsq : z.2 ^ 2 ≤ radius z ^ 2 := by
    rw [radius, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg z.1]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))

private lemma kernel_measurable : Measurable kernel :=
  measurable_fst.div (radius_continuous.measurable.pow_const 3)

/-- Concentric-annulus integral vanishing and exterior non-integrability for the 2D Riesz kernel
`z ↦ z.1 / |z|³`. -/
theorem solution_main : type_of% @OMA.S_mo_419894.main := by
  intro ε hε
  refine ⟨?_, ?_⟩
  · intro R
    dsimp only
    set A : Set (ℝ × ℝ) := {z | ε ≤ radius z ∧ radius z ≤ R}
    have hA_meas : MeasurableSet A := by
      change MeasurableSet (radius ⁻¹' Icc ε R)
      exact (isClosed_Icc.preimage radius_continuous).measurableSet
    refine ⟨?_, ?_⟩
    · have hA_sub : A ⊆ Icc (-|R|) |R| ×ˢ Icc (-|R|) |R| := by
        intro z hz
        exact ⟨abs_le.mp ((abs_fst_le_radius z).trans (hz.2.trans (le_abs_self R))),
          abs_le.mp ((abs_snd_le_radius z).trans (hz.2.trans (le_abs_self R)))⟩
      have hvol : volume A < ⊤ := by
        refine (measure_mono hA_sub).trans_lt ?_
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hbound : ∀ᵐ z ∂volume.restrict A, ‖kernel z‖ ≤ (ε ^ 2)⁻¹ := by
        refine ae_restrict_of_forall_mem hA_meas fun z hz => ?_
        have hr_pos : 0 < radius z := lt_of_lt_of_le hε hz.1
        rw [Real.norm_eq_abs, kernel, abs_div, abs_of_pos (pow_pos hr_pos 3)]
        have h1 : |z.1| / radius z ^ 3 ≤ radius z / radius z ^ 3 :=
          div_le_div_of_nonneg_right (abs_fst_le_radius z) (pow_nonneg hr_pos.le 3)
        have h2 : radius z / radius z ^ 3 = (radius z ^ 2)⁻¹ := by
          field_simp
        have h3 : (radius z ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hz.1 2)
        linarith
      exact IntegrableOn.of_bound hvol kernel_measurable.aestronglyMeasurable ((ε ^ 2)⁻¹) hbound
    · let negFst : ℝ × ℝ → ℝ × ℝ := Prod.map Neg.neg id
      let negFstEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
        { toFun := negFst
          invFun := negFst
          left_inv := fun ⟨x, y⟩ => by simp [negFst]
          right_inv := fun ⟨x, y⟩ => by simp [negFst]
          measurable_toFun := measurable_neg.prodMap measurable_id
          measurable_invFun := measurable_neg.prodMap measurable_id }
      have hmp : MeasurePreserving negFst volume volume := by
        rw [Measure.volume_eq_prod]
        exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
      have hpre : negFst ⁻¹' A = A := by
        ext ⟨x, y⟩
        simp [A, negFst, radius]
      have hkern : ∀ z, kernel (negFst z) = -kernel z := by
        intro ⟨x, y⟩
        simp [kernel, negFst, radius, neg_div]
      have hint := hmp.setIntegral_preimage_emb negFstEquiv.measurableEmbedding kernel A
      rw [hpre] at hint
      simp_rw [hkern] at hint
      rw [integral_neg] at hint
      linarith
  · intro hInt
    set S : Set (ℝ × ℝ) := {z | ε ≤ radius z}
    have hlt : (∫⁻ z in S, ENNReal.ofReal (kernel z)) < ⊤ :=
      IntegrableOn.setLIntegral_lt_top hInt
    let M : ℝ := max ε 1
    have hM_ge_ε : ε ≤ M := le_max_left _ _
    have hM_ge_1 : 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge_1
    let a : ℕ → ℝ := fun k => (2 : ℝ) ^ k * M
    let R : ℕ → Set (ℝ × ℝ) := fun k => Ico (a k) (2 * a k) ×ˢ Icc 0 (a k)
    have ha_pos : ∀ k, 0 < a k := fun k => by positivity
    have hM_le_a : ∀ k, M ≤ a k := fun k => by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hR_meas : ∀ k, MeasurableSet (R k) := fun k => measurableSet_Ico.prod measurableSet_Icc
    have hR_sub : ∀ k, R k ⊆ S := by
      intro k z hz
      have h1 : ε ≤ |z.1| := by
        have hzx : a k ≤ z.1 := hz.1.1
        have hεx : ε ≤ z.1 := hM_ge_ε.trans ((hM_le_a k).trans hzx)
        exact hεx.trans (le_abs_self z.1)
      exact h1.trans (abs_fst_le_radius z)
    have hR_int : ∀ k, ENNReal.ofReal (1 / 64 : ℝ) ≤ ∫⁻ z in R k, ENNReal.ofReal (kernel z) := by
      intro k
      have hvol : volume (R k) = ENNReal.ofReal (a k ^ 2) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc, sub_zero,
          show 2 * a k - a k = a k by ring, ← ENNReal.ofReal_mul (ha_pos k).le, sq]
      have hconst : ENNReal.ofReal (1 / 64 : ℝ) =
          ∫⁻ _ in R k, ENNReal.ofReal (1 / (64 * a k ^ 2)) := by
        rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have ha0 : a k ≠ 0 := (ha_pos k).ne'
        field_simp
      rw [hconst]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem (hR_meas k) fun z hz => ?_)
      apply ENNReal.ofReal_le_ofReal
      have hzx1 : a k ≤ z.1 := hz.1.1
      have hzx2 : z.1 < 2 * a k := hz.1.2
      have hzy1 : 0 ≤ z.2 := hz.2.1
      have hzy2 : z.2 ≤ a k := hz.2.2
      have hr_pos : 0 < radius z := lt_of_lt_of_le (ha_pos k) (hzx1.trans (le_abs_self z.1 |>.trans (abs_fst_le_radius z)))
      have hr_sq_le : radius z ^ 2 ≤ (4 * a k) ^ 2 := by
        rw [radius, Real.sq_sqrt (by positivity)]
        nlinarith
      have hr_le : radius z ≤ 4 * a k := by
        exact (abs_le_of_sq_le_sq' hr_sq_le (by positivity)).2
      have hr3_le : radius z ^ 3 ≤ 64 * a k ^ 3 := by
        calc
          radius z ^ 3 ≤ (4 * a k) ^ 3 := pow_le_pow_left₀ hr_pos.le hr_le 3
          _ = 64 * a k ^ 3 := by ring
      have hratio : a k / (64 * a k ^ 3) ≤ z.1 / radius z ^ 3 :=
        div_le_div₀ ((ha_pos k).le.trans hzx1) hzx1 (pow_pos hr_pos 3) hr3_le
      have ha0 : a k ≠ 0 := (ha_pos k).ne'
      have heq : 1 / (64 * a k ^ 2) = a k / (64 * a k ^ 3) := by
        field_simp
      rw [heq]
      exact hratio
    have hc_pos : ENNReal.ofReal (1 / 64 : ℝ) ≠ 0 := by
      simp
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hc_pos hlt.ne
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) R := by
      intro k _ m _ hkm
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hxk, _⟩ ⟨hxm, _⟩
      rcases lt_or_gt_of_ne hkm with h | h
      · have hle : 2 * a k ≤ a m := by
          have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) h
          dsimp only [a]
          linarith [show 2 * ((2 : ℝ) ^ k * M) = (2 : ℝ) ^ (k + 1) * M by rw [pow_succ']; ring,
            mul_le_mul_of_nonneg_right hpow hM_pos.le]
        exact False.elim (by linarith [hxk.2, hxm.1, hle])
      · have hle : 2 * a m ≤ a k := by
          have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) h
          dsimp only [a]
          linarith [show 2 * ((2 : ℝ) ^ m * M) = (2 : ℝ) ^ (m + 1) * M by rw [pow_succ']; ring,
            mul_le_mul_of_nonneg_right hpow hM_pos.le]
        exact False.elim (by linarith [hxm.2, hxk.1, hle])
    have hU_sub : (⋃ k ∈ Finset.range N, R k) ⊆ S :=
      Set.iUnion₂_subset fun k _ => hR_sub k
    have hbound : (N : ENNReal) * ENNReal.ofReal (1 / 64 : ℝ) ≤
        ∫⁻ z in S, ENNReal.ofReal (kernel z) := by
      calc
        (N : ENNReal) * ENNReal.ofReal (1 / 64 : ℝ)
            = ∑ _k ∈ Finset.range N, ENNReal.ofReal (1 / 64 : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range N, ∫⁻ z in R k, ENNReal.ofReal (kernel z) :=
            Finset.sum_le_sum fun k _ => hR_int k
        _ = ∫⁻ z in ⋃ k ∈ Finset.range N, R k, ENNReal.ofReal (kernel z) :=
            (lintegral_biUnion_finset hdisj (fun k _ => hR_meas k) _).symm
        _ ≤ ∫⁻ z in S, ENNReal.ofReal (kernel z) :=
            lintegral_mono_set hU_sub
    exact absurd (lt_of_le_of_lt hbound hN) (lt_irrefl _)

end OMA.P_mo_419894

theorem OMA.solution : type_of% @OMA.S_mo_419894.main :=
  OMA.P_mo_419894.solution_main
