import OMAStatements.S_mo_212089

namespace OMA.S_mo_212089

private lemma calabi_ansatz_general :
    ∀ (m : ℕ) (a : ℝ), 1 ≤ m → 0 < a →
      (∀ s : ℝ, 0 < calabiF' m a s ∧ 0 < calabiF'' m a s) ∧
      (∀ s : ℝ, HasDerivAt (calabiF' m a) (calabiF'' m a s) s) ∧
      (∀ s : ℝ, (calabiF' m a s) ^ m * calabiF'' m a s * Real.exp (-s) = 1 / ((m : ℝ) + 1)) ∧
      (∀ M : ℝ, ∃ S : ℝ, 0 < S ∧ M < ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s)) := by
  intro m a hm ha
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := ne_of_gt hm1_pos
  have hbase_pos : ∀ s : ℝ, 0 < a + Real.exp s := fun s => add_pos ha (Real.exp_pos s)
  have hpos : ∀ s : ℝ, 0 < calabiF' m a s ∧ 0 < calabiF'' m a s := by
    intro s
    refine ⟨Real.rpow_pos_of_pos (hbase_pos s) _, ?_⟩
    unfold calabiF''
    exact div_pos (Real.exp_pos s)
      (mul_pos hm1_pos (Real.rpow_pos_of_pos (hbase_pos s) _))
  have hderiv : ∀ s : ℝ, HasDerivAt (calabiF' m a) (calabiF'' m a s) s := by
    intro s
    have hinner : HasDerivAt (fun x => a + Real.exp x) (Real.exp s) s := by
      have h := (hasDerivAt_const s a).add (Real.hasDerivAt_exp s)
      exact h.congr_deriv (by ring)
    have hpow := hinner.rpow_const (p := (1 : ℝ) / ((m : ℝ) + 1)) (Or.inl (ne_of_gt (hbase_pos s)))
    refine hpow.congr_deriv ?_
    unfold calabiF''
    have hexp : (1 : ℝ) / ((m : ℝ) + 1) - 1 = -((m : ℝ) / ((m : ℝ) + 1)) := by
      field_simp [hm1_ne]
      ring
    rw [hexp, Real.rpow_neg (le_of_lt (hbase_pos s))]
    have hrpow_ne : (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos (hbase_pos s) _)
    field_simp [hm1_ne, hrpow_ne]
  have hode : ∀ s : ℝ,
      (calabiF' m a s) ^ m * calabiF'' m a s * Real.exp (-s) = 1 / ((m : ℝ) + 1) := by
    intro s
    unfold calabiF' calabiF''
    have hpow_eq : ((a + Real.exp s) ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ m =
        (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hbase_pos s))]
      congr 1
      ring
    rw [hpow_eq]
    have hrpow_ne : (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos (hbase_pos s) _)
    have hexp_mul : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hm1_ne, hrpow_ne]
    exact hexp_mul
  have hcomplete : ∀ M : ℝ, ∃ S : ℝ, 0 < S ∧
      M < ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s) := by
    intro M
    have ha1_pos : 0 < a + 1 := by linarith
    let c₀ : ℝ := Real.sqrt (1 / (((m : ℝ) + 1) * (a + 1) ^ ((m : ℝ) / ((m : ℝ) + 1))))
    have hc₀_pos : 0 < c₀ := by
      dsimp only [c₀]
      exact Real.sqrt_pos.mpr (div_pos one_pos (mul_pos hm1_pos (Real.rpow_pos_of_pos ha1_pos _)))
    let S : ℝ := (max M 0 + 1) / c₀
    have hS_pos : 0 < S := by
      dsimp only [S]
      exact div_pos (by linarith [le_max_right M 0]) hc₀_pos
    refine ⟨S, hS_pos, ?_⟩
    have hlow : ∀ s ∈ Set.Icc (0 : ℝ) S, c₀ ≤ Real.sqrt (calabiF'' m a s) := by
      intro s hs
      dsimp only [c₀]
      refine Real.sqrt_le_sqrt ?_
      unfold calabiF''
      have hexp_ge1 : 1 ≤ Real.exp s := Real.one_le_exp hs.1
      have hbase_le : a + Real.exp s ≤ (a + 1) * Real.exp s := by nlinarith
      have hexp_pow_le : (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤
          (a + 1) ^ ((m : ℝ) / ((m : ℝ) + 1)) * (Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
        rw [← Real.mul_rpow (le_of_lt ha1_pos) (le_of_lt (Real.exp_pos s))]
        exact Real.rpow_le_rpow (le_of_lt (hbase_pos s)) hbase_le (by positivity)
      have hexp_ratio : 1 ≤ Real.exp s / (Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
        have h1 : Real.exp s / (Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) =
            (Real.exp s) ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
          have hne : (Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≠ 0 :=
            ne_of_gt (Real.rpow_pos_of_pos (Real.exp_pos s) _)
          rw [div_eq_iff hne, ← Real.rpow_add (Real.exp_pos s)]
          have hsum : (1 : ℝ) / ((m : ℝ) + 1) + (m : ℝ) / ((m : ℝ) + 1) = 1 := by
            field_simp [hm1_ne]
            ring
          rw [hsum, Real.rpow_one]
        rw [h1]
        exact Real.one_le_rpow hexp_ge1 (by positivity)
      have hden1 : 0 < ((m : ℝ) + 1) * (a + 1) ^ ((m : ℝ) / ((m : ℝ) + 1)) :=
        mul_pos hm1_pos (Real.rpow_pos_of_pos ha1_pos _)
      have hden2 : 0 < ((m : ℝ) + 1) * (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) :=
        mul_pos hm1_pos (Real.rpow_pos_of_pos (hbase_pos s) _)
      rw [div_le_div_iff₀ hden1 hden2]
      have h1 : (Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤ Real.exp s := by
        have hp : 0 < (Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) :=
          Real.rpow_pos_of_pos (Real.exp_pos s) _
        rwa [one_le_div hp] at hexp_ratio
      have h2 : (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤
          (a + 1) ^ ((m : ℝ) / ((m : ℝ) + 1)) * Real.exp s :=
        le_trans hexp_pow_le
          (mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.rpow_pos_of_pos ha1_pos _)))
      nlinarith
    have hcont : Continuous (fun s => Real.sqrt (calabiF'' m a s)) := by
      unfold calabiF''
      refine Real.continuous_sqrt.comp ?_
      refine Continuous.div Real.continuous_exp ?_ ?_
      · refine continuous_const.mul ?_
        exact Continuous.rpow_const (continuous_const.add Real.continuous_exp)
          (fun s => Or.inl (ne_of_gt (hbase_pos s)))
      · intro s
        exact ne_of_gt (mul_pos hm1_pos (Real.rpow_pos_of_pos (hbase_pos s) _))
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (le_of_lt hS_pos)
      intervalIntegrable_const (hcont.intervalIntegrable 0 S) hlow
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hSc : S * c₀ = max M 0 + 1 := by
      dsimp only [S]
      field_simp [ne_of_gt hc₀_pos]
    linarith [le_max_left M 0]
  exact ⟨hpos, hderiv, hode, hcomplete⟩

private lemma det_general_block2_plus_rank1 (B : Fin 3 → Fin 3 → ℂ) (c : ℂ) (u : Fin 3 → ℂ)
    (h02 : B 0 2 = 0) (h12 : B 1 2 = 0) (h20 : B 2 0 = 0) (h21 : B 2 1 = 0) (h22 : B 2 2 = 0) :
    (Matrix.of fun i j : Fin 3 => B i j + c * u i * star (u j)).det =
    (B 0 0 * B 1 1 - B 0 1 * B 1 0) * c * (u 2 * star (u 2)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, h02, h12, h20, h21, h22]
  ring

private lemma quad_general_block2_plus_rank1 (B : Fin 3 → Fin 3 → ℂ) (c : ℂ) (u v : Fin 3 → ℂ)
    (h02 : B 0 2 = 0) (h12 : B 1 2 = 0) (h20 : B 2 0 = 0) (h21 : B 2 1 = 0) (h22 : B 2 2 = 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * (B i j + c * u i * star (u j)) * v j) =
    (star (v 0) * B 0 0 * v 0 + star (v 0) * B 0 1 * v 1 +
      star (v 1) * B 1 0 * v 0 + star (v 1) * B 1 1 * v 1) +
    c * (star (star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2) *
      (star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2)) := by
  simp only [Fin.sum_univ_three, Fin.isValue, h02, h12, h20, h21, h22, star_add, star_mul, star_star]
  ring

private lemma localCP2_calabi_yau :
    ∀ (a : ℝ) (z₁ z₂ w : ℂ), 0 < a → w ≠ 0 →
      (∀ i j : Fin 3, star (localCP2Metric a z₁ z₂ w i j) = localCP2Metric a z₁ z₂ w j i) ∧
      (localCP2Metric a z₁ z₂ w).det = 3 ∧
      (∀ v : Fin 3 → ℂ, v ≠ 0 →
        0 < (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * localCP2Metric a z₁ z₂ w i j * v j).re) := by
  intro a z₁ z₂ w ha hw
  set ρ : ℝ := 1 + Complex.normSq z₁ + Complex.normSq z₂
  set s : ℝ := Real.log (ρ ^ 3 * Complex.normSq w)
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    linarith [Complex.normSq_nonneg z₁, Complex.normSq_nonneg z₂]
  have hw_nsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have ht_pos : 0 < ρ ^ 3 * Complex.normSq w := mul_pos (pow_pos hρ_pos 3) hw_nsq_pos
  have ⟨hcal_pos, _, hcal_ode, _⟩ := calabi_ansatz_general 2 a (by omega) ha
  have hfp_pos : 0 < calabiF' 2 a s := (hcal_pos s).1
  have hfpp_pos : 0 < calabiF'' 2 a s := (hcal_pos s).2
  have hherm : ∀ i j : Fin 3,
      star (localCP2Metric a z₁ z₂ w i j) = localCP2Metric a z₁ z₂ w j i := by
    intro i j
    unfold localCP2Metric
    dsimp only [Matrix.of_apply]
    rw [star_add]
    congr 1
    · rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (simp only [star_zero, star_div₀, star_mul, star_sub, star_neg, star_pow,
            Complex.star_def, Complex.conj_ofReal, map_ofNat, starRingEnd_self_apply]; try ring)
    · rw [star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
      ring
  have hdet : (localCP2Metric a z₁ z₂ w).det = 3 := by
    unfold localCP2Metric
    dsimp only
    rw [det_general_block2_plus_rank1 _ _ _ rfl rfl rfl rfl rfl]
    change (3 * (calabiF' 2 a s : ℂ) * ((ρ : ℂ) - star z₁ * z₁) / (ρ : ℂ) ^ 2 *
        (3 * (calabiF' 2 a s : ℂ) * ((ρ : ℂ) - star z₂ * z₂) / (ρ : ℂ) ^ 2) -
      3 * (calabiF' 2 a s : ℂ) * -(star z₁ * z₂) / (ρ : ℂ) ^ 2 *
        (3 * (calabiF' 2 a s : ℂ) * -(star z₂ * z₁) / (ρ : ℂ) ^ 2)) *
      (calabiF'' 2 a s : ℂ) * (w⁻¹ * star w⁻¹) = 3
    have hρc_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
    have hz1 : star z₁ * z₁ = ((Complex.normSq z₁ : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hz2 : star z₂ * z₂ = ((Complex.normSq z₂ : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hsum_z : (ρ : ℂ) - star z₁ * z₁ - star z₂ * z₂ = 1 := by
      rw [hz1, hz2]
      dsimp only [ρ]
      push_cast
      ring
    have hbase_det :
        3 * (calabiF' 2 a s : ℂ) * ((ρ : ℂ) - star z₁ * z₁) / (ρ : ℂ) ^ 2 *
            (3 * (calabiF' 2 a s : ℂ) * ((ρ : ℂ) - star z₂ * z₂) / (ρ : ℂ) ^ 2) -
          3 * (calabiF' 2 a s : ℂ) * -(star z₁ * z₂) / (ρ : ℂ) ^ 2 *
            (3 * (calabiF' 2 a s : ℂ) * -(star z₂ * z₁) / (ρ : ℂ) ^ 2) =
        9 * (calabiF' 2 a s : ℂ) ^ 2 / (ρ : ℂ) ^ 3 := by
      have hnum :
          ((ρ : ℂ) - star z₁ * z₁) * ((ρ : ℂ) - star z₂ * z₂) -
            (star z₁ * z₂) * (star z₂ * z₁) = (ρ : ℂ) := by
        linear_combination (ρ : ℂ) * hsum_z
      field_simp [hρc_ne]
      linear_combination 9 * (calabiF' 2 a s : ℂ) ^ 2 * hnum
    rw [hbase_det]
    have hw_inv : w⁻¹ * star w⁻¹ = (((Complex.normSq w : ℝ) : ℂ))⁻¹ := by
      rw [Complex.star_def, map_inv₀, ← mul_inv, Complex.mul_conj]
    rw [hw_inv]
    have hode_s : (calabiF' 2 a s) ^ 2 * calabiF'' 2 a s * Real.exp (-s) = 1 / 3 := by
      have h := hcal_ode s
      norm_num at h ⊢
      exact h
    have hexp_neg : Real.exp (-s) = (ρ ^ 3 * Complex.normSq w)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log ht_pos]
    rw [hexp_neg] at hode_s
    have hreal : 9 * (calabiF' 2 a s) ^ 2 / ρ ^ 3 * calabiF'' 2 a s * (Complex.normSq w)⁻¹ = 3 := by
      have hρ3_ne : ρ ^ 3 ≠ 0 := ne_of_gt (pow_pos hρ_pos 3)
      have hwn_ne : Complex.normSq w ≠ 0 := ne_of_gt hw_nsq_pos
      field_simp [hρ3_ne, hwn_ne] at hode_s ⊢
      linarith
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
    push_cast at hcast
    exact hcast
  have hposdef : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      0 < (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * localCP2Metric a z₁ z₂ w i j * v j).re := by
    intro v hv
    let u0 : ℂ := 3 * star z₁ / (ρ : ℂ)
    let u1 : ℂ := 3 * star z₂ / (ρ : ℂ)
    let u2 : ℂ := w⁻¹
    let L : ℂ := star u0 * v 0 + star u1 * v 1 + star u2 * v 2
    let Q : ℂ := star z₁ * v 1 - star z₂ * v 0
    have hquad_eq :
        (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * localCP2Metric a z₁ z₂ w i j * v j) =
        ((3 * calabiF' 2 a s / ρ ^ 2 *
          (Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq Q) +
          calabiF'' 2 a s * Complex.normSq L : ℝ) : ℂ) := by
      unfold localCP2Metric
      dsimp only [Matrix.of_apply]
      rw [quad_general_block2_plus_rank1 _ _ _ _ rfl rfl rfl rfl rfl]
      change (star (v 0) * (3 * (calabiF' 2 a s : ℂ) * ((ρ : ℂ) - star z₁ * z₁) / (ρ : ℂ) ^ 2) * v 0 +
          star (v 0) * (3 * (calabiF' 2 a s : ℂ) * -(star z₁ * z₂) / (ρ : ℂ) ^ 2) * v 1 +
          star (v 1) * (3 * (calabiF' 2 a s : ℂ) * -(star z₂ * z₁) / (ρ : ℂ) ^ 2) * v 0 +
          star (v 1) * (3 * (calabiF' 2 a s : ℂ) * ((ρ : ℂ) - star z₂ * z₂) / (ρ : ℂ) ^ 2) * v 1) +
        (calabiF'' 2 a s : ℂ) * (star L * L) = _
      have hns : ∀ c : ℂ, ((Complex.normSq c : ℝ) : ℂ) = star c * c := fun c => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      have hρ_cast : (ρ : ℂ) = 1 + star z₁ * z₁ + star z₂ * z₂ := by
        dsimp only [ρ]
        push_cast
        rw [hns z₁, hns z₂]
      push_cast
      rw [hns (v 0), hns (v 1), hns Q, hns L]
      dsimp only [Q]
      simp only [star_sub, star_mul, star_star]
      have hρc_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
      field_simp [hρc_ne]
      linear_combination
        (3 * (calabiF' 2 a s : ℂ) * (star (v 0) * v 0 + star (v 1) * v 1)) * hρ_cast
    rw [hquad_eq, Complex.ofReal_re]
    have hcoef_pos : 0 < 3 * calabiF' 2 a s / ρ ^ 2 := by positivity
    by_cases hv01 : v 0 = 0 ∧ v 1 = 0
    · have hv2 : v 2 ≠ 0 := by
        intro h2
        apply hv
        funext i
        fin_cases i
        · exact hv01.1
        · exact hv01.2
        · exact h2
      have hL_eq : L = star w⁻¹ * v 2 := by
        dsimp only [L, u2]
        rw [hv01.1, hv01.2]
        ring
      have hL_ne : L ≠ 0 := by
        rw [hL_eq]
        exact mul_ne_zero (by simp [hw]) hv2
      have hL_pos : 0 < Complex.normSq L := Complex.normSq_pos.mpr hL_ne
      have h1 : 0 ≤ 3 * calabiF' 2 a s / ρ ^ 2 *
          (Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq Q) := by
        exact mul_nonneg (le_of_lt hcoef_pos)
          (add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
            (Complex.normSq_nonneg _))
      nlinarith
    · have h01_pos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
        by_cases h0 : v 0 = 0
        · have h1 : v 1 ≠ 0 := fun h1 => hv01 ⟨h0, h1⟩
          linarith [Complex.normSq_nonneg (v 0), Complex.normSq_pos.mpr h1]
        · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (v 1)]
      have h2 : 0 ≤ calabiF'' 2 a s * Complex.normSq L :=
        mul_nonneg (le_of_lt hfpp_pos) (Complex.normSq_nonneg L)
      nlinarith [Complex.normSq_nonneg Q]
  exact ⟨hherm, hdet, hposdef⟩

private lemma localCP1CP1_calabi_yau :
    ∀ (a : ℝ) (z₁ z₂ w : ℂ), 0 < a → w ≠ 0 →
      (∀ i j : Fin 3, star (localCP1CP1Metric a z₁ z₂ w i j) = localCP1CP1Metric a z₁ z₂ w j i) ∧
      (localCP1CP1Metric a z₁ z₂ w).det = (4 / 3 : ℂ) ∧
      (∀ v : Fin 3 → ℂ, v ≠ 0 →
        0 < (∑ i : Fin 3, ∑ j : Fin 3,
          star (v i) * localCP1CP1Metric a z₁ z₂ w i j * v j).re) := by
  intro a z₁ z₂ w ha hw
  set ρ₁ : ℝ := 1 + Complex.normSq z₁
  set ρ₂ : ℝ := 1 + Complex.normSq z₂
  set s : ℝ := Real.log (ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w)
  have hρ1_pos : 0 < ρ₁ := by dsimp only [ρ₁]; linarith [Complex.normSq_nonneg z₁]
  have hρ2_pos : 0 < ρ₂ := by dsimp only [ρ₂]; linarith [Complex.normSq_nonneg z₂]
  have hw_nsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have ht_pos : 0 < ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w :=
    mul_pos (mul_pos (sq_pos_of_pos hρ1_pos) (sq_pos_of_pos hρ2_pos)) hw_nsq_pos
  have ⟨hcal_pos, _, hcal_ode, _⟩ := calabi_ansatz_general 2 a (by omega) ha
  have hfp_pos : 0 < calabiF' 2 a s := (hcal_pos s).1
  have hfpp_pos : 0 < calabiF'' 2 a s := (hcal_pos s).2
  have hherm : ∀ i j : Fin 3,
      star (localCP1CP1Metric a z₁ z₂ w i j) = localCP1CP1Metric a z₁ z₂ w j i := by
    intro i j
    unfold localCP1CP1Metric
    dsimp only [Matrix.of_apply]
    rw [star_add]
    congr 1
    · rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (simp only [star_zero, star_div₀, star_mul, star_pow,
            Complex.star_def, Complex.conj_ofReal, map_ofNat]; try ring)
    · rw [star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
      ring
  have hdet : (localCP1CP1Metric a z₁ z₂ w).det = (4 / 3 : ℂ) := by
    unfold localCP1CP1Metric
    dsimp only
    rw [det_general_block2_plus_rank1 _ _ _ rfl rfl rfl rfl rfl]
    change (2 * (calabiF' 2 a s : ℂ) / (ρ₁ : ℂ) ^ 2 *
        (2 * (calabiF' 2 a s : ℂ) / (ρ₂ : ℂ) ^ 2) - 0 * 0) *
      (calabiF'' 2 a s : ℂ) * (w⁻¹ * star w⁻¹) = (4 / 3 : ℂ)
    have hw_inv : w⁻¹ * star w⁻¹ = (((Complex.normSq w : ℝ) : ℂ))⁻¹ := by
      rw [Complex.star_def, map_inv₀, ← mul_inv, Complex.mul_conj]
    rw [hw_inv]
    have hode_s : (calabiF' 2 a s) ^ 2 * calabiF'' 2 a s * Real.exp (-s) = 1 / 3 := by
      have h := hcal_ode s
      norm_num at h ⊢
      exact h
    have hexp_neg : Real.exp (-s) = (ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log ht_pos]
    rw [hexp_neg] at hode_s
    have hreal :
        (2 * calabiF' 2 a s / ρ₁ ^ 2 * (2 * calabiF' 2 a s / ρ₂ ^ 2) - 0 * 0) *
          calabiF'' 2 a s * (Complex.normSq w)⁻¹ = 4 / 3 := by
      have h1 : ρ₁ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hρ1_pos)
      have h2 : ρ₂ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hρ2_pos)
      have h3 : Complex.normSq w ≠ 0 := ne_of_gt hw_nsq_pos
      field_simp [h1, h2, h3] at hode_s ⊢
      linarith
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
    push_cast at hcast
    exact hcast
  have hposdef : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      0 < (∑ i : Fin 3, ∑ j : Fin 3,
        star (v i) * localCP1CP1Metric a z₁ z₂ w i j * v j).re := by
    intro v hv
    let u0 : ℂ := 2 * star z₁ / (ρ₁ : ℂ)
    let u1 : ℂ := 2 * star z₂ / (ρ₂ : ℂ)
    let u2 : ℂ := w⁻¹
    let L : ℂ := star u0 * v 0 + star u1 * v 1 + star u2 * v 2
    have hquad_eq :
        (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * localCP1CP1Metric a z₁ z₂ w i j * v j) =
        ((2 * calabiF' 2 a s / ρ₁ ^ 2 * Complex.normSq (v 0) +
          2 * calabiF' 2 a s / ρ₂ ^ 2 * Complex.normSq (v 1) +
          calabiF'' 2 a s * Complex.normSq L : ℝ) : ℂ) := by
      unfold localCP1CP1Metric
      dsimp only [Matrix.of_apply]
      rw [quad_general_block2_plus_rank1 _ _ _ _ rfl rfl rfl rfl rfl]
      change (star (v 0) * (2 * (calabiF' 2 a s : ℂ) / (ρ₁ : ℂ) ^ 2) * v 0 +
          star (v 0) * 0 * v 1 + star (v 1) * 0 * v 0 +
          star (v 1) * (2 * (calabiF' 2 a s : ℂ) / (ρ₂ : ℂ) ^ 2) * v 1) +
        (calabiF'' 2 a s : ℂ) * (star L * L) = _
      have hns : ∀ c : ℂ, ((Complex.normSq c : ℝ) : ℂ) = star c * c := fun c => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      push_cast
      rw [hns (v 0), hns (v 1), hns L]
      ring
    rw [hquad_eq, Complex.ofReal_re]
    have hc1 : 0 < 2 * calabiF' 2 a s / ρ₁ ^ 2 := by positivity
    have hc2 : 0 < 2 * calabiF' 2 a s / ρ₂ ^ 2 := by positivity
    have ht0 : 0 ≤ 2 * calabiF' 2 a s / ρ₁ ^ 2 * Complex.normSq (v 0) :=
      mul_nonneg (le_of_lt hc1) (Complex.normSq_nonneg _)
    have ht1 : 0 ≤ 2 * calabiF' 2 a s / ρ₂ ^ 2 * Complex.normSq (v 1) :=
      mul_nonneg (le_of_lt hc2) (Complex.normSq_nonneg _)
    have ht2 : 0 ≤ calabiF'' 2 a s * Complex.normSq L :=
      mul_nonneg (le_of_lt hfpp_pos) (Complex.normSq_nonneg _)
    by_cases hv0 : v 0 ≠ 0
    · linarith [mul_pos hc1 (Complex.normSq_pos.mpr hv0)]
    · push Not at hv0
      by_cases hv1 : v 1 ≠ 0
      · linarith [mul_pos hc2 (Complex.normSq_pos.mpr hv1)]
      · push Not at hv1
        have hv2 : v 2 ≠ 0 := by
          intro h2
          apply hv
          funext i
          fin_cases i
          · exact hv0
          · exact hv1
          · exact h2
        have hL_eq : L = star w⁻¹ * v 2 := by
          dsimp only [L, u2]
          rw [hv0, hv1]
          ring
        have hL_ne : L ≠ 0 := by
          rw [hL_eq]
          exact mul_ne_zero (by simp [hw]) hv2
        linarith [mul_pos hfpp_pos (Complex.normSq_pos.mpr hL_ne)]
  exact ⟨hherm, hdet, hposdef⟩

end OMA.S_mo_212089

theorem OMA.solution : type_of% @OMA.S_mo_212089.main := by
  exact ⟨OMA.S_mo_212089.calabi_ansatz_general,
    OMA.S_mo_212089.localCP2_calabi_yau,
    OMA.S_mo_212089.localCP1CP1_calabi_yau⟩
