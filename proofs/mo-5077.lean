import OMAStatements.S_mo_5077

namespace OMA.S_mo_5077_proof

open scoped Matrix

private lemma eq_one_of_forall_zpow_sub_one_lt_half {z : ℂ}
    (hz : ∀ k : ℤ, ‖z ^ k - 1‖ < (1 / 2 : ℝ)) : z = 1 := by
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 := hz 1
    rw [zpow_one, h0, zero_sub, norm_neg, norm_one] at h1
    norm_num at h1
  have hbound : ∀ k : ℤ, ‖z ^ k‖ < (3 / 2 : ℝ) := by
    intro k
    have hk := hz k
    have htri : ‖z ^ k‖ ≤ ‖z ^ k - 1‖ + ‖(1 : ℂ)‖ := by
      simpa [sub_add_cancel] using norm_add_le (z ^ k - 1) 1
    rw [norm_one] at htri
    linarith
  have hpow_unbdd : ∀ r : ℝ, 1 < r → ∃ m : ℕ, (3 / 2 : ℝ) ≤ r ^ m := by
    intro r hr
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (r - 1) ≤ r ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : (1 + (m : ℝ) * (r - 1)) * r ≤ r ^ (m + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right ih (by linarith)
        have h2 : 0 ≤ (m : ℝ) * (r - 1) ^ 2 := by positivity
        push_cast
        nlinarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((1 / 2 : ℝ) / (r - 1))
    refine ⟨m, ?_⟩
    have h3 : (1 / 2 : ℝ) < (m : ℝ) * (r - 1) := (div_lt_iff₀ (sub_pos.mpr hr)).mp hm
    linarith [hbern m]
  have hnorm : ‖z‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hinv : 1 < ‖z⁻¹‖ := by
        rw [norm_inv]
        have h1 : 1 * ‖z‖ < ‖z‖⁻¹ * ‖z‖ := by
          rw [one_mul, inv_mul_cancel₀ hpos.ne']
          exact hlt
        exact lt_of_mul_lt_mul_right h1 hpos.le
      obtain ⟨m, hm⟩ := hpow_unbdd ‖z⁻¹‖ hinv
      have hm' := hbound (-(m : ℤ))
      rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, ← norm_inv] at hm'
      linarith
    · obtain ⟨m, hm⟩ := hpow_unbdd ‖z‖ hgt
      have hm' := hbound (m : ℤ)
      rw [zpow_natCast, norm_pow] at hm'
      linarith
  set θ : ℝ := Complex.arg z
  have hz_eq : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hnorm_exp_sq : ∀ x : ℝ,
      ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos x := by
    intro x
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    have hsc := Real.sin_sq_add_cos_sq x
    nlinarith
  have habs_le : |θ| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hcos1 : (7 / 8 : ℝ) < Real.cos θ := by
    have h1 := hz 1
    rw [zpow_one, hz_eq] at h1
    have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 < 1 / 4 := by
      nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1)]
    rw [hnorm_exp_sq θ] at hsq
    linarith
  have habs_lt : |θ| < Real.pi / 3 := by
    by_contra hge
    push_neg at hge
    have hle : Real.cos |θ| ≤ Real.cos (Real.pi / 3) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) habs_le hge
    rw [Real.cos_abs, Real.cos_pi_div_three] at hle
    linarith
  have hθ0 : θ = 0 := by
    by_contra hne
    have hpos : 0 < |θ| := abs_pos.mpr hne
    let k : ℕ := Nat.ceil (Real.pi / (3 * |θ|))
    have hk_ge : Real.pi / (3 * |θ|) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_lt : (k : ℝ) < Real.pi / (3 * |θ|) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv_mul : Real.pi / (3 * |θ|) * |θ| = Real.pi / 3 := by
      calc Real.pi / (3 * |θ|) * |θ| = Real.pi / 3 * (|θ| / |θ|) := by ring
        _ = Real.pi / 3 := by rw [div_self hpos.ne', mul_one]
    have hlow : Real.pi / 3 ≤ (k : ℝ) * |θ| := by
      have h1 := mul_le_mul_of_nonneg_right hk_ge hpos.le
      linarith
    have hhigh : (k : ℝ) * |θ| ≤ Real.pi := by
      have h1 : (k : ℝ) * |θ| < (Real.pi / (3 * |θ|) + 1) * |θ| :=
        mul_lt_mul_of_pos_right hk_lt hpos
      have h2 : (Real.pi / (3 * |θ|) + 1) * |θ| = Real.pi / 3 + |θ| := by
        rw [add_mul, one_mul, hdiv_mul]
      linarith [Real.pi_pos]
    have hcos_k : Real.cos ((k : ℝ) * θ) ≤ 1 / 2 := by
      have h1 : Real.cos ((k : ℝ) * |θ|) ≤ Real.cos (Real.pi / 3) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hhigh hlow
      rw [Real.cos_pi_div_three] at h1
      have h2 : Real.cos ((k : ℝ) * θ) = Real.cos ((k : ℝ) * |θ|) := by
        rw [← Real.cos_abs ((k : ℝ) * θ), abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      linarith
    have hzk := hz (k : ℤ)
    rw [zpow_natCast, hz_eq, ← Complex.exp_nat_mul] at hzk
    have hmul_eq : (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul_eq] at hzk
    have hsq : ‖Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 < 1 / 4 := by
      nlinarith [norm_nonneg (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) - 1)]
    rw [hnorm_exp_sq ((k : ℝ) * θ)] at hsq
    linarith
  rw [hz_eq, hθ0]
  simp

private lemma eigenvalue_eq_one_of_small_powers {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hg : ∀ k : ℤ, ∀ i : Fin n, ∑ j : Fin n, ‖((g ^ k).val - 1) i j‖ < (1 / 2 : ℝ))
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0) (heig : g.val *ᵥ v = μ • v) :
    μ = 1 := by
  have hμ0 : μ ≠ 0 := by
    intro h0
    apply hv
    have h1 : g.inv *ᵥ (g.val *ᵥ v) = g.inv *ᵥ ((0 : ℂ) • v) := by
      rw [heig, h0]
    rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec, zero_smul, Matrix.mulVec_zero] at h1
    exact h1
  have hinv_eig : g.inv *ᵥ v = μ⁻¹ • v := by
    have h1 : g.inv *ᵥ (g.val *ᵥ v) = g.inv *ᵥ (μ • v) := congrArg (g.inv *ᵥ ·) heig
    rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (μ⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul] at h2
    exact h2.symm
  have hpow_nat : ∀ m : ℕ, (g ^ m).val *ᵥ v = (μ ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig,
        smul_smul, ← pow_succ]
  have hinv_pow_nat : ∀ m : ℕ, (g⁻¹ ^ m).val *ᵥ v = (μ⁻¹ ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
      change (μ⁻¹ ^ m) • (g.inv *ᵥ v) = _
      rw [hinv_eig, smul_smul, ← pow_succ]
  have hzpow : ∀ k : ℤ, (g ^ k).val *ᵥ v = (μ ^ k) • v := by
    intro k
    cases k with
    | ofNat m =>
      change (g ^ (m : ℤ)).val *ᵥ v = (μ ^ (m : ℤ)) • v
      rw [zpow_natCast, zpow_natCast]
      exact hpow_nat m
    | negSucc m =>
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      exact hinv_pow_nat (m + 1)
  obtain ⟨i₁, hi₁⟩ : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin n => ‖v i‖) ⟨i₁, Finset.mem_univ i₁⟩
  have hvi₀ : 0 < ‖v i₀‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hi₀ i₁ (Finset.mem_univ i₁))
  apply eq_one_of_forall_zpow_sub_one_lt_half
  intro k
  have hsub : ((g ^ k).val - 1) *ᵥ v = (μ ^ k - 1) • v := by
    rw [Matrix.sub_mulVec, hzpow k, Matrix.one_mulVec, sub_smul, one_smul]
  have hcoord : ‖(μ ^ k - 1) * v i₀‖ = ‖∑ j : Fin n, ((g ^ k).val - 1) i₀ j * v j‖ := by
    have h := congrFun hsub i₀
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrArg norm h.symm
  have hle1 : ‖∑ j : Fin n, ((g ^ k).val - 1) i₀ j * v j‖ ≤
      ∑ j : Fin n, ‖((g ^ k).val - 1) i₀ j‖ * ‖v j‖ := by
    calc ‖∑ j : Fin n, ((g ^ k).val - 1) i₀ j * v j‖
        ≤ ∑ j : Fin n, ‖((g ^ k).val - 1) i₀ j * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖((g ^ k).val - 1) i₀ j‖ * ‖v j‖ := by
          simp_rw [norm_mul]
  have hle2 : ∑ j : Fin n, ‖((g ^ k).val - 1) i₀ j‖ * ‖v j‖ ≤
      (∑ j : Fin n, ‖((g ^ k).val - 1) i₀ j‖) * ‖v i₀‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (norm_nonneg _)
  have hlt : (∑ j : Fin n, ‖((g ^ k).val - 1) i₀ j‖) * ‖v i₀‖ < (1 / 2 : ℝ) * ‖v i₀‖ :=
    mul_lt_mul_of_pos_right (hg k i₀) hvi₀
  have hmul_lt : ‖μ ^ k - 1‖ * ‖v i₀‖ < (1 / 2 : ℝ) * ‖v i₀‖ := by
    rw [← norm_mul, hcoord]
    exact lt_of_le_of_lt (le_trans hle1 hle2) hlt
  exact lt_of_mul_lt_mul_right hmul_lt hvi₀.le

private lemma exists_sub_one_pow_eq_zero {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hg : ∀ k : ℤ, ∀ i : Fin n, ∑ j : Fin n, ‖((g ^ k).val - 1) i j‖ < (1 / 2 : ℝ)) :
    ∃ m : ℕ, (g.val - 1) ^ m = 0 := by
  set N : Matrix (Fin n) (Fin n) ℂ := g.val - 1
  have hroot : ∀ r ∈ N.charpoly.roots, r = 0 := by
    intro r hr
    have hne : N.charpoly ≠ 0 := (Matrix.charpoly_monic N).ne_zero
    have heval : N.charpoly.eval r = 0 := (Polynomial.mem_roots hne).mp hr
    rw [Matrix.eval_charpoly] at heval
    have hnotunit : ¬ IsUnit (Matrix.scalar (Fin n) r - N) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact not_not.mpr heval
    have hnotinj : ¬ Function.Injective (Matrix.scalar (Fin n) r - N).mulVec := by
      rwa [Matrix.mulVec_injective_iff_isUnit]
    unfold Function.Injective at hnotinj
    push_neg at hnotinj
    obtain ⟨v₁, v₂, hmv, hvne⟩ := hnotinj
    set v : Fin n → ℂ := v₁ - v₂
    have hv0 : v ≠ 0 := sub_ne_zero.mpr hvne
    have hAv : (Matrix.scalar (Fin n) r - N) *ᵥ v = 0 := by
      rw [Matrix.mulVec_sub, hmv, sub_self]
    have hNv : N *ᵥ v = r • v := by
      rw [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.diagonal_const_mulVec, sub_eq_zero] at hAv
      exact hAv.symm
    have hgv : g.val *ᵥ v = (r + 1) • v := by
      have h1 : g.val = N + 1 := by simp [N]
      rw [h1, Matrix.add_mulVec, hNv, Matrix.one_mulVec, add_smul, one_smul]
    have hr1 : r + 1 = 1 := eigenvalue_eq_one_of_small_powers g hg hv0 hgv
    exact add_right_cancel (hr1.trans (zero_add 1).symm)
  have hchar : N.charpoly = Polynomial.X ^ N.charpoly.roots.card := by
    have hsplit :
        N.charpoly = (N.charpoly.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
      (IsAlgClosed.splits N.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic N)
    conv_lhs => rw [hsplit]
    have hmap : N.charpoly.roots.map (fun r => Polynomial.X - Polynomial.C r) =
        Multiset.replicate N.charpoly.roots.card (Polynomial.X : Polynomial ℂ) := by
      rw [← Multiset.map_const' N.charpoly.roots (Polynomial.X : Polynomial ℂ)]
      exact Multiset.map_congr rfl fun r hr => by rw [hroot r hr, map_zero, sub_zero]
    rw [hmap, Multiset.prod_replicate]
  refine ⟨N.charpoly.roots.card, ?_⟩
  have hch := Matrix.aeval_self_charpoly N
  rw [hchar, map_pow, Polynomial.aeval_X] at hch
  exact hch

private lemma eq_one_of_small_powers {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hg : ∀ k : ℤ, ∀ i : Fin n, ∑ j : Fin n, ‖((g ^ k).val - 1) i j‖ < (1 / 2 : ℝ)) :
    g = 1 := by
  set N : Matrix (Fin n) (Fin n) ℂ := g.val - 1
  suffices hN : N = 0 by
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.mp hN
  by_contra hN0
  obtain ⟨m₀, hm₀⟩ := exists_sub_one_pow_eq_zero g hg
  have hex : ∃ m : ℕ, N ^ (m + 1) = 0 := ⟨m₀, by rw [pow_succ, hm₀, zero_mul]⟩
  classical
  set d : ℕ := Nat.find hex
  have hd_zero : N ^ (d + 1) = 0 := Nat.find_spec hex
  have hd_pos : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    rw [hd0, zero_add, pow_one] at hd_zero
    exact hN0 hd_zero
  have hd_ne : N ^ d ≠ 0 := by
    have hlt : d - 1 < d := by omega
    have hspec := Nat.find_min hex hlt
    rwa [Nat.sub_add_cancel hd_pos] at hspec
  have hpow_gt : ∀ j : ℕ, d < j → N ^ j = 0 := by
    intro j hj
    have hj_eq : j = (d + 1) + (j - (d + 1)) := by omega
    rw [hj_eq, pow_add, hd_zero, zero_mul]
  have hex_entry : ∃ i₀ j₀ : Fin n, (N ^ d) i₀ j₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hd_ne (Matrix.ext fun i j => h i j)
  obtain ⟨i₀, j₀, hNd_ne⟩ := hex_entry
  have hbinom : ∀ k : ℕ, d ≤ k →
      (g ^ k).val = ∑ j ∈ Finset.range (d + 1), Nat.choose k j • N ^ j := by
    intro k hk
    have hgk : (g ^ k).val = (N + 1) ^ k := by
      have hg1 : g.val = N + 1 := by simp [N]
      rw [Units.val_pow_eq_pow_val, hg1]
    rw [hgk, (Commute.one_right N).add_pow k]
    have hsub : Finset.range (d + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (Nat.succ_le_succ hk)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, ← nsmul_eq_mul']
    · intro j hj1 hj2
      rw [Finset.mem_range] at hj1 hj2
      rw [hpow_gt j (by omega), zero_mul, zero_mul]
  set c : ℝ := ‖(N ^ d) i₀ j₀‖
  have hc : 0 < c := norm_pos_iff.mpr hNd_ne
  set C : ℝ := ∑ j ∈ Finset.range d, ‖(N ^ j) i₀ j₀‖
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((2 ^ (d - 1) * C + 2) * (d.factorial : ℝ) / c)
  set m : ℕ := max d m₁
  have hmd : d ≤ m := le_max_left d m₁
  have hm_pos : 1 ≤ m := le_trans hd_pos hmd
  have hm_big : (2 ^ (d - 1) * C + 2) * (d.factorial : ℝ) / c < (m : ℝ) :=
    lt_of_lt_of_le hm₁ (Nat.cast_le.mpr (le_max_right d m₁))
  set k : ℕ := m + d
  have hdk : d ≤ k := Nat.le_add_left d m
  have hupper : ‖(g ^ k).val i₀ j₀‖ < (3 / 2 : ℝ) := by
    have hgk_small := hg (k : ℤ) i₀
    rw [zpow_natCast] at hgk_small
    have hentry : ‖((g ^ k).val - 1) i₀ j₀‖ ≤ ∑ j : Fin n, ‖((g ^ k).val - 1) i₀ j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ j₀)
    have h1_le : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i₀ j₀‖ ≤ 1 := by
      by_cases hij : i₀ = j₀
      · subst hij
        simp
      · simp [Matrix.one_apply_ne hij]
    have htri : ‖(g ^ k).val i₀ j₀‖ ≤
        ‖((g ^ k).val - 1) i₀ j₀‖ + ‖(1 : Matrix (Fin n) (Fin n) ℂ) i₀ j₀‖ := by
      simpa [Matrix.sub_apply, sub_add_cancel] using
        norm_add_le (((g ^ k).val - 1) i₀ j₀) ((1 : Matrix (Fin n) (Fin n) ℂ) i₀ j₀)
    linarith
  have hdecomp : (g ^ k).val i₀ j₀ =
      (Nat.choose k d : ℂ) * (N ^ d) i₀ j₀ +
      ∑ j ∈ Finset.range d, (Nat.choose k j : ℂ) * (N ^ j) i₀ j₀ := by
    rw [hbinom k hdk, Matrix.sum_apply]
    simp only [Matrix.smul_apply]
    simp only [nsmul_eq_mul]
    rw [Finset.sum_range_succ, add_comm]
  have hlead_le : (Nat.choose k d : ℝ) * c ≤
      ‖(g ^ k).val i₀ j₀‖ + ∑ j ∈ Finset.range d, (Nat.choose k j : ℝ) * ‖(N ^ j) i₀ j₀‖ := by
    have h1 : (Nat.choose k d : ℂ) * (N ^ d) i₀ j₀ =
        (g ^ k).val i₀ j₀ - ∑ j ∈ Finset.range d, (Nat.choose k j : ℂ) * (N ^ j) i₀ j₀ := by
      rw [hdecomp, add_sub_cancel_right]
    have h2 : ‖(Nat.choose k d : ℂ) * (N ^ d) i₀ j₀‖ ≤
        ‖(g ^ k).val i₀ j₀‖ + ‖∑ j ∈ Finset.range d, (Nat.choose k j : ℂ) * (N ^ j) i₀ j₀‖ := by
      rw [h1]
      exact norm_sub_le _ _
    have h3 : ‖(Nat.choose k d : ℂ) * (N ^ d) i₀ j₀‖ = (Nat.choose k d : ℝ) * c := by
      rw [norm_mul, Complex.norm_natCast]
    have h4 : ‖∑ j ∈ Finset.range d, (Nat.choose k j : ℂ) * (N ^ j) i₀ j₀‖ ≤
        ∑ j ∈ Finset.range d, (Nat.choose k j : ℝ) * ‖(N ^ j) i₀ j₀‖ := by
      calc ‖∑ j ∈ Finset.range d, (Nat.choose k j : ℂ) * (N ^ j) i₀ j₀‖
          ≤ ∑ j ∈ Finset.range d, ‖(Nat.choose k j : ℂ) * (N ^ j) i₀ j₀‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range d, (Nat.choose k j : ℝ) * ‖(N ^ j) i₀ j₀‖ := by
            simp_rw [norm_mul, Complex.norm_natCast]
    linarith
  have hchoose_d : (m : ℝ) ^ d / (d.factorial : ℝ) ≤ (Nat.choose k d : ℝ) := by
    rw [div_le_iff₀ hfac]
    have hnat : m ^ d ≤ Nat.choose k d * d.factorial := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      calc m ^ d ≤ (k + 1 - d) ^ d := Nat.pow_le_pow_left (by omega) d
        _ ≤ k.descFactorial d := Nat.pow_sub_le_descFactorial k d
    exact_mod_cast hnat
  have htail : ∑ j ∈ Finset.range d, (Nat.choose k j : ℝ) * ‖(N ^ j) i₀ j₀‖ ≤
      (2 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1) * C := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hkj_nat : Nat.choose k j ≤ (2 * m) ^ (d - 1) := by
      calc Nat.choose k j ≤ k ^ j := Nat.choose_le_pow k j
        _ ≤ (2 * m) ^ j := Nat.pow_le_pow_left (by omega) j
        _ ≤ (2 * m) ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hkj : (Nat.choose k j : ℝ) ≤ (2 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1) := by
      have hcast : (Nat.choose k j : ℝ) ≤ ((2 * m) ^ (d - 1) : ℕ) := by
        exact_mod_cast hkj_nat
      simpa [Nat.cast_pow, Nat.cast_mul, mul_pow] using hcast
    exact mul_le_mul_of_nonneg_right hkj (norm_nonneg _)
  have hm_pow : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ]
  have hm_pow_ge_one : (1 : ℝ) ≤ (m : ℝ) ^ (d - 1) :=
    one_le_pow₀ (by exact_mod_cast hm_pos)
  have hbig : (2 : ℝ) ^ (d - 1) * C + 2 < (m : ℝ) * (c / (d.factorial : ℝ)) := by
    have h1 : (2 ^ (d - 1) * C + 2) * (d.factorial : ℝ) < (m : ℝ) * c :=
      (div_lt_iff₀ hc).mp hm_big
    rw [← mul_div_assoc]
    exact (lt_div_iff₀ hfac).mpr h1
  have hlower : (2 : ℝ) ≤ (Nat.choose k d : ℝ) * c -
      ∑ j ∈ Finset.range d, (Nat.choose k j : ℝ) * ‖(N ^ j) i₀ j₀‖ := by
    have h1 : (m : ℝ) ^ d / (d.factorial : ℝ) * c ≤ (Nat.choose k d : ℝ) * c :=
      mul_le_mul_of_nonneg_right hchoose_d hc.le
    have h2 : (m : ℝ) ^ d / (d.factorial : ℝ) * c =
        (m : ℝ) ^ (d - 1) * ((m : ℝ) * (c / (d.factorial : ℝ))) := by
      rw [hm_pow]
      ring
    have h3 : (2 : ℝ) ≤ (m : ℝ) ^ (d - 1) *
        ((m : ℝ) * (c / (d.factorial : ℝ)) - (2 : ℝ) ^ (d - 1) * C) := by
      nlinarith
    nlinarith
  linarith

theorem part1 :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ),
      Continuous ρ → @Continuous G (Matrix.GeneralLinearGroup (Fin n) ℂ) _ ⊥ ρ := by
  intro G _ _ _ _ _ _ n ρ hρ
  let U : Set (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
    {g | ∀ i : Fin n, ∑ j : Fin n, ‖(g.val - 1) i j‖ < (1 / 2 : ℝ)}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : Fin n,
        (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
          ∑ j : Fin n, ‖(g.val - 1) i j‖) ⁻¹' Set.Iio (1 / 2 : ℝ) := by
      ext g
      simp [U]
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun i => isOpen_Iio.preimage ?_
    refine continuous_finset_sum Finset.univ fun j _ => ?_
    have hcont_entry : Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ => g.val i j) := by
      have h1 : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact h1.comp Units.continuous_val
    have hcont_sub : Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ => (g.val - 1) i j) :=
      hcont_entry.sub continuous_const
    exact continuous_norm.comp hcont_sub
  have h1U : (1 : Matrix.GeneralLinearGroup (Fin n) ℂ) ∈ U := by
    intro i
    simp only [Units.val_one, sub_self, Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
    norm_num
  have hpre_open : IsOpen (ρ ⁻¹' U) := hU_open.preimage hρ
  have h1_pre : (1 : G) ∈ ρ ⁻¹' U := by
    show ρ 1 ∈ U
    rw [map_one]
    exact h1U
  obtain ⟨H, hHU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hpre_open h1_pre
  have hH_triv : ∀ h ∈ H, ρ h = 1 := by
    intro h hh
    apply eq_one_of_small_powers (ρ h)
    intro k
    have hk : h ^ k ∈ H := zpow_mem hh k
    have hmem : ρ (h ^ k) ∈ U := hHU hk
    rw [map_zpow] at hmem
    exact hmem
  rw [@continuous_def G (Matrix.GeneralLinearGroup (Fin n) ℂ) _ ⊥]
  intro s _
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hcoset_open : IsOpen ((x * ·) '' (H : Set G)) :=
    isOpenMap_mul_left x _ H.toOpenSubgroup.isOpen
  have hx_mem : x ∈ (x * ·) '' (H : Set G) :=
    ⟨1, one_mem H, mul_one x⟩
  have hcoset_sub : (x * ·) '' (H : Set G) ⊆ ρ ⁻¹' s := by
    rintro y ⟨h, hh, rfl⟩
    change ρ (x * h) ∈ s
    rw [map_mul, hH_triv h hh, mul_one]
    exact hx
  exact Filter.mem_of_superset (hcoset_open.mem_nhds hx_mem) hcoset_sub

theorem part2 :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
      ∃ (ρ : G →* Matrix.GeneralLinearGroup (Fin 1) ℂ),
        Continuous ρ ∧ ¬ @Continuous G (Matrix.GeneralLinearGroup (Fin 1) ℂ) _ ⊥ ρ := by
  refine ⟨Multiplicative ℚ, inferInstance, inferInstance,
    inferInstance, inferInstanceAs (T2Space ℚ), inferInstance, ?_⟩
  let e : ℚ → ℂ := fun q => (Real.exp (q : ℝ) : ℂ)
  let ρ : Multiplicative ℚ →* Matrix.GeneralLinearGroup (Fin 1) ℂ :=
    { toFun := fun q =>
        { val := Matrix.diagonal (fun _ => e (Multiplicative.toAdd q))
          inv := Matrix.diagonal (fun _ => e (-Multiplicative.toAdd q))
          val_inv := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            obtain rfl := Subsingleton.elim i j
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, e]
            rw [← Complex.ofReal_mul, ← Real.exp_add, Rat.cast_neg, add_neg_cancel, Real.exp_zero,
              Complex.ofReal_one]
          inv_val := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            obtain rfl := Subsingleton.elim i j
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, e]
            rw [← Complex.ofReal_mul, ← Real.exp_add, Rat.cast_neg, neg_add_cancel, Real.exp_zero,
              Complex.ofReal_one] }
      map_one' := by
        apply Units.ext
        ext i j
        obtain rfl := Subsingleton.elim i j
        simp only [Units.val_one, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, e,
          toAdd_one, Rat.cast_zero, Real.exp_zero, Complex.ofReal_one]
      map_mul' := fun x y => by
        apply Units.ext
        change Matrix.diagonal (fun _ : Fin 1 => e (Multiplicative.toAdd (x * y))) =
          Matrix.diagonal (fun _ : Fin 1 => e (Multiplicative.toAdd x)) *
          Matrix.diagonal (fun _ : Fin 1 => e (Multiplicative.toAdd y))
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        obtain rfl := Subsingleton.elim i j
        simp only [Matrix.diagonal_apply_eq, e, toAdd_mul, Rat.cast_add, Real.exp_add,
          Complex.ofReal_mul] }
  refine ⟨ρ, ?_, ?_⟩
  · refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain rfl := Subsingleton.elim i j
      have hfun : (fun q : Multiplicative ℚ => (ρ q).val i i) =
          fun q => (Real.exp ((Multiplicative.toAdd q : ℚ) : ℝ) : ℂ) := by
        ext q
        simp only [ρ, e, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_apply_eq]
      change Continuous (fun q : Multiplicative ℚ => (ρ q).val i i)
      rw [hfun]
      exact Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (Rat.continuous_coe_real.comp continuous_toAdd))
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain rfl := Subsingleton.elim i j
      have hfun : (fun q : Multiplicative ℚ =>
          ((ρ q)⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℂ).val i i) =
          fun q => (Real.exp ((-Multiplicative.toAdd q : ℚ) : ℝ) : ℂ) := by
        ext q
        change (ρ q).inv i i = _
        simp only [ρ, e, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_apply_eq]
      change Continuous
        (fun q : Multiplicative ℚ => ((ρ q)⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℂ).val i i)
      rw [hfun]
      exact Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (Rat.continuous_coe_real.comp (continuous_neg.comp continuous_toAdd)))
  · intro hdisc
    have h1_open : IsOpen (ρ ⁻¹' {(1 : Matrix.GeneralLinearGroup (Fin 1) ℂ)}) :=
      @Continuous.isOpen_preimage _ _ _ ⊥ ρ hdisc {1} (@isOpen_discrete _ ⊥ (discreteTopology_bot _) {1})
    have hpre_eq :
        ρ ⁻¹' {(1 : Matrix.GeneralLinearGroup (Fin 1) ℂ)} = {(1 : Multiplicative ℚ)} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hq
        have h00 : (ρ q).val 0 0 = (1 : Matrix.GeneralLinearGroup (Fin 1) ℂ).val 0 0 := by
          rw [hq]
        have hval : (ρ q).val 0 0 = (Real.exp ((Multiplicative.toAdd q : ℚ) : ℝ) : ℂ) := by
          simp only [ρ, e, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_apply_eq]
        have h1val : (1 : Matrix.GeneralLinearGroup (Fin 1) ℂ).val 0 0 = 1 := by
          simp
        rw [hval, h1val] at h00
        have hexp : Real.exp ((Multiplicative.toAdd q : ℚ) : ℝ) = Real.exp 0 := by
          rw [Real.exp_zero]
          exact Complex.ofReal_injective (by simpa using h00)
        have hrat : ((Multiplicative.toAdd q : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by
          rw [Rat.cast_zero]
          exact Real.exp_injective hexp
        have hq0 : Multiplicative.toAdd q = 0 := Rat.cast_injective hrat
        exact toAdd_eq_zero.mp hq0
      · intro hq
        rw [hq, map_one]
    rw [hpre_eq] at h1_open
    have h0_open : IsOpen ({(0 : ℚ)} : Set ℚ) := by
      have h : Multiplicative.toAdd '' ({(1 : Multiplicative ℚ)} : Set (Multiplicative ℚ)) =
          {(0 : ℚ)} := by
        simp
      rw [← h]
      exact isOpenMap_toAdd _ h1_open
    rw [Metric.isOpen_iff] at h0_open
    obtain ⟨ε, hε, hball⟩ := h0_open 0 (Set.mem_singleton 0)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    let q : ℚ := 1 / ((n : ℚ) + 1)
    have hq_mem : q ∈ Metric.ball (0 : ℚ) ε := by
      rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        simp only [q, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
        positivity
      rw [abs_of_pos hq_pos]
      have h1 : 1 / ε < (n : ℝ) + 1 := lt_trans hn (by linarith)
      have h2 : (1 : ℝ) < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
      have h3 : (1 : ℝ) / ((n : ℝ) + 1) < ε :=
        (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h2)
      simpa only [q, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using h3
    have hq0 : q = 0 := Set.mem_singleton_iff.mp (hball hq_mem)
    have hq_ne : q ≠ 0 := by
      simp only [q]
      exact div_ne_zero one_ne_zero (by positivity)
    exact hq_ne hq0

end OMA.S_mo_5077_proof

theorem OMA.solution : type_of% @OMA.S_mo_5077.main :=
  ⟨OMA.S_mo_5077_proof.part1, OMA.S_mo_5077_proof.part2⟩
