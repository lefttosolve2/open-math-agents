import OMAStatements.S_mo_354803

namespace MO354803Proof

open MeasureTheory FourierTransform SchwartzMap Complex Polynomial

open OMA.S_mo_354803

private lemma F_pow_four : F ^ 4 = 1 := by
  have hsch2 : ∀ (g : 𝓢(ℝ, ℂ)) (x : ℝ), (𝓕 (𝓕 g)) x = g (-x) := by
    intro g x
    have h1 : (𝓕 (𝓕 g)) x = (𝓕⁻ (𝓕 g)) (-x) := by
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
        Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [h1, fourierInv_fourier_eq]
  have hsch4 : ∀ g : 𝓢(ℝ, ℂ), 𝓕 (𝓕 (𝓕 (𝓕 g))) = g := by
    intro g
    ext x
    rw [hsch2, hsch2, neg_neg]
  apply ContinuousLinearMap.ext
  intro f
  change (F ^ 4) f = f
  have hpow : ∀ h : L2, (F ^ 4) h = 𝓕 (𝓕 (𝓕 (𝓕 h))) := fun _ => rfl
  refine DenseRange.induction_on (p := fun h : L2 => (F ^ 4) h = h)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ ?_
  · exact isClosed_eq (F ^ 4).continuous continuous_id
  · intro g
    rw [hpow]
    simp only [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourier_eq, hsch4]

private lemma F_isStarNormal : IsStarNormal F := by
  have hstar_mul : star F * F = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_right ℂ
    intro g
    change inner ℂ ((ContinuousLinearMap.adjoint F) (F f)) g = inner ℂ f g
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact Lp.inner_fourier_eq f g
  have hmul_star : F * star F = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    have hinv : F (𝓕⁻ f) = f := by
      change 𝓕 (𝓕⁻ f) = f
      exact fourier_fourierInv_eq f
    have hsf : (star F) f = 𝓕⁻ f := by
      calc (star F) f = (star F) (F (𝓕⁻ f)) := by rw [hinv]
        _ = (star F * F) (𝓕⁻ f) := rfl
        _ = 𝓕⁻ f := by rw [hstar_mul]; rfl
    change F ((star F) f) = f
    rw [hsf, hinv]
  exact ⟨by change star F * F = F * star F; rw [hstar_mul, hmul_star]⟩

private lemma spectrum_F_subset :
    spectrum ℂ F ⊆ ({1, -1, I, -I} : Set ℂ) := by
  intro z hz
  have hz4 : z ^ 4 = 1 := by
    by_contra hne
    have hsub : z ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr hne
    let qP : Polynomial ℂ :=
      C (z ^ 4 - 1)⁻¹ * (C (z ^ 3) + C (z ^ 2) * X + C z * X ^ 2 + X ^ 3)
    let pP : Polynomial ℂ := C z - X
    have hpoly : pP * qP = 1 - C (z ^ 4 - 1)⁻¹ * (X ^ 4 - 1) := by
      simp only [pP, qP]
      have h1 : (C z - X) * (C (z ^ 3) + C (z ^ 2) * X + C z * X ^ 2 + X ^ 3) =
          C (z ^ 4) - X ^ 4 := by
        simp only [map_pow]
        ring
      have h2 : C (z ^ 4 - 1)⁻¹ * C (z ^ 4 - 1) = (1 : Polynomial ℂ) := by
        rw [← map_mul, inv_mul_cancel₀ hsub, map_one]
      calc (C z - X) * (C (z ^ 4 - 1)⁻¹ * (C (z ^ 3) + C (z ^ 2) * X + C z * X ^ 2 + X ^ 3))
          = C (z ^ 4 - 1)⁻¹ * ((C z - X) * (C (z ^ 3) + C (z ^ 2) * X + C z * X ^ 2 + X ^ 3)) := by ring
        _ = C (z ^ 4 - 1)⁻¹ * (C (z ^ 4) - X ^ 4) := by rw [h1]
        _ = C (z ^ 4 - 1)⁻¹ * (C (z ^ 4 - 1) - (X ^ 4 - 1)) := by simp [map_sub, map_one]
        _ = C (z ^ 4 - 1)⁻¹ * C (z ^ 4 - 1) - C (z ^ 4 - 1)⁻¹ * (X ^ 4 - 1) := by ring
        _ = 1 - C (z ^ 4 - 1)⁻¹ * (X ^ 4 - 1) := by rw [h2]
    have hp_eval : Polynomial.aeval F pP = algebraMap ℂ (L2 →L[ℂ] L2) z - F := by
      simp [pP]
    have hmul : (algebraMap ℂ (L2 →L[ℂ] L2) z - F) * Polynomial.aeval F qP = 1 := by
      rw [← hp_eval, ← map_mul, hpoly, map_sub, map_one, map_mul, map_sub, map_pow,
        map_one, aeval_X, F_pow_four, sub_self, mul_zero, sub_zero]
    have hmul' : Polynomial.aeval F qP * (algebraMap ℂ (L2 →L[ℂ] L2) z - F) = 1 := by
      rw [← hp_eval, ← map_mul, mul_comm qP pP, hpoly, map_sub, map_one, map_mul, map_sub,
        map_pow, map_one, aeval_X, F_pow_four, sub_self, mul_zero, sub_zero]
    exact hz (isUnit_iff_exists.mpr ⟨Polynomial.aeval F qP, hmul, hmul'⟩)
  have hfac : (z - 1) * (z + 1) * (z - I) * (z + I) = 0 := by
    have : (z - 1) * (z + 1) * (z - I) * (z + I) = z ^ 4 - 1 := by
      ring_nf; simp [I_sq]; ring
    rw [this, hz4, sub_self]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hfac
  rcases hfac with (((h | h) | h) | h) <;> simp [h]

private lemma aeval_eq_of_eval_roots {p r : Polynomial ℂ}
    (h1 : p.eval 1 = r.eval 1) (hm1 : p.eval (-1) = r.eval (-1))
    (hI : p.eval I = r.eval I) (hmI : p.eval (-I) = r.eval (-I)) :
    Polynomial.aeval F p = Polynomial.aeval F r := by
  let d := p - r
  have hd1 : d.eval 1 = 0 := by simp [d, h1]
  obtain ⟨d1, hd1_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hd1
  have hdm1 : d1.eval (-1) = 0 := by
    have : d.eval (-1) = 0 := by simp [d, hm1]
    rw [hd1_eq, eval_mul, eval_sub, eval_X, eval_C] at this
    have hne : (-1 : ℂ) - 1 ≠ 0 := by norm_num
    exact (mul_eq_zero.mp this).resolve_left hne
  obtain ⟨d2, hd2_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hdm1
  have hdI : d2.eval I = 0 := by
    have : d.eval I = 0 := by simp [d, hI]
    rw [hd1_eq, hd2_eq, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C] at this
    have hne1 : (I : ℂ) - 1 ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have hne2 : (I : ℂ) - (-1) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne1)).resolve_left hne2
  obtain ⟨d3, hd3_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hdI
  have hdmI : d3.eval (-I) = 0 := by
    have : d.eval (-I) = 0 := by simp [d, hmI]
    rw [hd1_eq, hd2_eq, hd3_eq] at this
    simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    have hne1 : (-I : ℂ) - 1 ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have hne2 : (-I : ℂ) - (-1) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have hne3 : (-I : ℂ) - I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; norm_num at this
    have := (mul_eq_zero.mp this).resolve_left hne1
    have := (mul_eq_zero.mp this).resolve_left hne2
    exact (mul_eq_zero.mp this).resolve_left hne3
  obtain ⟨d4, hd4_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hdmI
  have hpoly : p - r = (X ^ 4 - 1) * d4 := by
    have hprod : (X - C (1 : ℂ)) * (X - C (-1)) * (X - C I) * (X - C (-I)) = X ^ 4 - 1 := by
      have hCI : C (I : ℂ) * C I = C (-1) := by rw [← map_mul, I_mul_I]
      simp only [map_neg, map_one, sub_neg_eq_add]
      ring_nf
      rw [show C I ^ 2 = C (-1) by rw [sq]; exact hCI]
      simp only [map_neg, map_one]
      ring
    calc p - r = d := rfl
      _ = (X - C 1) * ((X - C (-1)) * ((X - C I) * ((X - C (-I)) * d4))) := by
        rw [hd1_eq, hd2_eq, hd3_eq, hd4_eq]
      _ = ((X - C 1) * (X - C (-1)) * (X - C I) * (X - C (-I))) * d4 := by ring
      _ = (X ^ 4 - 1) * d4 := by rw [hprod]
  have h0 : Polynomial.aeval F (p - r) = 0 := by
    rw [hpoly, map_mul, map_sub, map_pow, map_one, aeval_X, F_pow_four, sub_self, zero_mul]
  rw [map_sub, sub_eq_zero] at h0
  exact h0

private noncomputable def qPoly : Fin 4 → Polynomial ℂ
  | 0 => C (1 / 4 : ℂ) * (1 + X + X ^ 2 + X ^ 3)
  | 1 => C (1 / 4 : ℂ) * (1 - C I * X - X ^ 2 + C I * X ^ 3)
  | 2 => C (1 / 4 : ℂ) * (1 - X + X ^ 2 - X ^ 3)
  | 3 => C (1 / 4 : ℂ) * (1 + C I * X - X ^ 2 - C I * X ^ 3)

private noncomputable def Pproj (k : Fin 4) : L2 →L[ℂ] L2 :=
  Polynomial.aeval F (qPoly k)

private lemma Pproj_sum : Pproj 0 + Pproj 1 + Pproj 2 + Pproj 3 = 1 := by
  simp only [Pproj, ← map_add]
  rw [← map_one (Polynomial.aeval (R := ℂ) F)]
  apply aeval_eq_of_eval_roots <;>
    simp [qPoly] <;> ring

private lemma Pproj_mul (j k : Fin 4) :
    Pproj j * Pproj k = if j = k then Pproj j else 0 := by
  split_ifs with h
  · subst h
    simp only [Pproj, ← map_mul]
    fin_cases j <;> apply aeval_eq_of_eval_roots <;>
      simp [qPoly] <;> ring_nf <;> simp [I_sq] <;> norm_num
  · simp only [Pproj, ← map_mul]
    rw [← map_zero (Polynomial.aeval (R := ℂ) F)]
    fin_cases j <;> fin_cases k <;> try exact absurd rfl h
    all_goals
      apply aeval_eq_of_eval_roots <;>
        simp [qPoly] <;> ring_nf <;> simp

end MO354803Proof

theorem OMA.solution : type_of% @OMA.S_mo_354803.main := by
  open MO354803Proof OMA.S_mo_354803 Complex in
  have : IsStarNormal F := F_isStarNormal
  constructor
  · let p : ℂ → ℂ := fun z =>
      ((1 / 4 : ℂ) * I * Real.pi) * (1 - (1 + I) * z + z ^ 2 - (1 - I) * z ^ 3)
    have hcongr : (spectrum ℂ F).EqOn Complex.log p := by
      intro z hz
      have hmem := spectrum_F_subset hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · simp [p]; ring
      · rw [Complex.log_neg_one]; simp only [p]; ring
      · rw [Complex.log_I]; simp only [p]; ring_nf; simp [I_sq]; ring
      · rw [Complex.log_neg_I]; simp only [p]; ring_nf; simp [I_sq]; ring
    rw [cfc_congr hcongr]
    have hcfc_p : cfc p F = L := by
      simp only [p, L]
      rw [cfc_const_mul ((1 / 4 : ℂ) * I * Real.pi)
        (fun z : ℂ => 1 - (1 + I) * z + z ^ 2 - (1 - I) * z ^ 3) F (by fun_prop)]
      congr 1
      rw [cfc_sub (R := ℂ) (a := F)
          (fun z : ℂ => 1 - (1 + I) * z + z ^ 2) (fun z : ℂ => (1 - I) * z ^ 3)
          (by fun_prop) (by fun_prop),
        cfc_add (R := ℂ) (a := F)
          (fun z : ℂ => 1 - (1 + I) * z) (fun z : ℂ => z ^ 2)
          (by fun_prop) (by fun_prop),
        cfc_sub (R := ℂ) (a := F)
          (fun _ : ℂ => (1 : ℂ)) (fun z : ℂ => (1 + I) * z)
          (by fun_prop) (by fun_prop),
        cfc_const_mul (1 + I) (fun z : ℂ => z) F (by fun_prop),
        cfc_const_mul (1 - I) (fun z : ℂ => z ^ 3) F (by fun_prop),
        cfc_const_one ℂ F, cfc_id' ℂ F, cfc_pow_id (R := ℂ) F 2, cfc_pow_id (R := ℂ) F 3]
    exact hcfc_p
  · let Φ : (Fin 4 → ℂ) →+* (L2 →L[ℂ] L2) :=
      { toFun := fun v => v 0 • Pproj 0 + v 1 • Pproj 1 + v 2 • Pproj 2 + v 3 • Pproj 3
        map_one' := by simp [Pproj_sum]
        map_mul' := fun v w => by
          simp only [Pi.mul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            Pproj_mul, ↓reduceIte, Fin.reduceEq, smul_zero, add_zero, zero_add, smul_smul]
          congr 1 <;> [congr 1 <;> [congr 1; skip]; skip] <;> rw [mul_comm]
        map_zero' := by simp
        map_add' := fun v w => by
          simp only [Pi.add_apply, add_smul]
          abel }
    have hΦ_cont : Continuous Φ := by
      change Continuous fun v : Fin 4 → ℂ =>
        v 0 • Pproj 0 + v 1 • Pproj 1 + v 2 • Pproj 2 + v 3 • Pproj 3
      fun_prop
    let v : Fin 4 → ℂ := ![0, (Real.pi / 2 : ℂ) * I, (Real.pi : ℂ) * I, -(Real.pi / 2 : ℂ) * I]
    have hΦv : Φ v = L := by
      change (0 : ℂ) • Pproj 0 + ((Real.pi / 2 : ℂ) * I) • Pproj 1 +
        ((Real.pi : ℂ) * I) • Pproj 2 + (-(Real.pi / 2 : ℂ) * I) • Pproj 3 = L
      simp only [zero_smul, zero_add, Pproj, L]
      have hL_aeval :
          ((1 / 4 : ℂ) * I * Real.pi) • (1 - (1 + I) • F + F ^ 2 - (1 - I) • F ^ 3) =
          Polynomial.aeval F
            (Polynomial.C ((1 / 4 : ℂ) * I * Real.pi) *
              (1 - Polynomial.C (1 + I) * Polynomial.X + Polynomial.X ^ 2 -
                Polynomial.C (1 - I) * Polynomial.X ^ 3)) := by
        simp [Algebra.smul_def]
      rw [hL_aeval]
      have hlhs :
          ((Real.pi / 2 : ℂ) * I) • Polynomial.aeval F (qPoly 1) +
          ((Real.pi : ℂ) * I) • Polynomial.aeval F (qPoly 2) +
          (-(Real.pi / 2 : ℂ) * I) • Polynomial.aeval F (qPoly 3) =
          Polynomial.aeval F
            (Polynomial.C ((Real.pi / 2 : ℂ) * I) * qPoly 1 +
              Polynomial.C ((Real.pi : ℂ) * I) * qPoly 2 +
              Polynomial.C (-(Real.pi / 2 : ℂ) * I) * qPoly 3) := by
        simp [Algebra.smul_def]
      rw [hlhs]
      apply aeval_eq_of_eval_roots <;>
        simp [qPoly] <;> ring_nf <;> simp [I_sq] <;> ring
    have hΦexp : Φ (NormedSpace.exp v) = F := by
      have hexp_v : NormedSpace.exp v = ![1, I, -1, -I] := by
        ext k
        rw [Pi.exp_def]
        dsimp only
        have hce : ∀ z : ℂ, NormedSpace.exp z = Complex.exp z := fun z =>
          congrFun Complex.exp_eq_exp_ℂ.symm z
        rw [hce]
        fin_cases k
        · simp [v]
        · simp [v, Complex.exp_pi_div_two_mul_I]
        · simp [v, Complex.exp_pi_mul_I]
        · change Complex.exp (-(Real.pi / 2 : ℂ) * I) = -I
          rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      rw [hexp_v]
      change (1 : ℂ) • Pproj 0 + I • Pproj 1 + (-1 : ℂ) • Pproj 2 + (-I) • Pproj 3 = F
      simp only [Pproj]
      have hlhs :
          (1 : ℂ) • Polynomial.aeval F (qPoly 0) + I • Polynomial.aeval F (qPoly 1) +
          (-1 : ℂ) • Polynomial.aeval F (qPoly 2) + (-I) • Polynomial.aeval F (qPoly 3) =
          Polynomial.aeval F
            (qPoly 0 + Polynomial.C I * qPoly 1 - qPoly 2 - Polynomial.C I * qPoly 3) := by
        simp [Algebra.smul_def, sub_eq_add_neg]
      rw [hlhs]
      conv_rhs => rw [← Polynomial.aeval_X (R := ℂ) F]
      apply aeval_eq_of_eval_roots <;> simp [qPoly, pow_succ] <;> ring
    rw [← hΦv, ← NormedSpace.map_exp Φ hΦ_cont v, hΦexp]
