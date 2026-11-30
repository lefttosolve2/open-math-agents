import OMAStatements.S_mo_83168

namespace OMA.P_mo_83168

open OMA.S_mo_83168 MeasureTheory Set Real Polynomial

private noncomputable def chebPoly : ℕ → Polynomial ℤ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X
  | k + 2 => Polynomial.X * chebPoly (k + 1) - chebPoly k

private lemma chebPoly_eval (α : ℝ) : ∀ k : ℕ,
    Polynomial.aeval (2 * Real.cos α) (chebPoly k) = 2 * Real.cos (k * α)
  | 0 => by simp [chebPoly, map_ofNat]
  | 1 => by simp [chebPoly]
  | k + 2 => by
    rw [chebPoly, map_sub, map_mul, Polynomial.aeval_X, chebPoly_eval α (k + 1), chebPoly_eval α k]
    have h1 : ((k + 2 : ℕ) : ℝ) * α = ((k + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
    have h2 : (k : ℝ) * α = ((k + 1 : ℕ) : ℝ) * α - α := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

private lemma chebPoly_monic_deg : ∀ k : ℕ, 1 ≤ k →
    (chebPoly k).Monic ∧ (chebPoly k).natDegree = k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [chebPoly, Polynomial.monic_X, Polynomial.natDegree_X]
  | 2, _ => by
    have heq : chebPoly 2 = Polynomial.X ^ 2 - Polynomial.C 2 := by
      simp [chebPoly, sq]
    rw [heq]
    have hdeg : (Polynomial.C (2 : ℤ)).natDegree < (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
      simp [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    exact ⟨(Polynomial.monic_X_pow 2).sub_of_left (Polynomial.degree_lt_degree hdeg), by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]⟩
  | k + 3, _ => by
    obtain ⟨hm1, hd1⟩ := chebPoly_monic_deg (k + 2) (by omega)
    obtain ⟨hm0, hd0⟩ := chebPoly_monic_deg (k + 1) (by omega)
    rw [chebPoly]
    have hxm : (Polynomial.X * chebPoly (k + 2)).Monic := Polynomial.monic_X.mul hm1
    have hxd : (Polynomial.X * chebPoly (k + 2)).natDegree = k + 3 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm1.ne_zero, Polynomial.natDegree_X, hd1]
      omega
    have hlt : (chebPoly (k + 1)).natDegree < (Polynomial.X * chebPoly (k + 2)).natDegree := by
      omega
    exact ⟨hxm.sub_of_left (Polynomial.degree_lt_degree hlt), by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hxd]⟩

private lemma arctan_sqrt3_div2_irrational_div_two_pi :
    ∀ q : ℚ, Real.arctan (Real.sqrt 3 / 2) / (2 * Real.pi) ≠ q := by
  intro q hq
  set θ := Real.arctan (Real.sqrt 3 / 2)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hθ : θ = (q : ℝ) * (2 * Real.pi) := by
    field_simp [hpi] at hq
    linarith
  have hcos_two : 2 * Real.cos (2 * θ) = ((2 / 7 : ℚ) : ℝ) := by
    rw [Real.cos_two_mul, Real.cos_arctan]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : 1 + (Real.sqrt 3 / 2) ^ 2 = 7 / 4 := by
      have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, hsq]; norm_num
      linarith
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), h1]
    push_cast
    ring
  set b : ℕ := q.den
  have hb : 1 ≤ b := q.pos
  have hbq : (b : ℝ) * (2 * θ) = (2 * q.num : ℤ) * (2 * Real.pi) := by
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (b : ℝ) := by
      simpa [b] using Rat.cast_def q
    have hbne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hθ, hq_eq]
    push_cast
    field_simp [hbne]
  have hcos_b : 2 * Real.cos ((b : ℝ) * (2 * θ)) = 2 := by
    rw [hbq, Real.cos_int_mul_two_pi]
    ring
  let P : Polynomial ℤ := chebPoly b - Polynomial.C 2
  have hP_monic : P.Monic := by
    obtain ⟨hm, hd⟩ := chebPoly_monic_deg b hb
    have hlt : (Polynomial.C (2 : ℤ)).natDegree < (chebPoly b).natDegree := by
      rw [Polynomial.natDegree_C, hd]; omega
    exact hm.sub_of_left (Polynomial.degree_lt_degree hlt)
  have hP_eval_real : Polynomial.aeval (((2 / 7 : ℚ) : ℝ)) P = 0 := by
    rw [← hcos_two]
    simp only [P, map_sub, Polynomial.aeval_C, eq_intCast, Int.cast_ofNat, map_ofNat]
    rw [chebPoly_eval (2 * θ) b, hcos_b, sub_self]
  have hP_eval_rat : Polynomial.aeval (2 / 7 : ℚ) P = 0 := by
    have hcast : ((Polynomial.aeval (2 / 7 : ℚ) P : ℚ) : ℝ) = Polynomial.aeval ((2 / 7 : ℚ) : ℝ) P := by
      have h1 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℚ ℝ) (2 / 7 : ℚ) P
      simpa using h1.symm
    have : ((Polynomial.aeval (2 / 7 : ℚ) P : ℚ) : ℝ) = 0 := hcast.trans hP_eval_real
    exact Rat.cast_eq_zero.mp this
  have hint : IsIntegral ℤ (2 / 7 : ℚ) := ⟨P, hP_monic, hP_eval_rat⟩
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [eq_intCast] at hm
  have hm' : (m : ℚ) * 7 = 2 := by rw [hm]; norm_num
  have hm_int : m * 7 = 2 := by exact_mod_cast hm'
  omega

private noncomputable def isoToH3Fun (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![z.re / Real.sqrt 2 + z.im / Real.sqrt 6,
                  -z.re / Real.sqrt 2 + z.im / Real.sqrt 6,
                  -2 * z.im / Real.sqrt 6]

private lemma isoToH3_mem (z : ℂ) : isoToH3Fun z ∈ H 3 := by
  rw [H, LinearMap.mem_ker, sumFun]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, isoToH3Fun, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma isoToH3_norm_sq (z : ℂ) : ‖isoToH3Fun z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Fin.sum_univ_three, isoToH3Fun, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h2ne, h6ne]
  ring_nf
  simp only [h2, h6]
  ring

private noncomputable def isoToH3 : ℂ ≃ₗᵢ[ℝ] H 3 where
  toFun z := ⟨isoToH3Fun z, isoToH3_mem z⟩
  invFun x := ⟨((x.1 0 - x.1 1) / Real.sqrt 2), ((x.1 0 + x.1 1 - 2 * x.1 2) / Real.sqrt 6)⟩
  map_add' z w := by
    apply Subtype.ext; ext i
    fin_cases i <;> simp [isoToH3Fun] <;> ring
  map_smul' r z := by
    apply Subtype.ext; ext i
    fin_cases i <;> simp [isoToH3Fun] <;> ring
  left_inv z := by
    apply Complex.ext
    · simp only [isoToH3Fun, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h2ne]; ring_nf; simp only [h2]
    · simp only [isoToH3Fun, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h6ne]; ring_nf; simp only [h6]; ring
  right_inv x := by
    apply Subtype.ext; ext i
    have hsum : x.1 0 + x.1 1 + x.1 2 = 0 := by
      have hx : x.1 ∈ LinearMap.ker (sumFun 3) := x.2
      rw [LinearMap.mem_ker] at hx
      simpa [sumFun, Fin.sum_univ_three] using hx
    have hx2 : x.1 2 = -(x.1 0 + x.1 1) := by linarith
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    match i with
    | 0 =>
      simp only [isoToH3Fun, WithLp.ofLp_toLp, Matrix.cons_val_zero, Fin.isValue]
      rw [hx2]; field_simp [h2ne, h6ne]; ring_nf; simp only [h2, h6]; ring
    | 1 =>
      simp only [isoToH3Fun, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      rw [hx2]; field_simp [h2ne, h6ne]; ring_nf; simp only [h2, h6]; ring
    | 2 =>
      simp only [isoToH3Fun, WithLp.ofLp_toLp, Matrix.cons_val, Fin.isValue]
      rw [hx2]; field_simp [h2ne, h6ne]; ring_nf; simp only [h6]
  norm_map' z := by
    change ‖(⟨isoToH3Fun z, isoToH3_mem z⟩ : H 3)‖ = ‖z‖
    have h1 : ‖(⟨isoToH3Fun z, isoToH3_mem z⟩ : H 3)‖ ^ 2 = ‖z‖ ^ 2 := isoToH3_norm_sq z
    nlinarith [norm_nonneg (⟨isoToH3Fun z, isoToH3_mem z⟩ : H 3), norm_nonneg z]

private noncomputable def p1 : H 3 :=
  ⟨WithLp.toLp 2 ![1, -1, 0], by
    rw [H, LinearMap.mem_ker, sumFun]
    simp [Fin.sum_univ_three]⟩

private noncomputable def p2 : H 3 :=
  ⟨WithLp.toLp 2 ![3, -1, -2], by
    rw [H, LinearMap.mem_ker, sumFun]
    simp [Fin.sum_univ_three]; norm_num⟩

private lemma p1_mem_Lam : p1 ∈ Lam 3 := by
  refine ⟨![1, -1, 0], ?_⟩
  ext i
  fin_cases i <;> simp [p1, Fin.sum_univ_three]

private lemma p2_mem_Lam : p2 ∈ Lam 3 := by
  refine ⟨![3, -1, -2], ?_⟩
  ext i
  fin_cases i <;> simp [p2, Fin.sum_univ_three] <;> norm_num

private lemma det_p1_iso (z : ℂ) :
    (detMat 3 ![p1] (isoToH3 z)).det = Real.sqrt 6 * z.im := by
  rw [Matrix.det_fin_three]
  simp [detMat, p1, isoToH3, isoToH3Fun]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h6ne]
  ring_nf
  simp only [h6]
  ring

private lemma det_p2_iso (z : ℂ) :
    (detMat 3 ![p2] (isoToH3 z)).det = Real.sqrt 6 * (2 * z.im - Real.sqrt 3 * z.re) := by
  rw [Matrix.det_fin_three]
  simp [detMat, p2, isoToH3, isoToH3Fun]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2cb : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  have h3cb : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [h6]
  field_simp [h2ne, h3ne]
  ring_nf
  simp only [h2, h3, h2cb, h3cb]
  ring

private lemma sector_volume (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    volume {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im ∧ z.im ≤ Real.tan θ * z.re} =
      ENNReal.ofReal (θ / 2) := by
  set S : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im ∧ z.im ≤ Real.tan θ * z.re}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const |>.measurableSet
    have h2 : MeasurableSet {z : ℂ | (0 : ℝ) ≤ z.im} := isClosed_le continuous_const Complex.continuous_im |>.measurableSet
    have h3 : MeasurableSet {z : ℂ | z.im ≤ Real.tan θ * z.re} :=
      isClosed_le Complex.continuous_im (continuous_const.mul Complex.continuous_re) |>.measurableSet
    exact h1.inter (h2.inter h3)
  rw [← MeasureTheory.lintegral_indicator_one hS_meas]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  have hind_eq : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • S.indicator (1 : ℂ → ENNReal) (Complex.polarCoord.symm p) =
      ((Set.Ioo (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) θ)).indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) p := by
    rintro ⟨r, φ⟩ ⟨hr, hφ⟩
    dsimp at hr hφ
    have hr0 : 0 < r := hr
    have hmem : Complex.polarCoord.symm (r, φ) ∈ S ↔ r < 1 ∧ 0 ≤ φ ∧ φ ≤ θ := by
      have hnorm : ‖Complex.polarCoord.symm (r, φ)‖ = r := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
      have hre : (Complex.polarCoord.symm (r, φ)).re = r * Real.cos φ := by
        simp [Complex.polarCoord_symm_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have him : (Complex.polarCoord.symm (r, φ)).im = r * Real.sin φ := by
        simp [Complex.polarCoord_symm_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [S, Set.mem_setOf_eq, hnorm, hre, him]
      constructor
      · rintro ⟨hr1, hsin_nn, hle⟩
        have hφ0 : 0 ≤ φ := by
          by_contra hneg
          have hsin_neg : Real.sin φ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (not_le.mp hneg) hφ.1
          nlinarith
        have hcos_nn : 0 ≤ Real.cos φ := by
          by_contra hneg
          have h1 : Real.tan θ * (r * Real.cos φ) < 0 :=
            mul_neg_of_pos_of_neg htan_pos (mul_neg_of_pos_of_neg hr0 (not_le.mp hneg))
          linarith
        have hφ_half : φ ≤ Real.pi / 2 := by
          by_contra hgt
          have hcos_neg : Real.cos φ < 0 :=
            Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.mp hgt) (by linarith [hφ.2, Real.pi_pos])
          linarith
        have hφ_lt_half : φ < Real.pi / 2 := by
          apply lt_of_le_of_ne hφ_half
          intro heq; subst heq; rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at hle; linarith
        have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_lt_half⟩
        have htan_le : Real.tan φ ≤ Real.tan θ := by
          rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
          nlinarith
        have hφ_le : φ ≤ θ := by
          by_contra hgt
          have hlt := Real.strictMonoOn_tan
            ⟨by linarith [Real.pi_pos], hθ1⟩ ⟨by linarith [Real.pi_pos], hφ_lt_half⟩ (not_le.mp hgt)
          linarith
        exact ⟨hr1, hφ0, hφ_le⟩
      · rintro ⟨hr1, hφ0, hφθ⟩
        have hφ_lt : φ < Real.pi / 2 := lt_of_le_of_lt hφθ hθ1
        have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
        have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_lt⟩
        have htan_le : Real.tan φ ≤ Real.tan θ := by
          rcases eq_or_lt_of_le hφθ with rfl | hlt
          · exact le_rfl
          · exact (Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hφ_lt⟩
              ⟨by linarith [Real.pi_pos], hθ1⟩ hlt).le
        rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos] at htan_le
        refine ⟨hr1, mul_nonneg hr0.le hsin_nn, ?_⟩
        nlinarith
    by_cases hm : r < 1 ∧ 0 ≤ φ ∧ φ ≤ θ
    · have hmem_prod : (r, φ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) θ :=
        ⟨⟨hr, hm.1⟩, ⟨hm.2.1, hm.2.2⟩⟩
      rw [Set.indicator_of_mem (hmem.mpr hm), Set.indicator_of_mem hmem_prod]
      simp
    · rw [Set.indicator_of_notMem (mt hmem.mp hm), Set.indicator_of_notMem (by
        rintro ⟨⟨_, hr1⟩, ⟨h0, h1⟩⟩; exact hm ⟨hr1, h0, h1⟩)]
      simp
  rw [MeasureTheory.setLIntegral_congr_fun polarCoord.open_target.measurableSet hind_eq]
  have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) θ ⊆ polarCoord.target := by
    rintro ⟨r, φ⟩ ⟨⟨hr0, _⟩, ⟨hφ0, hφθ⟩⟩
    exact ⟨hr0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [MeasureTheory.lintegral_indicator (measurableSet_Ioo.prod measurableSet_Icc),
      Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Icc),
      Set.inter_eq_self_of_subset_left hsub]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [MeasureTheory.setLIntegral_prod_symm _ (by fun_prop)]
  have hinner : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
    have hint : MeasureTheory.IntegrableOn (fun r : ℝ => r) (Set.Ioo (0 : ℝ) 1) :=
      continuous_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun r : ℝ => r :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => hr.1.le
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num)]
    have : ∫ r in (0 : ℝ)..1, r = 1 / 2 := by
      simpa using integral_id (a := (0 : ℝ)) (b := 1)
    rw [this]
  simp_rw [hinner]
  rw [MeasureTheory.setLIntegral_const, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1; ring

end OMA.P_mo_83168

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83168.main) := by
  intro hmain
  let C : Set (OMA.S_mo_83168.H 3) :=
    OMA.S_mo_83168.halfSpace 3 ![OMA.P_mo_83168.p1] true ∩
    OMA.S_mo_83168.halfSpace 3 ![OMA.P_mo_83168.p2] false
  have hC : OMA.S_mo_83168.IsIntPolyCone 3 C :=
    OMA.S_mo_83168.IsIntPolyCone.inter
      (OMA.S_mo_83168.IsIntPolyCone.half _ (fun i => by fin_cases i; exact OMA.P_mo_83168.p1_mem_Lam) true)
      (OMA.S_mo_83168.IsIntPolyCone.half _ (fun i => by fin_cases i; exact OMA.P_mo_83168.p2_mem_Lam) false)
  obtain ⟨q, hq⟩ := hmain 3 (by norm_num) C hC
  set θ := Real.arctan (Real.sqrt 3 / 2)
  have hθ0 : 0 < θ := Real.arctan_pos.mpr (by positivity)
  have hθ1 : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hmp : MeasureTheory.MeasurePreserving OMA.P_mo_83168.isoToH3 :=
    LinearIsometryEquiv.measurePreserving OMA.P_mo_83168.isoToH3
  have hball_vol : MeasureTheory.volume (Metric.ball (0 : OMA.S_mo_83168.H 3) 1) =
      ENNReal.ofReal Real.pi := by
    have hpre : OMA.P_mo_83168.isoToH3 ⁻¹' Metric.ball (0 : OMA.S_mo_83168.H 3) 1 =
        Metric.ball (0 : ℂ) 1 := by
      ext z; simp [Metric.mem_ball, dist_zero_right]
    rw [← hmp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet, hpre,
        Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]
    exact congrArg ENNReal.ofNNReal (Subtype.ext rfl)
  have hC_pre : OMA.P_mo_83168.isoToH3 ⁻¹' (C ∩ Metric.ball (0 : OMA.S_mo_83168.H 3) 1) =
      {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im ∧ z.im ≤ Real.tan θ * z.re} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff, C, OMA.S_mo_83168.halfSpace,
      Set.mem_setOf_eq, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul,
      Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map, OMA.P_mo_83168.det_p1_iso,
      OMA.P_mo_83168.det_p2_iso, θ, Real.tan_arctan]
    have h6pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h3, ?_, ?_⟩
      · nlinarith
      · have : 2 * z.im - Real.sqrt 3 * z.re ≤ 0 := by nlinarith
        linarith
    · rintro ⟨h3, h1, h2⟩
      refine ⟨⟨mul_nonneg h6pos.le h1, ?_⟩, h3⟩
      nlinarith
  have hC_meas : MeasurableSet (C ∩ Metric.ball (0 : OMA.S_mo_83168.H 3) 1) := by
    have hpre_meas : MeasurableSet (OMA.P_mo_83168.isoToH3 ⁻¹' (C ∩ Metric.ball (0 : OMA.S_mo_83168.H 3) 1)) := by
      rw [hC_pre]
      exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
        ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
         (isClosed_le Complex.continuous_im (continuous_const.mul Complex.continuous_re)).measurableSet)
    have himg : OMA.P_mo_83168.isoToH3 '' (OMA.P_mo_83168.isoToH3 ⁻¹' (C ∩ Metric.ball (0 : OMA.S_mo_83168.H 3) 1)) =
        C ∩ Metric.ball (0 : OMA.S_mo_83168.H 3) 1 :=
      Set.image_preimage_eq _ OMA.P_mo_83168.isoToH3.surjective
    rw [← himg]
    exact OMA.P_mo_83168.isoToH3.toHomeomorph.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr hpre_meas
  have hC_vol : MeasureTheory.volume (C ∩ Metric.ball (0 : OMA.S_mo_83168.H 3) 1) =
      ENNReal.ofReal (θ / 2) := by
    rw [← hmp.measure_preimage hC_meas.nullMeasurableSet, hC_pre]
    exact OMA.P_mo_83168.sector_volume θ hθ0 hθ1
  have hsolid : OMA.S_mo_83168.solidAngle 3 C = θ / (2 * Real.pi) := by
    unfold OMA.S_mo_83168.solidAngle
    rw [hC_vol, hball_vol, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  rw [hsolid] at hq
  exact OMA.P_mo_83168.arctan_sqrt3_div2_irrational_div_two_pi q hq
