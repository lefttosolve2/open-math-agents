import OMAStatements.S_mo_383125
import Mathlib

namespace OMA.MO383125

open MeasureTheory ProbabilityTheory OMA.S_mo_383125

noncomputable def lam : Measure ℝ :=
  (2⁻¹ : ENNReal) • gaussianReal 0 1 + (2⁻¹ : ENNReal) • gaussianReal 0 4

lemma half_ne_top : (2⁻¹ : ENNReal) ≠ ⊤ := by simp

lemma lam_prob : IsProbabilityMeasure lam := ⟨by
  simp [lam, ENNReal.inv_two_add_inv_two]⟩

lemma mgf_gauss (m : ℝ) (v : NNReal) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(gaussianReal m v) = Real.exp (m * t + v * t ^ 2 / 2) := by
  have h := mgf_gaussianReal (p := gaussianReal m v) (X := id) (μ := m) (v := v) Measure.map_id t
  simpa [mgf] using h

lemma mgf_lam (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂lam = (Real.exp (t ^ 2 / 2) + Real.exp (2 * t ^ 2)) / 2 := by
  have i1 : Integrable (fun x => Real.exp (t * x)) ((2⁻¹ : ENNReal) • gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal t).smul_measure half_ne_top
  have i2 : Integrable (fun x => Real.exp (t * x)) ((2⁻¹ : ENNReal) • gaussianReal 0 4) :=
    (integrable_exp_mul_gaussianReal t).smul_measure half_ne_top
  rw [lam, integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
    mgf_gauss, mgf_gauss]
  have e1 : (0 : ℝ) * t + ((1 : NNReal) : ℝ) * t ^ 2 / 2 = t ^ 2 / 2 := by push_cast; ring
  have e2 : (0 : ℝ) * t + ((4 : NNReal) : ℝ) * t ^ 2 / 2 = 2 * t ^ 2 := by push_cast; ring
  rw [e1, e2]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

lemma lam_ne (m : ℝ) (v : NNReal) : lam ≠ gaussianReal m v := by
  intro h
  have key : ∀ t : ℝ, (Real.exp (t ^ 2 / 2) + Real.exp (2 * t ^ 2)) / 2
      = Real.exp (m * t + v * t ^ 2 / 2) := by
    intro t
    rw [← mgf_lam t, h, mgf_gauss]
  have k1 := key 1
  have k2 := key (-1)
  have hm : m = 0 := by
    have h12 : Real.exp (m * 1 + v * 1 ^ 2 / 2) = Real.exp (m * (-1) + v * (-1) ^ 2 / 2) := by
      rw [← k1, ← k2]; norm_num
    have := Real.exp_injective h12
    linarith
  subst hm
  have k3 := key 2
  have h1 : Real.exp ((1 : ℝ) ^ 2 / 2) = Real.exp (1 / 2) := by congr 1; norm_num
  have h2 : Real.exp (2 * (1 : ℝ) ^ 2) = Real.exp 2 := by congr 1; norm_num
  have h3 : Real.exp ((2 : ℝ) ^ 2 / 2) = Real.exp (1 / 2) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have h4 : Real.exp (2 * (2 : ℝ) ^ 2) = Real.exp 2 ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have h5 : Real.exp (0 * 2 + (v : ℝ) * (2 : ℝ) ^ 2 / 2)
      = Real.exp (0 * 1 + (v : ℝ) * (1 : ℝ) ^ 2 / 2) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, h2] at k1
  rw [h3, h4, h5, ← k1] at k3
  have hab : Real.exp (1 / 2) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  have ha0 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  generalize Real.exp (1 / 2) = a at *
  generalize Real.exp 2 = b at *
  have hb0 : 0 < b := lt_trans ha0 hab
  have hq : 0 < 7 * a ^ 2 + 10 * a * b + 7 * b ^ 2 := by nlinarith [mul_pos ha0 hb0]
  have hid : (a ^ 4 + b ^ 4) / 2 - ((a + b) / 2) ^ 4
      = (b - a) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) / 16 := by ring
  have hpos : 0 < (b - a) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) :=
    mul_pos (pow_pos (sub_pos.mpr hab) 2) hq
  linarith

lemma lam_sq : Integrable (fun x : ℝ => x ^ 2) lam := by
  have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 4) :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact (h1.smul_measure half_ne_top).add_measure (h2.smul_measure half_ne_top)

lemma exp_int (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) :
    ∫ x, Real.exp (x 0 + x 1) ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S)
      = Real.exp ((S 0 0 + 2 * S 0 1 + S 1 1) / 2) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) => Real.exp (x 0 + x 1))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) := by
  have hL : ∀ x : EuclideanSpace ℝ (Fin 2),
      (EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2) :
        StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) x = x 0 + x 1 := fun x => by simp
  have hLfun : (⇑(EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2) :
        StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) → ℝ)
      = fun x => x 0 + x 1 := funext hL
  have hmap := IsGaussian.map_eq_gaussianReal
    (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S)
    (EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2))
  have M : ∀ k, MemLp (fun x : EuclideanSpace ℝ (Fin 2) => x k) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) := fun k =>
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian hS)
  have hmeas : ∀ k, Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x k) := fun k => by fun_prop
  have z : ∀ k, ∫ x, x k ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) = 0 := by
    intro k
    have hm := (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := k)).map_eq
    have := integral_map (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S)
      (hmeas k).aemeasurable (f := fun y : ℝ => y) aestronglyMeasurable_id
    rw [hm, integral_id_gaussianReal] at this
    simpa using this.symm
  have hvn := variance_nonneg (⇑(EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2) :
        StrongDual ℝ (EuclideanSpace ℝ (Fin 2))))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S)
  rw [hLfun] at hmap hvn
  rw [integral_add ((M 0).integrable one_le_two) ((M 1).integrable one_le_two), z, z,
    variance_fun_add (M 0) (M 1), variance_eval_multivariateGaussian hS,
    variance_eval_multivariateGaussian hS, covariance_eval_multivariateGaussian hS] at hmap
  rw [variance_fun_add (M 0) (M 1), variance_eval_multivariateGaussian hS,
    variance_eval_multivariateGaussian hS, covariance_eval_multivariateGaussian hS] at hvn
  have hmeasL : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 0 + x 1) := by fun_prop
  constructor
  · have h1 := integral_map (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S)
      hmeasL.aemeasurable (f := fun y : ℝ => Real.exp (1 * y)) (by fun_prop)
    rw [hmap, mgf_gauss] at h1
    simp only [one_mul] at h1
    rw [← h1, Real.coe_toNNReal _ hvn]
    congr 1; ring
  · have h2 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ) + 0)
      (v := (S 0 0 + 2 * S 0 1 + S 1 1).toNNReal) 1
    rw [← hmap] at h2
    have h3 := (integrable_map_measure (by fun_prop) hmeasL.aemeasurable).mp h2
    simpa [Function.comp_def] using h3

theorem mix (n : ℕ) (S1 S2 C : Matrix (Fin n) (Fin n) ℝ) (hS1 : S1.PosSemidef)
    (hS2 : S2.PosSemidef)
    (hd : ∀ i, (S1 i i = 1 ∧ S2 i i = 4) ∨ (S1 i i = 4 ∧ S2 i i = 1))
    (hC : ∀ i j, S1 i j + S2 i j = 5 * C i j) (hC1 : ∀ i, C i i = 1) :
    HasMarginalsCorr lam C ((2⁻¹ : ENNReal) • multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S1
      + (2⁻¹ : ENNReal) • multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S2) := by
  have hmeas : ∀ k, Measurable (fun x : EuclideanSpace ℝ (Fin n) => x k) := fun k => by fun_prop
  have L1 : ∀ k, MemLp (fun x : EuclideanSpace ℝ (Fin n) => x k) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S1) := fun k =>
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian hS1)
  have L2 : ∀ k, MemLp (fun x : EuclideanSpace ℝ (Fin n) => x k) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S2) := fun k =>
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian hS2)
  have z1 : ∀ k, ∫ x, x k ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S1) = 0 := by
    intro k
    have hm := (measurePreserving_eval_multivariateGaussian (μ := 0) hS1 (i := k)).map_eq
    have := integral_map (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S1)
      (hmeas k).aemeasurable (f := fun y : ℝ => y) aestronglyMeasurable_id
    rw [hm, integral_id_gaussianReal] at this
    simpa using this.symm
  have z2 : ∀ k, ∫ x, x k ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S2) = 0 := by
    intro k
    have hm := (measurePreserving_eval_multivariateGaussian (μ := 0) hS2 (i := k)).map_eq
    have := integral_map (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S2)
      (hmeas k).aemeasurable (f := fun y : ℝ => y) aestronglyMeasurable_id
    rw [hm, integral_id_gaussianReal] at this
    simpa using this.symm
  have p1 : ∀ i j, ∫ x, x i * x j ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S1)
      = S1 i j := by
    intro i j
    have c1 := covariance_eq_sub (L1 i) (L1 j)
    rw [covariance_eval_multivariateGaussian hS1, z1, z1] at c1
    simpa using c1.symm
  have p2 : ∀ i j, ∫ x, x i * x j ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S2)
      = S2 i j := by
    intro i j
    have c1 := covariance_eq_sub (L2 i) (L2 j)
    rw [covariance_eval_multivariateGaussian hS2, z2, z2] at c1
    simpa using c1.symm
  refine ⟨⟨by simp [ENNReal.inv_two_add_inv_two]⟩, ?_, ?_⟩
  · intro i
    have m1 := (measurePreserving_eval_multivariateGaussian (μ := 0) hS1 (i := i)).map_eq
    have m2 := (measurePreserving_eval_multivariateGaussian (μ := 0) hS2 (i := i)).map_eq
    rw [Measure.map_add _ _ (hmeas i), Measure.map_smul, Measure.map_smul, m1, m2]
    rcases hd i with ⟨a, b⟩ | ⟨a, b⟩
    · simp [lam, a, b]
    · rw [a, b, add_comm]; simp [lam]
  · have mi : ∀ k, ∫ x, x k ∂((2⁻¹ : ENNReal) • multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S1
        + (2⁻¹ : ENNReal) • multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S2) = 0 := by
      intro k
      rw [integral_add_measure (((L1 k).integrable one_le_two).smul_measure half_ne_top)
        (((L2 k).integrable one_le_two).smul_measure half_ne_top),
        integral_smul_measure, integral_smul_measure, z1, z2]
      simp
    have hcov : ∀ i j, cov[fun x => x i, fun x => x j;
        (2⁻¹ : ENNReal) • multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S1
        + (2⁻¹ : ENNReal) • multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S2]
        = 5 / 2 * C i j := by
      intro i j
      simp only [covariance, mi, sub_zero]
      have I1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) => x i * x j)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S1) := (L1 i).integrable_mul (L1 j)
      have I2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) => x i * x j)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S2) := (L2 i).integrable_mul (L2 j)
      rw [integral_add_measure (I1.smul_measure half_ne_top) (I2.smul_measure half_ne_top),
        integral_smul_measure, integral_smul_measure, p1, p2]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
      have := hC i j
      linarith
    intro i j
    rw [← covariance_self (hmeas i).aemeasurable, ← covariance_self (hmeas j).aemeasurable,
      hcov, hcov, hcov, hC1 i, hC1 j]
    have hs : √(5 / 2 * 1 : ℝ) * √(5 / 2 * 1 : ℝ) = 5 / 2 := by
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hs]
    field_simp

theorem construct (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef)
    (hd : ∀ i, C i i = 1) : ∃ mu, HasMarginalsCorr lam C mu :=
  ⟨_, mix n C ((4 : ℝ) • C) C hC (hC.smul (by norm_num))
    (fun i => Or.inl ⟨hd i, by simp [hd i]⟩)
    (fun i j => by simp only [Matrix.smul_apply, smul_eq_mul]; ring) hd⟩

/-- the white-noise autocovariance -/
noncomputable def gam : ℤ → ℝ := fun k => if k = 0 then 1 else 0

lemma gam_mat (n : ℕ) (t : Fin n → ℤ) (ht : Function.Injective t) :
    (Matrix.of fun i j => gam (t i - t j)) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp [gam, Matrix.one_apply, sub_eq_zero, ht.eq_iff]

lemma gam_mat' (n : ℕ) (t : Fin n → ℤ) (ht : Function.Injective t) :
    (Matrix.of fun i j => gam (t i - t j) / gam 0) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp [gam, Matrix.one_apply, sub_eq_zero, ht.eq_iff]

lemma two_laws : ∃ ν1 ν2 : Measure (EuclideanSpace ℝ (Fin 2)),
    HasMarginalsCorr lam (1 : Matrix (Fin 2) (Fin 2) ℝ) ν1 ∧
    HasMarginalsCorr lam (1 : Matrix (Fin 2) (Fin 2) ℝ) ν2 ∧ ν1 ≠ ν2 := by
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hB : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := hA.smul (by norm_num)
  have hD1 : (Matrix.diagonal ![(1 : ℝ), 4]).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> simp)
  have hD2 : (Matrix.diagonal ![(4 : ℝ), 1]).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> simp)
  refine ⟨_, _, mix 2 1 ((4 : ℝ) • 1) 1 hA hB (fun i => Or.inl ⟨by simp, by simp⟩)
    (fun i j => by simp only [Matrix.smul_apply, smul_eq_mul]; ring) (by simp),
    mix 2 (Matrix.diagonal ![(1 : ℝ), 4]) (Matrix.diagonal ![(4 : ℝ), 1]) 1 hD1 hD2
      (fun i => by fin_cases i <;> simp)
      (fun i j => by fin_cases i <;> fin_cases j <;> simp <;> norm_num) (by simp), ?_⟩
  intro h
  have h' := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) =>
    ∫ x, Real.exp (x 0 + x 1) ∂ν) h
  simp only at h'
  rw [integral_add_measure ((exp_int _ hA).2.smul_measure half_ne_top)
      ((exp_int _ hB).2.smul_measure half_ne_top),
    integral_add_measure ((exp_int _ hD1).2.smul_measure half_ne_top)
      ((exp_int _ hD2).2.smul_measure half_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    (exp_int _ hA).1, (exp_int _ hB).1, (exp_int _ hD1).1, (exp_int _ hD2).1] at h'
  have v1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      + (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1) / 2 = ((2 : ℕ) : ℝ) * (1 / 2) := by simp
  have v2 : (((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
      + 2 * ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1
      + ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1) / 2 = ((8 : ℕ) : ℝ) * (1 / 2) := by
    simp; norm_num
  have v3 : ((Matrix.diagonal ![(1 : ℝ), 4]) 0 0 + 2 * (Matrix.diagonal ![(1 : ℝ), 4]) 0 1
      + (Matrix.diagonal ![(1 : ℝ), 4]) 1 1) / 2 = ((5 : ℕ) : ℝ) * (1 / 2) := by
    simp; norm_num
  have v4 : ((Matrix.diagonal ![(4 : ℝ), 1]) 0 0 + 2 * (Matrix.diagonal ![(4 : ℝ), 1]) 0 1
      + (Matrix.diagonal ![(4 : ℝ), 1]) 1 1) / 2 = ((5 : ℕ) : ℝ) * (1 / 2) := by
    simp; norm_num
  rw [v1, v2, v3, v4, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul] at h'
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul] at h'
  have ha1 : 1 < Real.exp (1 / 2) := by
    have := Real.add_one_lt_exp (x := (1 / 2 : ℝ)) (by norm_num)
    linarith
  generalize Real.exp (1 / 2) = a at *
  have h3 : 0 < a ^ 3 - 1 := sub_pos.mpr (one_lt_pow₀ ha1 (by norm_num))
  have hpos : 0 < a ^ 2 * (a ^ 3 - 1) ^ 2 := mul_pos (by positivity) (pow_pos h3 2)
  nlinarith [hpos]

end OMA.MO383125

theorem OMA.solution : type_of% @OMA.S_mo_383125.main := by
  refine ⟨OMA.MO383125.lam, OMA.MO383125.lam_prob, OMA.MO383125.lam_sq, OMA.MO383125.lam_ne,
    OMA.MO383125.construct, OMA.MO383125.gam, by simp [OMA.MO383125.gam], ?_, ?_⟩
  · intro n t ht
    rw [OMA.MO383125.gam_mat n t ht]
    exact Matrix.PosSemidef.one
  · intro H
    obtain ⟨ν1, ν2, h1, h2, hne⟩ := OMA.MO383125.two_laws
    choose A hA using fun n : ℕ => OMA.MO383125.construct n 1 Matrix.PosSemidef.one (by simp)
    have inj : Function.Injective (fun i : Fin (2 + 1) => ((i : ℕ) : ℤ)) :=
      Nat.cast_injective.comp Fin.val_injective
    have c0 : MeasureTheory.Measure.map _ (A (2 + 1)) = A 2 :=
      H (fun n _ => A n) (fun n t ht => by rw [OMA.MO383125.gam_mat' n t ht]; exact hA n) 2 _ inj
    have key : ∀ ν, OMA.S_mo_383125.HasMarginalsCorr OMA.MO383125.lam
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ν → ν = A 2 := by
      intro ν hν
      have c1 : MeasureTheory.Measure.map _ (Function.update A 2 ν (2 + 1)) = Function.update A 2 ν 2 :=
        H (fun n _ => Function.update A 2 ν n) (fun n t ht => by
          rw [OMA.MO383125.gam_mat' n t ht]
          by_cases hn : n = 2
          · subst hn; rw [Function.update_self]; exact hν
          · rw [Function.update_of_ne hn]; exact hA n) 2 _ inj
      rw [Function.update_self, Function.update_of_ne (by norm_num)] at c1
      rw [← c1, c0]
    exact hne ((key ν1 h1).trans (key ν2 h2).symm)
