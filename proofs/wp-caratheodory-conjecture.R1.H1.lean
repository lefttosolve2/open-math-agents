import OMAReductions.R_wp_caratheodory_conjecture_R1

-- Step wp-caratheodory-conjecture.R1.H1: hypothesis H1 of reduction wp-caratheodory-conjecture.R1
-- Credit: @walterreade

open Set Filter Topology
open scoped RealInnerProductSpace BigOperators ContDiff

namespace CaratheodoryH1

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev R2 := EuclideanSpace ℝ (Fin 2)
abbrev S2 := Metric.sphere (0 : R3) 1

section Mod12

open MeasureTheory Polynomial
open scoped ENNReal NNReal Pointwise ContDiff

/-! ### Module 1: Milnor's Analytic Proof of the Hairy Ball Theorem on S^2 -/

private lemma poly_cube_not_sq {c0 c1 c2 c3 V0 ε : ℝ} (hV0 : 0 < V0) (hε : 0 < ε)
    (heq : ∀ t ∈ Ioo (-ε) ε,
      V0 * (1 + t ^ 2) ^ (3 / 2 : ℝ) = c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) : False := by
  let P : Polynomial ℝ :=
    C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3
  let Q : Polynomial ℝ := C (V0 ^ 2) * (1 + X ^ 2) ^ 3
  have hsq : ∀ t ∈ Ioo (-ε) ε, (P.eval t) ^ 2 = Q.eval t := by
    intro t ht
    have h1 := heq t ht
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hrpow : ((1 + t ^ 2) ^ (3 / 2 : ℝ)) ^ 2 = (1 + t ^ 2) ^ 3 := by
      rw [← Real.rpow_natCast ((1 + t ^ 2) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hpos.le]
      norm_num
    have hPe : P.eval t = c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 := by
      simp [P]
    have hQe : Q.eval t = V0 ^ 2 * (1 + t ^ 2) ^ 3 := by
      simp [Q]
    rw [hPe, hQe, ← h1, mul_pow, hrpow]
  have hpoly : P ^ 2 = Q := by
    apply Polynomial.eq_of_infinite_eval_eq (P ^ 2) Q
    have hinf : (Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
    refine hinf.mono fun t ht => ?_
    simp only [Set.mem_ofPred_eq, eval_pow]
    exact hsq t ht
  have hI : (Polynomial.eval₂ (algebraMap ℝ ℂ) Complex.I P) ^ 2 = 0 := by
    have hmap := congrArg (Polynomial.eval₂ (algebraMap ℝ ℂ) Complex.I) hpoly
    simp only [Polynomial.eval₂_pow, Q, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X, Complex.I_sq] at hmap
    simpa using hmap
  have hPI : Polynomial.eval₂ (algebraMap ℝ ℂ) Complex.I P = 0 := sq_eq_zero_iff.mp hI
  simp only [P, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_X_pow] at hPI
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hI2, hI3] at hPI
  have hre := congrArg Complex.re hPI
  have him := congrArg Complex.im hPI
  simp only [Complex.coe_algebraMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im,
    mul_zero, add_zero, zero_add, sub_zero, mul_one, mul_neg] at hre him
  have hc02 : c0 = c2 := by linarith
  have hc13 : c1 = c3 := by linarith
  have hquad : ∀ t ∈ Ioo (-ε) ε, (c0 + c1 * t) ^ 2 = V0 ^ 2 * (1 + t ^ 2) := by
    intro t ht
    have h := hsq t ht
    have hPe : P.eval t = (c0 + c1 * t) * (1 + t ^ 2) := by
      simp only [P, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      rw [hc02, hc13]; ring
    have hQe : Q.eval t = V0 ^ 2 * (1 + t ^ 2) ^ 3 := by simp [Q]
    rw [hPe, hQe] at h
    have hpos : 0 < (1 + t ^ 2) ^ 2 := by positivity
    nlinarith
  have h0 := hquad 0 ⟨by linarith, hε⟩
  have hp := hquad (ε / 2) ⟨by linarith, by linarith⟩
  have hm := hquad (-(ε / 2)) ⟨by linarith, by linarith⟩
  have h0' : c0 ^ 2 = V0 ^ 2 := by linarith
  have hc1_zero : c1 = 0 := by
    have hsub : 4 * c0 * c1 * (ε / 2) = 0 := by linarith
    have hc0_ne : c0 ≠ 0 := by
      intro h; rw [h] at h0'; nlinarith
    have hmul : c0 * c1 = 0 := by
      have : 2 * ε * (c0 * c1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    exact (mul_eq_zero.mp hmul).resolve_left hc0_ne
  rw [hc1_zero] at hp
  have hprod : 0 < V0 ^ 2 * (ε / 2) ^ 2 := by positivity
  nlinarith

private lemma exists_orth_nonzero_R3 (x y : R3) :
    ∃ z : R3, z ≠ 0 ∧ ⟪x, z⟫ = 0 ∧ ⟪y, z⟫ = 0 := by
  -- Cross product (x1*y2 - x2*y1, x2*y0 - x0*y2, x0*y1 - x1*y0)
  let c : R3 := WithLp.toLp 2 ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]
  by_cases hc : c ≠ 0
  · refine ⟨c, hc, ?_, ?_⟩
    · simp [PiLp.inner_apply, Fin.sum_univ_three, c]; ring
    · simp [PiLp.inner_apply, Fin.sum_univ_three, c]; ring
  · push Not at hc
    -- x and y are collinear; pick a nonzero vector orthogonal to whichever of x, y is nonzero
    have hsingle : ∀ v : R3, ∃ z : R3, z ≠ 0 ∧ ⟪v, z⟫ = 0 := by
      intro v
      by_cases h0 : v 0 = 0 ∧ v 1 = 0
      · refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
        · intro h
          have := congrFun (congrArg WithLp.ofLp h) 0
          simp [EuclideanSpace.single] at this
        · simp [PiLp.inner_apply, EuclideanSpace.single, h0.1]
      · let z : R3 := WithLp.toLp 2 ![-v 1, v 0, 0]
        refine ⟨z, ?_, ?_⟩
        · intro hz
          have hz0 : z 0 = 0 := by simp [hz]
          have hz1 : z 1 = 0 := by simp [hz]
          simp [z] at hz0 hz1
          exact h0 ⟨hz1, hz0⟩
        · simp [PiLp.inner_apply, Fin.sum_univ_three, z]; ring
    by_cases hx0 : x = 0
    · obtain ⟨z, hz, hyz⟩ := hsingle y
      exact ⟨z, hz, by simp [hx0], hyz⟩
    · obtain ⟨z, hz, hxz⟩ := hsingle x
      refine ⟨z, hz, hxz, ?_⟩
      -- Since c = 0 and x != 0, y is a scalar multiple of x
      have hc0 : x 1 * y 2 - x 2 * y 1 = 0 := by
        have := congrFun (congrArg WithLp.ofLp hc) 0; simpa [c] using this
      have hc1 : x 2 * y 0 - x 0 * y 2 = 0 := by
        have := congrFun (congrArg WithLp.ofLp hc) 1; simpa [c] using this
      have hc2 : x 0 * y 1 - x 1 * y 0 = 0 := by
        have := congrFun (congrArg WithLp.ofLp hc) 2; simpa [c] using this
      have hxz' : z 0 * x 0 + z 1 * x 1 + z 2 * x 2 = 0 := by
        simpa [PiLp.inner_apply, Fin.sum_univ_three] using hxz
      have hgoal : z 0 * y 0 + z 1 * y 1 + z 2 * y 2 = 0 := by
        by_cases h0 : x 0 ≠ 0
        · apply mul_left_cancel₀ h0
          linear_combination y 0 * hxz' + z 1 * hc2 - z 2 * hc1
        · push Not at h0
          by_cases h1 : x 1 ≠ 0
          · apply mul_left_cancel₀ h1
            linear_combination y 1 * hxz' - z 0 * hc2 + z 2 * hc0
          · push Not at h1
            have h2 : x 2 ≠ 0 := by
              intro h2; apply hx0; ext i; fin_cases i <;> assumption
            apply mul_left_cancel₀ h2
            linear_combination y 2 * hxz' + z 0 * hc1 - z 1 * hc0
      simpa [PiLp.inner_apply, Fin.sum_univ_three] using hgoal

private lemma isPreconnected_open_annulus {r1 r2 : ℝ} (hr1 : 0 < r1) (h12 : r1 < r2) :
    IsPreconnected {x : R3 | r1 < ‖x‖ ∧ ‖x‖ < r2} := by
  let A : Set R3 := {x : R3 | r1 < ‖x‖ ∧ ‖x‖ < r2}
  have hmid : ∃ m : ℝ, r1 < m ∧ m < r2 := ⟨(r1 + r2) / 2, by linarith, by linarith⟩
  obtain ⟨m, hm1, hm2⟩ := hmid
  have hm0 : 0 < m := by linarith
  have hjoin : ∀ a b : R3, a ∈ A → b ∈ A → ⟪a, b⟫ = 0 → JoinedIn A a b := by
    intro a b ha hb horth
    have ha0 : 0 < ‖a‖ := by linarith [ha.1]
    have hb0 : 0 < ‖b‖ := by linarith [hb.1]
    let γ : unitInterval → R3 := fun t =>
      let θ : ℝ := (Real.pi / 2) * (t : ℝ)
      let rad : ℝ := (1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖
      rad • ((Real.cos θ / ‖a‖) • a + (Real.sin θ / ‖b‖) • b)
    refine ⟨{ toFun := γ, continuous_toFun := by fun_prop, source' := ?_, target' := ?_ }, ?_⟩
    · simp only [γ, Set.Icc.coe_zero, mul_zero, sub_zero, one_mul, zero_mul, add_zero,
        Real.cos_zero, Real.sin_zero, zero_div, zero_smul, smul_smul]
      rw [mul_one_div_cancel ha0.ne', one_smul]
    · simp only [γ, Set.Icc.coe_one, mul_one, sub_self, zero_mul, one_mul, zero_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two, zero_div, zero_smul, smul_smul]
      rw [mul_one_div_cancel hb0.ne', one_smul]
    · intro t
      set θ : ℝ := (Real.pi / 2) * (t : ℝ)
      set rad : ℝ := (1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hrad1 : r1 < rad := by
        by_cases ht : (t : ℝ) = 0
        · dsimp only [rad]; rw [ht]; linarith [ha.1]
        · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
          dsimp only [rad]; nlinarith [ha.1, hb.1]
      have hrad2 : rad < r2 := by
        by_cases ht : (t : ℝ) = 0
        · dsimp only [rad]; rw [ht]; linarith [ha.2]
        · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
          dsimp only [rad]; nlinarith [ha.2, hb.2]
      have hrad0 : 0 < rad := by linarith
      have hunit : ‖(Real.cos θ / ‖a‖) • a + (Real.sin θ / ‖b‖) • b‖ = 1 := by
        have hsq : ‖(Real.cos θ / ‖a‖) • a + (Real.sin θ / ‖b‖) • b‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth]
          simp only [mul_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
          have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 ha0.ne'
          have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 hb0.ne'
          field_simp [ha2, hb2]
          nlinarith [Real.cos_sq_add_sin_sq θ]
        nlinarith [norm_nonneg ((Real.cos θ / ‖a‖) • a + (Real.sin θ / ‖b‖) • b)]
      change r1 < ‖γ t‖ ∧ ‖γ t‖ < r2
      have hγnorm : ‖γ t‖ = rad := by
        change ‖rad • ((Real.cos θ / ‖a‖) • a + (Real.sin θ / ‖b‖) • b)‖ = rad
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad0, hunit, mul_one]
      rw [hγnorm]
      exact ⟨hrad1, hrad2⟩
  have hpc : IsPathConnected A := by
    refine ⟨m • EuclideanSpace.single 0 1, ?_, ?_⟩
    · have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
      change r1 < ‖m • EuclideanSpace.single 0 1‖ ∧ ‖m • EuclideanSpace.single 0 1‖ < r2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0, h1, mul_one]
      exact ⟨hm1, hm2⟩
    · intro y hy
      obtain ⟨z, hz_ne, hxz, hyz⟩ := exists_orth_nonzero_R3 (m • EuclideanSpace.single 0 1) y
      let z' : R3 := (m / ‖z‖) • z
      have hz'_mem : z' ∈ A := by
        have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        change r1 < ‖z'‖ ∧ ‖z'‖ < r2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hm0 hz0), div_mul_cancel₀ m hz0.ne']
        exact ⟨hm1, hm2⟩
      have h1 : JoinedIn A (m • EuclideanSpace.single 0 1) z' := by
        apply hjoin _ _ _ hz'_mem
        · rw [inner_smul_right, hxz, mul_zero]
        · have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
          change r1 < ‖m • EuclideanSpace.single 0 1‖ ∧ ‖m • EuclideanSpace.single 0 1‖ < r2
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0, h1, mul_one]
          exact ⟨hm1, hm2⟩
      have h2 : JoinedIn A z' y := by
        apply hjoin _ _ hz'_mem hy
        rw [real_inner_comm, inner_smul_right, hyz, mul_zero]
      exact h1.trans h2
  exact hpc.isConnected.isPreconnected

private lemma det_id_add_smul_fin3 (M : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + t • M).det =
      1 +
      t * (M 0 0 + M 1 1 + M 2 2) +
      t ^ 2 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1)) +
      t ^ 3 * M.det := by
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.isValue]
  norm_num [Fin.ext_iff]
  ring

private lemma clm_det_eq_matrix_det (L : R3 →L[ℝ] R3) :
    L.det = (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap).det := by
  rw [ContinuousLinearMap.det, LinearMap.det_toMatrix]

private lemma clm_det_id_add_smul_pos {L : R3 →L[ℝ] R3} (hL : ‖L‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ R3 + L).det := by
  let g : ℝ → ℝ := fun τ => (ContinuousLinearMap.id ℝ R3 + τ • L).det
  have hg_cont : Continuous g := by
    have hmat : ∀ τ, g τ =
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
          τ • LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap).det := by
      intro τ
      dsimp only [g]
      rw [clm_det_eq_matrix_det]
      congr 1
      change LinearMap.toMatrix _ _ (LinearMap.id + τ • L.toLinearMap) = _
      rw [map_add, map_smul, LinearMap.toMatrix_id]
    have hgeq : g = fun τ =>
        1 + τ * ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 0 0 +
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 1 1 +
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 2 2) +
        τ ^ 2 * (((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 0 0 *
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 1 1 -
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 0 1 *
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 1 0) +
          ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 0 0 *
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 2 2 -
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 0 2 *
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 2 0) +
          ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 1 1 *
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 2 2 -
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 1 2 *
          (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) 2 1)) +
        τ ^ 3 * (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap).det :=
      funext fun τ => (hmat τ).trans (det_id_add_smul_fin3 _ τ)
    rw [hgeq]
    fun_prop
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    have h0 : (0 : ℝ) • L = 0 := zero_smul ℝ L
    rw [h0, add_zero, ContinuousLinearMap.det]
    exact LinearMap.det_id
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, g τ ≠ 0 := by
    intro τ hτ hgzero
    have hnot_inj : ¬ Function.Injective (ContinuousLinearMap.id ℝ R3 + τ • L) := by
      intro hinj
      have hbij : Function.Bijective (ContinuousLinearMap.id ℝ R3 + τ • L).toLinearMap :=
        (LinearMap.injective_iff_surjective.mp hinj) |> fun hsurj => ⟨hinj, hsurj⟩
      have hunit : IsUnit (ContinuousLinearMap.id ℝ R3 + τ • L).toLinearMap := by
        rw [Module.End.isUnit_iff]
        exact hbij
      have hdet_ne : (ContinuousLinearMap.id ℝ R3 + τ • L).det ≠ 0 := by
        rw [ContinuousLinearMap.det]
        exact (LinearMap.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
      exact hdet_ne hgzero
    have hker : ∃ v : R3, v ≠ 0 ∧ (ContinuousLinearMap.id ℝ R3 + τ • L) v = 0 := by
      by_contra hall
      push Not at hall
      apply hnot_inj
      intro u w huw
      by_contra hne_uw
      have hsub : (ContinuousLinearMap.id ℝ R3 + τ • L) (u - w) = 0 := by
        rw [map_sub, huw, sub_self]
      exact hall (u - w) (sub_ne_zero.mpr hne_uw) hsub
    obtain ⟨v, hv_ne, hv0⟩ := hker
    have hv_eq : v = -(τ • L v) := by
      have : v + τ • L v = 0 := by simpa using hv0
      exact eq_neg_of_add_eq_zero_left this
    have hnorm : ‖v‖ ≤ ‖L‖ * ‖v‖ := by
      calc ‖v‖ = ‖-(τ • L v)‖ := congrArg norm hv_eq
        _ = |τ| * ‖L v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * (‖L‖ * ‖v‖) := by
            apply mul_le_mul (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) (L.le_opNorm v) (norm_nonneg _) zero_le_one
        _ = ‖L‖ * ‖v‖ := one_mul _
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    nlinarith
  by_contra hle
  push Not at hle
  have h1 : g 1 < 0 := lt_of_le_of_ne (by simpa [g] using hle) (hne 1 ⟨zero_le_one, le_refl 1⟩)
  have h0_mem : (0 : ℝ) ∈ Icc (g 1) (g 0) := ⟨h1.le, by linarith⟩
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' (a := 0) (b := 1) zero_le_one hg_cont.continuousOn h0_mem
  exact hne τ hτ hτ0

private lemma annulus_volume_pos_and_lt_top :
    let U : Set R3 := {x : R3 | 1 < ‖x‖ ∧ ‖x‖ < 2}
    0 < (volume U).toReal ∧ volume U ≠ ⊤ := by
  intro U
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hne : U.Nonempty := by
    refine ⟨(3 / 2 : ℝ) • EuclideanSpace.single 0 1, ?_⟩
    have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    change 1 < ‖(3 / 2 : ℝ) • EuclideanSpace.single 0 1‖ ∧ ‖(3 / 2 : ℝ) • EuclideanSpace.single 0 1‖ < 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), h1, mul_one]
    norm_num
  have hsub : U ⊆ Metric.closedBall (0 : R3) 2 := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2.le
  have hpos : 0 < volume U := hopen.measure_pos volume hne
  have hlt : volume U < ⊤ := lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  exact ⟨ENNReal.toReal_pos hpos.ne' hlt.ne, hlt.ne⟩

private lemma hairy_ball_image_eq (V : R3 → R3)
    (hV_cont : ContinuousOn V {x : R3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2})
    (hV_orth : ∀ x : R3, x ≠ 0 → ⟪x, V x⟫ = 0)
    (hV_norm : ∀ x : R3, x ≠ 0 → ‖V x‖ = ‖x‖)
    {L t : ℝ} (hL_pos : 0 < L)
    (hV_lip : ∀ x ∈ ({x : R3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} : Set R3),
      ∀ y ∈ ({x : R3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} : Set R3), ‖V x - V y‖ ≤ L * ‖x - y‖)
    (htL : |t| * L < 1 / 2) :
    let U : Set R3 := {x : R3 | 1 < ‖x‖ ∧ ‖x‖ < 2}
    let f : R3 → R3 := fun x => x + t • V x
    Set.InjOn f U ∧ f '' U = Real.sqrt (1 + t ^ 2) • U := by
  intro U f
  let K_ann : Set R3 := {x : R3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hK_ann_comp : IsCompact K_ann :=
    (isCompact_closedBall (0 : R3) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun x hx => by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2)
  have hUK : U ⊆ K_ann := fun x hx => ⟨hx.1.le, hx.2.le⟩
  let c : ℝ≥0 := ⟨|t| * L, by positivity⟩
  have hc_lt : (c : ℝ) < 1 := by change |t| * L < 1; linarith
  have happrox : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ R3 : R3 →L[ℝ] R3) U c := by
    intro x hx y hy
    have hsub : f x - f y - (ContinuousLinearEquiv.refl ℝ R3 : R3 →L[ℝ] R3) (x - y) =
        t • (V x - V y) := by
      simp only [f, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
      module
    rw [hsub, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖V x - V y‖ ≤ |t| * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hV_lip x (hUK hx) y (hUK hy)) (abs_nonneg t)
      _ = (c : ℝ) * ‖x - y‖ := by change |t| * (L * ‖x - y‖) = (|t| * L) * ‖x - y‖; ring
  have hc_cond : Subsingleton R3 ∨ c < ‖((ContinuousLinearEquiv.refl ℝ R3).symm : R3 →L[ℝ] R3)‖₊⁻¹ := by
    right
    have hnorm_id : ‖ContinuousLinearMap.id ℝ R3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hge : (1 : ℝ) ≤ ‖ContinuousLinearMap.id ℝ R3‖ := by
      have := ContinuousLinearMap.le_opNorm (ContinuousLinearMap.id ℝ R3) (EuclideanSpace.single 0 1)
      have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
      simp only [ContinuousLinearMap.id_apply, h1, mul_one] at this
      exact this
    have hnorm_eq : ‖((ContinuousLinearEquiv.refl ℝ R3).symm : R3 →L[ℝ] R3)‖₊ = 1 := by
      apply NNReal.eq
      change ‖ContinuousLinearMap.id ℝ R3‖ = 1
      exact le_antisymm hnorm_id hge
    rw [hnorm_eq, inv_one]
    exact_mod_cast hc_lt
  let ph := happrox.toOpenPartialHomeomorph f U hc_cond hU_open
  have hf_inj : Set.InjOn f U := ph.injOn
  have hf_open : IsOpen (f '' U) := by
    have := ph.open_target
    rwa [ApproximatesLinearOn.toOpenPartialHomeomorph_target] at this
  set s : ℝ := Real.sqrt (1 + t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hnorm_f : ∀ x ∈ K_ann, ‖f x‖ = s * ‖x‖ := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h; rw [h] at hx
      have h1 : (1 : ℝ) ≤ ‖(0 : R3)‖ := hx.1
      rw [norm_zero] at h1; linarith
    have hsq : ‖f x‖ ^ 2 = (s * ‖x‖) ^ 2 := by
      dsimp only [f]
      rw [norm_add_sq_real, inner_smul_right, hV_orth x hx0, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hV_norm x hx0, mul_pow,
        Real.sq_sqrt (by positivity)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs_pos.le (norm_nonneg _))).mp hsq
  let W : Set R3 := {y : R3 | s < ‖y‖ ∧ ‖y‖ < 2 * s}
  have hW_eq : W = s • U := by
    ext y
    simp only [W, U, Set.mem_smul_set, Set.mem_ofPred_eq]
    constructor
    · intro hy
      refine ⟨s⁻¹ • y, ?_, smul_inv_smul₀ hs_pos.ne' y⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
      constructor
      · rw [inv_mul_eq_div, one_lt_div hs_pos]; exact hy.1
      · rw [inv_mul_eq_div, div_lt_iff₀ hs_pos]; linarith [hy.2]
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hfU_sub : f '' U ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    change s < ‖f x‖ ∧ ‖f x‖ < 2 * s
    rw [hnorm_f x (hUK hx)]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hfU_eq_inter : f '' U = (f '' K_ann) ∩ W := by
    apply subset_antisymm
    · exact Set.subset_inter (Set.image_mono hUK) hfU_sub
    · rintro y ⟨⟨x, hxK, rfl⟩, hyW⟩
      refine ⟨x, ?_, rfl⟩
      have hnx := hnorm_f x hxK
      change s < ‖f x‖ ∧ ‖f x‖ < 2 * s at hyW
      rw [hnx] at hyW
      exact ⟨by nlinarith [hyW.1], by nlinarith [hyW.2]⟩
  have hf_cont_K : ContinuousOn f K_ann :=
    continuousOn_id.add (hV_cont.const_smul t)
  have hfK_closed : IsClosed (f '' K_ann) := (hK_ann_comp.image_of_continuousOn hf_cont_K).isClosed
  have hW_conn : IsPreconnected W := isPreconnected_open_annulus hs_pos (by linarith)
  have hfU_ne : (f '' U).Nonempty := by
    refine ⟨f ((3 / 2 : ℝ) • EuclideanSpace.single 0 1), (3 / 2 : ℝ) • EuclideanSpace.single 0 1, ?_, rfl⟩
    have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    change 1 < ‖(3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ∧
      ‖(3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ < 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), h1, mul_one]
    norm_num
  have hfU_eq_W : f '' U = W := by
    apply subset_antisymm hfU_sub
    have hsub := hW_conn (f '' U) ((f '' K_ann)ᶜ) hf_open hfK_closed.isOpen_compl
    have hcov : W ⊆ f '' U ∪ (f '' K_ann)ᶜ := by
      intro y hy
      by_cases hmem : y ∈ f '' K_ann
      · left; rw [hfU_eq_inter]; exact ⟨hmem, hy⟩
      · right; exact hmem
    have hne1 : (W ∩ (f '' U)).Nonempty := by
      obtain ⟨y, hy⟩ := hfU_ne
      exact ⟨y, hfU_sub hy, hy⟩
    by_contra hnot
    have hne2 : (W ∩ (f '' K_ann)ᶜ).Nonempty := by
      rw [Set.not_subset] at hnot
      obtain ⟨y, hyW, hyNot⟩ := hnot
      refine ⟨y, hyW, ?_⟩
      intro hmem
      apply hyNot
      rw [hfU_eq_inter]
      exact ⟨hmem, hyW⟩
    obtain ⟨y, _, hy1, hy2⟩ := hsub hcov hne1 hne2
    exact hy2 (Set.image_mono hUK hy1)
  exact ⟨hf_inj, hfU_eq_W.trans hW_eq⟩

private lemma hairy_ball_smooth_homog (V : R3 → R3)
    (hV_smooth : ∀ x : R3, x ≠ 0 → ContDiffAt ℝ ∞ V x)
    (hV_orth : ∀ x : R3, x ≠ 0 → ⟪x, V x⟫ = 0)
    (hV_norm : ∀ x : R3, x ≠ 0 → ‖V x‖ = ‖x‖) : False := by
  let U : Set R3 := {x : R3 | 1 < ‖x‖ ∧ ‖x‖ < 2}
  let K_ann : Set R3 := {x : R3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let K_big : Set R3 := {x : R3 | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 3}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hK_ann_comp : IsCompact K_ann :=
    (isCompact_closedBall (0 : R3) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun x hx => by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2)
  have hK_big_comp : IsCompact K_big :=
    (isCompact_closedBall (0 : R3) 3).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun x hx => by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2)
  have hV_diff_big : ∀ x ∈ K_big, ContDiffAt ℝ ∞ V x := fun x hx =>
    hV_smooth x (by
      intro h; rw [h] at hx
      have h1 : (1 / 2 : ℝ) ≤ ‖(0 : R3)‖ := hx.1
      rw [norm_zero] at h1; linarith)
  have hfd_cont : ContinuousOn (fun x => ‖fderiv ℝ V x‖) K_big := by
    intro x hx
    have hfd : ContinuousAt (fderiv ℝ V) x :=
      ((hV_diff_big x hx).fderiv_right (m := 0) (by
        have h1 : (0 : WithTop ℕ∞) + 1 = 1 := zero_add 1
        rw [h1]; exact WithTop.coe_le_coe.mpr le_top)).continuousAt
    exact (continuous_norm.continuousAt.comp hfd).continuousWithinAt
  obtain ⟨M, hM⟩ := hK_big_comp.exists_bound_of_continuousOn hfd_cont
  have hM' : ∀ x ∈ K_big, ‖fderiv ℝ V x‖ ≤ max M 0 := fun x hx =>
    le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM x hx)) (le_max_left _ _)
  let M0 : ℝ := max M 0
  let L : ℝ := max M0 8
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_right _ _)
  have hV_lip : ∀ x ∈ K_ann, ∀ y ∈ K_ann, ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : ‖x - y‖ ≤ 1 / 2
    · have hseg : ∀ z ∈ segment ℝ x y, z ∈ K_big := by
        intro z hz
        rw [segment_eq_image] at hz
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
        have hzx : ‖((1 - s) • x + s • y) - x‖ ≤ 1 / 2 := by
          have : (1 - s) • x + s • y - x = s • (y - x) := by module
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, norm_sub_rev]
          nlinarith
        have hnorm_lo : (1 / 2 : ℝ) ≤ ‖(1 - s) • x + s • y‖ := by
          have := norm_sub_norm_le x ((1 - s) • x + s • y)
          rw [norm_sub_rev] at this
          linarith [hx.1]
        have hnorm_hi : ‖(1 - s) • x + s • y‖ ≤ 3 := by
          calc ‖(1 - s) • x + s • y‖ ≤ (1 - s) * ‖x‖ + s * ‖y‖ := by
                calc _ ≤ ‖(1 - s) • x‖ + ‖s • y‖ := norm_add_le _ _
                  _ = (1 - s) * ‖x‖ + s * ‖y‖ := by
                      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                        abs_of_nonneg (by linarith), abs_of_nonneg hs0]
            _ ≤ (1 - s) * 2 + s * 2 := by nlinarith [hx.2, hy.2]
            _ = 2 := by ring
            _ ≤ 3 := by norm_num
        exact ⟨hnorm_lo, hnorm_hi⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := segment ℝ x y)
        (f := V) (C := M0)
        (fun z hz => (hV_diff_big z (hseg z hz)).differentiableAt (by simp))
        (fun z hz => hM' z (hseg z hz))
        (convex_segment x y) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
      exact hmvt.trans (mul_le_mul_of_nonneg_right (le_max_left M0 8) (norm_nonneg _))
    · push Not at hxy
      have hx0 : x ≠ 0 := by
        intro h; rw [h] at hx
        have h1 : (1 : ℝ) ≤ ‖(0 : R3)‖ := hx.1; rw [norm_zero] at h1; linarith
      have hy0 : y ≠ 0 := by
        intro h; rw [h] at hy
        have h1 : (1 : ℝ) ≤ ‖(0 : R3)‖ := hy.1; rw [norm_zero] at h1; linarith
      calc ‖V x - V y‖ ≤ ‖V x‖ + ‖V y‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖y‖ := by rw [hV_norm x hx0, hV_norm y hy0]
        _ ≤ 4 := by linarith [hx.2, hy.2]
        _ ≤ 8 * ‖x - y‖ := by linarith
        _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_right M0 8) (norm_nonneg _)
  have hV_cont_K : ContinuousOn V K_ann := fun x hx =>
    ((hV_diff_big x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt).continuousWithinAt
  let ε : ℝ := 1 / (2 * L)
  have hε_pos : 0 < ε := by positivity
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let Mmat : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    LinearMap.toMatrix B B (fderiv ℝ V x).toLinearMap
  let a1 : R3 → ℝ := fun x => Mmat x 0 0 + Mmat x 1 1 + Mmat x 2 2
  let a2 : R3 → ℝ := fun x =>
    (Mmat x 0 0 * Mmat x 1 1 - Mmat x 0 1 * Mmat x 1 0) +
    (Mmat x 0 0 * Mmat x 2 2 - Mmat x 0 2 * Mmat x 2 0) +
    (Mmat x 1 1 * Mmat x 2 2 - Mmat x 1 2 * Mmat x 2 1)
  let a3 : R3 → ℝ := fun x => (Mmat x).det
  have hMmat_cont : ∀ i j : Fin 3, ContinuousOn (fun x => Mmat x i j) K_ann := by
    intro i j x hx
    have hbig : x ∈ K_big := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfd : ContinuousAt (fderiv ℝ V) x :=
      ((hV_diff_big x hbig).fderiv_right (m := 0) (by
        have h1 : (0 : WithTop ℕ∞) + 1 = 1 := zero_add 1
        rw [h1]; exact WithTop.coe_le_coe.mpr le_top)).continuousAt
    have hent : (fun y => Mmat y i j) =
        fun y => (fderiv ℝ V y (EuclideanSpace.single j 1)) i := by
      ext y
      simp only [Mmat, B, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    rw [hent]
    exact (((EuclideanSpace.proj i).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ R3 (EuclideanSpace.single j 1)).continuous.continuousAt.comp
        hfd))).continuousWithinAt
  have ha1_cont : ContinuousOn a1 K_ann :=
    ((hMmat_cont 0 0).add (hMmat_cont 1 1)).add (hMmat_cont 2 2)
  have ha2_cont : ContinuousOn a2 K_ann :=
    ((((hMmat_cont 0 0).mul (hMmat_cont 1 1)).sub ((hMmat_cont 0 1).mul (hMmat_cont 1 0))).add
      (((hMmat_cont 0 0).mul (hMmat_cont 2 2)).sub ((hMmat_cont 0 2).mul (hMmat_cont 2 0)))).add
      (((hMmat_cont 1 1).mul (hMmat_cont 2 2)).sub ((hMmat_cont 1 2).mul (hMmat_cont 2 1)))
  have ha3_cont : ContinuousOn a3 K_ann := by
    have : a3 = fun x =>
        Mmat x 0 0 * Mmat x 1 1 * Mmat x 2 2 + Mmat x 0 1 * Mmat x 1 2 * Mmat x 2 0 +
        Mmat x 0 2 * Mmat x 1 0 * Mmat x 2 1 - Mmat x 0 0 * Mmat x 1 2 * Mmat x 2 1 -
        Mmat x 0 1 * Mmat x 1 0 * Mmat x 2 2 - Mmat x 0 2 * Mmat x 1 1 * Mmat x 2 0 := by
      ext x; simp only [a3, Matrix.det_fin_three]; ring
    rw [this]
    exact ((((((hMmat_cont 0 0).mul (hMmat_cont 1 1)).mul (hMmat_cont 2 2)).add
      (((hMmat_cont 0 1).mul (hMmat_cont 1 2)).mul (hMmat_cont 2 0))).add
      (((hMmat_cont 0 2).mul (hMmat_cont 1 0)).mul (hMmat_cont 2 1))).sub
      (((hMmat_cont 0 0).mul (hMmat_cont 1 2)).mul (hMmat_cont 2 1))).sub
      (((hMmat_cont 0 1).mul (hMmat_cont 1 0)).mul (hMmat_cont 2 2)) |>.sub
      (((hMmat_cont 0 2).mul (hMmat_cont 1 1)).mul (hMmat_cont 2 0))
  have hUK : U ⊆ K_ann := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hInt_of_cont : ∀ g : R3 → ℝ, ContinuousOn g K_ann → IntegrableOn g U volume := by
    intro g hg
    exact (hg.integrableOn_compact hK_ann_comp).mono_set hUK
  have hI0 : IntegrableOn (fun _ : R3 => (1 : ℝ)) U volume := hInt_of_cont _ continuousOn_const
  have hI1 : IntegrableOn a1 U volume := hInt_of_cont a1 ha1_cont
  have hI2 : IntegrableOn a2 U volume := hInt_of_cont a2 ha2_cont
  have hI3 : IntegrableOn a3 U volume := hInt_of_cont a3 ha3_cont
  obtain ⟨hVol_pos, _⟩ := annulus_volume_pos_and_lt_top
  have hmain : ∀ t ∈ Ioo (-ε) ε,
      (volume U).toReal * (1 + t ^ 2) ^ (3 / 2 : ℝ) =
        (∫ _ in U, (1 : ℝ)) + (∫ x in U, a1 x) * t + (∫ x in U, a2 x) * t ^ 2 +
        (∫ x in U, a3 x) * t ^ 3 := by
    intro t ht
    have ht_abs : |t| < ε := abs_lt.mpr ht
    have htL : |t| * L < 1 / 2 := by
      have : |t| * L < ε * L := mul_lt_mul_of_pos_right ht_abs hL_pos
      have hεL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    let f : R3 → R3 := fun x => x + t • V x
    obtain ⟨hf_inj, hf_img⟩ := hairy_ball_image_eq V hV_cont_K hV_orth hV_norm hL_pos hV_lip htL
    set s : ℝ := Real.sqrt (1 + t ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hvol1 : (volume (f '' U)).toReal = (volume U).toReal * (1 + t ^ 2) ^ (3 / 2 : ℝ) := by
      rw [hf_img, Measure.addHaar_smul, finrank_euclideanSpace_fin]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_pow, abs_of_pos hs_pos]
      have hs3 : s ^ 3 = (1 + t ^ 2) ^ (3 / 2 : ℝ) := by
        have hpos : 0 ≤ 1 + t ^ 2 := by positivity
        rw [show s = (1 + t ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow (1 + t ^ 2)]
        rw [← Real.rpow_natCast ((1 + t ^ 2) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hpos]
        norm_num
      rw [hs3, mul_comm]
    let df : R3 → (R3 →L[ℝ] R3) := fun x => ContinuousLinearMap.id ℝ R3 + t • fderiv ℝ V x
    have hdf : ∀ x ∈ U, HasFDerivWithinAt f (df x) U x := by
      intro x hx
      have hbig : x ∈ K_big := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hVd : HasFDerivAt V (fderiv ℝ V x) x :=
        ((hV_diff_big x hbig).differentiableAt (by simp)).hasFDerivAt
      exact ((hasFDerivAt_id x).add (hVd.const_smul t)).hasFDerivWithinAt
    have hdet_pos : ∀ x ∈ U, 0 < (df x).det := by
      intro x hx
      have hbig : x ∈ K_big := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hnorm_lt : ‖t • fderiv ℝ V x‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖fderiv ℝ V x‖ ≤ L := le_trans (hM' x hbig) (le_max_left M0 8)
        calc |t| * ‖fderiv ℝ V x‖ ≤ |t| * L := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
          _ < 1 := by linarith
      exact clm_det_id_add_smul_pos hnorm_lt
    have hdet_eq : ∀ x ∈ U, (df x).det = 1 + t * a1 x + t ^ 2 * a2 x + t ^ 3 * a3 x := by
      intro x _
      dsimp only [df, a1, a2, a3, Mmat]
      rw [clm_det_eq_matrix_det]
      have hmat : LinearMap.toMatrix B B (ContinuousLinearMap.id ℝ R3 + t • fderiv ℝ V x).toLinearMap =
          (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • LinearMap.toMatrix B B (fderiv ℝ V x).toLinearMap := by
        change LinearMap.toMatrix B B (LinearMap.id + t • (fderiv ℝ V x).toLinearMap) = _
        rw [map_add, map_smul, LinearMap.toMatrix_id]
      rw [hmat, det_id_add_smul_fin3]
    have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume hU_meas hdf hf_inj (fun _ => (1 : ℝ≥0∞))
    simp only [mul_one, setLIntegral_one] at hjac
    have hI01 : IntegrableOn (fun x => (1 : ℝ) + t * a1 x) U volume := hI0.add (hI1.const_mul t)
    have hI012 : IntegrableOn (fun x => (1 : ℝ) + t * a1 x + t ^ 2 * a2 x) U volume :=
      hI01.add (hI2.const_mul (t ^ 2))
    have hpoly_int : IntegrableOn (fun x => (1 : ℝ) + t * a1 x + t ^ 2 * a2 x + t ^ 3 * a3 x) U volume :=
      hI012.add (hI3.const_mul (t ^ 3))
    have hjac2 : (volume (f '' U)).toReal =
        ∫ x in U, (1 + t * a1 x + t ^ 2 * a2 x + t ^ 3 * a3 x) := by
      rw [hjac]
      have hcongr : (∫⁻ x in U, ENNReal.ofReal |(df x).det|) =
          ∫⁻ x in U, ENNReal.ofReal (1 + t * a1 x + t ^ 2 * a2 x + t ^ 3 * a3 x) := by
        apply setLIntegral_congr_fun hU_meas
        intro x hx
        dsimp only
        rw [abs_of_pos (hdet_pos x hx), hdet_eq x hx]
      rw [hcongr]
      have hnn : ∀ x ∈ U, 0 ≤ 1 + t * a1 x + t ^ 2 * a2 x + t ^ 3 * a3 x := fun x hx =>
        (hdet_eq x hx ▸ hdet_pos x hx).le
      rw [← integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_iff' hU_meas).mpr (Eventually.of_forall hnn))
        hpoly_int.aestronglyMeasurable]
    have hlin : (∫ x in U, (1 + t * a1 x + t ^ 2 * a2 x + t ^ 3 * a3 x)) =
        (∫ _ in U, (1 : ℝ)) + (∫ x in U, a1 x) * t + (∫ x in U, a2 x) * t ^ 2 +
        (∫ x in U, a3 x) * t ^ 3 := by
      have hstep3 := integral_add hI012 (hI3.const_mul (t ^ 3))
      have hstep2 := integral_add hI01 (hI2.const_mul (t ^ 2))
      have hstep1 := integral_add hI0 (hI1.const_mul t)
      change ∫ x in U, ((1 : ℝ) + t * a1 x + t ^ 2 * a2 x) + t ^ 3 * a3 x = _
      rw [hstep3, hstep2, hstep1, integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    rw [← hvol1, hjac2, hlin]
  exact poly_cube_not_sq hVol_pos hε_pos hmain

private lemma hairy_ball_continuous (v : S2 → R3) (hv_cont : Continuous v)
    (hv_unit : ∀ u : S2, ‖v u‖ = 1) (hv_orth : ∀ u : S2, ⟪(u : R3), v u⟫ = 0) : False := by
  -- Define subalgebra of C(S2, R) generated by the 3 coordinate functions
  let coord : Fin 3 → C(S2, ℝ) := fun k =>
    ⟨fun u => (u : R3) k, (EuclideanSpace.proj k).continuous.comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(S2, ℝ) := Algebra.adjoin ℝ (Set.range coord)
  have hsep : A.SeparatesPoints := by
    intro u1 u2 hne
    have hcoord_ne : ∃ k : Fin 3, (u1 : R3) k ≠ (u2 : R3) k := by
      by_contra hall
      push Not at hall
      apply hne
      apply Subtype.ext
      ext k
      exact hall k
    obtain ⟨k, hk⟩ := hcoord_ne
    refine ⟨coord k, ?_, hk⟩
    exact ⟨coord k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩
  have hA_smooth : ∀ f ∈ A, ∃ F : R3 → ℝ, ContDiff ℝ ∞ F ∧ ∀ u : S2, F u = f u := by
    intro f hf
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨k, rfl⟩
      exact ⟨fun x : R3 => x k, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).contDiff, fun _ => rfl⟩
    · intro r
      exact ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
    · rintro f1 f2 _ _ ⟨F1, hF1, heq1⟩ ⟨F2, hF2, heq2⟩
      exact ⟨fun x => F1 x + F2 x, hF1.add hF2, fun u => by simp [heq1 u, heq2 u]⟩
    · rintro f1 f2 _ _ ⟨F1, hF1, heq1⟩ ⟨F2, hF2, heq2⟩
      exact ⟨fun x => F1 x * F2 x, hF1.mul hF2, fun u => by simp [heq1 u, heq2 u]⟩
  have hex_coord : ∀ k : Fin 3, ∃ Q : R3 → ℝ, ContDiff ℝ ∞ Q ∧
      ∀ u : S2, |Q u - (v u) k| < 1 / 6 := by
    intro k
    have hvk : Continuous (fun u : S2 => (v u) k) :=
      (EuclideanSpace.proj k).continuous.comp hv_cont
    obtain ⟨⟨f, hfA⟩, hnear⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      A hsep (fun u : S2 => (v u) k) hvk (1 / 6) (by norm_num)
    obtain ⟨Q, hQ_smooth, hQ_eq⟩ := hA_smooth f hfA
    refine ⟨Q, hQ_smooth, fun u => ?_⟩
    simpa [hQ_eq u, Real.norm_eq_abs] using hnear u
  choose Q hQ_smooth hQ_near using hex_coord
  let q : R3 → R3 := fun x => WithLp.toLp 2 (fun k => Q k x)
  have hq_smooth : ContDiff ℝ ∞ q := by
    have heq : q = fun x =>
        Q 0 x • EuclideanSpace.single 0 1 + Q 1 x • EuclideanSpace.single 1 1 +
        Q 2 x • EuclideanSpace.single 2 1 := by
      ext x k
      fin_cases k <;> simp [q, EuclideanSpace.single]
    rw [heq]
    exact (((hQ_smooth 0).smul contDiff_const).add ((hQ_smooth 1).smul contDiff_const)).add
      ((hQ_smooth 2).smul contDiff_const)
  let qT : R3 → R3 := fun x => q x - ⟪q x, x⟫ • x
  have hqT_smooth : ContDiff ℝ ∞ qT :=
    hq_smooth.sub ((hq_smooth.inner ℝ contDiff_id).smul contDiff_id)
  have hqT_ne : ∀ u : S2, 1 / 2 < ‖qT u‖ := by
    intro u
    have hu_norm : ‖(u : R3)‖ = 1 := by simp [S2]
    have hdiff_q : ‖q u - v u‖ < 1 / 2 := by
      have hsq : ‖q u - v u‖ ^ 2 = ∑ k : Fin 3, (Q k u - (v u) k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [q]
      have hlt : ∑ k : Fin 3, (Q k u - (v u) k) ^ 2 < 3 * (1 / 6 : ℝ) ^ 2 := by
        rw [Fin.sum_univ_three]
        have h0 : (Q 0 u - (v u) 0) ^ 2 < (1 / 6 : ℝ) ^ 2 := by
          have := hQ_near 0 u; nlinarith [abs_lt.mp this]
        have h1 : (Q 1 u - (v u) 1) ^ 2 < (1 / 6 : ℝ) ^ 2 := by
          have := hQ_near 1 u; nlinarith [abs_lt.mp this]
        have h2 : (Q 2 u - (v u) 2) ^ 2 < (1 / 6 : ℝ) ^ 2 := by
          have := hQ_near 2 u; nlinarith [abs_lt.mp this]
        linarith
      nlinarith [norm_nonneg (q u - v u)]
    have hproj : ‖qT u - v u‖ ≤ ‖q u - v u‖ := by
      have hvu_orth : ⟪v u, (u : R3)⟫ = 0 := by rw [real_inner_comm]; exact hv_orth u
      have hsub : qT u - v u = (q u - v u) - ⟪q u - v u, (u : R3)⟫ • (u : R3) := by
        simp only [qT, inner_sub_left, hvu_orth, sub_zero]
        module
      have hsq : ‖qT u - v u‖ ^ 2 = ‖q u - v u‖ ^ 2 - ⟪q u - v u, (u : R3)⟫ ^ 2 := by
        rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
          sq_abs]
        ring
      nlinarith [norm_nonneg (qT u - v u), norm_nonneg (q u - v u),
        sq_nonneg ⟪q u - v u, (u : R3)⟫]
    have htri := norm_sub_norm_le (v u) (qT u)
    rw [hv_unit u] at htri
    have hrev : ‖v u - qT u‖ = ‖qT u - v u‖ := norm_sub_rev (v u) (qT u)
    linarith [htri, hrev, hproj, hdiff_q]
  let V : R3 → R3 := fun x =>
    let u := ‖x‖⁻¹ • x
    let w := qT u
    ‖x‖ • (‖w‖⁻¹ • w)
  have hV_smooth : ∀ x : R3, x ≠ 0 → ContDiffAt ℝ ∞ V x := by
    intro x hx
    have hnorm_cd : ContDiffAt ℝ ∞ (fun y : R3 => ‖y‖) x := contDiffAt_norm ℝ hx
    have hu_cd : ContDiffAt ℝ ∞ (fun y : R3 => ‖y‖⁻¹ • y) x :=
      (hnorm_cd.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
    have hw_cd : ContDiffAt ℝ ∞ (fun y : R3 => qT (‖y‖⁻¹ • y)) x :=
      (hqT_smooth.contDiffAt).comp x hu_cd
    have hu_mem : ‖x‖⁻¹ • x ∈ S2 := by
      simp [S2, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hw_ne : qT (‖x‖⁻¹ • x) ≠ 0 := by
      have := hqT_ne ⟨‖x‖⁻¹ • x, hu_mem⟩
      intro h0; rw [h0, norm_zero] at this; linarith
    have hwn_cd : ContDiffAt ℝ ∞ (fun y : R3 => ‖qT (‖y‖⁻¹ • y)‖) x :=
      (contDiffAt_norm ℝ hw_ne).comp x hw_cd
    exact hnorm_cd.smul ((hwn_cd.inv (norm_ne_zero_iff.mpr hw_ne)).smul hw_cd)
  have hV_orth : ∀ x : R3, x ≠ 0 → ⟪x, V x⟫ = 0 := by
    intro x hx
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let u := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnx]
    have hqT_orth : ⟪u, qT u⟫ = 0 := by
      simp only [qT, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
        one_pow, mul_one, real_inner_comm (q u) u, sub_self]
    have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnx]
    have hVx : V x = ‖x‖ • (‖qT u‖⁻¹ • qT u) := rfl
    calc ⟪x, V x⟫ = ⟪‖x‖ • u, ‖x‖ • (‖qT u‖⁻¹ • qT u)⟫ := by rw [hVx, ← hx_eq]
      _ = ‖x‖ * (‖x‖ * (‖qT u‖⁻¹ * ⟪u, qT u⟫)) := by
            rw [inner_smul_left, inner_smul_right, inner_smul_right]; simp
      _ = 0 := by rw [hqT_orth]; ring
  have hV_norm : ∀ x : R3, x ≠ 0 → ‖V x‖ = ‖x‖ := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu_mem : ‖x‖⁻¹ • x ∈ S2 := by
      simp [S2, norm_smul, inv_mul_cancel₀ hnx.ne']
    have hw_pos : 0 < ‖qT (‖x‖⁻¹ • x)‖ := lt_trans (by norm_num) (hqT_ne ⟨‖x‖⁻¹ • x, hu_mem⟩)
    dsimp only [V]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hnx,
      abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne', mul_one]
  exact hairy_ball_smooth_homog V hV_smooth hV_orth hV_norm

/-! ### Module 2: Lifting a continuous rank-1 orthogonal projection on S^2 to a unit vector field -/

private def IsRankOneProj (P : R3 →L[ℝ] R3) : Prop :=
  (∀ x, P (P x) = P x) ∧ (∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) ∧
    (∃ u : R3, ‖u‖ = 1 ∧ ∀ x, P x = ⟪u, x⟫ • u)

private lemma rankOneProj_unit_eq_or_neg {P : R3 →L[ℝ] R3} (hP : IsRankOneProj P)
    {w1 w2 : R3} (hw1 : ‖w1‖ = 1) (hp1 : P w1 = w1) (hw2 : ‖w2‖ = 1) (hp2 : P w2 = w2) :
    w1 = w2 ∨ w1 = -w2 := by
  obtain ⟨u, hu, hPu⟩ := hP.2.2
  have h1 : w1 = ⟪u, w1⟫ • u := hp1.symm.trans (hPu w1)
  have h2 : w2 = ⟪u, w2⟫ • u := hp2.symm.trans (hPu w2)
  have ha1 : |⟪u, w1⟫| = 1 := by
    have := congrArg norm h1
    rw [hw1, norm_smul, Real.norm_eq_abs, hu, mul_one] at this
    exact this.symm
  have ha2 : |⟪u, w2⟫| = 1 := by
    have := congrArg norm h2
    rw [hw2, norm_smul, Real.norm_eq_abs, hu, mul_one] at this
    exact this.symm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha1 with c1 | c1 <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha2 with c2 | c2
  · left; rw [h1, h2, c1, c2]
  · right; rw [h1, h2, c1, c2]; simp
  · right; rw [h1, h2, c1, c2]; simp
  · left; rw [h1, h2, c1, c2]

private lemma lift_rankOneProj_disk (Q : Metric.closedBall (0 : R2) 1 → (R3 →L[ℝ] R3))
    (hQ_cont : Continuous Q) (hQ_rk : ∀ z, IsRankOneProj (Q z)) :
    ∃ w : Metric.closedBall (0 : R2) 1 → R3, Continuous w ∧
      (∀ z, ‖w z‖ = 1) ∧ (∀ z, Q z (w z) = w z) := by
  have : CompactSpace (Metric.closedBall (0 : R2) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : R2) 1)
  have huc : UniformContinuous Q := CompactSpace.uniformContinuous_of_continuous hQ_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    rw [h0] at hN
    simp only [Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hδ_pos]
  have hstep_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h1 := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  -- Construct continuous lifts on closed balls of radius k / N by induction on k <= N
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ w : Metric.closedBall (0 : R2) 1 → R3, Continuous w ∧
        (∀ z : Metric.closedBall (0 : R2) 1, ‖(z : R2)‖ ≤ (k : ℝ) / (N : ℝ) → ‖w z‖ = 1 ∧ Q z (w z) = w z) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨u0, hu0, hPu0⟩ := (hQ_rk ⟨0, Metric.mem_closedBall_self zero_le_one⟩).2.2
      refine ⟨fun _ => u0, continuous_const, fun z hz => ?_⟩
      have hz0 : (z : R2) = 0 := by
        simp only [Nat.cast_zero, zero_div] at hz
        exact norm_le_zero_iff.mp hz
      have hzeq : z = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := Subtype.ext hz0
      refine ⟨hu0, ?_⟩
      rw [hzeq, hPu0, real_inner_self_eq_norm_sq, hu0, one_pow, one_smul]
    | succ k ih =>
      intro hkN
      obtain ⟨wprev, hw_cont, hw_spec⟩ := ih (Nat.le_of_succ_le hkN)
      let r : ℝ := (k : ℝ) / (N : ℝ)
      let proj : Metric.closedBall (0 : R2) 1 → Metric.closedBall (0 : R2) 1 := fun z =>
        if h : ‖(z : R2)‖ ≤ r then z
        else ⟨(r / ‖(z : R2)‖) • (z : R2), by
          have hz_pos : 0 < ‖(z : R2)‖ := lt_of_le_of_lt (by positivity) (not_le.mp h)
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (by positivity) hz_pos.le), div_mul_cancel₀ r hz_pos.ne']
          have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hkN)
          exact (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr this⟩
      have hproj_cont : Continuous proj := by
        have hval : ∀ z : Metric.closedBall (0 : R2) 1,
            ((proj z : Metric.closedBall (0 : R2) 1) : R2) =
              (if ‖(z : R2)‖ ≤ r then (1 : ℝ) else r / ‖(z : R2)‖) • (z : R2) := by
          intro z
          dsimp only [proj]
          split_ifs with h
          · simp
          · rfl
        rw [continuous_induced_rng]
        have hfun : (Subtype.val ∘ proj) =
            fun z : Metric.closedBall (0 : R2) 1 =>
              (if ‖(z : R2)‖ ≤ r then (1 : ℝ) else r / ‖(z : R2)‖) • (z : R2) :=
          funext hval
        rw [hfun]
        by_cases hr0 : r = 0
        · have hzero : (fun z : Metric.closedBall (0 : R2) 1 =>
              (if ‖(z : R2)‖ ≤ r then (1 : ℝ) else r / ‖(z : R2)‖) • (z : R2)) = fun _ => 0 := by
            ext z
            split_ifs with h
            · have : (z : R2) = 0 := norm_le_zero_iff.mp (hr0 ▸ h)
              simp [this]
            · simp [hr0]
          rw [hzero]
          exact continuous_const
        · have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
          have hsc : (fun z : Metric.closedBall (0 : R2) 1 =>
              (if ‖(z : R2)‖ ≤ r then (1 : ℝ) else r / ‖(z : R2)‖) • (z : R2)) =
              fun z : Metric.closedBall (0 : R2) 1 => (r / max r ‖(z : R2)‖) • (z : R2) := by
            ext z
            split_ifs with h
            · rw [max_eq_left h, div_self hr_pos.ne']
            · rw [max_eq_right (not_le.mp h).le]
          rw [hsc]
          have hsc_cont : Continuous (fun z : Metric.closedBall (0 : R2) 1 => r / max r ‖(z : R2)‖) :=
            continuous_const.div (continuous_const.max (continuous_norm.comp continuous_subtype_val))
              (fun z => (lt_of_lt_of_le hr_pos (le_max_left _ _)).ne')
          exact hsc_cont.smul continuous_subtype_val
      have hproj_norm : ∀ z : Metric.closedBall (0 : R2) 1, ‖((proj z : Metric.closedBall (0 : R2) 1) : R2)‖ ≤ r := by
        intro z
        dsimp only [proj]
        split_ifs with h
        · exact h
        · have hz_pos : 0 < ‖(z : R2)‖ := lt_of_le_of_lt (by positivity) (not_le.mp h)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hz_pos.le),
            div_mul_cancel₀ r hz_pos.ne']
      have hproj_dist : ∀ z : Metric.closedBall (0 : R2) 1,
          ‖(z : R2)‖ ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) → dist z (proj z) < δ := by
        intro z hz
        dsimp only [proj]
        split_ifs with h
        · simpa using hδ_pos
        · have hz_gt : r < ‖(z : R2)‖ := not_le.mp h
          have hz_pos : 0 < ‖(z : R2)‖ := lt_of_le_of_lt (by positivity) hz_gt
          change dist (z : R2) ((r / ‖(z : R2)‖) • (z : R2)) < δ
          rw [dist_eq_norm]
          have hsub : (z : R2) - (r / ‖(z : R2)‖) • (z : R2) = (1 - r / ‖(z : R2)‖) • (z : R2) := by
            module
          rw [hsub, norm_smul, Real.norm_eq_abs]
          have h1 : 0 < 1 - r / ‖(z : R2)‖ := by
            rw [sub_pos, div_lt_one hz_pos]; exact hz_gt
          rw [abs_of_pos h1, sub_mul, one_mul, div_mul_cancel₀ r hz_pos.ne']
          have hdiff : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - r = 1 / (N : ℝ) := by
            dsimp only [r]; push_cast; ring
          linarith
      let raw : Metric.closedBall (0 : R2) 1 → R3 := fun z => Q z (wprev (proj z))
      have hraw_cont : Continuous raw :=
        hQ_cont.clm_apply (hw_cont.comp hproj_cont)
      have hraw_pos : ∀ z : Metric.closedBall (0 : R2) 1,
          ‖(z : R2)‖ ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) → 1 / 2 < ‖raw z‖ := by
        intro z hz
        obtain ⟨hwn, hwQ⟩ := hw_spec (proj z) (hproj_norm z)
        have hQdist : ‖Q z - Q (proj z)‖ < 1 / 2 := by
          simpa [dist_eq_norm] using hδ (hproj_dist z hz)
        have hsub : ‖raw z - wprev (proj z)‖ < 1 / 2 := by
          calc ‖Q z (wprev (proj z)) - wprev (proj z)‖
              = ‖(Q z - Q (proj z)) (wprev (proj z))‖ := by
                  simp [hwQ]
            _ ≤ ‖Q z - Q (proj z)‖ * ‖wprev (proj z)‖ := (Q z - Q (proj z)).le_opNorm _
            _ = ‖Q z - Q (proj z)‖ := by rw [hwn, mul_one]
            _ < 1 / 2 := hQdist
        have htri := norm_sub_norm_le (wprev (proj z)) (raw z)
        rw [hwn, norm_sub_rev] at htri
        linarith
      let w : Metric.closedBall (0 : R2) 1 → R3 := fun z => (max ‖raw z‖ (1 / 4 : ℝ))⁻¹ • raw z
      have hw_cont' : Continuous w := by
        have hsc : Continuous (fun z => (max ‖raw z‖ (1 / 4 : ℝ))⁻¹) :=
          ((continuous_norm.comp hraw_cont).max continuous_const).inv₀ (fun z =>
            (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne')
        exact hsc.smul hraw_cont
      refine ⟨w, hw_cont', fun z hz => ?_⟩
      have hgt := hraw_pos z hz
      have hmax : max ‖raw z‖ (1 / 4 : ℝ) = ‖raw z‖ := max_eq_left (by linarith)
      have hne : ‖raw z‖ ≠ 0 := by linarith
      refine ⟨?_, ?_⟩
      · simp only [w, hmax, norm_smul, Real.norm_eq_abs]
        rw [abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_cancel₀ hne]
      · simp only [w, hmax, map_smul]
        congr 1
        exact (hQ_rk z).1 _
  obtain ⟨w, hw_cont, hw_spec⟩ := hind N (le_refl N)
  refine ⟨w, hw_cont, ?_, ?_⟩
  · intro z
    have hz : ‖(z : R2)‖ ≤ (N : ℝ) / (N : ℝ) := by
      rw [div_self (Nat.cast_ne_zero.mpr hN_pos.ne')]
      have hzm := z.2
      rw [Metric.mem_closedBall, dist_zero_right] at hzm
      exact hzm
    exact (hw_spec z hz).1
  · intro z
    have hz : ‖(z : R2)‖ ≤ (N : ℝ) / (N : ℝ) := by
      rw [div_self (Nat.cast_ne_zero.mpr hN_pos.ne')]
      have hzm := z.2
      rw [Metric.mem_closedBall, dist_zero_right] at hzm
      exact hzm
    exact (hw_spec z hz).2

private lemma lift_rankOneProj_sphere (P : S2 → (R3 →L[ℝ] R3))
    (hP_cont : Continuous P) (hP_rk : ∀ u : S2, IsRankOneProj (P u)) :
    ∃ w : S2 → R3, Continuous w ∧ (∀ u : S2, ‖w u‖ = 1) ∧ (∀ u : S2, P u (w u) = w u) := by
  let D := Metric.closedBall (0 : R2) 1
  let hemi : (σ : ℝ) → σ ^ 2 = 1 → D → S2 := fun σ hσ z =>
    ⟨WithLp.toLp 2 ![(z : R2) 0, (z : R2) 1, σ * Real.sqrt (1 - ‖(z : R2)‖ ^ 2)], by
      have hz : ‖(z : R2)‖ ^ 2 ≤ 1 := by
        have hzm := z.2
        rw [Metric.mem_closedBall, dist_zero_right] at hzm
        nlinarith [norm_nonneg (z : R2)]
      have hsq : ‖(z : R2)‖ ^ 2 = (z : R2) 0 ^ 2 + (z : R2) 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hnorm_sq : ‖(WithLp.toLp 2 ![(z : R2) 0, (z : R2) 1, σ * Real.sqrt (1 - ‖(z : R2)‖ ^ 2)] : R3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - ‖(z : R2)‖ ^ 2)]
        nlinarith [hσ, hsq]
      rw [Metric.mem_sphere, dist_zero_right]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(z : R2) 0, (z : R2) 1, σ * Real.sqrt (1 - ‖(z : R2)‖ ^ 2)] : R3)]⟩
  have hhemi_cont : ∀ (σ : ℝ) (hσ : σ ^ 2 = 1), Continuous (hemi σ hσ) := by
    intro σ hσ
    rw [continuous_induced_rng]
    have hfun : (Subtype.val ∘ hemi σ hσ) = fun z : D =>
        (z : R2) 0 • EuclideanSpace.single 0 1 + (z : R2) 1 • EuclideanSpace.single 1 1 +
        (σ * Real.sqrt (1 - ‖(z : R2)‖ ^ 2)) • EuclideanSpace.single 2 1 := by
      ext z k
      fin_cases k <;> simp [hemi, EuclideanSpace.single]
    rw [hfun]
    fun_prop
  obtain ⟨wp, hwp_cont, hwp_unit, hwp_fix⟩ :=
    lift_rankOneProj_disk (P ∘ hemi 1 (by norm_num)) (hP_cont.comp (hhemi_cont 1 (by norm_num)))
      (fun z => hP_rk _)
  obtain ⟨wm, hwm_cont, hwm_unit, hwm_fix⟩ :=
    lift_rankOneProj_disk (P ∘ hemi (-1) (by norm_num)) (hP_cont.comp (hhemi_cont (-1) (by norm_num)))
      (fun z => hP_rk _)
  -- Projection S2 -> D sending (x, y, z) to (x, y)
  let projD : S2 → D := fun u =>
    ⟨WithLp.toLp 2 ![(u : R3) 0, (u : R3) 1], by
      have hu : ‖(u : R3)‖ = 1 := by simp [S2]
      have hsq : ‖(u : R3)‖ ^ 2 = (u : R3) 0 ^ 2 + (u : R3) 1 ^ 2 + (u : R3) 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      have hd_sq : ‖(WithLp.toLp 2 ![(u : R3) 0, (u : R3) 1] : R2)‖ ^ 2 = (u : R3) 0 ^ 2 + (u : R3) 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(u : R3) 0, (u : R3) 1] : R2), sq_nonneg ((u : R3) 2)]⟩
  have hprojD_cont : Continuous projD := by
    rw [continuous_induced_rng]
    have hfun : (Subtype.val ∘ projD) = fun u : S2 =>
        (u : R3) 0 • EuclideanSpace.single 0 1 + (u : R3) 1 • EuclideanSpace.single 1 1 := by
      ext u k
      fin_cases k <;> simp [projD, EuclideanSpace.single]
    rw [hfun]
    fun_prop
  have hhemi_proj_pos : ∀ u : S2, 0 ≤ (u : R3) 2 → hemi 1 (by norm_num) (projD u) = u := by
    intro u hu2
    have hu : ‖(u : R3)‖ = 1 := by simp [S2]
    have hsq : (u : R3) 0 ^ 2 + (u : R3) 1 ^ 2 + (u : R3) 2 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq (u : R3)
      rw [hu, one_pow, Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hdp : ‖(projD u : R2)‖ ^ 2 = (u : R3) 0 ^ 2 + (u : R3) 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [projD, Real.norm_eq_abs, sq_abs]
    apply Subtype.ext
    ext k
    fin_cases k
    · simp [hemi, projD]
    · simp [hemi, projD]
    · change 1 * Real.sqrt (1 - ‖(projD u : R2)‖ ^ 2) = (u : R3) 2
      rw [one_mul, hdp]
      have : 1 - ((u : R3) 0 ^ 2 + (u : R3) 1 ^ 2) = (u : R3) 2 ^ 2 := by linarith
      rw [this, Real.sqrt_sq hu2]
  have hhemi_proj_neg : ∀ u : S2, (u : R3) 2 ≤ 0 → hemi (-1) (by norm_num) (projD u) = u := by
    intro u hu2
    have hu : ‖(u : R3)‖ = 1 := by simp [S2]
    have hsq : (u : R3) 0 ^ 2 + (u : R3) 1 ^ 2 + (u : R3) 2 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq (u : R3)
      rw [hu, one_pow, Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hdp : ‖(projD u : R2)‖ ^ 2 = (u : R3) 0 ^ 2 + (u : R3) 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [projD, Real.norm_eq_abs, sq_abs]
    apply Subtype.ext
    ext k
    fin_cases k
    · simp [hemi, projD]
    · simp [hemi, projD]
    · change (-1 : ℝ) * Real.sqrt (1 - ‖(projD u : R2)‖ ^ 2) = (u : R3) 2
      rw [neg_one_mul, hdp]
      have : 1 - ((u : R3) 0 ^ 2 + (u : R3) 1 ^ 2) = (-(u : R3) 2) ^ 2 := by linarith
      rw [this, Real.sqrt_sq (by linarith), neg_neg]
  -- On the equator (z in D with ||z|| = 1), wp z = +- wm z, and by connectedness of S^1 the sign is constant
  let eqMap : ℝ → D := fun θ =>
    ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : R2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : R2)]⟩
  have heqMap_cont : Continuous eqMap := by
    rw [continuous_induced_rng]
    have hfun : (Subtype.val ∘ eqMap) = fun θ : ℝ =>
        Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1 := by
      ext θ k
      fin_cases k <;> simp [eqMap, EuclideanSpace.single]
    rw [hfun]
    fun_prop
  have heq_hemi : ∀ z : D, ‖(z : R2)‖ = 1 →
      hemi 1 (by norm_num) z = hemi (-1) (by norm_num) z := by
    intro z hz
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [hemi, hz]
  let dotEq : ℝ → ℝ := fun θ => ⟪wp (eqMap θ), wm (eqMap θ)⟫
  have hdot_cont : Continuous dotEq :=
    (hwp_cont.comp heqMap_cont).inner (hwm_cont.comp heqMap_cont)
  have hdot_pm : ∀ θ : ℝ, dotEq θ = 1 ∨ dotEq θ = -1 := by
    intro θ
    have hnorm : ‖(eqMap θ : R2)‖ = 1 := by
      have hsq : ‖(eqMap θ : R2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [eqMap, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (eqMap θ : R2)]
    have hhe := heq_hemi (eqMap θ) hnorm
    have hfix1 : P (hemi 1 (by norm_num) (eqMap θ)) (wp (eqMap θ)) = wp (eqMap θ) := hwp_fix _
    have hfix2 : P (hemi 1 (by norm_num) (eqMap θ)) (wm (eqMap θ)) = wm (eqMap θ) := by
      rw [hhe]; exact hwm_fix _
    rcases rankOneProj_unit_eq_or_neg (hP_rk _) (hwp_unit _) hfix1 (hwm_unit _) hfix2 with heq | hneg
    · left; dsimp only [dotEq]; rw [heq, real_inner_self_eq_norm_sq, hwm_unit, one_pow]
    · right; dsimp only [dotEq]; rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, hwm_unit, one_pow]
  have hdot_const : ∀ θ : ℝ, dotEq θ = dotEq 0 := by
    intro θ
    rcases hdot_pm 0 with h0 | h0
    · by_contra hne
      have hθ : dotEq θ = -1 := (hdot_pm θ).resolve_left (by rwa [h0] at hne)
      have hzero : (0 : ℝ) ∈ Icc (dotEq θ) (dotEq 0) := by rw [h0, hθ]; norm_num
      have hmem : (0 : ℝ) ∈ Set.range dotEq := by
        rcases le_total θ 0 with hle | hle
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hdot_cont.continuousOn hzero
          exact ⟨c, hc⟩
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hle hdot_cont.continuousOn hzero
          exact ⟨c, hc⟩
      obtain ⟨c, hc⟩ := hmem
      rcases hdot_pm c with h1 | h1 <;> linarith
    · by_contra hne
      have hθ : dotEq θ = 1 := (hdot_pm θ).resolve_right (by rwa [h0] at hne)
      have hzero : (0 : ℝ) ∈ Icc (dotEq 0) (dotEq θ) := by rw [h0, hθ]; norm_num
      have hmem : (0 : ℝ) ∈ Set.range dotEq := by
        rcases le_total 0 θ with hle | hle
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hdot_cont.continuousOn hzero
          exact ⟨c, hc⟩
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hle hdot_cont.continuousOn hzero
          exact ⟨c, hc⟩
      obtain ⟨c, hc⟩ := hmem
      rcases hdot_pm c with h1 | h1 <;> linarith
  -- Choose sign s = dotEq 0 in {1, -1} so wp z = s • wm z on the equator
  let s : ℝ := dotEq 0
  have hs_pm : s = 1 ∨ s = -1 := hdot_pm 0
  have hagree_eq : ∀ u : S2, (u : R3) 2 = 0 → wp (projD u) = s • wm (projD u) := by
    intro u hu2
    have hu : ‖(u : R3)‖ = 1 := by simp [S2]
    have hsq : (u : R3) 0 ^ 2 + (u : R3) 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq (u : R3)
      rw [hu, one_pow, Fin.sum_univ_three, hu2] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    -- Represent ((u 0), (u 1)) = (cos θ, sin θ) via Complex.arg
    let zc : ℂ := ⟨(u : R3) 0, (u : R3) 1⟩
    have hznorm : ‖zc‖ = 1 := by
      have hns : ‖zc‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [zc]; nlinarith
      nlinarith [norm_nonneg zc]
    let θ : ℝ := Complex.arg zc
    have hcos : Real.cos θ = (u : R3) 0 := by
      have := Complex.cos_arg (by intro h; rw [h, norm_zero] at hznorm; norm_num at hznorm : zc ≠ 0)
      simp [hznorm, zc] at this
      exact this
    have hsin : Real.sin θ = (u : R3) 1 := by
      have := Complex.sin_arg zc
      simp [hznorm, zc] at this
      exact this
    have hproj_eq : projD u = eqMap θ := by
      apply Subtype.ext; ext k
      fin_cases k
      · simp [projD, eqMap, hcos]
      · simp [projD, eqMap, hsin]
    rw [hproj_eq]
    have hd := hdot_const θ
    have hnorm_eq : ‖(eqMap θ : R2)‖ = 1 := by
      have hsq' : ‖(eqMap θ : R2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [eqMap, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (eqMap θ : R2)]
    have hfix1 : P (hemi 1 (by norm_num) (eqMap θ)) (wp (eqMap θ)) = wp (eqMap θ) := hwp_fix _
    have hfix2 : P (hemi 1 (by norm_num) (eqMap θ)) (wm (eqMap θ)) = wm (eqMap θ) := by
      rw [heq_hemi (eqMap θ) hnorm_eq]; exact hwm_fix _
    rcases rankOneProj_unit_eq_or_neg (hP_rk _) (hwp_unit _) hfix1 (hwm_unit _) hfix2 with heq | hneg
    · have hd1 : dotEq θ = 1 := by
        dsimp only [dotEq]; rw [heq, real_inner_self_eq_norm_sq, hwm_unit, one_pow]
      have hs1 : s = 1 := by dsimp only [s]; linarith
      rw [hs1, one_smul, heq]
    · have hdm1 : dotEq θ = -1 := by
        dsimp only [dotEq]; rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, hwm_unit, one_pow]
      have hsm1 : s = -1 := by dsimp only [s]; linarith
      rw [hsm1, neg_one_smul, hneg]
  -- Paste wp ∘ projD on upper hemisphere and s • (wm ∘ projD) on lower hemisphere
  let w : S2 → R3 := fun u => if 0 ≤ (u : R3) 2 then wp (projD u) else s • wm (projD u)
  have hw_cont : Continuous w := by
    let Hp : Set S2 := {u : S2 | 0 ≤ (u : R3) 2}
    let Hm : Set S2 := {u : S2 | (u : R3) 2 ≤ 0}
    have hHp_cl : IsClosed Hp :=
      isClosed_le continuous_const ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val)
    have hHm_cl : IsClosed Hm :=
      isClosed_le ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val) continuous_const
    have hcov : Hp ∪ Hm = Set.univ := by
      ext u; simp only [Hp, Hm, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_total 0 ((u : R3) 2)
    have hcont_p : ContinuousOn w Hp := by
      refine (hwp_cont.comp hprojD_cont).continuousOn.congr ?_
      intro u hu
      exact if_pos (hu : 0 ≤ (u : R3) 2)
    have hcont_m : ContinuousOn w Hm := by
      refine ((hwm_cont.comp hprojD_cont).const_smul s).continuousOn.congr ?_
      intro u hu
      dsimp only [w]
      split_ifs with hge
      · exact hagree_eq u (le_antisymm hu hge)
      · rfl
    rw [← continuousOn_univ, ← hcov]
    exact hcont_p.union_of_isClosed hcont_m hHp_cl hHm_cl
  refine ⟨w, hw_cont, ?_, ?_⟩
  · intro u
    dsimp only [w]
    split_ifs
    · exact hwp_unit _
    · rw [norm_smul, Real.norm_eq_abs, hwm_unit, mul_one]
      rcases hs_pm with hs1 | hsm1
      · rw [hs1]; norm_num
      · rw [hsm1]; norm_num
  · intro u
    dsimp only [w]
    split_ifs with hge
    · have h := hwp_fix (projD u)
      simpa only [Function.comp_apply, hhemi_proj_pos u hge] using h
    · have hle : (u : R3) 2 ≤ 0 := (not_le.mp hge).le
      have h := hwm_fix (projD u)
      simp only [Function.comp_apply, hhemi_proj_neg u hle] at h
      rw [map_smul, h]


end Mod12

section Mod3

open OMA.S_wp_caratheodory_conjecture

/-! ### Part 3.1: Convexity, radial homeomorphism S^2 ~= frontier K, and antipodal pairing -/

private lemma convex_seg_mem_interior {K : Set R3} (hK_conv : Convex ℝ K)
    {x0 p : R3} (hx0 : x0 ∈ interior K) (hp : p ∈ K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • p + t • x0 ∈ interior K := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx0)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨t * δ, mul_pos ht0 hδ_pos, fun y hy => ?_⟩
  let z : R3 := t⁻¹ • (y - (1 - t) • p)
  have hz_ball : z ∈ Metric.ball x0 δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hdiff : z - x0 = t⁻¹ • (y - ((1 - t) • p + t • x0)) := by
      dsimp only [z]
      rw [smul_sub t⁻¹ y ((1 - t) • p + t • x0), smul_add, smul_smul t⁻¹ t x0,
        inv_mul_cancel₀ ht0.ne', one_smul, smul_sub]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), inv_mul_lt_iff₀ ht0]
    simpa [mul_comm] using hy
  have hzK : z ∈ K := interior_subset (hball hz_ball)
  have hy_eq : y = (1 - t) • p + t • z := by
    dsimp only [z]
    rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hy_eq]
  exact hK_conv hp hzK (by linarith) ht0.le (by ring)

private lemma radial_homeo {K : Set R3} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0_int : (0 : R3) ∈ interior K) :
    ∃ r : S2 → frontier K, Continuous r ∧
      ∀ u : S2, ∃ ρ : ℝ, 0 < ρ ∧ (r u : R3) = ρ • (u : R3) := by
  have hK_cl : IsClosed K := hK_comp.isClosed
  have hfront_sub : frontier K ⊆ K := by
    rw [frontier, hK_cl.closure_eq]; exact sdiff_subset
  have hfront_comp : IsCompact (frontier K) := hK_comp.of_isClosed_subset isClosed_frontier hfront_sub
  have hp_ne : ∀ p : frontier K, (p : R3) ≠ 0 := by
    intro p h0
    have := p.2.2
    rw [h0] at this
    exact this h0_int
  let projS2 : frontier K → S2 := fun p =>
    ⟨‖(p : R3)‖⁻¹ • (p : R3), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hp_ne p))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hp_ne p))]⟩
  have hproj_cont : Continuous projS2 := by
    rw [continuous_induced_rng]
    have hsc : Continuous (fun p : frontier K => (‖(p : R3)‖)⁻¹) :=
      (continuous_norm.comp continuous_subtype_val).inv₀ (fun p => norm_ne_zero_iff.mpr (hp_ne p))
    exact hsc.smul continuous_subtype_val
  have hproj_inj : Function.Injective projS2 := by
    intro p q hpq
    have hval : ‖(p : R3)‖⁻¹ • (p : R3) = ‖(q : R3)‖⁻¹ • (q : R3) := congrArg Subtype.val hpq
    have hp_pos : 0 < ‖(p : R3)‖ := norm_pos_iff.mpr (hp_ne p)
    have hq_pos : 0 < ‖(q : R3)‖ := norm_pos_iff.mpr (hp_ne q)
    rcases lt_trichotomy ‖(p : R3)‖ ‖(q : R3)‖ with hlt | heq | hgt
    · exfalso
      let t : ℝ := 1 - ‖(p : R3)‖ / ‖(q : R3)‖
      have ht0 : 0 < t := by dsimp only [t]; rw [sub_pos, div_lt_one hq_pos]; exact hlt
      have ht1 : t ≤ 1 := by dsimp only [t]; linarith [div_pos hp_pos hq_pos]
      have hp_eq : (p : R3) = (1 - t) • (q : R3) + t • (0 : R3) := by
        rw [smul_zero, add_zero]
        have h1t : 1 - t = ‖(p : R3)‖ / ‖(q : R3)‖ := by dsimp only [t]; ring
        rw [h1t, div_eq_mul_inv, mul_smul, ← hval, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      have hint : (p : R3) ∈ interior K := by
        rw [hp_eq]
        exact convex_seg_mem_interior hK_conv h0_int (hfront_sub q.2) ht0 ht1
      exact p.2.2 hint
    · apply Subtype.ext
      have h1 := congrArg (fun v : R3 => ‖(p : R3)‖ • v) hval
      simp only [smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul] at h1
      rw [heq, mul_inv_cancel₀ hq_pos.ne', one_smul] at h1
      exact h1
    · exfalso
      let t : ℝ := 1 - ‖(q : R3)‖ / ‖(p : R3)‖
      have ht0 : 0 < t := by dsimp only [t]; rw [sub_pos, div_lt_one hp_pos]; exact hgt
      have ht1 : t ≤ 1 := by dsimp only [t]; linarith [div_pos hq_pos hp_pos]
      have hq_eq : (q : R3) = (1 - t) • (p : R3) + t • (0 : R3) := by
        rw [smul_zero, add_zero]
        have h1t : 1 - t = ‖(q : R3)‖ / ‖(p : R3)‖ := by dsimp only [t]; ring
        rw [h1t, div_eq_mul_inv, mul_smul, hval, smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
      have hint : (q : R3) ∈ interior K := by
        rw [hq_eq]
        exact convex_seg_mem_interior hK_conv h0_int (hfront_sub p.2) ht0 ht1
      exact q.2.2 hint
  have hproj_surj : Function.Surjective projS2 := by
    intro u
    have hu_norm : ‖(u : R3)‖ = 1 := by simp [S2]
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK_comp.isBounded
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0_int)
    let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • (u : R3) ∈ K}
    have hA_cl : IsClosed A :=
      (isClosed_le continuous_const continuous_id).inter
        (hK_cl.preimage (continuous_id.smul continuous_const))
    have hA_ne : A.Nonempty := ⟨0, le_refl 0, by simpa using interior_subset h0_int⟩
    have hA_bdd : BddAbove A := ⟨max M 0, fun t ht => by
      have hle := hM (t • (u : R3)) ht.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hu_norm, mul_one] at hle
      exact le_trans hle (le_max_left _ _)⟩
    let ρ : ℝ := sSup A
    have hρ_mem : ρ ∈ A := hA_cl.csSup_mem hA_ne hA_bdd
    have hρ_pos : 0 < ρ := by
      have hmem : δ / 2 ∈ A := by
        refine ⟨by linarith, interior_subset (hball ?_)⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith), hu_norm, mul_one]
        linarith
      exact lt_of_lt_of_le (by linarith) (le_csSup hA_bdd hmem)
    have hρ_front : ρ • (u : R3) ∈ frontier K := by
      refine ⟨subset_closure hρ_mem.2, fun hint => ?_⟩
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
      have hmem : ρ + η / 2 ∈ A := by
        refine ⟨by linarith, interior_subset (hη_ball ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (ρ + η / 2) • (u : R3) - ρ • (u : R3) = (η / 2) • (u : R3) := by module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu_norm, mul_one]
        linarith
      have hle : ρ + η / 2 ≤ ρ := le_csSup hA_bdd hmem
      linarith
    refine ⟨⟨ρ • (u : R3), hρ_front⟩, Subtype.ext ?_⟩
    change ‖ρ • (u : R3)‖⁻¹ • (ρ • (u : R3)) = (u : R3)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hu_norm, mul_one, smul_smul,
      inv_mul_cancel₀ hρ_pos.ne', one_smul]
  have : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp hfront_comp
  let eqv : frontier K ≃ S2 := Equiv.ofBijective projS2 ⟨hproj_inj, hproj_surj⟩
  let homeo : frontier K ≃ₜ S2 := hproj_cont.homeoOfEquivCompactToT2 (f := eqv)
  refine ⟨homeo.symm, homeo.symm.continuous, fun u => ?_⟩
  have hru : projS2 (homeo.symm u) = u := homeo.apply_symm_apply u
  have hval : ‖(homeo.symm u : R3)‖⁻¹ • (homeo.symm u : R3) = (u : R3) := congrArg Subtype.val hru
  have hpos : 0 < ‖(homeo.symm u : R3)‖ := norm_pos_iff.mpr (hp_ne (homeo.symm u))
  refine ⟨‖(homeo.symm u : R3)‖, hpos, ?_⟩
  rw [← hval, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private lemma antipodal_umbilic {K : Set R3} (h0_int : (0 : R3) ∈ interior K)
    (hsymm : ∀ x ∈ K, -x ∈ K) {p : R3} (hp : p ∈ frontier K) (humb : IsUmbilic (frontier K) p) :
    -p ∈ frontier K ∧ p ≠ -p ∧ IsUmbilic (frontier K) (-p) := by
  let negIso : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.neg ℝ
  have hK_eq : (fun x : R3 => -x) '' K = K := by
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hsymm x hx, fun hy => ⟨-y, hsymm y hy, neg_neg y⟩⟩
  have hf_eq : (fun x : R3 => -x) '' frontier K = frontier K := by
    have := (Homeomorph.neg R3).image_frontier K
    simpa [hK_eq] using this
  have hnp : -p ∈ frontier K := by rw [← hf_eq]; exact ⟨p, hp, rfl⟩
  have hp_ne0 : p ≠ 0 := fun h => hp.2 (h ▸ h0_int)
  have hne : p ≠ -p := fun h => by
    have : (2 : ℝ) • p = 0 := by
      calc (2 : ℝ) • p = p + p := two_smul ℝ p
        _ = p + (-p) := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel p
    rcases smul_eq_zero.mp this with h2 | hp0
    · norm_num at h2
    · exact hp_ne0 hp0
  obtain ⟨Φ, h, ⟨hcd, hh0, hdh0, U, V, hU, h0U, hV, hpV, hSV⟩, c, hc⟩ := humb
  let Φ' : R3 ≃ₗᵢ[ℝ] R3 := Φ.trans negIso
  refine ⟨hnp, hne, Φ', h, ⟨hcd, hh0, hdh0, U, (fun x : R3 => -x) '' V, hU, h0U,
    (Homeomorph.neg R3).isOpenMap V hV, ⟨p, hpV, rfl⟩, ?_⟩, c, hc⟩
  have hcp : ∀ x : R2, chartPoint (-p) Φ' h x = -(chartPoint p Φ h x) := by
    intro x
    change -p + -(Φ _) = -(p + Φ _)
    abel
  ext y
  constructor
  · rintro ⟨hyf, z, hzV, rfl⟩
    have hzf : z ∈ frontier K := by
      rw [← hf_eq] at hyf
      obtain ⟨w, hwf, hwz⟩ := hyf
      have : w = z := neg_injective hwz
      exact this ▸ hwf
    have hzSV : z ∈ frontier K ∩ V := ⟨hzf, hzV⟩
    rw [hSV] at hzSV
    obtain ⟨x, hxU, rfl⟩ := hzSV
    exact ⟨x, hxU, hcp x⟩
  · rintro ⟨x, hxU, rfl⟩
    rw [hcp x]
    have hmem : chartPoint p Φ h x ∈ frontier K ∩ V := by
      rw [hSV]; exact ⟨x, hxU, rfl⟩
    exact ⟨by rw [← hf_eq]; exact ⟨_, hmem.1, rfl⟩, _, hmem.2, rfl⟩

/-! ### Part 3.2: Chart geometry, outward normal N, and C^1 chart formula -/

private noncomputable def e3 (k : Fin 3) : R3 := EuclideanSpace.single k 1
private noncomputable def e2 (k : Fin 2) : R2 := EuclideanSpace.single k 1

private lemma e3_inner (i j : Fin 3) : ⟪e3 i, e3 j⟫ = if i = j then 1 else 0 := by
  match i, j with
  | 0, 0 => simp [e3, EuclideanSpace.single]
  | 0, 1 => simp [e3, PiLp.inner_apply, EuclideanSpace.single]
  | 0, 2 => simp [e3, PiLp.inner_apply, EuclideanSpace.single]
  | 1, 0 => simp [e3, PiLp.inner_apply, EuclideanSpace.single]
  | 1, 1 => simp [e3, EuclideanSpace.single]
  | 1, 2 => simp [e3, PiLp.inner_apply, EuclideanSpace.single]
  | 2, 0 => simp [e3, PiLp.inner_apply, EuclideanSpace.single]
  | 2, 1 => simp [e3, PiLp.inner_apply, EuclideanSpace.single]
  | 2, 2 => simp [e3, EuclideanSpace.single]

private lemma proj_Φ_apply (Φ : R3 ≃ₗᵢ[ℝ] R3) (i : Fin 3) (v : R3) :
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp Φ.symm.toContinuousLinearMap) v = (Φ.symm v) i := rfl

private noncomputable def proj2 (Φ : R3 ≃ₗᵢ[ℝ] R3) (p y : R3) : R2 :=
  (Φ.symm (y - p)) 0 • e2 0 + (Φ.symm (y - p)) 1 • e2 1

private noncomputable def proj2Lin (Φ : R3 ≃ₗᵢ[ℝ] R3) : R3 →L[ℝ] R2 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).comp Φ.symm.toContinuousLinearMap).smulRight (e2 0) +
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).comp Φ.symm.toContinuousLinearMap).smulRight (e2 1)

private lemma proj2_eq (Φ : R3 ≃ₗᵢ[ℝ] R3) (p y : R3) :
    proj2 Φ p y = proj2Lin Φ (y - p) := by
  simp [proj2, proj2Lin]

private lemma proj2_chartPoint (p : R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) (x : R2) :
    proj2 Φ p (chartPoint p Φ h x) = x := by
  have hsub : chartPoint p Φ h x - p = Φ (x 0 • e3 0 + x 1 • e3 1 + h x • e3 2) := by
    simp [chartPoint, e3]
  ext k
  fin_cases k <;> simp [proj2, hsub, e2, e3, EuclideanSpace.single]

private lemma inner_chartPoint_normal (p : R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) (x : R2) :
    ⟪chartPoint p Φ h x - p, Φ (e3 2)⟫ = h x := by
  have hsub : chartPoint p Φ h x - p = Φ (x 0 • e3 0 + x 1 • e3 1 + h x • e3 2) := by
    simp [chartPoint, e3]
  rw [hsub, Φ.inner_map_map]
  simp [e3, PiLp.inner_apply, EuclideanSpace.single]

private lemma inner_pos_ne_zero_of_graphChart {K : Set R3} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (h0_int : (0 : R3) ∈ interior K)
    {p : R3} (hp : p ∈ frontier K) {Φ : R3 ≃ₗᵢ[ℝ] R3} {h : R2 → ℝ}
    (hGC : GraphChart (frontier K) p Φ h) :
    ⟪p, Φ (e3 2)⟫ ≠ 0 := by
  intro horth
  obtain ⟨hcd, hh0, hdh0, U, V, hU, h0U, hV, hpV, hSV⟩ := hGC
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0_int)
  have hK_cl : IsClosed K := hK_comp.isClosed
  have hpK : p ∈ K := by have := hp.1; rwa [hK_cl.closure_eq] at this
  have hp2 : (Φ.symm p) 2 = 0 := by
    have h1 : ⟪Φ.symm p, e3 2⟫ = 0 := by
      rw [← Φ.inner_map_map, Φ.apply_symm_apply]; exact horth
    simpa [e3, PiLp.inner_apply, EuclideanSpace.single] using h1
  let x0 : R2 := (Φ.symm p) 0 • e2 0 + (Φ.symm p) 1 • e2 1
  have hΦx0 : Φ (x0 0 • e3 0 + x0 1 • e3 1) = p := by
    have hvec : x0 0 • e3 0 + x0 1 • e3 1 = Φ.symm p := by
      ext k
      fin_cases k
      · simp [x0, e2, e3, EuclideanSpace.single]
      · simp [x0, e2, e3, EuclideanSpace.single]
      · simp [x0, e2, e3, EuclideanSpace.single, hp2]
    rw [hvec, Φ.apply_symm_apply]
  have hfderiv : HasFDerivAt h (0 : R2 →L[ℝ] ℝ) 0 := by
    have hd : DifferentiableAt ℝ h 0 := (hcd.contDiffAt).differentiableAt (by norm_num)
    simpa [hdh0] using hd.hasFDerivAt
  have hlo := hfderiv.isLittleO
  have hc_pos : 0 < δ / (4 * (‖x0‖ + 1)) := by positivity
  have hev := (Asymptotics.isLittleO_iff.mp hlo) hc_pos
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη_pos, hη⟩ := hev
  obtain ⟨ρU, hρU_pos, hρU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  have hcp_cont : Continuous (chartPoint p Φ h) := by
    unfold chartPoint
    have hc_h : Continuous h := hcd.continuous
    fun_prop
  have hcp0 : chartPoint p Φ h 0 = p := by simp [chartPoint, hh0]
  have hpreV : IsOpen ((chartPoint p Φ h) ⁻¹' V) := hV.preimage hcp_cont
  have h0_preV : (0 : R2) ∈ (chartPoint p Φ h) ⁻¹' V := by
    show chartPoint p Φ h 0 ∈ V
    rw [hcp0]; exact hpV
  obtain ⟨ρV, hρV_pos, hρV⟩ := Metric.mem_nhds_iff.mp (hpreV.mem_nhds h0_preV)
  let t : ℝ := min (1 / 2) (min (η / (2 * (‖x0‖ + 1))) (min (ρU / (2 * (‖x0‖ + 1))) (ρV / (2 * (‖x0‖ + 1)))))
  have ht_pos : 0 < t := by
    dsimp only [t]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have htx0_lt : ∀ r : ℝ, t ≤ r / (2 * (‖x0‖ + 1)) → 0 < r → ‖(-t) • x0‖ < r := by
    intro r htr hr
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    have h1 : t * ‖x0‖ < t * (‖x0‖ + 1) := by nlinarith
    have h2 : t * (‖x0‖ + 1) ≤ r / 2 := by
      have hpos : 0 < ‖x0‖ + 1 := by positivity
      calc t * (‖x0‖ + 1) ≤ (r / (2 * (‖x0‖ + 1))) * (‖x0‖ + 1) :=
            mul_le_mul_of_nonneg_right htr hpos.le
        _ = r / 2 := by field_simp [hpos.ne']
    linarith
  have hx_η : ‖(-t) • x0‖ < η :=
    htx0_lt η (le_trans (min_le_right _ _) (min_le_left _ _)) hη_pos
  have hx_U : (-t) • x0 ∈ U :=
    hρU (by
      rw [Metric.mem_ball, dist_zero_right]
      exact htx0_lt ρU (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) hρU_pos)
  have hx_V : chartPoint p Φ h ((-t) • x0) ∈ V :=
    hρV (by
      rw [Metric.mem_ball, dist_zero_right]
      exact htx0_lt ρV (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) hρV_pos)
  have hh_bound : |h ((-t) • x0)| ≤ (δ / (4 * (‖x0‖ + 1))) * ‖(-t) • x0‖ := by
    have h1 := hη (y := (-t) • x0) (by simpa [dist_zero_right] using hx_η)
    simpa only [hh0, sub_zero, _root_.zero_apply, Real.norm_eq_abs] using h1
  have hht_lt : |h ((-t) • x0)| < t * δ := by
    have h1 : ‖(-t) • x0‖ = t * ‖x0‖ := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    rw [h1] at hh_bound
    have hpos : 0 < ‖x0‖ + 1 := by positivity
    have hfrac : ‖x0‖ / (‖x0‖ + 1) < 1 := by rw [div_lt_one hpos]; linarith
    have h2 : (δ / (4 * (‖x0‖ + 1))) * (t * ‖x0‖) = (t * δ / 4) * (‖x0‖ / (‖x0‖ + 1)) := by
      field_simp [hpos.ne']
    have htd_pos : 0 < t * δ := mul_pos ht_pos hδ_pos
    nlinarith
  let z : R3 := (h ((-t) • x0) / t) • Φ (e3 2)
  have hz_int : z ∈ interior K := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, Φ.norm_map]
    have he2_norm : ‖e3 2‖ = 1 := by simp [e3]
    rw [he2_norm, mul_one, abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
    linarith
  have hcp_eq : chartPoint p Φ h ((-t) • x0) = (1 - t) • p + t • z := by
    unfold chartPoint
    have h1 : ((-t) • x0) 0 • e3 0 + ((-t) • x0) 1 • e3 1 = (-t) • (x0 0 • e3 0 + x0 1 • e3 1) := by
      simp [PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
    change p + Φ (((-t) • x0) 0 • e3 0 + ((-t) • x0) 1 • e3 1 + h ((-t) • x0) • e3 2) = _
    rw [h1, map_add, map_smul, map_smul, hΦx0]
    dsimp only [z]
    rw [smul_smul, mul_div_cancel₀ _ ht_pos.ne']
    module
  have hmem_int : chartPoint p Φ h ((-t) • x0) ∈ interior K := by
    rw [hcp_eq]
    exact convex_seg_mem_interior hK_conv hz_int hpK ht_pos ht_le1
  have hmem_front : chartPoint p Φ h ((-t) • x0) ∈ frontier K := by
    have : chartPoint p Φ h ((-t) • x0) ∈ frontier K ∩ V := by
      rw [hSV]; exact ⟨(-t) • x0, hx_U, rfl⟩
    exact this.1
  exact hmem_front.2 hmem_int

private lemma tangent_orth_normal_of_graphChart {S : Set R3} {p : R3} {Φ : R3 ≃ₗᵢ[ℝ] R3}
    {h : R2 → ℝ} (hGC : GraphChart S p Φ h) {γ : ℝ → R3} {v : R3}
    (hγ0 : γ 0 = p) (hγd : HasDerivAt γ v 0) (hγS : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S) :
    ⟪v, Φ (e3 2)⟫ = 0 := by
  obtain ⟨hcd, hh0, hdh0, U, V, hU, _, hV, hpV, hSV⟩ := hGC
  have hγ_cont : ContinuousAt γ 0 := hγd.continuousAt
  have hγV : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ V := hγ_cont.eventually (hV.mem_nhds (hγ0.symm ▸ hpV))
  have heq : (fun t => ⟪γ t - p, Φ (e3 2)⟫) =ᶠ[𝓝 (0 : ℝ)] fun t => h (proj2 Φ p (γ t)) := by
    filter_upwards [hγS, hγV] with t htS htV
    have hmem : γ t ∈ S ∩ V := ⟨htS, htV⟩
    rw [hSV] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    rw [← hx, proj2_chartPoint, inner_chartPoint_normal]
  have hd_lhs : HasDerivAt (fun t => ⟪γ t - p, Φ (e3 2)⟫) ⟪v, Φ (e3 2)⟫ 0 := by
    have h1 : HasDerivAt (fun t => γ t - p) v 0 := hγd.sub_const p
    have h2 : HasDerivAt (fun t => ⟪Φ (e3 2), γ t - p⟫) ⟪Φ (e3 2), v⟫ 0 :=
      (innerSL ℝ (Φ (e3 2))).hasFDerivAt.comp_hasDerivAt 0 h1
    rw [real_inner_comm v (Φ (e3 2))] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => real_inner_comm _ _)
  have hproj_d : HasDerivAt (fun t => proj2 Φ p (γ t)) (proj2Lin Φ v) 0 := by
    have h1 : HasDerivAt (fun t => γ t - p) v 0 := hγd.sub_const p
    have h2 := (proj2Lin Φ).hasFDerivAt.comp_hasDerivAt 0 h1
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (proj2_eq Φ p (γ t)).symm)
  have hproj0 : proj2 Φ p (γ 0) = 0 := by rw [hγ0, proj2_eq, sub_self, map_zero]
  have hh_fd : HasFDerivAt h (0 : R2 →L[ℝ] ℝ) (proj2 Φ p (γ 0)) := by
    rw [hproj0]
    have hd : DifferentiableAt ℝ h 0 := (hcd.contDiffAt).differentiableAt (by norm_num)
    simpa [hdh0] using hd.hasFDerivAt
  have hd_rhs : HasDerivAt (fun t => h (proj2 Φ p (γ t))) 0 0 := by
    have hcomp := hh_fd.comp_hasDerivAt 0 hproj_d
    rw [_root_.zero_apply] at hcomp
    exact hcomp
  exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq)

/-! ### Part 3.3: Unique outward unit normal N, C^1 chart formula, and chart shape operator -/

private noncomputable def chartSign (p : R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) : ℝ :=
  if 0 < ⟪p, Φ (e3 2)⟫ then 1 else -1

private lemma chartSign_sq (p : R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) : (chartSign p Φ) ^ 2 = 1 := by
  unfold chartSign; split_ifs <;> norm_num

private noncomputable def nRaw (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) (x : R2) : R3 :=
  Φ (-(fderiv ℝ h x (e2 0)) • e3 0 - (fderiv ℝ h x (e2 1)) • e3 1 + e3 2)

private noncomputable def nDenom (h : R2 → ℝ) (x : R2) : ℝ :=
  Real.sqrt (1 + (fderiv ℝ h x (e2 0)) ^ 2 + (fderiv ℝ h x (e2 1)) ^ 2)

private noncomputable def nUnit (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) (x : R2) : R3 :=
  (nDenom h x)⁻¹ • nRaw Φ h x

private noncomputable def chartTanVec (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) (x : R2) (k : Fin 2) : R3 :=
  Φ (e3 k.castSucc + (fderiv ℝ h x (e2 k)) • e3 2)

private lemma nDenom_pos (h : R2 → ℝ) (x : R2) : 0 < nDenom h x :=
  Real.sqrt_pos.mpr (by positivity)

private lemma norm_nRaw (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) (x : R2) :
    ‖nRaw Φ h x‖ = nDenom h x := by
  unfold nRaw nDenom
  rw [Φ.norm_map]
  have hsq : ‖-(fderiv ℝ h x (e2 0)) • e3 0 - (fderiv ℝ h x (e2 1)) • e3 1 + e3 2‖ ^ 2 =
      1 + (fderiv ℝ h x (e2 0)) ^ 2 + (fderiv ℝ h x (e2 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [e3, EuclideanSpace.single, Real.norm_eq_abs, sq_abs]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_nUnit (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) (x : R2) :
    ‖nUnit Φ h x‖ = 1 := by
  unfold nUnit
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (nDenom_pos h x)),
    norm_nRaw, inv_mul_cancel₀ (nDenom_pos h x).ne']

private lemma nUnit_zero (Φ : R3 ≃ₗᵢ[ℝ] R3) {h : R2 → ℝ} (hdh0 : fderiv ℝ h 0 = 0) :
    nUnit Φ h 0 = Φ (e3 2) := by
  simp [nUnit, nDenom, nRaw, hdh0]

private lemma hasDerivAt_chartPoint_dir (p : R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) {h : R2 → ℝ}
    (hcd : ContDiff ℝ 2 h) (x : R2) (k : Fin 2) :
    HasDerivAt (fun t : ℝ => chartPoint p Φ h (x + t • e2 k)) (chartTanVec Φ h x k) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • e2 k) (e2 k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 k)).const_add x
  have hh_fd : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • e2 k) := by
    simpa using ((hcd.contDiffAt (x := x)).differentiableAt (by norm_num)).hasFDerivAt
  have hh_d : HasDerivAt (fun t : ℝ => h (x + t • e2 k)) (fderiv ℝ h x (e2 k)) 0 :=
    hh_fd.comp_hasDerivAt 0 hline
  have h0_d : HasDerivAt (fun t : ℝ => (x + t • e2 k) 0) ((e2 k) 0) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivAt 0 hline
  have h1_d : HasDerivAt (fun t : ℝ => (x + t • e2 k) 1) ((e2 k) 1) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt 0 hline
  have hvec_d : HasDerivAt
      (fun t : ℝ => (x + t • e2 k) 0 • e3 0 + (x + t • e2 k) 1 • e3 1 + h (x + t • e2 k) • e3 2)
      (((e2 k) 0 • e3 0 + (e2 k) 1 • e3 1) + fderiv ℝ h x (e2 k) • e3 2) 0 :=
    ((h0_d.smul_const (e3 0)).add (h1_d.smul_const (e3 1))).add (hh_d.smul_const (e3 2))
  have hvec_eq : ((e2 k) 0 • e3 0 + (e2 k) 1 • e3 1) + fderiv ℝ h x (e2 k) • e3 2 =
      e3 k.castSucc + fderiv ℝ h x (e2 k) • e3 2 := by
    fin_cases k <;> simp [e2, e3, EuclideanSpace.single]
  rw [hvec_eq] at hvec_d
  have hΦ_d := (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hvec_d).const_add p
  simpa [chartPoint, chartTanVec, e3] using hΦ_d

private lemma orth_to_chartTanVecs_eq_pm_nUnit (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) (x : R2)
    {w : R3} (hw_norm : ‖w‖ = 1)
    (h0 : ⟪chartTanVec Φ h x 0, w⟫ = 0) (h1 : ⟪chartTanVec Φ h x 1, w⟫ = 0) :
    w = nUnit Φ h x ∨ w = -(nUnit Φ h x) := by
  let u : R3 := Φ.symm w
  have hu_norm : ‖u‖ = 1 := by simp [u, hw_norm]
  have h0' : u 0 + fderiv ℝ h x (e2 0) * u 2 = 0 := by
    have := h0
    unfold chartTanVec at this
    rw [show w = Φ u from (Φ.apply_symm_apply w).symm, Φ.inner_map_map] at this
    simp [e3, PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.single] at this
    linarith
  have h1' : u 1 + fderiv ℝ h x (e2 1) * u 2 = 0 := by
    have := h1
    unfold chartTanVec at this
    rw [show w = Φ u from (Φ.apply_symm_apply w).symm, Φ.inner_map_map] at this
    simp [e3, PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.single] at this
    linarith
  have hu_eq : u = u 2 • (-(fderiv ℝ h x (e2 0)) • e3 0 - (fderiv ℝ h x (e2 1)) • e3 1 + e3 2) := by
    ext k
    fin_cases k
    · simp [e3, EuclideanSpace.single]; linarith
    · simp [e3, EuclideanSpace.single]; linarith
    · simp [e3, EuclideanSpace.single]
  have hw_eq : w = u 2 • nRaw Φ h x := by
    calc w = Φ u := (Φ.apply_symm_apply w).symm
      _ = u 2 • nRaw Φ h x := by
          conv_lhs => rw [hu_eq]
          rw [map_smul]; rfl
  have habs : |u 2| = (nDenom h x)⁻¹ := by
    have hnw := congrArg norm hw_eq
    rw [hw_norm, norm_smul, Real.norm_eq_abs, norm_nRaw] at hnw
    exact eq_inv_of_mul_eq_one_left hnw.symm
  rcases abs_eq (inv_nonneg.mpr (nDenom_pos h x).le) |>.mp habs with hu2 | hu2
  · left; rw [hw_eq, hu2]; rfl
  · right; rw [hw_eq, hu2, neg_smul]; rfl

private lemma nUnit_contDiff {Φ : R3 ≃ₗᵢ[ℝ] R3} {h : R2 → ℝ} (hcd : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (nUnit Φ h) := by
  have hfd_cd : ContDiff ℝ 1 (fderiv ℝ h) :=
    hcd.fderiv_right (m := 1) (by norm_num)
  have h0_cd : ContDiff ℝ 1 (fun x : R2 => fderiv ℝ h x (e2 0)) :=
    hfd_cd.clm_apply contDiff_const
  have h1_cd : ContDiff ℝ 1 (fun x : R2 => fderiv ℝ h x (e2 1)) :=
    hfd_cd.clm_apply contDiff_const
  have hraw_cd : ContDiff ℝ 1 (nRaw Φ h) := by
    unfold nRaw
    exact Φ.toContinuousLinearMap.contDiff.comp
      (((h0_cd.neg.smul contDiff_const).sub (h1_cd.smul contDiff_const)).add contDiff_const)
  have hsq_cd : ContDiff ℝ 1 (fun x : R2 => 1 + (fderiv ℝ h x (e2 0)) ^ 2 + (fderiv ℝ h x (e2 1)) ^ 2) :=
    (contDiff_const.add (h0_cd.pow 2)).add (h1_cd.pow 2)
  have hden_cd : ContDiff ℝ 1 (nDenom h) :=
    hsq_cd.sqrt (fun x => by positivity)
  exact (hden_cd.inv (fun x => (nDenom_pos h x).ne')).smul hraw_cd

private lemma fderiv_nUnit_zero (Φ : R3 ≃ₗᵢ[ℝ] R3) {h : R2 → ℝ}
    (hcd : ContDiff ℝ 2 h) (hdh0 : fderiv ℝ h 0 = 0) (u : R2) :
    fderiv ℝ (nUnit Φ h) 0 u =
      -Φ (iteratedFDeriv ℝ 2 h 0 ![u, e2 0] • e3 0 +
          iteratedFDeriv ℝ 2 h 0 ![u, e2 1] • e3 1) := by
  have hfd_cd : ContDiff ℝ 1 (fderiv ℝ h) := hcd.fderiv_right (m := 1) (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ h) 0 := hfd_cd.contDiffAt.differentiableAt one_ne_zero
  have hdk : ∀ k : Fin 2, HasFDerivAt (fun x : R2 => fderiv ℝ h x (e2 k))
      ((fderiv ℝ (fderiv ℝ h) 0).flip (e2 k)) 0 := by
    intro k
    have h1 := hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (e2 k) (0 : R2))
    simpa using h1
  have hdk0 : ∀ k : Fin 2, fderiv ℝ h 0 (e2 k) = 0 := fun k => by simp [hdh0]
  have hsq_d : HasFDerivAt (fun x : R2 => 1 + (fderiv ℝ h x (e2 0)) ^ 2 + (fderiv ℝ h x (e2 1)) ^ 2)
      (0 : R2 →L[ℝ] ℝ) 0 := by
    have hp0 : HasFDerivAt (fun x : R2 => (fderiv ℝ h x (e2 0)) ^ 2) (0 : R2 →L[ℝ] ℝ) 0 := by
      have h1 := (hdk 0).pow 2
      rwa [show ((2 : ℕ) • (fderiv ℝ h 0 (e2 0)) ^ (2 - 1)) • ((fderiv ℝ (fderiv ℝ h) 0).flip (e2 0)) = 0 by
        simp [hdk0 0]] at h1
    have hp1 : HasFDerivAt (fun x : R2 => (fderiv ℝ h x (e2 1)) ^ 2) (0 : R2 →L[ℝ] ℝ) 0 := by
      have h1 := (hdk 1).pow 2
      rwa [show ((2 : ℕ) • (fderiv ℝ h 0 (e2 1)) ^ (2 - 1)) • ((fderiv ℝ (fderiv ℝ h) 0).flip (e2 1)) = 0 by
        simp [hdk0 1]] at h1
    have hsum := ((hasFDerivAt_const (1 : ℝ) (0 : R2)).add hp0).add hp1
    rwa [zero_add, zero_add] at hsum
  have hden_d : HasFDerivAt (nDenom h) (0 : R2 →L[ℝ] ℝ) 0 := by
    have hsq0 : 1 + (fderiv ℝ h 0 (e2 0)) ^ 2 + (fderiv ℝ h 0 (e2 1)) ^ 2 = 1 := by
      simp [hdk0 0, hdk0 1]
    have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt 1))
        (1 + (fderiv ℝ h 0 (e2 0)) ^ 2 + (fderiv ℝ h 0 (e2 1)) ^ 2) := by
      rw [hsq0]; exact Real.hasDerivAt_sqrt one_ne_zero
    have hcomp := h1.comp_hasFDerivAt (0 : R2) hsq_d
    rwa [smul_zero] at hcomp
  have hinv_d : HasFDerivAt (fun x : R2 => (nDenom h x)⁻¹) (0 : R2 →L[ℝ] ℝ) 0 := by
    have hden0 : nDenom h 0 = 1 := by simp [nDenom, hdk0 0, hdk0 1]
    have h1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(1 ^ 2)⁻¹) (nDenom h 0) := by
      rw [hden0]; exact hasDerivAt_inv one_ne_zero
    have hcomp := h1.comp_hasFDerivAt (0 : R2) hden_d
    rwa [smul_zero] at hcomp
  let L0 : R2 →L[ℝ] R3 :=
    -((fderiv ℝ (fderiv ℝ h) 0).flip (e2 0)).smulRight (e3 0) -
     ((fderiv ℝ (fderiv ℝ h) 0).flip (e2 1)).smulRight (e3 1)
  have hraw_d : HasFDerivAt (nRaw Φ h) (Φ.toContinuousLinearMap.comp L0) 0 := by
    have hsub : HasFDerivAt
        (fun x : R2 => -(fderiv ℝ h x (e2 0)) • e3 0 - (fderiv ℝ h x (e2 1)) • e3 1 + e3 2) L0 0 := by
      have h0' := ((hdk 0).neg).smul_const (e3 0)
      have h1' := (hdk 1).smul_const (e3 1)
      have h2' : HasFDerivAt (fun _ : R2 => e3 2) (0 : R2 →L[ℝ] R3) 0 :=
        hasFDerivAt_const (e3 2) (0 : R2)
      have hL : L0 = (-((fderiv ℝ (fderiv ℝ h) 0).flip (e2 0))).smulRight (e3 0) -
          ((fderiv ℝ (fderiv ℝ h) 0).flip (e2 1)).smulRight (e3 1) + 0 := by
        ext v; simp [L0]
      rw [hL]
      exact (h0'.sub h1').add h2'
    exact Φ.toContinuousLinearMap.hasFDerivAt.comp 0 hsub
  have hnUnit_d : HasFDerivAt (nUnit Φ h) (Φ.toContinuousLinearMap.comp L0) 0 := by
    have hden0 : (nDenom h 0)⁻¹ = 1 := by simp [nDenom, hdk0 0, hdk0 1]
    have hsmul := hinv_d.smul hraw_d
    rwa [hden0, one_smul, ContinuousLinearMap.zero_smulRight, add_zero] at hsmul
  rw [hnUnit_d.fderiv]
  change Φ (L0 u) = _
  simp only [L0, _root_.sub_apply, _root_.neg_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← map_neg]
  congr 1
  abel

/-- Explicit chart shape operator A_chart p Φ h on R3: kills Φ e2 and acts as -σ * Hessian(h)(0)
on span{Φ e0, Φ e1}. -/
private noncomputable def shapeOpOfChart (p : R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) : R3 →L[ℝ] R3 :=
  let σ := chartSign p Φ
  let c0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).comp Φ.symm.toContinuousLinearMap
  let c1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).comp Φ.symm.toContinuousLinearMap
  let w0 : R3 := (-σ) • Φ (iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 0] • e3 0 +
      iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 1] • e3 1)
  let w1 : R3 := (-σ) • Φ (iteratedFDeriv ℝ 2 h 0 ![e2 1, e2 0] • e3 0 +
      iteratedFDeriv ℝ 2 h 0 ![e2 1, e2 1] • e3 1)
  c0.smulRight w0 + c1.smulRight w1

private lemma shapeOpOfChart_apply (p : R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) {h : R2 → ℝ}
    (hcd : ContDiff ℝ 2 h) (hdh0 : fderiv ℝ h 0 = 0) (v : R3) :
    shapeOpOfChart p Φ h v =
      chartSign p Φ • fderiv ℝ (nUnit Φ h) 0 (proj2Lin Φ v) := by
  rw [fderiv_nUnit_zero Φ hcd hdh0]
  have hp2 : proj2Lin Φ v = (Φ.symm v) 0 • e2 0 + (Φ.symm v) 1 • e2 1 := by
    simp [proj2Lin]
  have hlin : ∀ k : Fin 2,
      iteratedFDeriv ℝ 2 h 0 ![proj2Lin Φ v, e2 k] =
        (Φ.symm v) 0 * iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 k] +
        (Φ.symm v) 1 * iteratedFDeriv ℝ 2 h 0 ![e2 1, e2 k] := by
    intro k
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hp2, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [hlin 0, hlin 1]
  simp only [shapeOpOfChart, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
    proj_Φ_apply, neg_smul, add_smul, mul_smul, map_add, map_smul, smul_add, smul_neg]
  module

private lemma shapeOpOfChart_apply_e0 (p : R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) :
    shapeOpOfChart p Φ h (Φ (e3 0)) =
      ((-chartSign p Φ) * iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 0]) • Φ (e3 0) +
      ((-chartSign p Φ) * iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 1]) • Φ (e3 1) := by
  simp only [shapeOpOfChart, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
    proj_Φ_apply, Φ.symm_apply_apply, map_add, map_smul, smul_add, smul_smul]
  have h0 : (e3 0) 0 = 1 := by simp [e3, EuclideanSpace.single]
  have h1 : (e3 0) 1 = 0 := by simp [e3, EuclideanSpace.single]
  rw [h0, h1]; simp

private lemma shapeOpOfChart_apply_e1 (p : R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) :
    shapeOpOfChart p Φ h (Φ (e3 1)) =
      ((-chartSign p Φ) * iteratedFDeriv ℝ 2 h 0 ![e2 1, e2 0]) • Φ (e3 0) +
      ((-chartSign p Φ) * iteratedFDeriv ℝ 2 h 0 ![e2 1, e2 1]) • Φ (e3 1) := by
  simp only [shapeOpOfChart, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
    proj_Φ_apply, Φ.symm_apply_apply, map_add, map_smul, smul_add, smul_smul]
  have h0 : (e3 1) 0 = 0 := by simp [e3, EuclideanSpace.single]
  have h1 : (e3 1) 1 = 1 := by simp [e3, EuclideanSpace.single]
  rw [h0, h1]; simp

private lemma shapeOpOfChart_apply_e2 (p : R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) (h : R2 → ℝ) :
    shapeOpOfChart p Φ h (Φ (e3 2)) = 0 := by
  simp [shapeOpOfChart, e3, EuclideanSpace.single]

/-! ### Part 3.4: Modular helpers for global continuous N, A, trace invariance, and P -/

private lemma trace_iso (L : R3 →L[ℝ] R3) (Φ : R3 ≃ₗᵢ[ℝ] R3) :
    (∑ i : Fin 3, ⟪e3 i, L (e3 i)⟫) = ∑ i : Fin 3, ⟪Φ (e3 i), L (Φ (e3 i))⟫ := by
  have hexp : ∀ v : R3, v = ∑ j : Fin 3, ⟪Φ (e3 j), v⟫ • Φ (e3 j) := by
    intro v
    have h1 : Φ.symm v = ∑ j : Fin 3, (Φ.symm v) j • e3 j := by
      ext k; fin_cases k <;> simp [Fin.sum_univ_three, e3, EuclideanSpace.single]
    have h2 : v = ∑ j : Fin 3, (Φ.symm v) j • Φ (e3 j) := by
      calc v = Φ (Φ.symm v) := (Φ.apply_symm_apply v).symm
        _ = Φ (∑ j : Fin 3, (Φ.symm v) j • e3 j) := by conv_lhs => rw [h1]
        _ = ∑ j : Fin 3, (Φ.symm v) j • Φ (e3 j) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul Φ _ _
    conv_lhs => rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hv_eq : ⟪Φ (e3 j), v⟫ = (Φ.symm v) j := by
      rw [show v = Φ (Φ.symm v) from (Φ.apply_symm_apply v).symm, Φ.inner_map_map]
      simp [e3, PiLp.inner_apply, EuclideanSpace.single]
    exact hv_eq.symm
  have h1 : ∀ i : Fin 3, ⟪e3 i, L (e3 i)⟫ =
      ∑ j : Fin 3, ∑ k : Fin 3, ⟪Φ (e3 j), e3 i⟫ * ⟪Φ (e3 k), e3 i⟫ * ⟪Φ (e3 j), L (Φ (e3 k))⟫ := by
    intro i
    conv_lhs => rw [hexp (e3 i)]
    simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
          ⟪Φ (e3 j), e3 i⟫ * ⟪Φ (e3 k), e3 i⟫ * ⟪Φ (e3 j), L (Φ (e3 k))⟫
      = ∑ j : Fin 3, ∑ k : Fin 3,
          (∑ i : Fin 3, ⟪Φ (e3 j), e3 i⟫ * ⟪Φ (e3 k), e3 i⟫) * ⟪Φ (e3 j), L (Φ (e3 k))⟫ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ j : Fin 3, ∑ k : Fin 3,
          ⟪Φ (e3 j), Φ (e3 k)⟫ * ⟪Φ (e3 j), L (Φ (e3 k))⟫ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          congr 1
          simp only [PiLp.inner_apply, Fin.sum_univ_three, e3, EuclideanSpace.single,
            RCLike.inner_apply, conj_trivial]
          simp; ring
    _ = ∑ j : Fin 3, ⟪Φ (e3 j), L (Φ (e3 j))⟫ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [Φ.inner_map_map, e3_inner, if_pos rfl, one_mul]
          · intro k _ hkj
            rw [Φ.inner_map_map, e3_inner, if_neg hkj.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ j) h

private lemma chart_normal_local {K : Set R3} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0_int : (0 : R3) ∈ interior K)
    (Φ_of : frontier K → R3 ≃ₗᵢ[ℝ] R3) (h_of : frontier K → R2 → ℝ)
    (hGC_of : ∀ p : frontier K, GraphChart (frontier K) p.1 (Φ_of p) (h_of p))
    (p : frontier K) :
    let N : frontier K → R3 := fun q => chartSign q.1 (Φ_of q) • Φ_of q (e3 2)
    ∃ (U' : Set R2) (V' : Set R3), IsOpen U' ∧ (0 : R2) ∈ U' ∧ IsOpen V' ∧ p.1 ∈ V' ∧
      (∀ q : frontier K, q.1 ∈ V' →
        proj2 (Φ_of p) p.1 q.1 ∈ U' ∧
        chartPoint p.1 (Φ_of p) (h_of p) (proj2 (Φ_of p) p.1 q.1) = q.1 ∧
        N q = chartSign p.1 (Φ_of p) • nUnit (Φ_of p) (h_of p) (proj2 (Φ_of p) p.1 q.1)) ∧
      (∀ x ∈ U', chartPoint p.1 (Φ_of p) (h_of p) x ∈ frontier K ∩ V') := by
  intro N
  have hN_norm : ∀ q : frontier K, ‖N q‖ = 1 := by
    intro q; dsimp only [N]
    rw [norm_smul, Real.norm_eq_abs, (Φ_of q).norm_map]
    have h1 : ‖e3 2‖ = 1 := by simp [e3]
    rw [h1, mul_one]; unfold chartSign; split_ifs <;> norm_num
  have hN_pos : ∀ q : frontier K, 0 < ⟪(q : R3), N q⟫ := by
    intro q
    have hne := inner_pos_ne_zero_of_graphChart hK_comp hK_conv h0_int q.2 (hGC_of q)
    dsimp only [N]; rw [inner_smul_right]; unfold chartSign
    split_ifs with h
    · linarith
    · have : ⟪(q : R3), Φ_of q (e3 2)⟫ < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      linarith
  obtain ⟨hcd, hh0, hdh0, U, V, hU, h0U, hV, hpV, hSV⟩ := hGC_of p
  set Φ := Φ_of p
  set h := h_of p
  set σ := chartSign p.1 Φ
  have hcp_cont : Continuous (chartPoint p.1 Φ h) := by
    unfold chartPoint; have := hcd.continuous; fun_prop
  have hn_cont : Continuous (nUnit Φ h) := (nUnit_contDiff hcd).continuous
  let posSet : Set R2 := {x : R2 | 0 < ⟪chartPoint p.1 Φ h x, σ • nUnit Φ h x⟫}
  have hpos_open : IsOpen posSet :=
    isOpen_lt continuous_const (hcp_cont.inner (hn_cont.const_smul σ))
  have h0_pos : (0 : R2) ∈ posSet := by
    change 0 < ⟪chartPoint p.1 Φ h 0, σ • nUnit Φ h 0⟫
    rw [show chartPoint p.1 Φ h 0 = p.1 by simp [chartPoint, hh0], nUnit_zero Φ hdh0]
    exact hN_pos p
  let U' : Set R2 := U ∩ posSet
  have hU'_open : IsOpen U' := hU.inter hpos_open
  have h0U' : (0 : R2) ∈ U' := ⟨h0U, h0_pos⟩
  have hproj_cont : Continuous (proj2 Φ p.1) := by
    have : proj2 Φ p.1 = fun y => proj2Lin Φ (y - p.1) := funext (proj2_eq Φ p.1)
    rw [this]; fun_prop
  let V' : Set R3 := V ∩ (proj2 Φ p.1) ⁻¹' U'
  have hV'_open : IsOpen V' := hV.inter (hU'_open.preimage hproj_cont)
  have hpV' : p.1 ∈ V' := ⟨hpV, by
    show proj2 Φ p.1 p.1 ∈ U'
    rw [proj2_eq, sub_self, map_zero]; exact h0U'⟩
  refine ⟨U', V', hU'_open, h0U', hV'_open, hpV', ?_, ?_⟩
  · intro q hqV'
    have hqU' : proj2 Φ p.1 q.1 ∈ U' := hqV'.2
    have hqSV : q.1 ∈ frontier K ∩ V := ⟨q.2, hqV'.1⟩
    rw [hSV] at hqSV
    obtain ⟨x, hxU, hxq⟩ := hqSV
    have hx_eq : proj2 Φ p.1 q.1 = x := by rw [← hxq, proj2_chartPoint]
    refine ⟨hqU', by rw [hx_eq]; exact hxq, ?_⟩
    rw [hx_eq]
    have hxU' : x ∈ U' := hx_eq ▸ hqU'
    have horth : ∀ k : Fin 2, ⟪chartTanVec Φ h x k, N q⟫ = 0 := by
      intro k
      have htan : ⟪chartTanVec Φ h x k, Φ_of q (e3 2)⟫ = 0 := by
        refine tangent_orth_normal_of_graphChart (hGC_of q) (by simp [hxq])
          (hasDerivAt_chartPoint_dir p.1 Φ hcd x k) ?_
        have hcont : ContinuousAt (fun t : ℝ => x + t • e2 k) 0 := by fun_prop
        have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • e2 k ∈ U :=
          hcont.eventually (hU.mem_nhds (by simpa using hxU))
        filter_upwards [hev] with t ht
        have hmem : chartPoint p.1 Φ h (x + t • e2 k) ∈ frontier K ∩ V := by
          rw [hSV]; exact ⟨x + t • e2 k, ht, rfl⟩
        exact hmem.1
      dsimp only [N]
      rw [inner_smul_right, htan, mul_zero]
    have hpm := orth_to_chartTanVecs_eq_pm_nUnit Φ h x (hN_norm q) (horth 0) (horth 1)
    have hqpos : 0 < ⟪q.1, N q⟫ := hN_pos q
    have hxpos : 0 < ⟪q.1, σ • nUnit Φ h x⟫ := by rw [← hxq]; exact hxU'.2
    have hσ_pm : σ = 1 ∨ σ = -1 := by unfold σ chartSign; split_ifs <;> simp
    rcases hpm with h1 | h1 <;> rcases hσ_pm with hs | hs
    · rw [hs, one_smul]; exact h1
    · rw [hs, neg_one_smul, inner_neg_right, ← h1] at hxpos; linarith
    · rw [hs, one_smul] at hxpos; rw [h1, inner_neg_right] at hqpos; linarith
    · rw [hs, neg_one_smul]; exact h1
  · intro x hxU'
    have hmem : chartPoint p.1 Φ h x ∈ frontier K ∩ V := by
      rw [hSV]; exact ⟨x, hxU'.1, rfl⟩
    exact ⟨hmem.1, hmem.2, by show proj2 Φ p.1 (chartPoint p.1 Φ h x) ∈ U'; rw [proj2_chartPoint]; exact hxU'⟩

private lemma continuous_shapeOp_and_normal {K : Set R3} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0_int : (0 : R3) ∈ interior K)
    (Φ_of : frontier K → R3 ≃ₗᵢ[ℝ] R3) (h_of : frontier K → R2 → ℝ)
    (hGC_of : ∀ p : frontier K, GraphChart (frontier K) p.1 (Φ_of p) (h_of p)) :
    Continuous (fun p : frontier K => shapeOpOfChart p.1 (Φ_of p) (h_of p)) ∧
    Continuous (fun p : frontier K => chartSign p.1 (Φ_of p) • Φ_of p (e3 2)) := by
  let N : frontier K → R3 := fun p => chartSign p.1 (Φ_of p) • Φ_of p (e3 2)
  let A : frontier K → (R3 →L[ℝ] R3) := fun p => shapeOpOfChart p.1 (Φ_of p) (h_of p)
  have hN_chart := chart_normal_local hK_comp hK_conv h0_int Φ_of h_of hGC_of
  constructor
  · rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨U', V', hU'_open, _, hV'_open, hpV', hN_V', hU'_V'⟩ := hN_chart p
    set Φ := Φ_of p
    set h := h_of p
    set σ := chartSign p.1 Φ
    have hcd : ContDiff ℝ 2 h := (hGC_of p).1
    have hAq_tan : ∀ (q : frontier K), q.1 ∈ V' → ∀ k : Fin 2,
        let x := proj2 Φ p.1 q.1
        A q (chartTanVec Φ h x k) = σ • fderiv ℝ (nUnit Φ h) x (e2 k) := by
      intro q hqV' k x
      have hxU' : x ∈ U' := (hN_V' q hqV').1
      have hxq : chartPoint p.1 Φ h x = q.1 := (hN_V' q hqV').2.1
      obtain ⟨_, Vq', _, _, hVq'_open, hqVq', hNq_V', _⟩ := hN_chart q
      let γ : ℝ → R3 := fun t => chartPoint p.1 Φ h (x + t • e2 k)
      have hγ0 : γ 0 = q.1 := by simp [γ, hxq]
      have hγd : HasDerivAt γ (chartTanVec Φ h x k) 0 := hasDerivAt_chartPoint_dir p.1 Φ hcd x k
      have hevU' : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • e2 k ∈ U' :=
        (by fun_prop : ContinuousAt (fun t : ℝ => x + t • e2 k) 0).eventually
          (hU'_open.mem_nhds (by simpa using hxU'))
      have hevVq' : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), γ t ∈ Vq' :=
        hγd.continuousAt.eventually (hVq'_open.mem_nhds (hγ0.symm ▸ hqVq'))
      have heq_n : (fun t : ℝ => σ • nUnit Φ h (x + t • e2 k)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => chartSign q.1 (Φ_of q) • nUnit (Φ_of q) (h_of q) (proj2 (Φ_of q) q.1 (γ t)) := by
        filter_upwards [hevU', hevVq'] with t htU' htVq'
        have htF : γ t ∈ frontier K ∩ V' := hU'_V' (x + t • e2 k) htU'
        let qt : frontier K := ⟨γ t, htF.1⟩
        have h1 : N qt = σ • nUnit Φ h (x + t • e2 k) := by
          have := (hN_V' qt htF.2).2.2
          simpa [qt, γ, proj2_chartPoint] using this
        have h2 : N qt = chartSign q.1 (Φ_of q) • nUnit (Φ_of q) (h_of q) (proj2 (Φ_of q) q.1 (γ t)) :=
          (hNq_V' qt htVq').2.2
        exact h1.symm.trans h2
      have hdl : HasDerivAt (fun t : ℝ => σ • nUnit Φ h (x + t • e2 k))
          (σ • fderiv ℝ (nUnit Φ h) x (e2 k)) 0 := by
        have hnd : HasFDerivAt (nUnit Φ h) (fderiv ℝ (nUnit Φ h) x) (x + (0 : ℝ) • e2 k) := by
          simpa using ((nUnit_contDiff hcd).contDiffAt (x := x)).differentiableAt one_ne_zero |>.hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ => x + t • e2 k) (e2 k) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 k)).const_add x
        exact (hnd.comp_hasDerivAt 0 hline).const_smul σ
      have hdr : HasDerivAt
          (fun t : ℝ => chartSign q.1 (Φ_of q) • nUnit (Φ_of q) (h_of q) (proj2 (Φ_of q) q.1 (γ t)))
          (A q (chartTanVec Φ h x k)) 0 := by
        have hGCq := hGC_of q
        have hproj_d : HasDerivAt (fun t => proj2 (Φ_of q) q.1 (γ t))
            (proj2Lin (Φ_of q) (chartTanVec Φ h x k)) 0 := by
          have h1 : HasDerivAt (fun t => γ t - q.1) (chartTanVec Φ h x k) 0 := hγd.sub_const q.1
          exact ((proj2Lin (Φ_of q)).hasFDerivAt.comp_hasDerivAt 0 h1).congr_of_eventuallyEq
            (Eventually.of_forall fun t => (proj2_eq (Φ_of q) q.1 (γ t)).symm)
        have hproj0 : proj2 (Φ_of q) q.1 (γ 0) = 0 := by
          rw [hγ0, proj2_eq, sub_self, map_zero]
        have hndq : HasFDerivAt (nUnit (Φ_of q) (h_of q))
            (fderiv ℝ (nUnit (Φ_of q) (h_of q)) 0) (proj2 (Φ_of q) q.1 (γ 0)) := by
          rw [hproj0]
          exact ((nUnit_contDiff hGCq.1).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
        have hcomp := (hndq.comp_hasDerivAt 0 hproj_d).const_smul (chartSign q.1 (Φ_of q))
        have hAq_eq : A q (chartTanVec Φ h x k) =
            chartSign q.1 (Φ_of q) • fderiv ℝ (nUnit (Φ_of q) (h_of q)) 0
              (proj2Lin (Φ_of q) (chartTanVec Φ h x k)) :=
          shapeOpOfChart_apply q.1 (Φ_of q) hGCq.1 hGCq.2.2.1 _
        rwa [← hAq_eq] at hcomp
      exact (hdr.congr_of_eventuallyEq heq_n).unique hdl
    have hAq_nRaw : ∀ (q : frontier K), q.1 ∈ V' →
        A q (nRaw Φ h (proj2 Φ p.1 q.1)) = 0 := by
      intro q hqV'
      set x := proj2 Φ p.1 q.1
      have hNq : N q = σ • nUnit Φ h x := (hN_V' q hqV').2.2
      have hANq : A q (N q) = 0 := by
        dsimp only [A, N]; rw [map_smul, shapeOpOfChart_apply_e2, smul_zero]
      have hnRaw_eq : nRaw Φ h x = (σ * nDenom h x) • N q := by
        rw [hNq]; unfold nUnit; rw [smul_smul, smul_smul]
        have hσ2 : σ ^ 2 = 1 := chartSign_sq p.1 Φ
        have hsc : σ * nDenom h x * σ * (nDenom h x)⁻¹ = 1 := by
          have hd : nDenom h x ≠ 0 := (nDenom_pos h x).ne'
          calc σ * nDenom h x * σ * (nDenom h x)⁻¹
              = σ ^ 2 * (nDenom h x * (nDenom h x)⁻¹) := by ring
            _ = 1 := by rw [hσ2, mul_inv_cancel₀ hd, mul_one]
        rw [hsc, one_smul]
      rw [hnRaw_eq, map_smul, hANq, smul_zero]
    let D0 : R2 → R3 := fun x => σ • fderiv ℝ (nUnit Φ h) x (e2 0)
    let D1 : R2 → R3 := fun x => σ • fderiv ℝ (nUnit Φ h) x (e2 1)
    let h0f : R2 → ℝ := fun x => fderiv ℝ h x (e2 0)
    let h1f : R2 → ℝ := fun x => fderiv ℝ h x (e2 1)
    let den : R2 → ℝ := fun x => 1 + (h0f x) ^ 2 + (h1f x) ^ 2
    let p0 : R3 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).comp Φ.symm.toContinuousLinearMap
    let p1 : R3 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).comp Φ.symm.toContinuousLinearMap
    let p2 : R3 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).comp Φ.symm.toContinuousLinearMap
    let c2L : R2 → (R3 →L[ℝ] ℝ) := fun x => (den x)⁻¹ • (-(h0f x) • p0 - (h1f x) • p1 + p2)
    let A_loc : R2 → (R3 →L[ℝ] R3) := fun x =>
      (p0 + h0f x • c2L x).smulRight (D0 x) + (p1 + h1f x • c2L x).smulRight (D1 x)
    have hA_loc_eq : ∀ (q : frontier K), q.1 ∈ V' → A q = A_loc (proj2 Φ p.1 q.1) := by
      intro q hqV'
      set x := proj2 Φ p.1 q.1
      ext v
      let w : R3 := Φ.symm v
      let c2 : ℝ := (-(h0f x) * w 0 - h1f x * w 1 + w 2) / den x
      let c0 : ℝ := w 0 + h0f x * c2
      let c1 : ℝ := w 1 + h1f x * c2
      have hdecomp : v = c0 • chartTanVec Φ h x 0 + c1 • chartTanVec Φ h x 1 + c2 • nRaw Φ h x := by
        have hv_eq : v = Φ w := (Φ.apply_symm_apply v).symm
        rw [hv_eq]
        unfold chartTanVec nRaw
        rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
        congr 1
        ext j
        have hden_ne : den x ≠ 0 := by dsimp only [den]; positivity
        match j with
        | 0 => simp [c0, c2, h0f, e3, EuclideanSpace.single]; ring
        | 1 => simp [c1, c2, h1f, e3, EuclideanSpace.single]; ring
        | 2 =>
          simp [e3, EuclideanSpace.single]
          dsimp only [c0, c1, c2, den, h0f, h1f]
          field_simp [hden_ne]
          ring
      conv_lhs => rw [hdecomp]
      rw [map_add, map_add, map_smul, map_smul, map_smul,
        hAq_tan q hqV' 0, hAq_tan q hqV' 1, hAq_nRaw q hqV', smul_zero, add_zero]
      simp only [A_loc, c2L, D0, D1, c0, c1, c2, p0, p1, p2, w,
        _root_.add_apply, ContinuousLinearMap.smulRight_apply,
        _root_.smul_apply, _root_.sub_apply, proj_Φ_apply, smul_eq_mul, div_eq_inv_mul]
      module
    have hD_cont : ∀ k : Fin 2, Continuous (fun x : R2 => σ • fderiv ℝ (nUnit Φ h) x (e2 k)) := by
      intro k
      have hfd : Continuous (fderiv ℝ (nUnit Φ h)) :=
        ((nUnit_contDiff hcd).fderiv_right (m := 0) (by norm_num)).continuous
      exact (hfd.clm_apply continuous_const).const_smul σ
    have hhf_cont : ∀ k : Fin 2, Continuous (fun x : R2 => fderiv ℝ h x (e2 k)) := by
      intro k
      have hfd : Continuous (fderiv ℝ h) := (hcd.fderiv_right (m := 1) (by norm_num)).continuous
      exact hfd.clm_apply continuous_const
    have hden_cont : Continuous den :=
      (continuous_const.add ((hhf_cont 0).pow 2)).add ((hhf_cont 1).pow 2)
    have hc2L_cont : Continuous c2L := by
      refine Continuous.smul (hden_cont.inv₀ fun x => by dsimp only [den]; positivity) ?_
      exact (((hhf_cont 0).neg.smul continuous_const).sub ((hhf_cont 1).smul continuous_const)).add
        continuous_const
    have hsmulRight_cont : ∀ (L : R2 → (R3 →L[ℝ] ℝ)) (v : R2 → R3),
        Continuous L → Continuous v → Continuous (fun x => (L x).smulRight (v x)) := by
      intro L v hL hv
      have : (fun x => (L x).smulRight (v x)) =
          fun x => (ContinuousLinearMap.smulRightL ℝ R3 R3 (L x)) (v x) := funext fun _ => rfl
      rw [this]
      exact ((ContinuousLinearMap.smulRightL ℝ R3 R3).continuous.comp hL).clm_apply hv
    have hAloc_cont : Continuous A_loc :=
      (hsmulRight_cont _ _ (continuous_const.add ((hhf_cont 0).smul hc2L_cont)) (hD_cont 0)).add
        (hsmulRight_cont _ _ (continuous_const.add ((hhf_cont 1).smul hc2L_cont)) (hD_cont 1))
    have hproj_cont : Continuous (fun q : frontier K => proj2 Φ p.1 q.1) := by
      have : (fun q : frontier K => proj2 Φ p.1 q.1) =
          fun q => proj2Lin Φ (q.1 - p.1) := funext fun q => proj2_eq _ _ _
      rw [this]; fun_prop
    refine (hAloc_cont.comp hproj_cont).continuousAt.congr ?_
    have hnhds : {q : frontier K | q.1 ∈ V'} ∈ 𝓝 p :=
      (hV'_open.preimage continuous_subtype_val).mem_nhds hpV'
    filter_upwards [hnhds] with q hq
    exact (hA_loc_eq q hq).symm
  · rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨_, V', _, _, hV'_open, hpV', hN_V', _⟩ := hN_chart p
    have hproj_cont : Continuous (fun q : frontier K => proj2 (Φ_of p) p.1 q.1) := by
      have : (fun q : frontier K => proj2 (Φ_of p) p.1 q.1) =
          fun q => proj2Lin (Φ_of p) (q.1 - p.1) := funext fun q => proj2_eq _ _ _
      rw [this]; fun_prop
    have hnu_cont : Continuous (fun q : frontier K =>
        nUnit (Φ_of p) (h_of p) (proj2 (Φ_of p) p.1 q.1)) :=
      ((nUnit_contDiff (hGC_of p).1).continuous).comp hproj_cont
    have hn_cont : Continuous (fun q : frontier K =>
        chartSign p.1 (Φ_of p) • nUnit (Φ_of p) (h_of p) (proj2 (Φ_of p) p.1 q.1)) :=
      hnu_cont.const_smul (chartSign p.1 (Φ_of p))
    refine hn_cont.continuousAt.congr ?_
    have hnhds : {q : frontier K | q.1 ∈ V'} ∈ 𝓝 p :=
      (hV'_open.preimage continuous_subtype_val).mem_nhds hpV'
    filter_upwards [hnhds] with q hq
    exact (hN_V' q hq).2.2.symm

private lemma isRankOneProj_of_basis_2x2 (P : R3 →L[ℝ] R3) (Φ : R3 ≃ₗᵢ[ℝ] R3)
    {α β γ : ℝ} (hα_add_γ : α + γ = 1) (hαγ : α * γ = β ^ 2)
    (hP0 : P (Φ (e3 0)) = α • Φ (e3 0) + β • Φ (e3 1))
    (hP1 : P (Φ (e3 1)) = β • Φ (e3 0) + γ • Φ (e3 1))
    (hP2 : P (Φ (e3 2)) = 0) :
    IsRankOneProj P := by
  have he_orth : ∀ i j : Fin 3, ⟪Φ (e3 i), Φ (e3 j)⟫ = if i = j then 1 else 0 := fun i j => by
    rw [Φ.inner_map_map, e3_inner]
  have hα_nn : 0 ≤ α := by nlinarith [sq_nonneg β]
  have hγ_nn : 0 ≤ γ := by nlinarith [sq_nonneg β]
  have hex_ab : ∃ r0 r1 : ℝ, r0 ^ 2 = α ∧ r1 ^ 2 = γ ∧ r0 * r1 = β := by
    by_cases hle : γ ≤ α
    · have hα_pos : 0 < α := by linarith
      refine ⟨Real.sqrt α, β / Real.sqrt α, Real.sq_sqrt hα_nn, ?_, ?_⟩
      · rw [div_pow, Real.sq_sqrt hα_nn, ← hαγ]; field_simp [hα_pos.ne']
      · exact mul_div_cancel₀ β (Real.sqrt_pos.mpr hα_pos).ne'
    · push Not at hle
      have hγ_pos : 0 < γ := by linarith
      refine ⟨β / Real.sqrt γ, Real.sqrt γ, ?_, Real.sq_sqrt hγ_nn, ?_⟩
      · rw [div_pow, Real.sq_sqrt hγ_nn, ← hαγ]; field_simp [hγ_pos.ne']
      · exact div_mul_cancel₀ β (Real.sqrt_pos.mpr hγ_pos).ne'
  obtain ⟨r0, r1, hr0, hr1, hr01⟩ := hex_ab
  let u : R3 := r0 • Φ (e3 0) + r1 • Φ (e3 1)
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he_orth]
      norm_num [Fin.ext_iff]
      nlinarith [hr0, hr1, hα_add_γ]
    nlinarith [norm_nonneg u]
  have hPu : ∀ x : R3, P x = ⟪u, x⟫ • u := by
    intro x
    have hx_exp : x = (Φ.symm x) 0 • Φ (e3 0) + (Φ.symm x) 1 • Φ (e3 1) + (Φ.symm x) 2 • Φ (e3 2) := by
      have h1 : Φ.symm x = (Φ.symm x) 0 • e3 0 + (Φ.symm x) 1 • e3 1 + (Φ.symm x) 2 • e3 2 := by
        ext k; fin_cases k <;> simp [e3, EuclideanSpace.single]
      calc x = Φ (Φ.symm x) := (Φ.apply_symm_apply x).symm
        _ = _ := by conv_lhs => rw [h1]; simp only [map_add, map_smul]
    conv_lhs => rw [hx_exp]
    conv_rhs => rw [hx_exp]
    simp only [map_add, map_smul, hP0, hP1, hP2, smul_zero, add_zero, u,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      he_orth, ↓reduceIte, Fin.isValue]
    norm_num [Fin.ext_iff]
    rw [← hr0, ← hr1, ← hr01]
    module
  refine ⟨?_, ?_, u, hu_norm, hPu⟩
  · intro x
    rw [hPu x, hPu (⟪u, x⟫ • u), inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  · intro x y
    rw [hPu x, hPu y, inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm x u]
    ring

private lemma principal_proj_props {K : Set R3} {p : R3}
    {Φ : R3 ≃ₗᵢ[ℝ] R3} {h : R2 → ℝ}
    (hGC : GraphChart (frontier K) p Φ h) (hno_umb : ¬IsUmbilic (frontier K) p) :
    let N : R3 := chartSign p Φ • Φ (e3 2)
    let A : R3 →L[ℝ] R3 := shapeOpOfChart p Φ h
    let trA : ℝ := ∑ i : Fin 3, ⟪e3 i, A (e3 i)⟫
    let trA2 : ℝ := ∑ i : Fin 3, ⟪e3 i, A.comp A (e3 i)⟫
    let disc : ℝ := 2 * trA2 - trA ^ 2
    let Δ : ℝ := Real.sqrt disc
    let lam2 : ℝ := (trA - Δ) / 2
    let P : R3 →L[ℝ] R3 :=
      Δ⁻¹ • (A - lam2 • (ContinuousLinearMap.id ℝ R3 - (innerSL ℝ N).smulRight N))
    0 < disc ∧ IsRankOneProj P ∧ P N = 0 := by
  intro N A trA trA2 disc Δ lam2 P
  set σ := chartSign p Φ
  have hcd : ContDiff ℝ 2 h := hGC.1
  let a : ℝ := (-σ) * iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 0]
  let b : ℝ := (-σ) * iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 1]
  let d : ℝ := (-σ) * iteratedFDeriv ℝ 2 h 0 ![e2 1, e2 1]
  have hsymm_H : iteratedFDeriv ℝ 2 h 0 ![e2 1, e2 0] = iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 1] := by
    have hs := (hcd.contDiffAt (x := (0 : R2))).isSymmSndFDerivAt (by simp)
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hs.eq (e2 1) (e2 0)
  have hA0 : A (Φ (e3 0)) = a • Φ (e3 0) + b • Φ (e3 1) :=
    shapeOpOfChart_apply_e0 p Φ h
  have hA1 : A (Φ (e3 1)) = b • Φ (e3 0) + d • Φ (e3 1) := by
    rw [shapeOpOfChart_apply_e1 p Φ h, hsymm_H]
  have hA2 : A (Φ (e3 2)) = 0 := shapeOpOfChart_apply_e2 p Φ h
  have he_orth : ∀ i j : Fin 3, ⟪Φ (e3 i), Φ (e3 j)⟫ = if i = j then 1 else 0 := fun i j => by
    rw [Φ.inner_map_map, e3_inner]
  have htrA_eq : trA = a + d := by
    dsimp only [trA]
    rw [trace_iso A Φ, Fin.sum_univ_three, hA0, hA1, hA2]
    simp only [inner_add_right, inner_smul_right, inner_zero_right, he_orth]
    norm_num
  have htrA2_eq : trA2 = a ^ 2 + 2 * b ^ 2 + d ^ 2 := by
    dsimp only [trA2]
    rw [trace_iso (A.comp A) Φ, Fin.sum_univ_three]
    simp only [ContinuousLinearMap.comp_apply, hA0, hA1, hA2, map_add, map_smul, map_zero,
      inner_add_right, inner_smul_right, inner_zero_right, he_orth]
    norm_num [Fin.ext_iff]
    ring
  have hdisc_eq : disc = (a - d) ^ 2 + 4 * b ^ 2 := by
    dsimp only [disc]; rw [htrA_eq, htrA2_eq]; ring
  have hdisc_pos : 0 < disc := by
    rw [hdisc_eq]
    by_contra hle
    push Not at hle
    have had : a = d := by nlinarith [sq_nonneg (a - d), sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b]
    apply hno_umb
    have hσ2 : σ ^ 2 = 1 := chartSign_sq p Φ
    refine ⟨Φ, h, hGC, (-σ) * a, fun u v => ?_⟩
    have hu : u = u 0 • e2 0 + u 1 • e2 1 := by
      ext k; fin_cases k <;> simp [e2, EuclideanSpace.single]
    have hv : v = v 0 • e2 0 + v 1 • e2 1 := by
      ext k; fin_cases k <;> simp [e2, EuclideanSpace.single]
    have hH00 : iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 0] = (-σ) * a := by
      dsimp only [a]; linear_combination (-iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 0]) * hσ2
    have hH01 : iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 1] = 0 := by
      have : (-σ) * b = 0 := by rw [hb0, mul_zero]
      dsimp only [b] at this; linear_combination this - iteratedFDeriv ℝ 2 h 0 ![e2 0, e2 1] * hσ2
    have hH11 : iteratedFDeriv ℝ 2 h 0 ![e2 1, e2 1] = (-σ) * a := by
      have h1 : (-σ) * d = iteratedFDeriv ℝ 2 h 0 ![e2 1, e2 1] := by
        dsimp only [d]; linear_combination iteratedFDeriv ℝ 2 h 0 ![e2 1, e2 1] * hσ2
      rw [← had] at h1; exact h1.symm
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    conv_lhs => rw [hu, hv]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hH00 hH01 hH11 hsymm_H
    rw [hsymm_H, hH00, hH01, hH11]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
  have hΔ_sq : Δ ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := by
    dsimp only [Δ]; rw [Real.sq_sqrt hdisc_pos.le, hdisc_eq]
  let α : ℝ := (a - lam2) / Δ
  let β : ℝ := b / Δ
  let γ : ℝ := (d - lam2) / Δ
  have hα_add_γ : α + γ = 1 := by
    dsimp only [α, γ, lam2]; rw [htrA_eq]; field_simp [hΔ_pos.ne']; ring
  have hαγ : α * γ = β ^ 2 := by
    dsimp only [α, β, γ, lam2]; rw [htrA_eq]; field_simp [hΔ_pos.ne']
    nlinarith [hΔ_sq]
  have hP0 : P (Φ (e3 0)) = α • Φ (e3 0) + β • Φ (e3 1) := by
    have hN0 : ⟪N, Φ (e3 0)⟫ = 0 := by
      dsimp only [N]; rw [inner_smul_left, RCLike.conj_to_real, he_orth 2 0]; simp
    simp only [P, _root_.smul_apply, _root_.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      hA0, hN0, zero_smul, smul_sub, smul_add, smul_smul]
    dsimp only [α, β]; rw [div_eq_inv_mul, div_eq_inv_mul]; module
  have hP1 : P (Φ (e3 1)) = β • Φ (e3 0) + γ • Φ (e3 1) := by
    have hN1 : ⟪N, Φ (e3 1)⟫ = 0 := by
      dsimp only [N]; rw [inner_smul_left, RCLike.conj_to_real, he_orth 2 1]; simp
    simp only [P, _root_.smul_apply, _root_.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      hA1, hN1, zero_smul, smul_sub, smul_add, smul_smul]
    dsimp only [β, γ]; rw [div_eq_inv_mul, div_eq_inv_mul]; module
  have hP2 : P (Φ (e3 2)) = 0 := by
    have hN2 : ⟪N, Φ (e3 2)⟫ • N = Φ (e3 2) := by
      dsimp only [N]
      rw [inner_smul_left, RCLike.conj_to_real, he_orth 2 2, if_pos rfl, mul_one, smul_smul]
      have hσ2 : σ ^ 2 = 1 := chartSign_sq p Φ
      rw [show σ * σ = σ ^ 2 by ring, hσ2, one_smul]
    simp [P, hA2, hN2]
  have hPN : P N = 0 := by dsimp only [N]; rw [map_smul, hP2, smul_zero]
  exact ⟨hdisc_pos, isRankOneProj_of_basis_2x2 P Φ hα_add_γ hαγ hP0 hP1 hP2, hPN⟩

private lemma exists_umbilic_of_compact_convex_C2
    (hHairy : ∀ (v : S2 → R3), Continuous v → (∀ u : S2, ‖v u‖ = 1) → (∀ u : S2, ⟪(u : R3), v u⟫ = 0) → False)
    (hLift : ∀ (P : S2 → (R3 →L[ℝ] R3)), Continuous P → (∀ u : S2, IsRankOneProj (P u)) →
      ∃ w : S2 → R3, Continuous w ∧ (∀ u : S2, ‖w u‖ = 1) ∧ (∀ u : S2, P u (w u) = w u))
    {K : Set R3} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0_int : (0 : R3) ∈ interior K)
    (hsmooth : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    ∃ p ∈ frontier K, IsUmbilic (frontier K) p := by
  by_contra hno_umb
  push Not at hno_umb
  choose Φ_of h_of hGC_of using fun p : frontier K => hsmooth p.1 p.2
  let N : frontier K → R3 := fun p => chartSign p.1 (Φ_of p) • Φ_of p (e3 2)
  let A : frontier K → (R3 →L[ℝ] R3) := fun p => shapeOpOfChart p.1 (Φ_of p) (h_of p)
  have hN_pos : ∀ p : frontier K, 0 < ⟪(p : R3), N p⟫ := by
    intro p
    have hne := inner_pos_ne_zero_of_graphChart hK_comp hK_conv h0_int p.2 (hGC_of p)
    dsimp only [N]; rw [inner_smul_right]; unfold chartSign
    split_ifs with h
    · linarith
    · have : ⟪(p : R3), Φ_of p (e3 2)⟫ < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      linarith
  obtain ⟨hA_cont, hN_cont⟩ := continuous_shapeOp_and_normal hK_comp hK_conv h0_int Φ_of h_of hGC_of
  let trA : frontier K → ℝ := fun p => ∑ i : Fin 3, ⟪e3 i, A p (e3 i)⟫
  let trA2 : frontier K → ℝ := fun p => ∑ i : Fin 3, ⟪e3 i, (A p).comp (A p) (e3 i)⟫
  let disc : frontier K → ℝ := fun p => 2 * trA2 p - (trA p) ^ 2
  have htrA_cont : Continuous trA :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.inner (hA_cont.clm_apply continuous_const)
  have htrA2_cont : Continuous trA2 :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.inner (hA_cont.clm_apply (hA_cont.clm_apply continuous_const))
  have hdisc_cont : Continuous disc := (continuous_const.mul htrA2_cont).sub (htrA_cont.pow 2)
  let Δ : frontier K → ℝ := fun p => Real.sqrt (disc p)
  let lam2 : frontier K → ℝ := fun p => (trA p - Δ p) / 2
  let P : frontier K → (R3 →L[ℝ] R3) := fun p =>
    (Δ p)⁻¹ • (A p - lam2 p • (ContinuousLinearMap.id ℝ R3 - (innerSL ℝ (N p)).smulRight (N p)))
  have hP_props : ∀ p : frontier K, 0 < disc p ∧ IsRankOneProj (P p) ∧ P p (N p) = 0 :=
    fun p => principal_proj_props (hGC_of p) (hno_umb p.1 p.2)
  have hP_cont : Continuous P := by
    have hΔ_cont : Continuous Δ := hdisc_cont.sqrt
    have hlam2_cont : Continuous lam2 := (htrA_cont.sub hΔ_cont).div_const 2
    have hN_proj_cont : Continuous (fun p : frontier K => (innerSL ℝ (N p)).smulRight (N p)) := by
      have h1 : Continuous (fun p : frontier K => innerSL ℝ (N p)) :=
        (innerSL ℝ).continuous.comp hN_cont
      have h2 : (fun p : frontier K => (innerSL ℝ (N p)).smulRight (N p)) =
          fun p => (ContinuousLinearMap.smulRightL ℝ R3 R3 (innerSL ℝ (N p))) (N p) := funext fun _ => rfl
      rw [h2]
      exact ((ContinuousLinearMap.smulRightL ℝ R3 R3).continuous.comp h1).clm_apply hN_cont
    refine (hΔ_cont.inv₀ fun p => (Real.sqrt_pos.mpr (hP_props p).1).ne').smul ?_
    exact hA_cont.sub (hlam2_cont.smul (continuous_const.sub hN_proj_cont))
  obtain ⟨r, hr_cont, hr_rad⟩ := radial_homeo hK_comp hK_conv h0_int
  obtain ⟨w, hw_cont, hw_unit, hw_fix⟩ :=
    hLift (P ∘ r) (hP_cont.comp hr_cont) (fun u => (hP_props (r u)).2.1)
  let wT : S2 → R3 := fun u => w u - ⟪w u, (u : R3)⟫ • (u : R3)
  have hdot_cont : Continuous (fun u : S2 => ⟪w u, (u : R3)⟫) :=
    hw_cont.inner continuous_subtype_val
  have hwT_cont : Continuous wT :=
    hw_cont.sub (hdot_cont.smul continuous_subtype_val)
  have hwT_ne : ∀ u : S2, wT u ≠ 0 := by
    intro u h0
    have hw_eq : w u = ⟪w u, (u : R3)⟫ • (u : R3) := sub_eq_zero.mp h0
    have hcoeff_ne : ⟪w u, (u : R3)⟫ ≠ 0 := by
      intro hc; rw [hc, zero_smul] at hw_eq
      have := hw_unit u; rw [hw_eq, norm_zero] at this; norm_num at this
    have horthN : ⟪w u, N (r u)⟫ = 0 := by
      have hsymm := (hP_props (r u)).2.1.2.1 (w u) (N (r u))
      have hw_fix' : P (r u) (w u) = w u := hw_fix u
      rw [hw_fix', (hP_props (r u)).2.2, inner_zero_right] at hsymm
      exact hsymm
    rw [hw_eq, inner_smul_left, RCLike.conj_to_real] at horthN
    have huN : ⟪(u : R3), N (r u)⟫ = 0 := (mul_eq_zero.mp horthN).resolve_left hcoeff_ne
    obtain ⟨ρ, hρ_pos, hru⟩ := hr_rad u
    have hpos := hN_pos (r u)
    rw [hru, inner_smul_left, RCLike.conj_to_real, huN, mul_zero] at hpos
    linarith
  let v : S2 → R3 := fun u => (‖wT u‖)⁻¹ • wT u
  have hv_cont : Continuous v :=
    ((continuous_norm.comp hwT_cont).inv₀ fun u => norm_ne_zero_iff.mpr (hwT_ne u)).smul hwT_cont
  have hv_unit : ∀ u : S2, ‖v u‖ = 1 := by
    intro u
    have hpos : 0 < ‖wT u‖ := norm_pos_iff.mpr (hwT_ne u)
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hv_orth : ∀ u : S2, ⟪(u : R3), v u⟫ = 0 := by
    intro u
    have hu_norm : ‖(u : R3)‖ = 1 := by simp [S2]
    dsimp only [v, wT]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
      one_pow, mul_one, real_inner_comm (w u) (u : R3), sub_self, mul_zero]
  exact hHairy v hv_cont hv_unit hv_orth


end Mod3

end CaratheodoryH1

theorem OMA.solution : OMA.R_wp_caratheodory_conjecture_R1.H1 := by
  intro K hK_comp hK_conv h0_int hsymm hsmooth
  obtain ⟨p, hp, humb⟩ := CaratheodoryH1.exists_umbilic_of_compact_convex_C2
    CaratheodoryH1.hairy_ball_continuous CaratheodoryH1.lift_rankOneProj_sphere
    hK_comp hK_conv h0_int hsmooth
  obtain ⟨hnp, hne, humb_np⟩ := CaratheodoryH1.antipodal_umbilic h0_int hsymm hp humb
  exact ⟨p, hp, -p, hnp, hne, humb, humb_np⟩
