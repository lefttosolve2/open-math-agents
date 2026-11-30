import OMAStatements.S_mo_389690

/-!
Proof for `mo-389690`: operator norm of triangular truncation on symmetric matrices.

We take `B n` to be the symmetric interleaved discrete Hilbert matrix:
  `B n (2a) (2b + 1) = B n (2b + 1) (2a) = 1 / (a - b)` for `a ≠ b`, and `0` otherwise.
Then:
1. `B n` is symmetric, `1 ≤ ‖B n‖` for `n ≥ 4`, and `‖B n‖ ≤ π` for all `n` (via the
   Fourier integral representation of `1 / k` on `[0, 2π]` and Parseval's identity).
2. For the lower-triangular truncation `L` (`j ≤ i`), testing on indicator vectors of
   even/odd indices gives `‖L‖ ≥ H_{m - 1} - 1 ≥ (1 / 4) log n` for `n ≥ 100`, where `m = n / 2`.
3. Row and column `ℓ¹` sums of `L` are bounded by `H_n ≤ 1 + log n`, so Schur's test gives
   `‖L‖ ≤ 2 log n ≤ 2 ‖B n‖ log n` for `n ≥ 100`.
-/

namespace OMA_mo_389690

open scoped Matrix.Norms.L2Operator

private noncomputable def B (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2 then
    1 / (((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ))
  else if i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≠ j.val / 2 then
    1 / (((j.val / 2 : ℕ) : ℝ) - ((i.val / 2 : ℕ) : ℝ))
  else 0

private lemma B_isSymm (n : ℕ) : (B n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, B]
  by_cases h1 : i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2
  · have h2 : ¬ (j.val % 2 = 0 ∧ i.val % 2 = 1 ∧ j.val / 2 ≠ i.val / 2) := by omega
    have h3 : j.val % 2 = 1 ∧ i.val % 2 = 0 ∧ j.val / 2 ≠ i.val / 2 := by omega
    rw [if_pos h1, if_neg h2, if_pos h3]
  · by_cases h2 : i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≠ j.val / 2
    · have h3 : j.val % 2 = 0 ∧ i.val % 2 = 1 ∧ j.val / 2 ≠ i.val / 2 := by omega
      rw [if_neg h1, if_pos h2, if_pos h3]
    · have h3 : ¬ (j.val % 2 = 0 ∧ i.val % 2 = 1 ∧ j.val / 2 ≠ i.val / 2) := by omega
      have h4 : ¬ (j.val % 2 = 1 ∧ i.val % 2 = 0 ∧ j.val / 2 ≠ i.val / 2) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

private lemma norm_euclidean_eq_sqrt {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = Real.sqrt (∑ i : Fin n, (x.ofLp i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma inner_euclidean_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ y ((EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec x.ofLp)) =
      ∑ i : Fin n, ∑ j : Fin n, y.ofLp i * A i j * x.ofLp j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ i : Fin n, A.mulVec x.ofLp i * y.ofLp i = _
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma bilinear_le_l2_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y x : Fin n → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, y i * A i j * x j| ≤
      ‖A‖ * Real.sqrt (∑ i : Fin n, (y i) ^ 2) * Real.sqrt (∑ j : Fin n, (x j) ^ 2) := by
  let y' : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm y
  let x' : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm x
  have h1 : |inner ℝ y' ((EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec x'.ofLp))| ≤
      ‖y'‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec x'.ofLp)‖ :=
    abs_real_inner_le_norm _ _
  have h2 := Matrix.l2_opNorm_mulVec A x'
  have h3 : |inner ℝ y' ((EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec x'.ofLp))| ≤
      ‖A‖ * ‖y'‖ * ‖x'‖ := by
    calc |inner ℝ y' ((EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec x'.ofLp))|
        ≤ ‖y'‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec x'.ofLp)‖ := h1
      _ ≤ ‖y'‖ * (‖A‖ * ‖x'‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖A‖ * ‖y'‖ * ‖x'‖ := by ring
  rwa [inner_euclidean_mulVec, norm_euclidean_eq_sqrt, norm_euclidean_eq_sqrt] at h3

private lemma l2_opNorm_le_of_bilinear {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y x : Fin n → ℝ,
      |∑ i : Fin n, ∑ j : Fin n, y i * A i j * x j| ≤
        M * Real.sqrt (∑ i : Fin n, (y i) ^ 2) * Real.sqrt (∑ j : Fin n, (x j) ^ 2)) :
    ‖A‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  set v : EuclideanSpace ℝ (Fin n) := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A x
  have hv_eq : v = (EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec x.ofLp) := rfl
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]; exact mul_nonneg hM (norm_nonneg x)
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hsq : ‖v‖ ^ 2 ≤ M * ‖v‖ * ‖x‖ := by
      have hinner : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      have hle := h v.ofLp x.ofLp
      rw [← norm_euclidean_eq_sqrt v, ← norm_euclidean_eq_sqrt x] at hle
      have heq : inner ℝ v ((EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec x.ofLp)) =
          ∑ i : Fin n, ∑ j : Fin n, v.ofLp i * A i j * x.ofLp j :=
        inner_euclidean_mulVec A v x
      rw [← hv_eq, hinner] at heq
      rw [← heq] at hle
      exact le_trans (le_abs_self _) hle
    nlinarith

private lemma one_le_norm_B {n : ℕ} (hn : 4 ≤ n) : 1 ≤ ‖B n‖ := by
  let i0 : Fin n := ⟨2, by omega⟩
  let j0 : Fin n := ⟨1, by omega⟩
  let y : Fin n → ℝ := Pi.single i0 1
  let x : Fin n → ℝ := Pi.single j0 1
  have hbil := bilinear_le_l2_opNorm (B n) y x
  have hsum : ∑ i : Fin n, ∑ j : Fin n, y i * B n i j * x j = B n i0 j0 := by
    simp [y, x, Pi.single_apply]
  have hBval : B n i0 j0 = 1 := by
    simp [B, i0, j0]
  have hy : ∑ i : Fin n, (y i) ^ 2 = 1 := by simp [y, Pi.single_apply]
  have hx : ∑ j : Fin n, (x j) ^ 2 = 1 := by simp [x, Pi.single_apply]
  rw [hsum, hBval, hy, hx] at hbil
  simpa using hbil

private lemma integral_exp_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hne : Complex.I * (k : ℂ) ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      exact Int.cast_ne_zero.mpr hk
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (Complex.I * (k : ℂ))) θ :=
        h1.cexp
      simpa [F, mul_div_cancel_right₀ _ hne] using h2.div_const (Complex.I * (k : ℂ))
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp only [F, hexp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma integral_linear_exp_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Real.pi - θ : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then 0 else (2 * Real.pi * Complex.I) / (k : ℂ) := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    let F : ℝ → ℂ := fun θ => ((Real.pi * θ - θ ^ 2 / 2 : ℝ) : ℂ)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F ((Real.pi - θ : ℝ) : ℂ) θ := by
      intro θ _
      have hr : HasDerivAt (fun t : ℝ => Real.pi * t - t ^ 2 / 2) (Real.pi - θ) θ := by
        have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi θ := by
          simpa using (hasDerivAt_id θ).const_mul Real.pi
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) θ θ := by
          simpa using ((hasDerivAt_pow 2 θ).div_const 2)
        exact h1.sub h2
      exact hr.ofReal_comp
    have hint : IntervalIntegrable (fun θ : ℝ => ((Real.pi - θ : ℝ) : ℂ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    push_cast
    ring
  · have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let c : ℂ := Complex.I * (k : ℂ)
    let F : ℝ → ℂ := fun θ =>
      ((Real.pi - θ : ℝ) : ℂ) * Complex.exp (c * (θ : ℂ)) / c +
      Complex.exp (c * (θ : ℂ)) / c ^ 2
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (((Real.pi - θ : ℝ) : ℂ) * Complex.exp (c * (θ : ℂ))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ => ((Real.pi - t : ℝ) : ℂ)) (-1 : ℂ) θ := by
        have hr : HasDerivAt (fun t : ℝ => Real.pi - t) (-1 : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_sub Real.pi
        simpa using hr.ofReal_comp
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (θ : ℂ)) * c) θ := by
        have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
        exact h1.cexp
      have hprod := (hlin.mul hexp).div_const c
      have hterm2 := hexp.div_const (c ^ 2)
      have hc : c ≠ 0 := hne
      exact (hprod.add hterm2).congr_deriv (by field_simp [hc]; ring)
    have hint : IntervalIntegrable
        (fun θ : ℝ => ((Real.pi - θ : ℝ) : ℂ) * Complex.exp (c * (θ : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hkne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hsub : F (2 * Real.pi) - F 0 = (-(2 * Real.pi : ℂ)) / c := by
      simp only [F, hexp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      push_cast
      ring
    rw [hsub]
    dsimp only [c]
    field_simp [hkne, Complex.I_ne_zero]
    exact Complex.I_sq.symm

private lemma parseval_trig {m : ℕ} (u : Fin m → ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ a : Fin m, (u a : ℂ) * Complex.exp (Complex.I * (a.val : ℂ) * (θ : ℂ))‖ ^ 2 =
      2 * Real.pi * ∑ a : Fin m, (u a) ^ 2 := by
  let P : ℝ → ℂ := fun θ => ∑ a : Fin m, (u a : ℂ) * Complex.exp (Complex.I * (a.val : ℂ) * (θ : ℂ))
  have hpoint : ∀ θ : ℝ, ((‖P θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : Fin m, ∑ b : Fin m,
        ((u a * u b : ℝ) : ℂ) * Complex.exp (Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    have hconj : starRingEnd ℂ (P θ) =
        ∑ b : Fin m, (u b : ℂ) * Complex.exp (-(Complex.I * (b.val : ℂ) * (θ : ℂ))) := by
      simp only [P, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 2
      simp [map_mul, Complex.conj_ofReal]
    have hnormSq : ((‖P θ‖ ^ 2 : ℝ) : ℂ) = P θ * starRingEnd ℂ (P θ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnormSq, hconj]
    simp only [P, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hexp : Complex.exp (Complex.I * (a.val : ℂ) * (θ : ℂ)) *
        Complex.exp (-(Complex.I * (b.val : ℂ) * (θ : ℂ))) =
        Complex.exp (Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (u a : ℂ) * Complex.exp (Complex.I * (a.val : ℂ) * (θ : ℂ)) *
          ((u b : ℂ) * Complex.exp (-(Complex.I * (b.val : ℂ) * (θ : ℂ))))
        = ((u a * u b : ℝ) : ℂ) * (Complex.exp (Complex.I * (a.val : ℂ) * (θ : ℂ)) *
            Complex.exp (-(Complex.I * (b.val : ℂ) * (θ : ℂ)))) := by push_cast; ring
      _ = _ := by rw [hexp]
  have hint_c : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖P θ‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi * ∑ a : Fin m, (u a) ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finset_sum]
    · trans ∑ a : Fin m, ∑ b : Fin m,
          ((u a * u b : ℝ) : ℂ) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (θ : ℂ))
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [intervalIntegral.integral_finset_sum]
        · refine Finset.sum_congr rfl fun b _ => ?_
          exact intervalIntegral.integral_const_mul _ _
        · intro b _
          exact (Continuous.intervalIntegrable (by fun_prop) _ _)
      · simp_rw [integral_exp_int]
        have hdiag : ∀ a : Fin m,
            ∑ b : Fin m, ((u a * u b : ℝ) : ℂ) *
              (if ((a.val : ℤ) - (b.val : ℤ)) = 0 then (2 * Real.pi : ℂ) else 0) =
            ((2 * Real.pi : ℂ) * ((u a) ^ 2 : ℂ)) := by
          intro a
          rw [Finset.sum_eq_single a]
          · simp [sq]; ring
          · intro b _ hba
            have hne : (a.val : ℤ) - (b.val : ℤ) ≠ 0 := by
              intro h; apply hba; exact Fin.ext (by omega)
            simp [hne]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        simp_rw [hdiag]
        rw [← Finset.mul_sum]
        push_cast
        rfl
    · intro a _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hre := congrArg Complex.re hint_c
  rw [intervalIntegral.integral_ofReal] at hre
  simpa [Complex.ofReal_re, ← Complex.ofReal_pow] using hre

private lemma hilbert_bilinear_le {m : ℕ} (u v : Fin m → ℝ) :
    |∑ a : Fin m, ∑ b : Fin m,
        u a * (if a = b then (0 : ℝ) else 1 / ((a.val : ℝ) - (b.val : ℝ))) * v b| ≤
      Real.pi * Real.sqrt (∑ a : Fin m, (u a) ^ 2) * Real.sqrt (∑ b : Fin m, (v b) ^ 2) := by
  let S : ℝ := ∑ a : Fin m, ∑ b : Fin m,
    u a * (if a = b then (0 : ℝ) else 1 / ((a.val : ℝ) - (b.val : ℝ))) * v b
  by_cases hu0 : ∑ a : Fin m, (u a) ^ 2 = 0
  · have hu : ∀ a : Fin m, u a = 0 := fun a => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp hu0 a (Finset.mem_univ a)
      exact sq_eq_zero_iff.mp this
    simp [hu, hu0]
  by_cases hv0 : ∑ b : Fin m, (v b) ^ 2 = 0
  · have hv : ∀ b : Fin m, v b = 0 := fun b => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp hv0 b (Finset.mem_univ b)
      exact sq_eq_zero_iff.mp this
    simp [hv, hv0]
  let P : ℝ → ℂ := fun θ => ∑ a : Fin m, (u a : ℂ) * Complex.exp (Complex.I * (a.val : ℂ) * (θ : ℂ))
  let Q : ℝ → ℂ := fun θ => ∑ b : Fin m, (v b : ℂ) * Complex.exp (Complex.I * (b.val : ℂ) * (θ : ℂ))
  have hid : (S : ℂ) * (2 * Real.pi * Complex.I) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.pi - θ : ℝ) : ℂ) * P θ * starRingEnd ℂ (Q θ) := by
    have hpoint : ∀ θ : ℝ, ((Real.pi - θ : ℝ) : ℂ) * P θ * starRingEnd ℂ (Q θ) =
        ∑ a : Fin m, ∑ b : Fin m,
          ((u a * v b : ℝ) : ℂ) *
            (((Real.pi - θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by
      intro θ
      have hconj : starRingEnd ℂ (Q θ) =
          ∑ b : Fin m, (v b : ℂ) * Complex.exp (-(Complex.I * (b.val : ℂ) * (θ : ℂ))) := by
        simp only [Q, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 2; simp [map_mul, Complex.conj_ofReal]
      rw [hconj]
      dsimp only [P]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hexp : Complex.exp (Complex.I * (a.val : ℂ) * (θ : ℂ)) *
          Complex.exp (-(Complex.I * (b.val : ℂ) * (θ : ℂ))) =
          Complex.exp (Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc ((Real.pi - θ : ℝ) : ℂ) * ((u a : ℂ) * Complex.exp (Complex.I * (a.val : ℂ) * (θ : ℂ))) *
            ((v b : ℂ) * Complex.exp (-(Complex.I * (b.val : ℂ) * (θ : ℂ))))
          = ((u a * v b : ℝ) : ℂ) * (((Real.pi - θ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (a.val : ℂ) * (θ : ℂ)) *
                Complex.exp (-(Complex.I * (b.val : ℂ) * (θ : ℂ))))) := by push_cast; ring
        _ = _ := by rw [hexp]
    simp_rw [hpoint]
    symm
    rw [intervalIntegral.integral_finset_sum]
    · trans ∑ a : Fin m, ∑ b : Fin m,
          ((u a * v b : ℝ) : ℂ) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((Real.pi - θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (θ : ℂ))
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [intervalIntegral.integral_finset_sum]
        · refine Finset.sum_congr rfl fun b _ => ?_
          exact intervalIntegral.integral_const_mul _ _
        · intro b _; exact (Continuous.intervalIntegrable (by fun_prop) _ _)
      · simp_rw [integral_linear_exp_int]
        simp only [S, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : a = b
        · subst hab; simp
        · have hne : (a.val : ℤ) - (b.val : ℤ) ≠ 0 := fun h => hab (Fin.ext (by omega))
          simp only [if_neg hab, if_neg hne]
          push_cast
          ring
    · intro a _; exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hA_pos : 0 < Real.sqrt (∑ a : Fin m, (u a) ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hu0))
  have hB_pos : 0 < Real.sqrt (∑ b : Fin m, (v b) ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0))
  set A := Real.sqrt (∑ a : Fin m, (u a) ^ 2)
  set Bv := Real.sqrt (∑ b : Fin m, (v b) ^ 2)
  have hnorm_lhs : ‖(S : ℂ) * (2 * Real.pi * Complex.I)‖ = |S| * (2 * Real.pi) := by
    simp [abs_of_pos hpi_pos]
  have hnorm_le : |S| * (2 * Real.pi) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖((Real.pi - θ : ℝ) : ℂ) * P θ * starRingEnd ℂ (Q θ)‖ := by
    rw [← hnorm_lhs, hid]
    exact intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have hpoint_bound : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖((Real.pi - θ : ℝ) : ℂ) * P θ * starRingEnd ℂ (Q θ)‖ ≤
        Real.pi * ((Bv / A * ‖P θ‖ ^ 2 + A / Bv * ‖Q θ‖ ^ 2) / 2) := by
    intro θ hθ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    have habs : |Real.pi - θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hamgm : ‖P θ‖ * ‖Q θ‖ ≤ (Bv / A * ‖P θ‖ ^ 2 + A / Bv * ‖Q θ‖ ^ 2) / 2 := by
      have hsq : 0 ≤ (Real.sqrt (Bv / A) * ‖P θ‖ - Real.sqrt (A / Bv) * ‖Q θ‖) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt (Bv / A) * Real.sqrt (A / Bv) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : Bv / A * (A / Bv) = 1 := by field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
        rw [this, Real.sqrt_one]
      have hsq1 : (Real.sqrt (Bv / A)) ^ 2 = Bv / A := Real.sq_sqrt (by positivity)
      have hsq2 : (Real.sqrt (A / Bv)) ^ 2 = A / Bv := Real.sq_sqrt (by positivity)
      have ht1 : (Real.sqrt (Bv / A) * ‖P θ‖) ^ 2 = Bv / A * ‖P θ‖ ^ 2 := by rw [mul_pow, hsq1]
      have ht2 : (Real.sqrt (A / Bv) * ‖Q θ‖) ^ 2 = A / Bv * ‖Q θ‖ ^ 2 := by rw [mul_pow, hsq2]
      have htm : Real.sqrt (Bv / A) * ‖P θ‖ * (Real.sqrt (A / Bv) * ‖Q θ‖) = ‖P θ‖ * ‖Q θ‖ := by
        calc Real.sqrt (Bv / A) * ‖P θ‖ * (Real.sqrt (A / Bv) * ‖Q θ‖)
            = (Real.sqrt (Bv / A) * Real.sqrt (A / Bv)) * (‖P θ‖ * ‖Q θ‖) := by ring
          _ = ‖P θ‖ * ‖Q θ‖ := by rw [hmul, one_mul]
      nlinarith [hsq, ht1, ht2, htm]
    calc |Real.pi - θ| * ‖P θ‖ * ‖Q θ‖
        = |Real.pi - θ| * (‖P θ‖ * ‖Q θ‖) := by ring
      _ ≤ Real.pi * (‖P θ‖ * ‖Q θ‖) :=
          mul_le_mul_of_nonneg_right habs (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ Real.pi * ((Bv / A * ‖P θ‖ ^ 2 + A / Bv * ‖Q θ‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hamgm (le_of_lt hpi_pos)
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖((Real.pi - θ : ℝ) : ℂ) * P θ * starRingEnd ℂ (Q θ)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.pi * ((Bv / A * ‖P θ‖ ^ 2 + A / Bv * ‖Q θ‖ ^ 2) / 2) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact hpoint_bound
  have hrhs : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.pi * ((Bv / A * ‖P θ‖ ^ 2 + A / Bv * ‖Q θ‖ ^ 2) / 2) =
      2 * Real.pi ^ 2 * A * Bv := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      parseval_trig u, parseval_trig v]
    have hAsq : ∑ a : Fin m, (u a) ^ 2 = A ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hBsq : ∑ b : Fin m, (v b) ^ 2 = Bv ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [hAsq, hBsq]
    field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
    ring
  have hcomb : |S| * (2 * Real.pi) ≤ 2 * Real.pi ^ 2 * A * Bv := by
    linarith [le_trans hnorm_le hint_le]
  nlinarith

private lemma sum_even_eq {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, if i.val % 2 = 0 then f i else 0) =
      ∑ a : Fin n, if h : 2 * a.val < n then f ⟨2 * a.val, h⟩ else 0 := by
  rw [← Finset.sum_filter]
  have hrhs : (∑ a : Fin n, if h : 2 * a.val < n then f ⟨2 * a.val, h⟩ else 0) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin n => 2 * a.val < n),
        if h : 2 * a.val < n then f ⟨2 * a.val, h⟩ else 0 := by
    symm
    refine Finset.sum_filter_of_ne fun a _ hne => ?_
    by_contra h
    exact hne (dif_neg h)
  rw [hrhs]
  refine Finset.sum_bij (fun i _ => ⟨i.val / 2, by omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have : i₁.val / 2 = i₂.val / 2 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨⟨2 * a.val, ha⟩, by simp, Fin.ext (by simp)⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hlt : 2 * (i.val / 2) < n := by omega
    rw [dif_pos hlt]
    congr 1; exact Fin.ext (by simp; omega)

private lemma sum_odd_eq {n : ℕ} (f : Fin n → ℝ) :
    (∑ j : Fin n, if j.val % 2 = 1 then f j else 0) =
      ∑ b : Fin n, if h : 2 * b.val + 1 < n then f ⟨2 * b.val + 1, h⟩ else 0 := by
  rw [← Finset.sum_filter]
  have hrhs : (∑ b : Fin n, if h : 2 * b.val + 1 < n then f ⟨2 * b.val + 1, h⟩ else 0) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => 2 * b.val + 1 < n),
        if h : 2 * b.val + 1 < n then f ⟨2 * b.val + 1, h⟩ else 0 := by
    symm
    refine Finset.sum_filter_of_ne fun b _ hne => ?_
    by_contra h
    exact hne (dif_neg h)
  rw [hrhs]
  refine Finset.sum_bij (fun j _ => ⟨j.val / 2, by omega⟩) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have : j₁.val / 2 = j₂.val / 2 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨2 * b.val + 1, hb⟩, by simp, Fin.ext (by simp; omega)⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlt : 2 * (j.val / 2) + 1 < n := by omega
    rw [dif_pos hlt]
    congr 1; exact Fin.ext (by simp; omega)

private lemma sum_sq_even_odd {n : ℕ} (f : Fin n → ℝ) :
    (∑ a : Fin n, (if h : 2 * a.val < n then f ⟨2 * a.val, h⟩ else 0) ^ 2) +
    (∑ b : Fin n, (if h : 2 * b.val + 1 < n then f ⟨2 * b.val + 1, h⟩ else 0) ^ 2) =
    ∑ i : Fin n, (f i) ^ 2 := by
  have he : (∑ a : Fin n, (if h : 2 * a.val < n then f ⟨2 * a.val, h⟩ else 0) ^ 2) =
      ∑ i : Fin n, if i.val % 2 = 0 then (f i) ^ 2 else 0 := by
    rw [sum_even_eq (fun i => (f i) ^ 2)]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have ho : (∑ b : Fin n, (if h : 2 * b.val + 1 < n then f ⟨2 * b.val + 1, h⟩ else 0) ^ 2) =
      ∑ i : Fin n, if i.val % 2 = 1 then (f i) ^ 2 else 0 := by
    rw [sum_odd_eq (fun i => (f i) ^ 2)]
    refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  rw [he, ho, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val % 2 = 0
  · have h1 : i.val % 2 ≠ 1 := by omega
    simp [h, h1]
  · have h1 : i.val % 2 = 1 := by omega
    simp [h, h1]

private lemma norm_B_le_pi (n : ℕ) : ‖B n‖ ≤ Real.pi := by
  apply l2_opNorm_le_of_bilinear (B n) (le_of_lt Real.pi_pos)
  intro y x
  let m := n
  let yE : Fin m → ℝ := fun a => if h : 2 * a.val < n then y ⟨2 * a.val, h⟩ else 0
  let yO : Fin m → ℝ := fun a => if h : 2 * a.val + 1 < n then y ⟨2 * a.val + 1, h⟩ else 0
  let xE : Fin m → ℝ := fun a => if h : 2 * a.val < n then x ⟨2 * a.val, h⟩ else 0
  let xO : Fin m → ℝ := fun a => if h : 2 * a.val + 1 < n then x ⟨2 * a.val + 1, h⟩ else 0
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, y i * B n i j * x j =
      (∑ a : Fin m, ∑ b : Fin m,
        yE a * (if a = b then (0 : ℝ) else 1 / ((a.val : ℝ) - (b.val : ℝ))) * xO b) +
      (∑ a : Fin m, ∑ b : Fin m,
        xE a * (if a = b then (0 : ℝ) else 1 / ((a.val : ℝ) - (b.val : ℝ))) * yO b) := by
    have h1 : ∀ i j : Fin n, y i * B n i j * x j =
        (if i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2 then
          y i * (1 / (((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ))) * x j else 0) +
        (if i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≠ j.val / 2 then
          y i * (1 / (((j.val / 2 : ℕ) : ℝ) - ((i.val / 2 : ℕ) : ℝ))) * x j else 0) := by
      intro i j
      simp only [B]
      split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · -- Even i, Odd j
      trans ∑ i : Fin n, ∑ j : Fin n,
          (if i.val % 2 = 0 then
            if j.val % 2 = 1 then
              y i * (if i.val / 2 = j.val / 2 then (0 : ℝ) else
                1 / (((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ))) * x j
            else 0
          else 0)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 1 <;> by_cases hij : i.val / 2 = j.val / 2 <;>
          simp [hi, hj, hij]
      · -- Reindex i = 2a, j = 2b + 1
        have hpull : ∀ i : Fin n,
            (∑ j : Fin n,
              if i.val % 2 = 0 then
                if j.val % 2 = 1 then
                  y i * (if i.val / 2 = j.val / 2 then (0 : ℝ) else
                    1 / (((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ))) * x j
                else 0
              else 0) =
            if i.val % 2 = 0 then
              ∑ j : Fin n,
                if j.val % 2 = 1 then
                  y i * (if i.val / 2 = j.val / 2 then (0 : ℝ) else
                    1 / (((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ))) * x j
                else 0
            else 0 := fun i => by by_cases hi : i.val % 2 = 0 <;> simp [hi]
        simp_rw [hpull]
        rw [sum_even_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : 2 * a.val < n
        · rw [dif_pos ha, sum_odd_eq]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : 2 * b.val + 1 < n
          · simp only [dif_pos hb, yE, xO, dif_pos ha]
            have h1 : 2 * a.val / 2 = a.val := by omega
            have h2 : (2 * b.val + 1) / 2 = b.val := by omega
            simp [h1, h2, Fin.ext_iff]
          · simp [dif_neg hb, xO]
        · simp [dif_neg ha, yE]
    · -- Odd i, Even j (swap i and j)
      rw [Finset.sum_comm]
      trans ∑ j : Fin n, ∑ i : Fin n,
          (if j.val % 2 = 0 then
            if i.val % 2 = 1 then
              x j * (if j.val / 2 = i.val / 2 then (0 : ℝ) else
                1 / (((j.val / 2 : ℕ) : ℝ) - ((i.val / 2 : ℕ) : ℝ))) * y i
            else 0
          else 0)
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases hj : j.val % 2 = 0 <;> by_cases hi : i.val % 2 = 1 <;> by_cases hij : j.val / 2 = i.val / 2
        all_goals
          try (have hne : i.val / 2 ≠ j.val / 2 := Ne.symm hij; simp [hj, hi, hij, hne]; ring; done)
          try simp [hj, hi, hij]
      · have hpull : ∀ j : Fin n,
            (∑ i : Fin n,
              if j.val % 2 = 0 then
                if i.val % 2 = 1 then
                  x j * (if j.val / 2 = i.val / 2 then (0 : ℝ) else
                    1 / (((j.val / 2 : ℕ) : ℝ) - ((i.val / 2 : ℕ) : ℝ))) * y i
                else 0
              else 0) =
            if j.val % 2 = 0 then
              ∑ i : Fin n,
                if i.val % 2 = 1 then
                  x j * (if j.val / 2 = i.val / 2 then (0 : ℝ) else
                    1 / (((j.val / 2 : ℕ) : ℝ) - ((i.val / 2 : ℕ) : ℝ))) * y i
                else 0
            else 0 := fun j => by by_cases hj : j.val % 2 = 0 <;> simp [hj]
        simp_rw [hpull]
        rw [sum_even_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : 2 * a.val < n
        · rw [dif_pos ha, sum_odd_eq]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : 2 * b.val + 1 < n
          · simp only [dif_pos hb, xE, yO, dif_pos ha]
            have h1 : 2 * a.val / 2 = a.val := by omega
            have h2 : (2 * b.val + 1) / 2 = b.val := by omega
            simp [h1, h2, Fin.ext_iff]
          · simp [dif_neg hb, yO]
        · simp [dif_neg ha, xE]
  have hy_split : (∑ a : Fin m, (yE a) ^ 2) + (∑ a : Fin m, (yO a) ^ 2) = ∑ i : Fin n, (y i) ^ 2 :=
    sum_sq_even_odd y
  have hx_split : (∑ a : Fin m, (xE a) ^ 2) + (∑ a : Fin m, (xO a) ^ 2) = ∑ j : Fin n, (x j) ^ 2 :=
    sum_sq_even_odd x
  have hb1 := hilbert_bilinear_le yE xO
  have hb2 := hilbert_bilinear_le xE yO
  have hcs :
      Real.sqrt (∑ a : Fin m, (yE a) ^ 2) * Real.sqrt (∑ b : Fin m, (xO b) ^ 2) +
      Real.sqrt (∑ a : Fin m, (xE a) ^ 2) * Real.sqrt (∑ b : Fin m, (yO b) ^ 2) ≤
      Real.sqrt (∑ i : Fin n, (y i) ^ 2) * Real.sqrt (∑ j : Fin n, (x j) ^ 2) := by
    have hnonneg : 0 ≤ Real.sqrt (∑ a : Fin m, (yE a) ^ 2) * Real.sqrt (∑ b : Fin m, (xO b) ^ 2) +
        Real.sqrt (∑ a : Fin m, (xE a) ^ 2) * Real.sqrt (∑ b : Fin m, (yO b) ^ 2) := by positivity
    conv_rhs => rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hy_split, ← hx_split]
    have h1 : (Real.sqrt (∑ a : Fin m, (yE a) ^ 2)) ^ 2 = ∑ a : Fin m, (yE a) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : (Real.sqrt (∑ b : Fin m, (xO b) ^ 2)) ^ 2 = ∑ b : Fin m, (xO b) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : (Real.sqrt (∑ a : Fin m, (xE a) ^ 2)) ^ 2 = ∑ a : Fin m, (xE a) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h4 : (Real.sqrt (∑ b : Fin m, (yO b) ^ 2)) ^ 2 = ∑ b : Fin m, (yO b) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (Real.sqrt (∑ a : Fin m, (yE a) ^ 2) * Real.sqrt (∑ a : Fin m, (xE a) ^ 2) -
      Real.sqrt (∑ b : Fin m, (yO b) ^ 2) * Real.sqrt (∑ b : Fin m, (xO b) ^ 2))]
  rw [hsplit]
  calc |_ + _|
      ≤ |_| + |_| := abs_add_le _ _
    _ ≤ Real.pi * Real.sqrt (∑ a : Fin m, (yE a) ^ 2) * Real.sqrt (∑ b : Fin m, (xO b) ^ 2) +
        Real.pi * Real.sqrt (∑ a : Fin m, (xE a) ^ 2) * Real.sqrt (∑ b : Fin m, (yO b) ^ 2) :=
        add_le_add hb1 hb2
    _ = Real.pi * (Real.sqrt (∑ a : Fin m, (yE a) ^ 2) * Real.sqrt (∑ b : Fin m, (xO b) ^ 2) +
        Real.sqrt (∑ a : Fin m, (xE a) ^ 2) * Real.sqrt (∑ b : Fin m, (yO b) ^ 2)) := by ring
    _ ≤ Real.pi * (Real.sqrt (∑ i : Fin n, (y i) ^ 2) * Real.sqrt (∑ j : Fin n, (x j) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (le_of_lt Real.pi_pos)
    _ = _ := by ring

private lemma log_le_harmonic (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ ∑ d ∈ Finset.Ico 1 m, (1 : ℝ) / (d : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [Finset.sum_Ico_succ_top hk1]
      have hstep : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        rw [← Real.log_div (by positivity) (ne_of_gt hkpos)]
        have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
          push_cast; field_simp
        rw [hdiv]
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (k : ℝ))]
      linarith [ih hk1]

private lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hpos : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (ne_of_gt hkpos) (by positivity)] at hlog
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hk1]

private lemma lower_bound_L {n : ℕ} (hn : 100 ≤ n) :
    let L : Matrix (Fin n) (Fin n) ℝ := fun i j => if j ≤ i then B n i j else 0
    (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ ‖L‖ := by
  intro L
  let m : ℕ := n / 2
  have hm_ge : 50 ≤ m := by omega
  let y : Fin n → ℝ := fun i => if i.val % 2 = 0 ∧ i.val / 2 < m then 1 else 0
  let x : Fin n → ℝ := fun j => if j.val % 2 = 1 ∧ j.val / 2 < m then 1 else 0
  have hbil := bilinear_le_l2_opNorm L y x
  have hy_sq : ∑ i : Fin n, (y i) ^ 2 = (m : ℝ) := by
    have h1 : ∀ i : Fin n, (y i) ^ 2 = if i.val % 2 = 0 ∧ i.val / 2 < m then 1 else 0 := fun i => by
      simp only [y]; split_ifs <;> simp
    simp_rw [h1, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun i : Fin n => i.val % 2 = 0 ∧ i.val / 2 < m)).card = m := by
      conv_rhs => rw [← Finset.card_fin m]
      refine Finset.card_bij (fun i hi => ⟨i.val / 2, (Finset.mem_filter.mp hi).2.2⟩) ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have : i₁.val / 2 = i₂.val / 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro a _
        refine ⟨⟨2 * a.val, by omega⟩, by simp, Fin.ext (by simp)⟩
    exact_mod_cast hcard
  have hx_sq : ∑ j : Fin n, (x j) ^ 2 = (m : ℝ) := by
    have h1 : ∀ j : Fin n, (x j) ^ 2 = if j.val % 2 = 1 ∧ j.val / 2 < m then 1 else 0 := fun j => by
      simp only [x]; split_ifs <;> simp
    simp_rw [h1, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun j : Fin n => j.val % 2 = 1 ∧ j.val / 2 < m)).card = m := by
      conv_rhs => rw [← Finset.card_fin m]
      refine Finset.card_bij (fun j hj => ⟨j.val / 2, (Finset.mem_filter.mp hj).2.2⟩) ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have : j₁.val / 2 = j₂.val / 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro b _
        refine ⟨⟨2 * b.val + 1, by omega⟩, by simp; omega, Fin.ext (by simp; omega)⟩
    exact_mod_cast hcard
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, y i * L i j * x j =
      ∑ a : Fin m, ∑ b : Fin m, if b.val < a.val then (1 : ℝ) / ((a.val : ℝ) - (b.val : ℝ)) else 0 := by
    have hrewrite : ∀ i j : Fin n, y i * L i j * x j =
        if (i.val % 2 = 0 ∧ i.val / 2 < m) ∧ (j.val % 2 = 1 ∧ j.val / 2 < m) then
          if j.val / 2 < i.val / 2 then 1 / (((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ)) else 0
        else 0 := by
      intro i j
      by_cases hi : i.val % 2 = 0 ∧ i.val / 2 < m
      · by_cases hj : j.val % 2 = 1 ∧ j.val / 2 < m
        · simp only [y, x, L, B, Fin.le_iff_val_le_val, if_pos hi, if_pos hj, one_mul, mul_one,
            if_pos (And.intro hi hj)]
          by_cases hlt : j.val / 2 < i.val / 2
          · have hle : j.val ≤ i.val := by omega
            have hne : i.val / 2 ≠ j.val / 2 := by omega
            simp [hle, hi.1, hj.1, hne, hlt]
          · simp only [if_neg hlt]
            split_ifs <;> first | rfl | omega
        · simp [y, x, hj]
      · simp [y, x, hi]
    simp_rw [hrewrite]
    have houter : ∀ i : Fin n,
        (∑ j : Fin n,
          if (i.val % 2 = 0 ∧ i.val / 2 < m) ∧ (j.val % 2 = 1 ∧ j.val / 2 < m) then
            if j.val / 2 < i.val / 2 then 1 / (((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ)) else 0
          else 0) =
        if i.val % 2 = 0 ∧ i.val / 2 < m then
          ∑ j : Fin n,
            if j.val % 2 = 1 ∧ j.val / 2 < m then
              if j.val / 2 < i.val / 2 then 1 / (((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ)) else 0
            else 0
        else 0 := fun i => by
      by_cases hi : i.val % 2 = 0 ∧ i.val / 2 < m <;> simp [hi]
    simp_rw [houter]
    rw [← Finset.sum_filter]
    have hinner : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i.val % 2 = 0 ∧ i.val / 2 < m),
        (∑ j : Fin n,
          if j.val % 2 = 1 ∧ j.val / 2 < m then
            if j.val / 2 < i.val / 2 then 1 / (((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ)) else 0
          else 0) =
        ∑ b : Fin m, if b.val < i.val / 2 then 1 / (((i.val / 2 : ℕ) : ℝ) - (b.val : ℝ)) else 0 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj => ⟨j.val / 2, (Finset.mem_filter.mp hj).2.2⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have : j₁.val / 2 = j₂.val / 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro b _
        refine ⟨⟨2 * b.val + 1, by omega⟩, by simp; omega, Fin.ext (by simp; omega)⟩
      · intro j _; rfl
    trans ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val % 2 = 0 ∧ i.val / 2 < m),
        ∑ b : Fin m, if b.val < i.val / 2 then 1 / (((i.val / 2 : ℕ) : ℝ) - (b.val : ℝ)) else 0
    · exact Finset.sum_congr rfl fun i hi => hinner i hi
    · refine Finset.sum_bij (fun i hi => ⟨i.val / 2, (Finset.mem_filter.mp hi).2.2⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have : i₁.val / 2 = i₂.val / 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro a _
        refine ⟨⟨2 * a.val, by omega⟩, by simp, Fin.ext (by simp)⟩
      · intro i _; rfl
  have hdiag_sum :
      (∑ a : Fin m, ∑ b : Fin m, if b.val < a.val then (1 : ℝ) / ((a.val : ℝ) - (b.val : ℝ)) else 0) =
        (m : ℝ) * (∑ d ∈ Finset.Ico 1 m, (1 : ℝ) / (d : ℝ)) - ((m - 1 : ℕ) : ℝ) := by
    have hinner : ∀ a : Fin m,
        (∑ b : Fin m, if b.val < a.val then (1 : ℝ) / ((a.val : ℝ) - (b.val : ℝ)) else 0) =
          ∑ d ∈ Finset.Ico 1 (a.val + 1), (1 : ℝ) / (d : ℝ) := by
      intro a
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun b _ => a.val - b.val) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp only [Finset.mem_Ico]; omega
      · intro b₁ hb₁ b₂ hb₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        exact Fin.ext (by omega)
      · intro d hd
        simp only [Finset.mem_Ico] at hd
        refine ⟨⟨a.val - d, by omega⟩, ?_, by simp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        congr 1
        rw [Nat.cast_sub (le_of_lt hb)]
    simp_rw [hinner]
    have hswap : (∑ a : Fin m, ∑ d ∈ Finset.Ico 1 (a.val + 1), (1 : ℝ) / (d : ℝ)) =
        ∑ d ∈ Finset.Ico 1 m, (((m - d : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ))) := by
      have h1 : ∀ a : Fin m, (∑ d ∈ Finset.Ico 1 (a.val + 1), (1 : ℝ) / (d : ℝ)) =
          ∑ d ∈ Finset.Ico 1 m, if d ≤ a.val then (1 : ℝ) / (d : ℝ) else 0 := by
        intro a
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_Ico] at hd
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun a : Fin m => d ≤ a.val)).card = m - d := by
        rw [← Nat.card_Ico d m]
        refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; simp [Finset.mem_Ico, ha, a.isLt]
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
      exact_mod_cast hcard
    rw [hswap]
    have hterm : ∀ d ∈ Finset.Ico 1 m,
        ((m - d : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) = (m : ℝ) * ((1 : ℝ) / (d : ℝ)) - 1 := by
      intro d hd
      simp only [Finset.mem_Ico] at hd
      rw [Nat.cast_sub (le_of_lt hd.2)]
      have hdpos : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hdpos]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hlog_m : (m : ℝ) * (Real.log (m : ℝ) - 1) ≤ ∑ i : Fin n, ∑ j : Fin n, y i * L i j * x j := by
    rw [hsum_eq, hdiag_sum]
    have hhar := log_le_harmonic m (by omega)
    have hcast : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    nlinarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hL_ge : Real.log (m : ℝ) - 1 ≤ ‖L‖ := by
    rw [hy_sq, hx_sq] at hbil
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
    have hle : (m : ℝ) * (Real.log (m : ℝ) - 1) ≤ ‖L‖ * (m : ℝ) := by
      calc (m : ℝ) * (Real.log (m : ℝ) - 1)
          ≤ ∑ i : Fin n, ∑ j : Fin n, y i * L i j * x j := hlog_m
        _ ≤ |∑ i : Fin n, ∑ j : Fin n, y i * L i j * x j| := le_abs_self _
        _ ≤ ‖L‖ * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := hbil
        _ = ‖L‖ * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = ‖L‖ * (m : ℝ) := by rw [hsq]
    nlinarith
  -- Show (1/4) * log n ≤ log m - 1 for n ≥ 100
  have hlog_cmp : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (m : ℝ) - 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hm_ge_n3 : (n : ℝ) / 3 ≤ (m : ℝ) := by
      have : n ≤ 3 * m := by omega
      have : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
      linarith
    have h1 : Real.log ((n : ℝ) / 3) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hm_ge_n3
    rw [Real.log_div (ne_of_gt hn_pos) (by positivity)] at h1
    -- Need (3/4) * log n ≥ log 3 + 1, i.e., n^3 ≥ (3 * exp 1)^4 < 9^4 = 6561 ≤ 100^3 = 1000000
    have hexp_bound : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog3_1 : Real.log 3 + 1 < Real.log 9 := by
      have h9 : (9 : ℝ) = 3 * 3 := by norm_num
      rw [h9, Real.log_mul (by positivity) (by positivity)]
      have : 1 < Real.log 3 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hexp_bound
      linarith
    have hlog9_n : 4 * Real.log 9 ≤ 3 * Real.log (n : ℝ) := by
      have hpow : (9 : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 := by
        have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [sq_nonneg ((n : ℝ) - 100)]
      have hlogpow := Real.log_le_log (by positivity : (0 : ℝ) < (9 : ℝ) ^ 4) hpow
      rw [Real.log_pow, Real.log_pow] at hlogpow
      push_cast at hlogpow
      linarith
    linarith
  linarith

private lemma upper_bound_L {n : ℕ} (hn : 100 ≤ n) :
    let L : Matrix (Fin n) (Fin n) ℝ := fun i j => if j ≤ i then B n i j else 0
    ‖L‖ ≤ 2 * Real.log (n : ℝ) := by
  intro L
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge_1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  let H : ℝ := 1 + Real.log (n : ℝ)
  have hH_pos : 0 ≤ H := by linarith
  have hrow : ∀ i : Fin n, ∑ j : Fin n, |L i j| ≤ H := by
    intro i
    have hle : ∑ j : Fin n, |L i j| ≤ ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) := by
      have hsupp : ∀ j : Fin n, |L i j| =
          if j.val ≤ i.val ∧ j.val % 2 ≠ i.val % 2 ∧ j.val / 2 ≠ i.val / 2 then
            1 / ((i.val / 2 - j.val / 2 : ℕ) : ℝ)
          else 0 := by
        intro j
        simp only [L, B, Fin.le_iff_val_le_val]
        split_ifs with h1 h2 h3
        all_goals
          try (simp; done)
          try omega
        · have hlt : j.val / 2 < i.val / 2 := by omega
          rw [abs_of_pos]
          · congr 1; rw [Nat.cast_sub (le_of_lt hlt)]
          · have : ((j.val / 2 : ℕ) : ℝ) < ((i.val / 2 : ℕ) : ℝ) := by exact_mod_cast hlt
            positivity
        · have hlt : j.val / 2 < i.val / 2 := by omega
          rw [abs_div, abs_one, abs_sub_comm, abs_of_pos]
          · congr 1; rw [Nat.cast_sub (le_of_lt hlt)]
          · have : ((j.val / 2 : ℕ) : ℝ) < ((i.val / 2 : ℕ) : ℝ) := by exact_mod_cast hlt
            linarith
      simp_rw [hsupp, ← Finset.sum_filter]
      let f : Fin n → ℕ := fun j => i.val / 2 - j.val / 2
      have hsub : (Finset.univ.filter (fun j : Fin n => j.val ≤ i.val ∧ j.val % 2 ≠ i.val % 2 ∧ j.val / 2 ≠ i.val / 2)).image f ⊆ Finset.Icc 1 n := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Icc, f]
        omega
      have hinj : Set.InjOn f (Finset.univ.filter (fun j : Fin n => j.val ≤ i.val ∧ j.val % 2 ≠ i.val % 2 ∧ j.val / 2 ≠ i.val / 2) : Set (Fin n)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        dsimp [f] at heq
        exact Fin.ext (by omega)
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ i.val ∧ j.val % 2 ≠ i.val % 2 ∧ j.val / 2 ≠ i.val / 2),
              (1 : ℝ) / ((i.val / 2 - j.val / 2 : ℕ) : ℝ)
          = ∑ d ∈ (Finset.univ.filter (fun j : Fin n => j.val ≤ i.val ∧ j.val % 2 ≠ i.val % 2 ∧ j.val / 2 ≠ i.val / 2)).image f,
              (1 : ℝ) / (d : ℝ) :=
            (Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (g := f)
              (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    exact le_trans hle (harmonic_le_one_add_log n (by omega))
  have hcol : ∀ j : Fin n, ∑ i : Fin n, |L i j| ≤ H := by
    intro j
    have hle : ∑ i : Fin n, |L i j| ≤ ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) := by
      have hsupp : ∀ i : Fin n, |L i j| =
          if j.val ≤ i.val ∧ j.val % 2 ≠ i.val % 2 ∧ j.val / 2 ≠ i.val / 2 then
            1 / ((i.val / 2 - j.val / 2 : ℕ) : ℝ)
          else 0 := by
        intro i
        simp only [L, B, Fin.le_iff_val_le_val]
        split_ifs with h1 h2 h3
        all_goals
          try (simp; done)
          try omega
        · have hlt : j.val / 2 < i.val / 2 := by omega
          rw [abs_of_pos]
          · congr 1; rw [Nat.cast_sub (le_of_lt hlt)]
          · have : ((j.val / 2 : ℕ) : ℝ) < ((i.val / 2 : ℕ) : ℝ) := by exact_mod_cast hlt
            positivity
        · have hlt : j.val / 2 < i.val / 2 := by omega
          rw [abs_div, abs_one, abs_sub_comm, abs_of_pos]
          · congr 1; rw [Nat.cast_sub (le_of_lt hlt)]
          · have : ((j.val / 2 : ℕ) : ℝ) < ((i.val / 2 : ℕ) : ℝ) := by exact_mod_cast hlt
            linarith
      simp_rw [hsupp, ← Finset.sum_filter]
      let f : Fin n → ℕ := fun i => i.val / 2 - j.val / 2
      have hsub : (Finset.univ.filter (fun i : Fin n => j.val ≤ i.val ∧ j.val % 2 ≠ i.val % 2 ∧ j.val / 2 ≠ i.val / 2)).image f ⊆ Finset.Icc 1 n := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_Icc, f]
        omega
      have hinj : Set.InjOn f (Finset.univ.filter (fun i : Fin n => j.val ≤ i.val ∧ j.val % 2 ≠ i.val % 2 ∧ j.val / 2 ≠ i.val / 2) : Set (Fin n)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        dsimp [f] at heq
        exact Fin.ext (by omega)
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => j.val ≤ i.val ∧ j.val % 2 ≠ i.val % 2 ∧ j.val / 2 ≠ i.val / 2),
              (1 : ℝ) / ((i.val / 2 - j.val / 2 : ℕ) : ℝ)
          = ∑ d ∈ (Finset.univ.filter (fun i : Fin n => j.val ≤ i.val ∧ j.val % 2 ≠ i.val % 2 ∧ j.val / 2 ≠ i.val / 2)).image f,
              (1 : ℝ) / (d : ℝ) :=
            (Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (g := f)
              (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    exact le_trans hle (harmonic_le_one_add_log n (by omega))
  -- Schur's test: ‖L‖ ≤ H ≤ 2 * log n
  have hnorm_H : ‖L‖ ≤ H := by
    apply l2_opNorm_le_of_bilinear L hH_pos
    intro y x
    by_cases hy0 : ∑ i : Fin n, (y i) ^ 2 = 0
    · have hy : ∀ i : Fin n, y i = 0 := fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (y k))).mp hy0 i (Finset.mem_univ i))
      simp [hy, hy0]
    by_cases hx0 : ∑ j : Fin n, (x j) ^ 2 = 0
    · have hx : ∀ j : Fin n, x j = 0 := fun j =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (x k))).mp hx0 j (Finset.mem_univ j))
      simp [hx, hx0]
    set A := Real.sqrt (∑ i : Fin n, (y i) ^ 2)
    set Bv := Real.sqrt (∑ j : Fin n, (x j) ^ 2)
    have hA_pos : 0 < A := Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hy0))
    have hB_pos : 0 < Bv := Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hx0))
    have hAsq : ∑ i : Fin n, (y i) ^ 2 = A ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hBsq : ∑ j : Fin n, (x j) ^ 2 = Bv ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hamgm : ∀ i j : Fin n, |y i * L i j * x j| ≤
        |L i j| * ((Bv / A * (y i) ^ 2 + A / Bv * (x j) ^ 2) / 2) := by
      intro i j
      rw [abs_mul, abs_mul]
      have hsq : 0 ≤ (Real.sqrt (Bv / A) * |y i| - Real.sqrt (A / Bv) * |x j|) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt (Bv / A) * Real.sqrt (A / Bv) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : Bv / A * (A / Bv) = 1 := by field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
        rw [this, Real.sqrt_one]
      have hsq1 : (Real.sqrt (Bv / A)) ^ 2 = Bv / A := Real.sq_sqrt (by positivity)
      have hsq2 : (Real.sqrt (A / Bv)) ^ 2 = A / Bv := Real.sq_sqrt (by positivity)
      have h1 : |y i| * |x j| ≤ (Bv / A * (y i) ^ 2 + A / Bv * (x j) ^ 2) / 2 := by
        have ht1 : (Real.sqrt (Bv / A) * |y i|) ^ 2 = Bv / A * (y i) ^ 2 := by
          rw [mul_pow, hsq1, sq_abs]
        have ht2 : (Real.sqrt (A / Bv) * |x j|) ^ 2 = A / Bv * (x j) ^ 2 := by
          rw [mul_pow, hsq2, sq_abs]
        have htm : Real.sqrt (Bv / A) * |y i| * (Real.sqrt (A / Bv) * |x j|) = |y i| * |x j| := by
          calc Real.sqrt (Bv / A) * |y i| * (Real.sqrt (A / Bv) * |x j|)
              = (Real.sqrt (Bv / A) * Real.sqrt (A / Bv)) * (|y i| * |x j|) := by ring
            _ = |y i| * |x j| := by rw [hmul, one_mul]
        nlinarith [hsq, ht1, ht2, htm]
      calc |y i| * |L i j| * |x j|
          = |L i j| * (|y i| * |x j|) := by ring
        _ ≤ |L i j| * ((Bv / A * (y i) ^ 2 + A / Bv * (x j) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    calc |∑ i : Fin n, ∑ j : Fin n, y i * L i j * x j|
        ≤ ∑ i : Fin n, |∑ j : Fin n, y i * L i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |y i * L i j * x j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |L i j| * ((Bv / A * (y i) ^ 2 + A / Bv * (x j) ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hamgm i j
      _ = (Bv / (2 * A)) * (∑ i : Fin n, (y i) ^ 2 * (∑ j : Fin n, |L i j|)) +
          (A / (2 * Bv)) * (∑ j : Fin n, (x j) ^ 2 * (∑ i : Fin n, |L i j|)) := by
          have h1 : ∀ i j : Fin n, |L i j| * ((Bv / A * (y i) ^ 2 + A / Bv * (x j) ^ 2) / 2) =
              (Bv / (2 * A)) * ((y i) ^ 2 * |L i j|) + (A / (2 * Bv)) * ((x j) ^ 2 * |L i j|) := fun i j => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      _ ≤ (Bv / (2 * A)) * (∑ i : Fin n, (y i) ^ 2 * H) +
          (A / (2 * Bv)) * (∑ j : Fin n, (x j) ^ 2 * H) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)) (by positivity)
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)) (by positivity)
      _ = H * A * Bv := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hAsq, hBsq]
          field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
          ring
  linarith

end OMA_mo_389690

open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_389690.main := by
  refine ⟨OMA_mo_389690.B, OMA_mo_389690.B_isSymm,
    1 / (4 * Real.pi), 2, by positivity, by positivity, 100, ?_⟩
  intro n hn
  dsimp only
  set L : Matrix (Fin n) (Fin n) ℝ := fun i j => if j ≤ i then OMA_mo_389690.B n i j else 0
  have hB_ge : 1 ≤ ‖OMA_mo_389690.B n‖ := OMA_mo_389690.one_le_norm_B (by omega)
  have hB_le : ‖OMA_mo_389690.B n‖ ≤ Real.pi := OMA_mo_389690.norm_B_le_pi n
  have hL_ge : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ ‖L‖ := OMA_mo_389690.lower_bound_L hn
  have hL_le : ‖L‖ ≤ 2 * Real.log (n : ℝ) := OMA_mo_389690.upper_bound_L hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine ⟨by linarith, ?_, ?_⟩
  · have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : 1 / (4 * Real.pi) * ‖OMA_mo_389690.B n‖ ≤ 1 / 4 := by
      have : ‖OMA_mo_389690.B n‖ / (4 * Real.pi) ≤ Real.pi / (4 * Real.pi) :=
        div_le_div_of_nonneg_right hB_le (by positivity)
      have hsimp : Real.pi / (4 * Real.pi) = 1 / 4 := by field_simp [ne_of_gt hpi]
      linarith [show 1 / (4 * Real.pi) * ‖OMA_mo_389690.B n‖ = ‖OMA_mo_389690.B n‖ / (4 * Real.pi) by ring]
    calc 1 / (4 * Real.pi) * ‖OMA_mo_389690.B n‖ * Real.log (n : ℝ)
        ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right h1 hlog_nonneg
      _ ≤ ‖L‖ := hL_ge
  · calc ‖L‖ ≤ 2 * Real.log (n : ℝ) := hL_le
      _ ≤ 2 * ‖OMA_mo_389690.B n‖ * Real.log (n : ℝ) := by
          have : 2 * Real.log (n : ℝ) = 2 * 1 * Real.log (n : ℝ) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg

