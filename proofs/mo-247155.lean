import OMAStatements.S_mo_247155

-- Problem: what kind of Gaussian matrix models are these?
-- Upstream: formal-conjectures statements/mo-247155.lean:0 (declaration OMA.S_mo_247155.main)
-- Credit: @prathameshnium (agent: Claude Code, model claude-opus-5-5)
-- Proves all five parts: the Cauchy determinant (by row/column reduction and induction), the
-- hyperbolic kernel as a scaled Cauchy matrix, the sinh shift, the damped Gaussian integral and
-- its Abel limit |k|^(-n).

namespace OMA.P_mo_247155

open Matrix MeasureTheory Filter Finset OMA.S_mo_247155
open scoped BigOperators Topology ComplexConjugate

noncomputable section

/-! ## Products over pairs `i < j` -/

lemma pairProduct_succ {K : Type*} [CommMonoid K] {n : ℕ} (a : Fin (n + 1) → Fin (n + 1) → K) :
    pairProduct a = (∏ j : Fin n, a 0 j.succ) * pairProduct (fun i j : Fin n => a i.succ j.succ) := by
  unfold pairProduct
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp [Fin.succ_pos]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_lt_succ_iff]

lemma pairProduct_mul {K : Type*} [CommMonoid K] {n : ℕ} (a b : Fin n → Fin n → K) :
    pairProduct (fun i j => a i j * b i j) = pairProduct a * pairProduct b := by
  unfold pairProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma pairProduct_outer {K : Type*} [CommMonoid K] :
    ∀ {n : ℕ} (f : Fin n → K),
      pairProduct (fun i j : Fin n => f i * f j) = ∏ i, f i ^ (n - 1)
  | 0, f => by simp [pairProduct]
  | n + 1, f => by
    rw [pairProduct_succ, pairProduct_outer (fun i : Fin n => f i.succ), Fin.prod_univ_succ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ, Finset.prod_mul_distrib]
      ac_rfl

/-! ## The Cauchy determinant -/

lemma cauchy_step {K : Type*} [Field K] {n : ℕ} (x y : Fin (n + 1) → K)
    (h : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det =
      (∏ i : Fin n, (x 0 - x i.succ)) * (∏ j : Fin n, (y 0 - y j.succ)) *
        ((x 0 + y 0) * (∏ j : Fin n, (x 0 + y j.succ)) * ∏ i : Fin n, (x i.succ + y 0))⁻¹ *
        (cauchyMatrix (fun i : Fin n => x i.succ) (fun j => y j.succ)).det := by
  set a := x 0 with ha
  set b := y 0 with hb
  -- row operation: subtract row 0 from every other row
  let r : Fin (n + 1) → K := fun i => if i = 0 then 1 else a - x i
  let s : Fin (n + 1) → K := fun j => (a + y j)⁻¹
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j => if i = 0 then 1 else (x i + y j)⁻¹
  have h1 : (cauchyMatrix x y).det = (diagonal r * (M * diagonal s)).det := by
    apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then (0 : K) else 1) 0
      (by simp)
    intro i j
    simp only [cauchyMatrix, of_apply, diagonal_mul, mul_diagonal, r, s, M]
    by_cases hi : i = 0
    · subst hi; simp [ha]
    · simp only [hi, if_false, if_true, one_mul]
      have h0 := h 0 j
      have hij := h i j
      rw [← ha] at h0
      field_simp
      ring
  -- column operation on `M` (as a row operation on its transpose)
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else (x j + b)⁻¹)
    else (if j = 0 then 0 else (x j + y i)⁻¹ - (x j + b)⁻¹)
  have h2 : M.det = E.det := by
    rw [← det_transpose M]
    apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then (0 : K) else 1) 0
      (by simp)
    intro i j
    simp only [transpose_apply, M, E, of_apply]
    by_cases hi : i = 0
    · subst hi; by_cases hj : j = 0 <;> simp [hj, hb]
    · by_cases hj : j = 0 <;> simp [hi, hj]
  let u : Fin n → K := fun j => (x j.succ + b)⁻¹
  let v : Fin n → K := fun i => b - y i.succ
  have h3 : E.det =
      (diagonal v * ((cauchyMatrix (fun i : Fin n => x i.succ) (fun j => y j.succ))ᵀ *
        diagonal u)).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have hz : ∀ i : Fin n, E i.succ 0 = 0 := fun i => by simp [E, Fin.succ_ne_zero]
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have he : E 0 0 = 1 := by simp [E]
    rw [he, Fin.succAbove_zero]
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
    ext i j
    simp only [submatrix_apply, E, of_apply, Fin.succ_ne_zero, if_false, diagonal_mul,
      mul_diagonal, transpose_apply, cauchyMatrix, u, v]
    have h' := h j.succ i.succ
    have h'' := h j.succ 0
    rw [← hb] at h''
    field_simp
    ring
  rw [h1, det_mul, det_mul, det_diagonal, det_diagonal, h2, h3, det_mul, det_mul,
    det_diagonal, det_diagonal, det_transpose]
  simp only [Fin.prod_univ_succ, r, s, u, v, if_true, Fin.succ_ne_zero, if_false, one_mul]
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, ← hb]
  simp only [mul_inv]
  ring

theorem cauchy_det_mul {K : Type*} [Field K] :
    ∀ (n : ℕ) (x y : Fin n → K), (∀ i j, x i + y j ≠ 0) →
      (cauchyMatrix x y).det * (∏ i, ∏ j, (x i + y j)) =
        pairProduct (fun i j => x j - x i) * pairProduct (fun i j => y j - y i)
  | 0, x, y, _ => by simp [pairProduct]
  | n + 1, x, y, h => by
    have ih := cauchy_det_mul n (fun i => x i.succ) (fun j => y j.succ) (fun i j => h _ _)
    rw [cauchy_step x y h, pairProduct_succ, pairProduct_succ]
    simp only [Fin.prod_univ_succ]
    rw [Finset.prod_mul_distrib]
    have hS : (x 0 + y 0) * (∏ j : Fin n, (x 0 + y j.succ)) * ∏ i : Fin n, (x i.succ + y 0) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (h 0 0) ?_) ?_
      · exact Finset.prod_ne_zero_iff.mpr fun j _ => h 0 j.succ
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => h i.succ 0
    have hPQ : (∏ i : Fin n, (x 0 - x i.succ)) * (∏ j : Fin n, (y 0 - y j.succ)) =
        (∏ j : Fin n, (x j.succ - x 0)) * (∏ j : Fin n, (y j.succ - y 0)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by ring
    set S := (x 0 + y 0) * (∏ j : Fin n, (x 0 + y j.succ)) * ∏ i : Fin n, (x i.succ + y 0)
    calc _ = (∏ i : Fin n, (x 0 - x i.succ)) * (∏ j : Fin n, (y 0 - y j.succ)) *
            ((cauchyMatrix (fun i : Fin n => x i.succ) (fun j => y j.succ)).det *
              ∏ i : Fin n, ∏ j : Fin n, (x i.succ + y j.succ)) * (S⁻¹ * S) := by
          simp only [S]; ring
      _ = _ := by rw [inv_mul_cancel₀ hS, ih, hPQ]; ring

theorem cauchy_det {K : Type*} [Field K] (n : ℕ) (x y : Fin n → K) (h : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det =
      pairProduct (fun i j => x j - x i) * pairProduct (fun i j => y j - y i) /
        (∏ i, ∏ j, (x i + y j)) := by
  have hQ : (∏ i, ∏ j, (x i + y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => h i j
  rw [eq_div_iff hQ, cauchy_det_mul n x y h]

/-! ## The hyperbolic kernel -/

theorem hyperbolic (n : ℕ) (μ ν : Fin n → ℝ) :
    hyperbolicRatio μ ν = ((Matrix.of (fun i j => hyperbolicKernel (μ i) (ν j))).det) ^ 2 := by
  unfold hyperbolicRatio
  congr 1
  set e : Fin n → ℝ := fun i => Real.exp (μ i / 2) with he
  set g : Fin n → ℝ := fun j => Real.exp (ν j / 2) with hg
  have epos : ∀ i, 0 < e i := fun i => Real.exp_pos _
  have gpos : ∀ j, 0 < g j := fun j => Real.exp_pos _
  have hs : ∀ (p : Fin n → ℝ) (q : Fin n → ℝ), (∀ i, q i = Real.exp (p i / 2)) → ∀ i j,
      2 * Real.sinh ((p j - p i) / 2) = (q j ^ 2 - q i ^ 2) * ((q i)⁻¹ * (q j)⁻¹) := by
    intro p q hq i j
    rw [Real.sinh_eq, show (p j - p i) / 2 = p j / 2 - p i / 2 by ring, Real.exp_sub,
      neg_sub, Real.exp_sub, ← hq, ← hq]
    have := (hq i ▸ Real.exp_pos _ : 0 < q i).ne'
    have := (hq j ▸ Real.exp_pos _ : 0 < q j).ne'
    field_simp
  have hc : ∀ i j, 2 * Real.cosh ((μ i - ν j) / 2) =
      (e i ^ 2 + g j ^ 2) * ((e i)⁻¹ * (g j)⁻¹) := by
    intro i j
    rw [Real.cosh_eq, show (μ i - ν j) / 2 = μ i / 2 - ν j / 2 by ring, Real.exp_sub,
      neg_sub, Real.exp_sub]
    have := (epos i).ne'
    have := (gpos j).ne'
    simp only [he, hg] at *
    field_simp
  have hk : Matrix.of (fun i j => hyperbolicKernel (μ i) (ν j)) =
      diagonal e * (cauchyMatrix (fun i => e i ^ 2) (fun j => g j ^ 2) * diagonal g) := by
    ext i j
    simp only [of_apply, hyperbolicKernel, diagonal_mul, mul_diagonal, cauchyMatrix]
    rw [hc]
    have := (epos i).ne'
    have := (gpos j).ne'
    field_simp
  rw [hk, det_mul, det_mul, det_diagonal, det_diagonal,
    cauchy_det n _ _ (fun i j => by positivity)]
  simp only [hs μ e (fun _ => rfl), hs ν g (fun _ => rfl), hc]
  rw [pairProduct_mul (fun i j => e j ^ 2 - e i ^ 2) (fun i j => (e i)⁻¹ * (e j)⁻¹),
    pairProduct_mul (fun i j => g j ^ 2 - g i ^ 2) (fun i j => (g i)⁻¹ * (g j)⁻¹),
    pairProduct_outer (fun i => (e i)⁻¹), pairProduct_outer (fun i => (g i)⁻¹)]
  have hB : (∏ i, ∏ j, ((e i ^ 2 + g j ^ 2) * ((e i)⁻¹ * (g j)⁻¹))) =
      (∏ i, ∏ j, (e i ^ 2 + g j ^ 2)) * ((∏ i, e i)⁻¹ ^ n * (∏ j, g j)⁻¹ ^ n) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow, Finset.prod_inv_distrib]
  rw [hB]
  simp only [Finset.prod_pow, Finset.prod_inv_distrib]
  have hPE : (∏ i, e i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (epos i).ne'
  have hPG : (∏ i, g i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (gpos i).ne'
  have hX : (∏ i, ∏ j, (e i ^ 2 + g j ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  cases n with
  | zero => simp [pairProduct]
  | succ m =>
    simp only [Nat.add_sub_cancel]
    generalize (∏ i, e i) = PE at *
    generalize (∏ i, g i) = PG at *
    generalize (∏ i, ∏ j, (e i ^ 2 + g j ^ 2)) = PX at *
    generalize (pairProduct fun i j => e j ^ 2 - e i ^ 2) = X
    generalize (pairProduct fun i j => g j ^ 2 - g i ^ 2) = Y
    obtain ⟨a, rfl⟩ : ∃ a, PE = a⁻¹ := ⟨PE⁻¹, (inv_inv PE).symm⟩
    obtain ⟨c, rfl⟩ : ∃ c, PG = c⁻¹ := ⟨PG⁻¹, (inv_inv PG).symm⟩
    have ha : a ≠ 0 := fun h => hPE (by simp [h])
    have hc' : c ≠ 0 := fun h => hPG (by simp [h])
    simp only [inv_inv]
    field_simp
    ring

/-! ## The sinh shift -/

theorem sinh_shift (μ ν : ℂ) : Complex.sinh ((μ - (ν + (Real.pi : ℂ) * Complex.I)) / 2) =
    -Complex.I * Complex.cosh ((μ - ν) / 2) := by
  rw [show (μ - (ν + (Real.pi : ℂ) * Complex.I)) / 2 =
      (μ - ν) / 2 - ((Real.pi : ℂ) / 2) * Complex.I by ring,
    Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

/-! ## The damped Gaussian -/

lemma sqrt_conj_mul (z : ℂ) (hz : 0 < z.re) :
    z ^ (1 / 2 : ℂ) * (conj z) ^ (1 / 2 : ℂ) = (‖z‖ : ℂ) := by
  have harg : z.arg ≠ Real.pi := by
    intro h; rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
  have hc : (conj z) ^ (1 / 2 : ℂ) = conj (z ^ (1 / 2 : ℂ)) := by
    have := Complex.cpow_conj z (1 / 2 : ℂ) harg
    have h12 : conj (1 / 2 : ℂ) = 1 / 2 := by
      rw [map_div₀, map_one]; exact congrArg (1 / ·) (map_ofNat _ 2)
    rw [h12] at this
    rw [this, Complex.conj_conj]
  rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hn : ‖z ^ (1 / 2 : ℂ)‖ = ‖z‖ ^ (1 / 2 : ℝ) := by
    have := Complex.norm_cpow_real z (1 / 2 : ℝ)
    simpa using this
  rw [hn]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

lemma one_gauss (ε c : ℝ) (hε : 0 < ε) :
    ∫ x : ℝ, Complex.exp (-((ε : ℂ) - (c : ℂ) * Complex.I) * (x : ℂ) ^ 2) / (2 * (Real.pi : ℂ)) =
      (Real.pi / ((ε : ℂ) - (c : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) / (2 * (Real.pi : ℂ)) := by
  rw [integral_div, integral_gaussian_complex]
  simpa using hε

theorem gaussian (n : ℕ) (ε k : ℝ) (hε : 0 < ε) :
    dampedGaussian n ε k =
      ((((4 * Real.pi * Real.sqrt (ε ^ 2 + (k / (4 * Real.pi)) ^ 2))⁻¹) ^ n : ℝ) : ℂ) := by
  unfold dampedGaussian
  rw [show (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) = volume.prod volume from rfl,
    integral_prod_mul (fun v : Fin n → ℝ => ∏ i, dampedOne ε k (v i))
      (fun w : Fin n → ℝ => ∏ j, dampedOne ε (-k) (w j)),
    integral_fin_nat_prod_volume_eq_prod (fun _ x => dampedOne ε k x),
    integral_fin_nat_prod_volume_eq_prod (fun _ x => dampedOne ε (-k) x)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
  push_cast
  congr 1
  set c : ℝ := k / (4 * Real.pi) with hc
  have h1 : ∫ x, dampedOne ε k x =
      (Real.pi / ((ε : ℂ) - (c : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) / (2 * (Real.pi : ℂ)) := by
    unfold dampedOne; rw [← one_gauss ε c hε]
  have h2 : ∫ x, dampedOne ε (-k) x =
      (Real.pi / ((ε : ℂ) - ((-k / (4 * Real.pi) : ℝ) : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) /
        (2 * (Real.pi : ℂ)) := by
    unfold dampedOne; rw [← one_gauss ε _ hε]
  rw [h1, h2]
  set z : ℂ := Real.pi / ((ε : ℂ) - (c : ℂ) * Complex.I) with hz
  have hb : ((ε : ℂ) - (c : ℂ) * Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hzc : (Real.pi / ((ε : ℂ) - ((-k / (4 * Real.pi) : ℝ) : ℂ) * Complex.I)) = conj z := by
    rw [hz, map_div₀, Complex.conj_ofReal]
    congr 1
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, hc]
    push_cast; ring
  have hzre : 0 < z.re := by
    rw [hz, Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    have hns : 0 < Complex.normSq ((ε : ℂ) - (c : ℂ) * Complex.I) := Complex.normSq_pos.mpr hb
    simp only [mul_zero, sub_zero, mul_one, zero_mul, zero_sub] at hns ⊢
    have : 0 < Real.pi * ε / Complex.normSq ((ε : ℂ) - (c : ℂ) * Complex.I) :=
      div_pos (mul_pos Real.pi_pos hε) hns
    have h0 : (0 : ℝ) / Complex.normSq ((ε : ℂ) - (c : ℂ) * Complex.I) = 0 := zero_div _
    linarith [this, h0]
  have hnorm : ‖z‖ = Real.pi / Real.sqrt (ε ^ 2 + c ^ 2) := by
    rw [hz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    congr 1
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp; ring
  rw [hzc, show z ^ (1 / 2 : ℂ) / (2 * (Real.pi : ℂ)) * (conj z ^ (1 / 2 : ℂ) / (2 * (Real.pi : ℂ)))
      = (z ^ (1 / 2 : ℂ) * conj z ^ (1 / 2 : ℂ)) / (2 * (Real.pi : ℂ)) ^ 2 by ring,
    sqrt_conj_mul z hzre, hnorm]
  have hsq : 0 < Real.sqrt (ε ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq' : ((Real.sqrt (ε ^ 2 + c ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
  push_cast
  field_simp
  ring

theorem abel (n : ℕ) (k : ℝ) (hk : k ≠ 0) :
    Tendsto (fun ε => dampedGaussian n ε k) (𝓝[Set.Ioi 0] 0)
      (𝓝 (((|k|⁻¹) ^ n : ℝ) : ℂ)) := by
  set F : ℝ → ℝ := fun ε => ((4 * Real.pi * Real.sqrt (ε ^ 2 + (k / (4 * Real.pi)) ^ 2))⁻¹) ^ n
  have hF0 : F 0 = (|k|⁻¹) ^ n := by
    simp only [F]
    congr 2
    rw [show (0 : ℝ) ^ 2 + (k / (4 * Real.pi)) ^ 2 = (k / (4 * Real.pi)) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
    field_simp
  have hcont : ContinuousAt F 0 := by
    have hne : 4 * Real.pi * Real.sqrt ((0 : ℝ) ^ 2 + (k / (4 * Real.pi)) ^ 2) ≠ 0 := by
      have : 0 < (k / (4 * Real.pi)) ^ 2 := by
        have : k / (4 * Real.pi) ≠ 0 := div_ne_zero hk (by positivity)
        positivity
      have : 0 < Real.sqrt ((0 : ℝ) ^ 2 + (k / (4 * Real.pi)) ^ 2) :=
        Real.sqrt_pos.mpr (by linarith)
      positivity
    have hs : Continuous fun ε : ℝ => 4 * Real.pi * Real.sqrt (ε ^ 2 + (k / (4 * Real.pi)) ^ 2) := by
      fun_prop
    exact (hs.continuousAt.inv₀ hne).pow n
  have ht : Tendsto (fun ε => ((F ε : ℝ) : ℂ)) (𝓝[Set.Ioi 0] 0) (𝓝 ((F 0 : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hcont.tendsto).mono_left nhdsWithin_le_nhds
  rw [hF0] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (gaussian n ε k hε).symm

theorem solution_main : type_of% @OMA.S_mo_247155.main :=
  ⟨fun _ _ n x y h => cauchy_det n x y h, hyperbolic, sinh_shift, gaussian, abel⟩

end

end OMA.P_mo_247155

theorem OMA.solution : type_of% @OMA.S_mo_247155.main := OMA.P_mo_247155.solution_main
