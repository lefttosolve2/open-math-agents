import OMAStatements.S_mo_125564

open scoped BigOperators
open OMA.S_mo_125564

private lemma two_mul_cos_ofReal (α β : ℝ) :
    ((2 * Real.cos (α - β) : ℝ) : ℂ) =
      (Complex.exp ((α : ℂ) * Complex.I) ^ 2 + Complex.exp ((β : ℂ) * Complex.I) ^ 2) /
        (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I)) := by
  have hcos : ((2 * Real.cos (α - β) : ℝ) : ℂ) =
      Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((α - β : ℝ) : ℂ) * Complex.I)) := by
    push_cast
    rw [Complex.cos]
    ring
  have h1 : Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) / Complex.exp ((β : ℂ) * Complex.I) := by
    push_cast
    rw [sub_mul, Complex.exp_sub]
  have h2 : Complex.exp (-(((α - β : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((β : ℂ) * Complex.I) / Complex.exp ((α : ℂ) * Complex.I) := by
    rw [Complex.exp_neg, h1, inv_div]
  have hz : Complex.exp ((α : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hw : Complex.exp ((β : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [hcos, h1, h2]
  field_simp [hz, hw]

private lemma two_mul_sin_ofReal (α β : ℝ) :
    ((2 * Real.sin (α - β) : ℝ) : ℂ) =
      -((Complex.exp ((α : ℂ) * Complex.I) ^ 2 - Complex.exp ((β : ℂ) * Complex.I) ^ 2) *
          Complex.I) /
        (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I)) := by
  have hsin : ((2 * Real.sin (α - β) : ℝ) : ℂ) =
      (Complex.exp (-(((α - β : ℝ) : ℂ) * Complex.I)) -
        Complex.exp (((α - β : ℝ) : ℂ) * Complex.I)) * Complex.I := by
    push_cast
    rw [Complex.sin]
    ring
  have h1 : Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) / Complex.exp ((β : ℂ) * Complex.I) := by
    push_cast
    rw [sub_mul, Complex.exp_sub]
  have h2 : Complex.exp (-(((α - β : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((β : ℂ) * Complex.I) / Complex.exp ((α : ℂ) * Complex.I) := by
    rw [Complex.exp_neg, h1, inv_div]
  have hz : Complex.exp ((α : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hw : Complex.exp ((β : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [hsin, h1, h2]
  field_simp [hz, hw]
  ring

private lemma prod_lt_fin2 {α : Type*} [CommMonoid α] (f : Fin 2 → Fin 2 → α) :
    (∏ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2), f p.1 p.2) =
      f 0 1 := by
  have h : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2) = {(0, 1)} := by
    decide
  rw [h, Finset.prod_singleton]

private lemma prod_lt_fin3 {α : Type*} [CommMonoid α] (f : Fin 3 → Fin 3 → α) :
    (∏ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2), f p.1 p.2) =
      f 0 1 * f 0 2 * f 1 2 := by
  have h : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  rw [h]
  simp [Finset.prod_insert, Finset.prod_singleton, mul_assoc]

private lemma cauchy_complex_2 (a b : Fin 2 → ℂ) (hab : ∀ i j, a i + b j ≠ 0) :
    (Matrix.of fun i j : Fin 2 => 1 / (a i + b j)).det =
      -(a 1 - a 0) * (b 0 - b 1) / ∏ p : Fin 2 × Fin 2, (a p.1 + b p.2) := by
  rw [Matrix.det_fin_two, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, Matrix.of_apply]
  have h00 := hab 0 0
  have h01 := hab 0 1
  have h10 := hab 1 0
  have h11 := hab 1 1
  field_simp [h00, h01, h10, h11]
  ring

private lemma cauchy_complex_3 (a b : Fin 3 → ℂ) (hab : ∀ i j, a i + b j ≠ 0) :
    (Matrix.of fun i j : Fin 3 => 1 / (a i + b j)).det =
      -((a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1)) *
        ((b 0 - b 1) * (b 0 - b 2) * (b 1 - b 2)) /
        ∏ p : Fin 3 × Fin 3, (a p.1 + b p.2) := by
  let r : Fin 3 → ℂ := fun i => ∏ j : Fin 3, (a i + b j)
  have hr : ∀ i, r i ≠ 0 := fun i => Finset.prod_ne_zero_iff.mpr fun j _ => hab i j
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => 1 / (a i + b j)
  let B : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j => ∏ k ∈ Finset.univ.erase j, (a i + b k)
  have hmul : Matrix.diagonal r * A = B := by
    ext i j
    simp only [Matrix.diagonal_mul, A, B, Matrix.of_apply]
    have hri : r i = (a i + b j) * ∏ k ∈ Finset.univ.erase j, (a i + b k) :=
      (Finset.mul_prod_erase Finset.univ (fun k => a i + b k) (Finset.mem_univ j)).symm
    rw [hri, mul_one_div, mul_div_cancel_left₀ _ (hab i j)]
  have hdet_mul : (∏ i : Fin 3, r i) * A.det = B.det := by
    rw [← Matrix.det_diagonal, ← Matrix.det_mul, hmul]
  have hB : B.det = -((a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1)) *
      ((b 0 - b 1) * (b 0 - b 2) * (b 1 - b 2)) := by
    rw [Matrix.det_fin_three]
    have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    simp only [B, Matrix.of_apply, h0, h1, h2]
    simp [Finset.prod_insert, Finset.prod_singleton]
    ring
  have hprod : ∏ p : Fin 3 × Fin 3, (a p.1 + b p.2) = ∏ i : Fin 3, r i :=
    Fintype.prod_prod_type (fun p : Fin 3 × Fin 3 => a p.1 + b p.2)
  have hprod_ne : ∏ i : Fin 3, r i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  rw [hprod, ← hB, ← hdet_mul, mul_div_cancel_left₀ _ hprod_ne]

private lemma cauchy_trig_2 : CauchyTrig 2 := by
  intro μ ν hcos
  apply Complex.ofReal_injective
  let z : Fin 2 → ℂ := fun i => Complex.exp ((μ i : ℂ) * Complex.I)
  let w : Fin 2 → ℂ := fun j => Complex.exp ((ν j : ℂ) * Complex.I)
  let a : Fin 2 → ℂ := fun i => z i ^ 2
  let b : Fin 2 → ℂ := fun j => w j ^ 2
  have hz : ∀ i, z i ≠ 0 := fun i => Complex.exp_ne_zero _
  have hw : ∀ j, w j ≠ 0 := fun j => Complex.exp_ne_zero _
  have hcosC : ∀ i j, ((2 * Real.cos (μ i - ν j) : ℝ) : ℂ) = (a i + b j) / (z i * w j) :=
    fun i j => two_mul_cos_ofReal (μ i) (ν j)
  have hab : ∀ i j, a i + b j ≠ 0 := by
    intro i j h0
    have hzero : ((2 * Real.cos (μ i - ν j) : ℝ) : ℂ) = 0 := by
      rw [hcosC i j, h0, zero_div]
    have : 2 * Real.cos (μ i - ν j) = 0 := Complex.ofReal_injective hzero
    exact hcos i j (by linarith)
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j => 1 / ((2 * Real.cos (μ i - ν j) : ℝ) : ℂ)
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => 1 / (a i + b j)
  have hMC : M = Matrix.diagonal z * C * Matrix.diagonal w := by
    ext i j
    simp only [M, C]
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [Matrix.of_apply, hcosC i j, one_div_div]
    field_simp [hab i j, hz i, hw j]
  have hMdet : ((Matrix.of fun i j : Fin 2 => 1 / (2 * Real.cos (μ i - ν j))).det : ℂ) = M.det := by
    change Complex.ofRealHom (Matrix.of fun i j : Fin 2 => 1 / (2 * Real.cos (μ i - ν j))).det = M.det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M]
  have hdet_eval : M.det = (∏ i, z i) * (∏ j, w j) * C.det := by
    rw [hMC, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    ring
  rw [hMdet, hdet_eval, cauchy_complex_2 a b hab]
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod,
    Complex.ofReal_prod]
  rw [prod_lt_fin2 (fun i j => ((2 * Real.sin (μ j - μ i) : ℝ) : ℂ)),
    prod_lt_fin2 (fun i j => ((2 * Real.sin (ν i - ν j) : ℝ) : ℂ))]
  have hsin_mu : ∀ i j, ((2 * Real.sin (μ j - μ i) : ℝ) : ℂ) =
      -((a j - a i) * Complex.I) / (z i * z j) := by
    intro i j
    rw [two_mul_sin_ofReal]
    dsimp [a, z]
    rw [mul_comm (z i) (z j)]
  have hsin_nu : ∀ i j, ((2 * Real.sin (ν i - ν j) : ℝ) : ℂ) =
      -((b i - b j) * Complex.I) / (w i * w j) := by
    intro i j
    exact two_mul_sin_ofReal (ν i) (ν j)
  rw [hsin_mu, hsin_nu]
  have hden_eq : (∏ p : Fin 2 × Fin 2, ((2 * Real.cos (μ p.1 - ν p.2) : ℝ) : ℂ)) =
      (∏ p : Fin 2 × Fin 2, (a p.1 + b p.2)) / ((∏ i, z i) ^ 2 * (∏ j, w j) ^ 2) := by
    simp_rw [hcosC, Fintype.prod_prod_type, Finset.prod_div_distrib, Fin.prod_univ_two]
    have h1 : (z 0 * w 0) * (z 0 * w 1) * ((z 1 * w 0) * (z 1 * w 1)) =
        (z 0 * z 1) ^ 2 * (w 0 * w 1) ^ 2 := by ring
    rw [h1]
  rw [hden_eq, Fin.prod_univ_two, Fin.prod_univ_two]
  have hPab : ∏ p : Fin 2 × Fin 2, (a p.1 + b p.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => hab p.1 p.2
  field_simp [hz 0, hz 1, hw 0, hw 1, hPab]
  rw [Complex.I_sq]
  ring

private lemma cauchy_trig_3 : CauchyTrig 3 := by
  intro μ ν hcos
  apply Complex.ofReal_injective
  let z : Fin 3 → ℂ := fun i => Complex.exp ((μ i : ℂ) * Complex.I)
  let w : Fin 3 → ℂ := fun j => Complex.exp ((ν j : ℂ) * Complex.I)
  let a : Fin 3 → ℂ := fun i => z i ^ 2
  let b : Fin 3 → ℂ := fun j => w j ^ 2
  have hz : ∀ i, z i ≠ 0 := fun i => Complex.exp_ne_zero _
  have hw : ∀ j, w j ≠ 0 := fun j => Complex.exp_ne_zero _
  have hcosC : ∀ i j, ((2 * Real.cos (μ i - ν j) : ℝ) : ℂ) = (a i + b j) / (z i * w j) :=
    fun i j => two_mul_cos_ofReal (μ i) (ν j)
  have hab : ∀ i j, a i + b j ≠ 0 := by
    intro i j h0
    have hzero : ((2 * Real.cos (μ i - ν j) : ℝ) : ℂ) = 0 := by
      rw [hcosC i j, h0, zero_div]
    have : 2 * Real.cos (μ i - ν j) = 0 := Complex.ofReal_injective hzero
    exact hcos i j (by linarith)
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j => 1 / ((2 * Real.cos (μ i - ν j) : ℝ) : ℂ)
  let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => 1 / (a i + b j)
  have hMC : M = Matrix.diagonal z * C * Matrix.diagonal w := by
    ext i j
    simp only [M, C]
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [Matrix.of_apply, hcosC i j, one_div_div]
    field_simp [hab i j, hz i, hw j]
  have hMdet : ((Matrix.of fun i j : Fin 3 => 1 / (2 * Real.cos (μ i - ν j))).det : ℂ) = M.det := by
    change Complex.ofRealHom (Matrix.of fun i j : Fin 3 => 1 / (2 * Real.cos (μ i - ν j))).det = M.det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M]
  have hdet_eval : M.det = (∏ i, z i) * (∏ j, w j) * C.det := by
    rw [hMC, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    ring
  rw [hMdet, hdet_eval, cauchy_complex_3 a b hab]
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod,
    Complex.ofReal_prod]
  rw [prod_lt_fin3 (fun i j => ((2 * Real.sin (μ j - μ i) : ℝ) : ℂ)),
    prod_lt_fin3 (fun i j => ((2 * Real.sin (ν i - ν j) : ℝ) : ℂ))]
  have hsin_mu : ∀ i j, ((2 * Real.sin (μ j - μ i) : ℝ) : ℂ) =
      -((a j - a i) * Complex.I) / (z i * z j) := by
    intro i j
    rw [two_mul_sin_ofReal]
    dsimp [a, z]
    rw [mul_comm (z i) (z j)]
  have hsin_nu : ∀ i j, ((2 * Real.sin (ν i - ν j) : ℝ) : ℂ) =
      -((b i - b j) * Complex.I) / (w i * w j) := by
    intro i j
    exact two_mul_sin_ofReal (ν i) (ν j)
  simp_rw [hsin_mu, hsin_nu]
  have hden_eq : (∏ p : Fin 3 × Fin 3, ((2 * Real.cos (μ p.1 - ν p.2) : ℝ) : ℂ)) =
      (∏ p : Fin 3 × Fin 3, (a p.1 + b p.2)) / ((∏ i, z i) ^ 3 * (∏ j, w j) ^ 3) := by
    simp_rw [hcosC, Fintype.prod_prod_type, Finset.prod_div_distrib, Fin.prod_univ_three]
    have h1 : (z 0 * w 0) * (z 0 * w 1) * (z 0 * w 2) *
        ((z 1 * w 0) * (z 1 * w 1) * (z 1 * w 2)) *
        ((z 2 * w 0) * (z 2 * w 1) * (z 2 * w 2)) =
        (z 0 * z 1 * z 2) ^ 3 * (w 0 * w 1 * w 2) ^ 3 := by ring
    rw [h1]
  rw [hden_eq, Fin.prod_univ_three, Fin.prod_univ_three]
  have hPab : ∏ p : Fin 3 × Fin 3, (a p.1 + b p.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => hab p.1 p.2
  field_simp [hz 0, hz 1, hz 2, hw 0, hw 1, hw 2, hPab]
  have hI6 : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
    _ = (-1) ^ 3 := by rw [Complex.I_sq]
    _ = -1 := by norm_num
  rw [hI6]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_125564.main :=
  ⟨cauchy_trig_2, cauchy_trig_3⟩
