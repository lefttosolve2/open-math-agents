import OMAStatements.S_arxiv_2106_13129

open Matrix BigOperators
/-- The spectral theorem bounds the distance from a trial energy to the spectrum
by the norm of the residual divided by the norm of the trial vector. -/
private theorem near_eigenvalue {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (x : ι → ℂ) (lam ε : ℝ)
    (hε : 0 < ε)
    (h : (∑ i, ‖(A *ᵥ x) i - (lam : ℂ) * x i‖ ^ 2) <
      ε ^ 2 * ∑ i, ‖x i‖ ^ 2) :
    ∃ μ ∈ spectrum ℝ A, |μ - lam| < ε := by
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  let T := A.toEuclideanLin
  let b := hA.eigenvectorBasis
  let w := T y - (lam : ℂ) • y
  have hs : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hy (i : ι) : T (b i) = (hA.eigenvalues i : ℂ) • b i := by
    apply PiLp.ext
    intro j
    exact congrFun (hA.mulVec_eigenvectorBasis i) j
  have coords (i : ι) : (b.repr w) i =
      ((hA.eigenvalues i - lam : ℝ) : ℂ) * (b.repr y) i := by
    simp only [w, OrthonormalBasis.repr_apply_apply, inner_sub_right, inner_smul_right,
      Complex.ofReal_sub, sub_mul]
    rw [← hs, hy, inner_smul_left]
    simp
  have normCoords (v : EuclideanSpace ℂ ι) :
      ‖v‖ ^ 2 = ∑ i, ‖b.repr v i‖ ^ 2 := by
    rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
  by_contra! hn
  have hb : ε ^ 2 * (∑ i, ‖b.repr y i‖ ^ 2) ≤ ∑ i, ‖b.repr w i‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [coords, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have ha := hn _ (hA.eigenvalues_mem_spectrum_real i)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le ha 2) (sq_nonneg _)
  rw [← normCoords, ← normCoords, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hb
  exact (not_le_of_gt h) hb


open OMA.S_arxiv_2106_13129

private theorem chain_hermitian {m l r d : ℕ}
    {L : Matrix (Fin l) (Fin l) ℂ} {R : Matrix (Fin r) (Fin r) ℂ}
    {D B : Matrix (Fin d) (Fin d) ℂ} {E : Matrix (Fin l) (Fin d) ℂ}
    {F : Matrix (Fin d) (Fin r) ℂ} {C : Matrix (Fin l) (Fin r) ℂ}
    (hL : L.IsHermitian) (hR : R.IsHermitian) (hD : D.IsHermitian) :
    (chain m L R D B E F C).IsHermitian := by
  ext a b
  change star (chain m L R D B E F C b a) = _
  rcases a with i | (⟨i, k⟩ | i) <;> rcases b with j | (⟨j, s⟩ | j)
  all_goals simp only [chain, star_add, apply_ite, star_zero, star_star]
  · exact hL.apply i j
  · split <;> simp_all
  · split <;> simp_all
  · split <;> simp_all
  · by_cases hij : i = j
    · subst j
      simp [hD.apply]
    · have hji : j ≠ i := Ne.symm hij
      by_cases hplus : i.val + 1 = j.val <;>
        by_cases hminus : j.val + 1 = i.val <;>
        simp_all [add_comm]
  · split <;> simp_all
  · split <;> simp_all
  · split <;> simp_all
  · exact hR.apply i j

private theorem sum_fin_val {α : Type*} [AddCommMonoid α] {n : ℕ} (k : ℕ) (f : Fin n → α) :
    (∑ j, if j.val = k then f j else 0) =
      if h : k < n then f ⟨k, h⟩ else 0 := by
  split_ifs with h
  · have hf (j : Fin n) : j.val = k ↔ j = ⟨k, h⟩ := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
    simp [hf]
  · have hf (j : Fin n) : j.val ≠ k := fun e => h (e ▸ j.isLt)
    simp [hf]

/-- A Bloch wave on the middle cells, extended by zero on both end blocks. -/
private def truncatedWave {m d l r : ℕ} (z : ℂ) (v : Fin d → ℂ) :
    Vertices m d l r → ℂ
  | .inl _ => 0
  | .inr (.inl (i, j)) => z ^ i.val * v j
  | .inr (.inr _) => 0

private theorem wave_apply_cell {m l r d : ℕ}
    (L : Matrix (Fin l) (Fin l) ℂ) (R : Matrix (Fin r) (Fin r) ℂ)
    (D B : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin l) (Fin d) ℂ)
    (F : Matrix (Fin d) (Fin r) ℂ) (C : Matrix (Fin l) (Fin r) ℂ)
    (z : ℂ) (v : Fin d → ℂ) (i : Fin m) (k : Fin d) :
    (chain m L R D B E F C *ᵥ truncatedWave z v) (.inr (.inl (i,k))) =
      z ^ i.val * (D *ᵥ v) k +
      (if i.val + 1 < m then z ^ (i.val + 1) * (B *ᵥ v) k else 0) +
      (if 0 < i.val then z ^ (i.val - 1) * (Bᴴ *ᵥ v) k else 0) := by
  have hprev (j : Fin m) :
      (j.val + 1 = i.val) ↔ 0 < i.val ∧ j.val = i.val - 1 := by omega
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, chain,
    truncatedWave, mul_zero, Finset.sum_const_zero, add_zero, zero_add, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, ← mul_assoc, conjTranspose_apply]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp_rw [mul_comm _ (z ^ _), mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  rw [show (∑ j : Fin m, if i.val + 1 = j.val then z ^ j.val * ∑ s, B k s * v s else 0) =
      ∑ j : Fin m, if j.val = i.val + 1 then z ^ j.val * ∑ s, B k s * v s else 0 by
        apply Finset.sum_congr rfl; intro j _; by_cases h : i.val + 1 = j.val <;> simp [h, eq_comm (a := j.val)]]
  rw [sum_fin_val]
  by_cases h : 0 < i.val
  · simp [hprev, h, sum_fin_val, show i.val - 1 < m by omega]
  · simp [hprev, h]

private theorem wave_apply_left {m l r d : ℕ}
    (L : Matrix (Fin l) (Fin l) ℂ) (R : Matrix (Fin r) (Fin r) ℂ)
    (D B : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin l) (Fin d) ℂ)
    (F : Matrix (Fin d) (Fin r) ℂ) (C : Matrix (Fin l) (Fin r) ℂ)
    (hm : 0 < m) (z : ℂ) (v : Fin d → ℂ) (i : Fin l) :
    (chain m L R D B E F C *ᵥ truncatedWave z v) (.inl i) = (E *ᵥ v) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, chain,
    truncatedWave, mul_zero, Finset.sum_const_zero, add_zero, zero_add, ite_mul, zero_mul]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_fin_val, dif_pos hm]
  simp

private theorem wave_apply_right {m l r d : ℕ}
    (L : Matrix (Fin l) (Fin l) ℂ) (R : Matrix (Fin r) (Fin r) ℂ)
    (D B : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin l) (Fin d) ℂ)
    (F : Matrix (Fin d) (Fin r) ℂ) (C : Matrix (Fin l) (Fin r) ℂ)
    (hm : 0 < m) (z : ℂ) (v : Fin d → ℂ) (i : Fin r) :
    (chain m L R D B E F C *ᵥ truncatedWave z v) (.inr (.inr i)) =
      z ^ (m - 1) * (Fᴴ *ᵥ v) i := by
  have hlast (j : Fin m) : j.val + 1 = m ↔ j.val = m - 1 := by omega
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, chain,
    truncatedWave, mul_zero, Finset.sum_const_zero, add_zero, zero_add, ite_mul, zero_mul,
    conjTranspose_apply]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero, hlast, sum_fin_val, dif_pos (show m - 1 < m by omega),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem wave_norm {m l r d : ℕ} {z : ℂ} (hz : ‖z‖ = 1) (v : Fin d → ℂ) :
    (∑ i : Vertices m d l r, ‖truncatedWave z v i‖ ^ 2) =
      m * ∑ j, ‖v j‖ ^ 2 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, truncatedWave, norm_pow, hz]

/-- The equation for the infinite periodic chain cancels every term except
the two missing neighbor terms and the two attachments to the end blocks. -/
private theorem wave_residual {m l r d : ℕ}
    (L : Matrix (Fin l) (Fin l) ℂ) (R : Matrix (Fin r) (Fin r) ℂ)
    (D B : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin l) (Fin d) ℂ)
    (F : Matrix (Fin d) (Fin r) ℂ) (C : Matrix (Fin l) (Fin r) ℂ)
    (hm : 2 ≤ m) (z : ℂ) (hz : ‖z‖ = 1) (v : Fin d → ℂ) (a : ℝ)
    (h : ∀ j : Fin d,
      (D *ᵥ v) j + z * (B *ᵥ v) j + z⁻¹ * (Bᴴ *ᵥ v) j = (a : ℂ) * v j) :
    (∑ j : Vertices m d l r, ‖(chain m L R D B E F C *ᵥ truncatedWave z v) j -
        (a : ℂ) * truncatedWave z v j‖ ^ 2) =
      (∑ j, ‖(E *ᵥ v) j‖ ^ 2) + (∑ j, ‖(B *ᵥ v) j‖ ^ 2) +
      (∑ j, ‖(Bᴴ *ᵥ v) j‖ ^ 2) + (∑ j, ‖(Fᴴ *ᵥ v) j‖ ^ 2) := by
  have hm0 : 0 < m := by omega
  have hz0 : z ≠ 0 := by
    intro he
    simp [he] at hz
  have prevPow (i : ℕ) (hi : 0 < i) : z ^ (i - 1) = z ^ i * z⁻¹ := by
    conv_rhs => rw [show i = i - 1 + 1 by omega]
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
  have mid (i : Fin m) (j : Fin d) :
      (chain m L R D B E F C *ᵥ truncatedWave z v) (.inr (.inl (i,j))) -
        (a : ℂ) * truncatedWave (l := l) (r := r) z v (.inr (.inl (i,j))) =
        (if i.val + 1 = m then -(z ^ (i.val + 1) * (B *ᵥ v) j) else 0) +
        (if i.val = 0 then -(z⁻¹ * (Bᴴ *ᵥ v) j) else 0) := by
    rw [wave_apply_cell, truncatedWave]
    have identity := congrArg (fun w : ℂ => z ^ i.val * w) (h j)
    by_cases hl : i.val = 0
    · have hr : (1 : ℕ) < m := by omega
      simp [hl, hr, show (1 : ℕ) ≠ m by omega] at identity ⊢
      linear_combination identity
    · have hi : 0 < i.val := Nat.pos_of_ne_zero hl
      rw [if_pos hi, prevPow _ hi, pow_succ]
      by_cases hr : i.val + 1 < m
      · simp only [if_pos hr, if_neg hl, if_neg (show i.val + 1 ≠ m by omega), add_zero]
        linear_combination identity
      · simp only [if_neg hr, if_neg hl, if_pos (show i.val + 1 = m by omega), add_zero]
        linear_combination identity
  have midnorm (i : Fin m) (j : Fin d) :
      ‖(chain m L R D B E F C *ᵥ truncatedWave z v) (.inr (.inl (i,j))) -
        (a : ℂ) * truncatedWave (l := l) (r := r) z v (.inr (.inl (i,j)))‖ ^ 2 =
        (if i.val + 1 = m then ‖(B *ᵥ v) j‖ ^ 2 else 0) +
        (if i.val = 0 then ‖(Bᴴ *ᵥ v) j‖ ^ 2 else 0) := by
    rw [mid]
    by_cases hi : i.val = 0
    · simp [hi, show (1 : ℕ) ≠ m by omega, norm_inv, hz]
    · by_cases hj : i.val + 1 = m <;>
        simp [hi, hj, norm_pow, hz]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, midnorm]
  simp only [truncatedWave, mul_zero, sub_zero,
    wave_apply_left L R D B E F C hm0,
    wave_apply_right L R D B E F C hm0, norm_mul, norm_pow, hz, one_pow, one_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  simp_rw [Finset.sum_add_distrib, show ∀ i : Fin m, i.val + 1 = m ↔ i.val = m - 1 by
    intro i; omega, sum_fin_val, dif_pos hm0, dif_pos (show m - 1 < m by omega)]
  abel

private theorem wave_spectrum {l r d : ℕ}
    (L : Matrix (Fin l) (Fin l) ℂ) (R : Matrix (Fin r) (Fin r) ℂ)
    (D B : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin l) (Fin d) ℂ)
    (F : Matrix (Fin d) (Fin r) ℂ) (C : Matrix (Fin l) (Fin r) ℂ)
    (hL : L.IsHermitian) (hR : R.IsHermitian) (hD : D.IsHermitian)
    (z : ℂ) (hz : ‖z‖ = 1) (v : Fin d → ℂ) (hv : v ≠ 0) (a eps : ℝ) (heps : 0 < eps)
    (h : ∀ j : Fin d,
      (D *ᵥ v) j + z * (B *ᵥ v) j + z⁻¹ * (Bᴴ *ᵥ v) j = (a : ℂ) * v j) :
    ∃ m μ, μ ∈ spectrum ℝ (chain m L R D B E F C) ∧ |μ - a| < eps := by
  let K := (∑ j, ‖(E *ᵥ v) j‖ ^ 2) + (∑ j, ‖(B *ᵥ v) j‖ ^ 2) +
      (∑ j, ‖(Bᴴ *ᵥ v) j‖ ^ 2) + (∑ j, ‖(Fᴴ *ᵥ v) j‖ ^ 2)
  let N := ∑ j, ‖v j‖ ^ 2
  have hN : 0 < N := by
    have hidx : ∃ j, v j ≠ 0 := by
      by_contra! hh
      exact hv (funext hh)
    obtain ⟨j, hj⟩ := hidx
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
      (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have hp : 0 < eps ^ 2 * N := mul_pos (sq_pos_of_pos heps) hN
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (eps ^ 2 * N))
  let m := n + 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hnm : (n : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show n ≤ m by dsimp [m]; omega)
  have hbound := (div_lt_iff₀ hp).mp (hn.trans_le hnm)
  have happ := near_eigenvalue (chain m L R D B E F C)
    (chain_hermitian hL hR hD) (truncatedWave z v) a eps heps
  rw [wave_residual L R D B E F C hm z hz v a h, wave_norm hz] at happ
  have he := happ (by dsimp [K, N] at hbound; nlinarith only [hbound])
  obtain ⟨μ, hμ, hclose⟩ := he
  exact ⟨m, μ, hμ, hclose⟩

private theorem unit_trace (p : ℝ) (hp : -2 ≤ p) (hq : p ≤ 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z + z⁻¹ = (p : ℂ) := by
  let z : ℂ := ⟨p / 2, Real.sqrt (1 - (p / 2) ^ 2)⟩
  have hrad : 0 ≤ 1 - (p / 2) ^ 2 := by
    have hh := mul_nonneg (show 0 ≤ 2 - p by linarith) (show 0 ≤ 2 + p by linarith)
    nlinarith
  have hn : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    change p / 2 * (p / 2) + Real.sqrt (1 - (p / 2) ^ 2) *
      Real.sqrt (1 - (p / 2) ^ 2) = 1
    rw [show Real.sqrt (1 - (p / 2) ^ 2) * Real.sqrt (1 - (p / 2) ^ 2) =
      1 - (p / 2) ^ 2 by rw [← pow_two, Real.sq_sqrt hrad]]
    ring
  refine ⟨z, ?_, ?_⟩
  · rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg z]
  · rw [Complex.inv_def, hn, inv_one, Complex.ofReal_one, mul_one]
    apply Complex.ext <;> simp [z]

private theorem cubic_end_hermitian : cubicEnd.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cubicEnd, conjTranspose_apply]

private theorem cubic_cell_hermitian : cubicCell.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cubicCell, conjTranspose_apply]

private theorem quartic_left_hermitian : quarticLeft.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarticLeft, conjTranspose_apply]

private theorem quartic_right_hermitian : quarticRight.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarticRight, conjTranspose_apply]

private theorem quartic_cell_hermitian : quarticCell.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarticCell, conjTranspose_apply]

private theorem cubic_band (a eps : ℝ) (ha : Real.sqrt 5 < a) (hb : a < 3)
    (heps : 0 < eps) : ∃ m μ, μ ∈ spectrum ℝ (delta m) ∧ |μ - a| < eps := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have ha1 : 1 < a := by nlinarith [Real.sqrt_nonneg 5]
  have ha2 : 5 < a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a + Real.sqrt 5 by positivity)]
  let p := (a ^ 3 - a ^ 2 - 5 * a + 1) / 2
  have hlo : -2 ≤ p := by
    dsimp [p]
    nlinarith only [mul_pos (sub_pos.mpr ha1) (sub_pos.mpr ha2)]
  have hhi : p ≤ 2 := by
    dsimp [p]
    nlinarith only [mul_nonneg (show 0 ≤ 3 - a by linarith) (sq_nonneg (a + 1))]
  obtain ⟨z, hz, ht⟩ := unit_trace p hlo hhi
  have hz0 : z ≠ 0 := by
    intro e
    simp [e] at hz
  have hzinv := mul_inv_cancel₀ hz0
  have ht' : z + z⁻¹ = ((a : ℂ)^3 - (a : ℂ)^2 - 5 * a + 1) / 2 := by
    exact_mod_cast ht
  have hd : (a : ℂ)^2 - 1 ≠ 0 := by exact_mod_cast (show a ^ 2 - 1 ≠ 0 by linarith)
  let x : ℂ := (2 * a + 2 * z⁻¹) / ((a : ℂ)^2 - 1)
  let y : ℂ := (2 * a + 2 * z) / ((a : ℂ)^2 - 1)
  have hx : (a : ℂ) * x = 2 + z⁻¹ * y := by
    dsimp [x, y]
    field_simp [hd, hz0]
    ring
  have hy : (a : ℂ) * y = 2 + z * x := by
    dsimp [x, y]
    field_simp [hd, hz0]
    ring
  have hxy : x + y = (a : ℂ) - 1 := by
    dsimp [x, y]
    field_simp [hd, hz0]
    linear_combination 2 * z * ht' - 2 * hzinv
  let v : Fin 4 → ℂ := ![x,1,1,y]
  have hv : v ≠ 0 := by
    intro he
    have := congrFun he (1 : Fin 4)
    simp [v] at this
  have hwave (j : Fin 4) :
      (cubicCell *ᵥ v) j + z * (singleEdge 3 0 *ᵥ v) j +
        z⁻¹ * ((singleEdge 3 0)ᴴ *ᵥ v) j = (a : ℂ) * v j := by
    fin_cases j <;>
      simp (disch := decide) [mulVec, dotProduct, Fin.sum_univ_succ, cubicCell, singleEdge, v, conjTranspose_apply]
    · linear_combination -hx
    · linear_combination hxy
    · linear_combination hxy
    · linear_combination -hy
  exact wave_spectrum cubicEnd cubicEnd cubicCell (singleEdge 3 0)
    (singleEdge 4 0) (singleEdge 3 4) (singleEdge 4 4) cubic_end_hermitian
    cubic_end_hermitian cubic_cell_hermitian z hz v hv a eps heps hwave

private theorem quartic_band (a eps : ℝ)
    (ha : (1 < a ∧ a < (Real.sqrt 17 - 1) / 2) ∨ (3 < a ∧ a < 4))
    (heps : 0 < eps) : ∃ m μ, μ ∈ spectrum ℝ (gamma m) ∧ |μ - a| < eps := by
  let s := (Real.sqrt 17 - 1) / 2
  change (1 < a ∧ a < s) ∨ (3 < a ∧ a < 4) at ha
  have hs0 := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  have hs1 : 1 < s := by dsimp [s]; nlinarith [Real.sqrt_nonneg 17]
  have hs3 : s < 3 := by dsimp [s]; nlinarith [Real.sqrt_nonneg 17]
  have hsEq : s ^ 2 + s = 4 := by dsimp [s]; nlinarith
  have ha1 : 1 < a := by rcases ha with h | h <;> linarith [h.1]
  have ha4 : a < 4 := by rcases ha with h | h <;> linarith [h.2]
  have ha3 : a ≠ 3 := by rcases ha with h | h <;> linarith [h.1, h.2]
  have hpoly : 0 < (a - 3) * (a ^ 2 + a - 4) := by
    rcases ha with h | h
    · apply mul_pos_of_neg_of_neg
      · exact sub_neg.mpr (lt_trans h.2 hs3)
      · nlinarith [mul_pos (show 0 < s - a by exact sub_pos.mpr h.2)
          (show 0 < s + a + 1 by linarith)]
    · apply mul_pos (sub_pos.mpr h.1)
      nlinarith [sq_nonneg (a - 3)]
  let p := (a ^ 3 - 2 * a ^ 2 - 7 * a + 4) / 4
  have hlo : -2 ≤ p := by dsimp [p]; nlinarith only [hpoly]
  have hhi : p ≤ 2 := by
    dsimp [p]
    nlinarith only [mul_nonneg (show 0 ≤ 4 - a by linarith) (sq_nonneg (a + 1))]
  obtain ⟨z, hz, ht⟩ := unit_trace p hlo hhi
  have hz0 : z ≠ 0 := by
    intro e
    simp [e] at hz
  have hzinv := mul_inv_cancel₀ hz0
  have ht' : z + z⁻¹ = ((a : ℂ)^3 - 2 * (a : ℂ)^2 - 7 * a + 4) / 4 := by
    exact_mod_cast ht
  have hd : ((a : ℂ) - 1)^2 - 4 ≠ 0 := by
    rw [show ((a : ℂ) - 1)^2 - 4 = ((a : ℂ) - 3) * ((a : ℂ) + 1) by ring]
    apply mul_ne_zero
    · exact sub_ne_zero.mpr (by exact_mod_cast ha3)
    · exact_mod_cast (show a + 1 ≠ 0 by linarith)
  let x : ℂ := ((a : ℂ) - 1 + 2 * z) / (((a : ℂ) - 1)^2 - 4)
  let y : ℂ := (2 + ((a : ℂ) - 1) * z) / (((a : ℂ) - 1)^2 - 4)
  have hx : (a : ℂ) * x = 1 + x + 2 * y := by
    dsimp [x, y]
    field_simp [hd, hz0]
    ring
  have hy : (a : ℂ) * y = 2 * x + y + z := by
    dsimp [x, y]
    field_simp [hd, hz0]
    ring
  have ha' : (a : ℂ) = 2 * x + 2 * z⁻¹ * y := by
    dsimp [x, y]
    field_simp [hd, hz0]
    linear_combination -4 * z * ht' + 4 * hzinv
  let v : Fin 5 → ℂ := ![1,x,x,y,y]
  have hv : v ≠ 0 := by
    intro he
    have := congrFun he (0 : Fin 5)
    simp [v] at this
  let B : Matrix (Fin 5) (Fin 5) ℂ := singleEdge 3 0 + singleEdge 4 0
  have hwave (j : Fin 5) :
      (quarticCell *ᵥ v) j + z * (B *ᵥ v) j +
        z⁻¹ * (Bᴴ *ᵥ v) j = (a : ℂ) * v j := by
    fin_cases j <;>
      simp (disch := decide) [mulVec, dotProduct, Fin.sum_univ_succ, quarticCell, B, singleEdge,
        v, conjTranspose_apply, Matrix.add_apply]
    · linear_combination -ha'
    · linear_combination -hx
    · linear_combination -hx
    · linear_combination -hy
    · linear_combination -hy
  exact wave_spectrum quarticLeft quarticRight quarticCell B
    (singleEdge 3 0 + singleEdge 4 0) (singleEdge 3 0 + singleEdge 4 0)
    (singleEdge 3 0 + singleEdge 4 0) quartic_left_hermitian quartic_right_hermitian
    quartic_cell_hermitian z hz v hv a eps heps hwave

private theorem delta_one : (1 : ℝ) ∈ spectrum ℝ (delta 0) := by
  let a : Fin 5 → ℂ := ![1,1,0,0,-2]
  let v : Vertices 0 4 5 5 → ℂ
    | .inl i => a i
    | .inr (.inl (i, _)) => Fin.elim0 i
    | .inr (.inr i) => a i
  let w : EuclideanSpace ℂ (Vertices 0 4 5 5) := WithLp.toLp 2 v
  have ev : Module.End.HasEigenvector (delta 0).toEuclideanLin 1 w := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, one_smul]
    constructor
    · apply PiLp.ext
      intro i
      change (delta 0 *ᵥ v) i = v i
      rcases i with i | (⟨i, j⟩ | i)
      · fin_cases i <;> simp (disch := decide) [delta, chain, singleEdge, cubicEnd, mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_succ, v, a] <;> norm_num
      · exact Fin.elim0 i
      · fin_cases i <;> simp (disch := decide) [delta, chain, singleEdge, cubicEnd, mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_succ, v, a] <;> norm_num
    · intro eq0
      have eq1 := congrArg (fun y : EuclideanSpace ℂ (Vertices 0 4 5 5) => y (.inl 0)) eq0
      simp [w, v, a] at eq1
  apply spectrum.of_algebraMap_mem ℂ
  rw [map_one, ← Matrix.spectrum_toLpLin 2]
  exact (Module.End.hasEigenvalue_of_hasEigenvector ev).mem_spectrum

private theorem interval_hit (S : Set ℝ) (J : Set ℝ) (hJ : J.OrdConnected)
    {lo a hi : ℝ} (hlo : lo ∈ J) (hhi : hi ∈ J) (ha : lo < a) (hb : a < hi)
    (hits : ∀ eps : ℝ, 0 < eps → ∃ μ ∈ S, |μ - a| < eps) :
    ∃ μ, μ ∈ J ∧ μ ∈ S := by
  let eps := min (a - lo) (hi - a)
  obtain ⟨μ, hμS, hμ⟩ := hits eps (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  have htwo := abs_lt.mp hμ
  have hleft : eps ≤ a - lo := min_le_left _ _
  have hright : eps ≤ hi - a := min_le_right _ _
  exact ⟨μ, hJ.out hlo hhi ⟨by linarith [htwo.1], by linarith [htwo.2]⟩, hμS⟩

private theorem cubic_maximal :
    ∀ J : Set ℝ, J.OrdConnected → Set.Ioc 1 (Real.sqrt 5) ⊂ J →
      ∃ μ, μ ∈ J ∧ μ ∈ (⋃ m, spectrum ℝ (delta m)) := by
  intro J hJ hsub
  obtain ⟨x, hxJ, hx⟩ := Set.exists_of_ssubset hsub
  let s := Real.sqrt 5
  have hsSq : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsN : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 < s := by nlinarith
  have hs3 : s < 3 := by nlinarith
  have hsJ : s ∈ J := hsub.le ⟨hs1, le_rfl⟩
  change ¬ (1 < x ∧ x ≤ s) at hx
  by_cases hxl : x ≤ 1
  · exact ⟨1, hJ.out hxJ hsJ ⟨hxl, hs1.le⟩, Set.mem_iUnion.mpr ⟨0, delta_one⟩⟩
  · have hsx : s < x := by
      by_contra! e
      exact hx ⟨lt_of_not_ge hxl, e⟩
    let a := (s + min x 3) / 2
    have hmin1 : s < min x 3 := lt_min hsx hs3
    have hmin2 : min x 3 ≤ x := min_le_left _ _
    have hmin3 : min x 3 ≤ 3 := min_le_right _ _
    apply interval_hit _ _ hJ hsJ hxJ (a := a) (by dsimp [a]; linarith)
      (by dsimp [a]; linarith)
    intro eps heps
    obtain ⟨m, μ, hμ, hdist⟩ := cubic_band a eps (by dsimp [a]; linarith)
      (by dsimp [a]; linarith) heps
    exact ⟨μ, Set.mem_iUnion.mpr ⟨m, hμ⟩, hdist⟩

private theorem quartic_maximal :
    ∀ J : Set ℝ, J.OrdConnected → Set.Icc ((Real.sqrt 17 - 1) / 2) 3 ⊂ J →
      ∃ μ, μ ∈ J ∧ μ ∈ (⋃ m, spectrum ℝ (gamma m)) := by
  intro J hJ hsub
  obtain ⟨x, hxJ, hx⟩ := Set.exists_of_ssubset hsub
  let s := (Real.sqrt 17 - 1) / 2
  have hsSq := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  have hsN := Real.sqrt_nonneg 17
  have hs1 : 1 < s := by dsimp [s]; nlinarith
  have hs3 : s < 3 := by dsimp [s]; nlinarith
  have hsJ : s ∈ J := hsub.le ⟨le_rfl, hs3.le⟩
  have h3J : (3 : ℝ) ∈ J := hsub.le ⟨hs3.le, le_rfl⟩
  change ¬ (s ≤ x ∧ x ≤ 3) at hx
  by_cases hxl : x < s
  · let a := (max x 1 + s) / 2
    have hmax1 : max x 1 < s := max_lt hxl hs1
    have hmax2 : x ≤ max x 1 := le_max_left _ _
    have hmax3 : 1 ≤ max x 1 := le_max_right _ _
    apply interval_hit _ _ hJ hxJ hsJ (a := a) (by dsimp [a]; linarith)
      (by dsimp [a]; linarith)
    intro eps heps
    obtain ⟨m, μ, hμ, hdist⟩ := quartic_band a eps
      (.inl ⟨by dsimp [a]; linarith, by change a < s; dsimp [a]; linarith⟩) heps
    exact ⟨μ, Set.mem_iUnion.mpr ⟨m, hμ⟩, hdist⟩
  · have hx3 : 3 < x := by
      by_contra! e
      exact hx ⟨le_of_not_gt hxl, e⟩
    let a := (3 + min x 4) / 2
    have hmin1 : 3 < min x 4 := lt_min hx3 (by norm_num)
    have hmin2 : min x 4 ≤ x := min_le_left _ _
    have hmin3 : min x 4 ≤ 4 := min_le_right _ _
    apply interval_hit _ _ hJ h3J hxJ (a := a) (by dsimp [a]; linarith)
      (by dsimp [a]; linarith)
    intro eps heps
    obtain ⟨m, μ, hμ, hdist⟩ := quartic_band a eps
      (.inr ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩) heps
    exact ⟨μ, Set.mem_iUnion.mpr ⟨m, hμ⟩, hdist⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_13129.main := by
  exact ⟨cubic_maximal, quartic_maximal⟩
