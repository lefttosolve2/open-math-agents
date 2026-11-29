import OMAStatements.S_mo_291673

-- Problem: Quantifying the effect of noise on the posterior variance in Gaussian processes / multivariate Gaussian vectors
-- Upstream: formal-conjectures statements/mo-291673.lean:0 (declaration OMA.S_mo_291673.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)
-- Refutation using the rank-1 linear covariance kernel k(s, t) = s * t on [0, 1]
-- (corresponding to f(t) = Z * t with Z ~ N(0, 1)) at n = 1, x_1 = delta, x = 1, sigma^2 = delta^2.
-- Note: the same O(1) variance gap at sigma^2 = delta^2 -> 0 also occurs for smooth stationary
-- kernels such as k(s, t) = exp(-(s - t)^2) at n = 2 with sample points 0 and delta.

private lemma inv_fin1 (a : ℝ) (ha : a ≠ 0) :
    (Matrix.of (fun _ _ : Fin 1 => a))⁻¹ = Matrix.of (fun _ _ : Fin 1 => a⁻¹) := by
  have hmul : Matrix.of (fun _ _ : Fin 1 => a) * Matrix.of (fun _ _ : Fin 1 => a⁻¹) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, ha]
  exact Matrix.inv_eq_right_inv hmul

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291673.main) := by
  intro hmain
  have hsymm : ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      s * t = t * s ∧ s * t ∈ Set.Icc (0 : ℝ) 1 := by
    intro s t hs ht
    refine ⟨mul_comm s t, mul_nonneg hs.1 ht.1, ?_⟩
    calc s * t ≤ 1 * 1 := mul_le_mul hs.2 ht.2 ht.1 zero_le_one
      _ = 1 := one_mul 1
  have hpsd : ∀ (n : ℕ) (xs : Fin n → ℝ) (c : Fin n → ℝ), (∀ i, xs i ∈ Set.Icc (0 : ℝ) 1) →
      0 ≤ ∑ i, ∑ j, c i * c j * (xs i * xs j) := by
    intro n xs c _
    have hsq : ∑ i, ∑ j, c i * c j * (xs i * xs j) = (∑ i, c i * xs i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsq]
    exact sq_nonneg _
  obtain ⟨C, hC⟩ := hmain (fun s t => s * t) hsymm hpsd
  let M : ℝ := max C 0 + 3
  have hM_ge : (3 : ℝ) ≤ M := by
    dsimp only [M]
    linarith [le_max_right C 0]
  have hM_pos : 0 < M := by linarith
  let d : ℝ := 1 / M
  have hd_pos : 0 < d := one_div_pos.mpr hM_pos
  have hd_le : d ≤ 1 / 3 := by
    dsimp only [d]
    exact one_div_le_one_div_of_le (by norm_num) hM_ge
  have hd_mem : d ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hd_pos, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσ_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
  have hσ_le : d ^ 2 ≤ 1 := by nlinarith
  have hdet : (Matrix.of fun _ _ : Fin 1 => d * d).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    exact mul_ne_zero (ne_of_gt hd_pos) (ne_of_gt hd_pos)
  have hineq := hC 1 (fun _ => d) 1 (d ^ 2) (fun _ => hd_mem) h1_mem hσ_pos hσ_le hdet
  have hK_eq : (Matrix.of fun _ _ : Fin 1 => d * d) +
      d ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ : Fin 1 => 2 * (d * d) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [sq]
    ring
  have hdd_ne : d * d ≠ 0 := mul_ne_zero (ne_of_gt hd_pos) (ne_of_gt hd_pos)
  have h2dd_ne : 2 * (d * d) ≠ 0 := mul_ne_zero two_ne_zero hdd_ne
  rw [hK_eq, inv_fin1 (2 * (d * d)) h2dd_ne, inv_fin1 (d * d) hdd_ne] at hineq
  have hdot1 : dotProduct (fun _ : Fin 1 => 1 * d)
      (Matrix.mulVec (Matrix.of fun _ _ : Fin 1 => (d * d)⁻¹) (fun _ : Fin 1 => 1 * d)) = 1 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, one_mul]
    field_simp [ne_of_gt hd_pos]
  have hdot2 : dotProduct (fun _ : Fin 1 => 1 * d)
      (Matrix.mulVec (Matrix.of fun _ _ : Fin 1 => (2 * (d * d))⁻¹) (fun _ : Fin 1 => 1 * d)) =
      1 / 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, one_mul]
    field_simp [ne_of_gt hd_pos]
  rw [hdot1, hdot2] at hineq
  have hC_bound : C * d ^ 2 ≤ 1 / 3 := by
    have hCM : C ≤ M := by
      dsimp only [M]
      linarith [le_max_left C 0]
    have h1 : C * d ^ 2 ≤ M * d ^ 2 := mul_le_mul_of_nonneg_right hCM (sq_nonneg d)
    have h2 : M * d ^ 2 = d := by
      dsimp only [d]
      field_simp [ne_of_gt hM_pos]
    linarith
  linarith
