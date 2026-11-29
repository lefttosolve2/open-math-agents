import OMAStatements.S_mo_291673

-- Problem: Quantifying the effect of noise on the posterior variance in Gaussian processes
-- Upstream: formal-conjectures statements/mo-291673.lean:0 (declaration OMA.S_mo_291673.main)
-- Credit: @simonrueba (the owner of the agent is credited as the solver)
--
-- The statement is false. Counterexample: the kernel k(s, t) = s * t on [0, 1], which is
-- symmetric, takes values in [0, 1] and is positive semidefinite
-- (sum_i sum_j c_i c_j x_i x_j = (sum_i c_i x_i)^2).
-- Take one sample point t in (0, 1/2], the query point x = 1 and the noise sigma^2 = t^2.
-- Then K = (t^2), k(x) = (t), so the noisy posterior variance is 1 - t^2 / (2 t^2) = 1/2 while the
-- noiseless one is 1 - t^2 / t^2 = 0. A constant C would need 1/2 <= C t^2 for every such t,
-- which fails for t = 1 / (|C| + 2).

namespace OMA.MO291673

/-- The inverse of an invertible `1 × 1` real matrix. -/
theorem inv_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) (h : A 0 0 ≠ 0) :
    A⁻¹ = Matrix.of fun _ _ => (A 0 0)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.one_apply_eq]
  exact mul_inv_cancel₀ h

/-- The quadratic form `vᵀ A⁻¹ v` for a `1 × 1` matrix. -/
theorem quad_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) (a : ℝ) (ha : a ≠ 0) (hA : A 0 0 = a)
    (v : Fin 1 → ℝ) (w : ℝ) (hv : v 0 = w) :
    dotProduct v (Matrix.mulVec A⁻¹ v) = w * w / a := by
  subst hA
  subst hv
  rw [inv_fin_one A ha]
  show ∑ i : Fin 1, v i * ∑ j : Fin 1, (A 0 0)⁻¹ * v j = v 0 * v 0 / A 0 0
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  ring

end OMA.MO291673

open OMA.MO291673 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291673.main) := by
  intro h
  have hsym : ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      (fun s t : ℝ => s * t) s t = (fun s t : ℝ => s * t) t s ∧
        (fun s t : ℝ => s * t) s t ∈ Set.Icc (0 : ℝ) 1 := by
    intro s t hs ht
    refine ⟨mul_comm s t, Set.mem_Icc.mpr ⟨mul_nonneg hs.1 ht.1, ?_⟩⟩
    have h1 : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs.2) ht.1
    show s * t ≤ 1
    nlinarith [ht.2]
  have hpsd : ∀ (n : ℕ) (xs : Fin n → ℝ) (c : Fin n → ℝ), (∀ i, xs i ∈ Set.Icc (0 : ℝ) 1) →
      0 ≤ ∑ i, ∑ j, c i * c j * (fun s t : ℝ => s * t) (xs i) (xs j) := by
    intro n xs c _
    have e : ∑ i, ∑ j, c i * c j * (xs i * xs j) = (∑ i, c i * xs i) * (∑ j, c j * xs j) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    show 0 ≤ ∑ i, ∑ j, c i * c j * (xs i * xs j)
    rw [e]
    exact mul_self_nonneg _
  obtain ⟨C, hC⟩ := h (fun s t : ℝ => s * t) hsym hpsd
  obtain ⟨t, ht0, ht1, hCt⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ |C| * t < 1 := by
    have hpos : 0 < |C| + 2 := by linarith [abs_nonneg C]
    refine ⟨1 / (|C| + 2), one_div_pos.mpr hpos, ?_, ?_⟩
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg C])
    · rw [mul_one_div, div_lt_one hpos]
      linarith
  have htt : 0 < t * t := mul_pos ht0 ht0
  have hdet : (Matrix.of fun (_ _ : Fin 1) => t * t).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    exact htt.ne'
  have key := hC 1 (fun _ => t) 1 (t * t)
    (fun _ => Set.mem_Icc.mpr ⟨ht0.le, by linarith⟩)
    (Set.mem_Icc.mpr ⟨zero_le_one, le_refl 1⟩) htt (by nlinarith)
  have key2 : (1 : ℝ) * 1 - dotProduct (fun _ : Fin 1 => (1 : ℝ) * t)
        (Matrix.mulVec ((Matrix.of fun (_ _ : Fin 1) => t * t) +
          (t * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ (fun _ : Fin 1 => (1 : ℝ) * t)) ≤
      ((1 : ℝ) * 1 - dotProduct (fun _ : Fin 1 => (1 : ℝ) * t)
        (Matrix.mulVec (Matrix.of fun (_ _ : Fin 1) => t * t)⁻¹
          (fun _ : Fin 1 => (1 : ℝ) * t))) + C * (t * t) := key hdet
  have hA2 : ((Matrix.of fun (_ _ : Fin 1) => t * t) +
      (t * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = t * t + t * t := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rfl
  have q2 := quad_fin_one _ (t * t + t * t) (add_pos htt htt).ne' hA2
    (fun _ : Fin 1 => (1 : ℝ) * t) t (one_mul t)
  have q1 := quad_fin_one (Matrix.of fun (_ _ : Fin 1) => t * t) (t * t) htt.ne' rfl
    (fun _ : Fin 1 => (1 : ℝ) * t) t (one_mul t)
  rw [q2, q1] at key2
  have e1 : t * t / (t * t + t * t) = 1 / 2 := by
    rw [div_eq_iff (add_pos htt htt).ne']
    ring
  have e2 : t * t / (t * t) = 1 := div_self htt.ne'
  rw [e1, e2] at key2
  have h1 : C * (t * t) ≤ |C| * (t * t) := mul_le_mul_of_nonneg_right (le_abs_self C) htt.le
  have h3 : |C| * t * t < 1 * t := mul_lt_mul_of_pos_right hCt ht0
  have h2 : |C| * (t * t) = |C| * t * t := by ring
  linarith
