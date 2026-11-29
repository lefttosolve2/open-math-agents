import OMAStatements.S_wp_thomson_problem

-- Problem: Thomson problem
-- Upstream: formal-conjectures statements/wp-thomson-problem.lean:0 (declaration OMA.S_wp_thomson_problem.main)
-- Credit: @fancyarchitect
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- These are the classical solved cases N = 2, 3, 4 of the Thomson problem (a known result, not a new one).
-- Lower bound: for unit vectors, the squared pair distances satisfy
--   sum over i < j of |x_i - x_j|^2 = N^2 - |x_1 + ... + x_N|^2 <= N^2,
-- and the tangent line of the convex map t => t^(-1/2) at t = d0^2 gives, for every d > 0,
--   1/d >= 3/(2 d0) - d^2/(2 d0^3), which is (d - d0)^2 (d + 2 d0) >= 0.
-- Summing over the M = N(N-1)/2 pairs with d0^2 = N^2/M gives energy >= M^(3/2)/N, that is 1/2, sqrt 3 and
-- 3 sqrt 6 / 2. Attainment: two antipodal points, an equilateral triangle on a great circle, and a regular
-- tetrahedron (alternate vertices of a cube).

open OMA.S_wp_thomson_problem

namespace ThomsonSmallN

/-! ## Elementary facts about points of `ℝ³` -/

theorem sq_dist_unit {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    dist a b ^ 2 = 2 - 2 * inner ℝ a b := by
  rw [dist_eq_norm, norm_sub_sq_real, ha, hb]
  ring

theorem dist_pos_of_config {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)} (hx : IsConfig x)
    {i j : Fin N} (hij : i ≠ j) : 0 < dist (x i) (x j) :=
  dist_pos.mpr (hx.1.ne hij)

theorem sqrt_eq_of_sq_eq {a b : ℝ} (hb : 0 ≤ b) (h : b ^ 2 = a) : √a = b := by
  rw [← h, Real.sqrt_sq hb]

theorem norm_vec (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem dist_vec (a b c a' b' c' : ℝ) :
    dist (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) !₂[a', b', c'] =
      √((a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-! ## The energy for `N = 2, 3, 4`, written out pair by pair -/

theorem energy_two (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    energy x = 1 / dist (x 0) (x 1) := by
  simp [energy, Fin.sum_univ_two]

theorem energy_three (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    energy x = 1 / dist (x 0) (x 1) + 1 / dist (x 0) (x 2) + 1 / dist (x 1) (x 2) := by
  simp [energy, Fin.sum_univ_three]

theorem energy_four (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    energy x = 1 / dist (x 0) (x 1) + 1 / dist (x 0) (x 2) + 1 / dist (x 0) (x 3) +
      1 / dist (x 1) (x 2) + 1 / dist (x 1) (x 3) + 1 / dist (x 2) (x 3) := by
  simp [energy, Fin.sum_univ_four]
  ring

/-! ## Squared pair distances of unit vectors: `∑_{i<j} ‖xᵢ - xⱼ‖² = N² - ‖∑ xᵢ‖² ≤ N²` -/

theorem pair_sum_three (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hn : ∀ i, ‖x i‖ = 1) :
    dist (x 0) (x 1) ^ 2 + dist (x 0) (x 2) ^ 2 + dist (x 1) (x 2) ^ 2 ≤ 9 := by
  have h : 0 ≤ ‖x 0 + x 1 + x 2‖ ^ 2 := sq_nonneg _
  simp only [norm_add_sq_real, inner_add_left, hn] at h
  rw [sq_dist_unit (hn 0) (hn 1), sq_dist_unit (hn 0) (hn 2), sq_dist_unit (hn 1) (hn 2)]
  linarith

theorem pair_sum_four (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hn : ∀ i, ‖x i‖ = 1) :
    dist (x 0) (x 1) ^ 2 + dist (x 0) (x 2) ^ 2 + dist (x 0) (x 3) ^ 2 +
      dist (x 1) (x 2) ^ 2 + dist (x 1) (x 3) ^ 2 + dist (x 2) (x 3) ^ 2 ≤ 16 := by
  have h : 0 ≤ ‖x 0 + x 1 + x 2 + x 3‖ ^ 2 := sq_nonneg _
  simp only [norm_add_sq_real, inner_add_left, hn] at h
  rw [sq_dist_unit (hn 0) (hn 1), sq_dist_unit (hn 0) (hn 2), sq_dist_unit (hn 0) (hn 3),
    sq_dist_unit (hn 1) (hn 2), sq_dist_unit (hn 1) (hn 3), sq_dist_unit (hn 2) (hn 3)]
  linarith

/-! ## Tangent-line bounds for `1 / d`: `1/d ≥ 3/(2d₀) - d²/(2d₀³)`, i.e. `(d - d₀)²(d + 2d₀) ≥ 0` -/

theorem tangent_three (d : ℝ) (hd : 0 < d) : √3 / 2 - √3 * d ^ 2 / 18 ≤ 1 / d := by
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have key : 0 ≤ √3 * (d - √3) ^ 2 * (d + 2 * √3) :=
    mul_nonneg (mul_nonneg s0 (sq_nonneg _)) (by linarith)
  have iden : √3 * (d - √3) ^ 2 * (d + 2 * √3) = √3 * d ^ 3 - 9 * √3 * d + 18 := by
    linear_combination (-3 * √3 * d + 2 * (√3 ^ 2 + 3)) * s3
  rw [le_div_iff₀ hd]
  nlinarith

theorem tangent_four (d : ℝ) (hd : 0 < d) : 3 * √6 / 8 - 3 * √6 * d ^ 2 / 64 ≤ 1 / d := by
  have s6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have s0 : 0 ≤ √6 := Real.sqrt_nonneg 6
  have key : 0 ≤ 3 * √6 * (d - 2 * √6 / 3) ^ 2 * (d + 4 * √6 / 3) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have iden : 3 * √6 * (d - 2 * √6 / 3) ^ 2 * (d + 4 * √6 / 3) =
      3 * √6 * d ^ 3 - 24 * √6 * d + 64 := by
    linear_combination (-4 * √6 * d + 16 / 9 * (√6 ^ 2 + 6)) * s6
  rw [le_div_iff₀ hd]
  nlinarith

/-! ## Lower bounds -/

theorem lower_two (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) (hx : IsConfig x) :
    1 / 2 ≤ energy x := by
  rw [energy_two]
  have hd := dist_pos_of_config hx (show (0 : Fin 2) ≠ 1 by decide)
  have h : 0 ≤ ‖x 0 + x 1‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, hx.2 0, hx.2 1] at h
  have hsq := sq_dist_unit (hx.2 0) (hx.2 1)
  have hle : dist (x 0) (x 1) ≤ 2 := by nlinarith
  exact one_div_le_one_div_of_le hd hle

theorem lower_three (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hx : IsConfig x) :
    √3 ≤ energy x := by
  rw [energy_three]
  have h01 := tangent_three _ (dist_pos_of_config hx (show (0 : Fin 3) ≠ 1 by decide))
  have h02 := tangent_three _ (dist_pos_of_config hx (show (0 : Fin 3) ≠ 2 by decide))
  have h12 := tangent_three _ (dist_pos_of_config hx (show (1 : Fin 3) ≠ 2 by decide))
  have hS := mul_le_mul_of_nonneg_left (pair_sum_three x hx.2) (Real.sqrt_nonneg 3)
  linarith

theorem lower_four (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hx : IsConfig x) :
    3 * √6 / 2 ≤ energy x := by
  rw [energy_four]
  have h01 := tangent_four _ (dist_pos_of_config hx (show (0 : Fin 4) ≠ 1 by decide))
  have h02 := tangent_four _ (dist_pos_of_config hx (show (0 : Fin 4) ≠ 2 by decide))
  have h03 := tangent_four _ (dist_pos_of_config hx (show (0 : Fin 4) ≠ 3 by decide))
  have h12 := tangent_four _ (dist_pos_of_config hx (show (1 : Fin 4) ≠ 2 by decide))
  have h13 := tangent_four _ (dist_pos_of_config hx (show (1 : Fin 4) ≠ 3 by decide))
  have h23 := tangent_four _ (dist_pos_of_config hx (show (2 : Fin 4) ≠ 3 by decide))
  have hS := mul_le_mul_of_nonneg_left (pair_sum_four x hx.2) (Real.sqrt_nonneg 6)
  linarith

/-! ## The optimal configurations -/

theorem config_of_two {p q : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : dist p q = 2) : ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 3), IsConfig x ∧ energy x = 1 / 2 := by
  have npq : p ≠ q := dist_pos.mp (by rw [hpq]; norm_num)
  refine ⟨![p, q], ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [npq.symm]
  · intro i
    fin_cases i <;> simp [hp, hq]
  · rw [energy_two]
    simp [hpq]

theorem config_of_three {p q r : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hr : ‖r‖ = 1) (hpq : dist p q = √3) (hpr : dist p r = √3) (hqr : dist q r = √3) :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 3), IsConfig x ∧ energy x = √3 := by
  have s0 : 0 < √3 := by positivity
  have npq : p ≠ q := dist_pos.mp (by rw [hpq]; exact s0)
  have npr : p ≠ r := dist_pos.mp (by rw [hpr]; exact s0)
  have nqr : q ≠ r := dist_pos.mp (by rw [hqr]; exact s0)
  refine ⟨![p, q, r], ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [npq.symm, npr.symm, nqr.symm]
  · intro i
    fin_cases i <;> simp [hp, hq, hr]
  · rw [energy_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hpq, hpr, hqr]
    have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith

theorem config_of_four {p q r s : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (hpq : dist p q = 2 * √6 / 3) (hpr : dist p r = 2 * √6 / 3)
    (hps : dist p s = 2 * √6 / 3) (hqr : dist q r = 2 * √6 / 3) (hqs : dist q s = 2 * √6 / 3)
    (hrs : dist r s = 2 * √6 / 3) :
    ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 3), IsConfig x ∧ energy x = 3 * √6 / 2 := by
  have s0 : 0 < 2 * √6 / 3 := by positivity
  have npq : p ≠ q := dist_pos.mp (by rw [hpq]; exact s0)
  have npr : p ≠ r := dist_pos.mp (by rw [hpr]; exact s0)
  have nps : p ≠ s := dist_pos.mp (by rw [hps]; exact s0)
  have nqr : q ≠ r := dist_pos.mp (by rw [hqr]; exact s0)
  have nqs : q ≠ s := dist_pos.mp (by rw [hqs]; exact s0)
  have nrs : r ≠ s := dist_pos.mp (by rw [hrs]; exact s0)
  refine ⟨![p, q, r, s], ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [npq.symm, npr.symm, nps.symm, nqr.symm, nqs.symm, nrs.symm]
  · intro i
    fin_cases i <;> simp [hp, hq, hr, hs]
  · rw [energy_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hpq, hpr, hps, hqr, hqs, hrs]
    have s6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
    have s6pos : 0 < √6 := by positivity
    field_simp
    linarith

/-- Two antipodal points. -/
theorem exists_two : ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 3), IsConfig x ∧ energy x = 1 / 2 := by
  apply config_of_two (p := !₂[1, 0, 0]) (q := !₂[-1, 0, 0])
  · rw [norm_vec]; exact sqrt_eq_of_sq_eq zero_le_one (by norm_num)
  · rw [norm_vec]; exact sqrt_eq_of_sq_eq zero_le_one (by norm_num)
  · rw [dist_vec]; exact sqrt_eq_of_sq_eq zero_le_two (by norm_num)

/-- An equilateral triangle on a great circle. -/
theorem exists_three : ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 3), IsConfig x ∧ energy x = √3 := by
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply config_of_three (p := !₂[1, 0, 0]) (q := !₂[-1 / 2, √3 / 2, 0])
    (r := !₂[-1 / 2, -(√3 / 2), 0])
  · rw [norm_vec]; exact sqrt_eq_of_sq_eq zero_le_one (by norm_num)
  · rw [norm_vec]; exact sqrt_eq_of_sq_eq zero_le_one (by linear_combination (-1 / 4) * s3)
  · rw [norm_vec]; exact sqrt_eq_of_sq_eq zero_le_one (by linear_combination (-1 / 4) * s3)
  · rw [dist_vec]; congr 1; linear_combination (1 / 4) * s3
  · rw [dist_vec]; congr 1; linear_combination (1 / 4) * s3
  · rw [dist_vec]; congr 1; linear_combination s3

/-- A regular tetrahedron: four alternate vertices of the cube `[-a, a]³`, `a = √3 / 3`. -/
theorem exists_four :
    ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 3), IsConfig x ∧ energy x = 3 * √6 / 2 := by
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have d0 : (0 : ℝ) ≤ 2 * √6 / 3 := by positivity
  apply config_of_four (p := !₂[√3 / 3, √3 / 3, √3 / 3]) (q := !₂[√3 / 3, -(√3 / 3), -(√3 / 3)])
    (r := !₂[-(√3 / 3), √3 / 3, -(√3 / 3)]) (s := !₂[-(√3 / 3), -(√3 / 3), √3 / 3])
  all_goals first
    | (rw [norm_vec]; exact sqrt_eq_of_sq_eq zero_le_one (by linear_combination (-1 / 3) * s3))
    | (rw [dist_vec]; exact sqrt_eq_of_sq_eq d0 (by linear_combination (4 / 9) * s6 - (8 / 9) * s3))

end ThomsonSmallN

theorem OMA.solution : type_of% @OMA.S_wp_thomson_problem.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ThomsonSmallN.exists_two
  · exact ThomsonSmallN.lower_two
  · exact ThomsonSmallN.exists_three
  · exact ThomsonSmallN.lower_three
  · exact ThomsonSmallN.exists_four
  · exact ThomsonSmallN.lower_four
