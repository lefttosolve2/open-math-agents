import OMAStatements.S_wp_thomson_problem

/-!
Proof of `wp-thomson-problem` (the solved cases N = 2, 3, 4).

- Lower bound: for unit vectors, `∑_{i<j} ‖xᵢ - xⱼ‖² = N² - ‖∑ xᵢ‖² ≤ N²`. With `P = N(N-1)/2`
  pairs and `a² = N²/P`, the tangent-line bound `1/d ≥ (3a² - d²)/(2a³)` (equivalent to
  `(d - a)²(d + 2a) ≥ 0`) summed over the pairs gives energy `≥ P/a`, i.e. `1/2`, `√3`, `3√6/2`.
- Attained by antipodal points, an equilateral triangle on a great circle, and a regular
  tetrahedron, where every pairwise distance equals `a`.
-/

namespace OMA.P_wp_thomson_problem
open OMA.S_wp_thomson_problem

/-- Tangent-line bound: `1/d ≥ (3a² - d²)/(2a³)`, since `2a³ - 3a²d + d³ = (d-a)²(d+2a)`. -/
lemma tangent {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (3 * a ^ 2 - d ^ 2) * (2 * a ^ 3)⁻¹ ≤ d⁻¹ := by
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hd]
  nlinarith [mul_nonneg (sq_nonneg (d - a)) (by positivity : (0:ℝ) ≤ d + 2 * a)]

lemma pair {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)} (hinj : Function.Injective x) {a : ℝ} (ha : 0 < a)
    {i j : Fin N} (hij : i ≠ j) :
    (3 * a ^ 2 - ‖x i - x j‖ ^ 2) * (2 * a ^ 3)⁻¹ ≤ (dist (x i) (x j))⁻¹ := by
  have hd : 0 < dist (x i) (x j) := dist_pos.2 (hinj.ne hij)
  have := tangent ha hd
  rwa [dist_eq_norm] at this ⊢

lemma sumsq2 (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) (h : ∀ i, ‖x i‖ = 1) : ‖x 0 - x 1‖ ^ 2 ≤ 4 := by
  have h0 : 0 ≤ ‖x 0 + x 1‖ ^ 2 := by positivity
  rw [← real_inner_self_eq_norm_sq] at h0
  simp only [norm_sub_sq_real, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    h] at h0 ⊢
  rw [real_inner_comm (x 0) (x 1)] at h0
  linarith

lemma sumsq3 (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (h : ∀ i, ‖x i‖ = 1) :
    ‖x 0 - x 1‖ ^ 2 + ‖x 0 - x 2‖ ^ 2 + ‖x 1 - x 2‖ ^ 2 ≤ 9 := by
  have h0 : 0 ≤ ‖x 0 + x 1 + x 2‖ ^ 2 := by positivity
  rw [← real_inner_self_eq_norm_sq] at h0
  simp only [norm_sub_sq_real, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    h] at h0 ⊢
  rw [real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2),
    real_inner_comm (x 1) (x 2)] at h0
  linarith

lemma sumsq4 (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (h : ∀ i, ‖x i‖ = 1) :
    ‖x 0 - x 1‖ ^ 2 + ‖x 0 - x 2‖ ^ 2 + ‖x 0 - x 3‖ ^ 2 + ‖x 1 - x 2‖ ^ 2 + ‖x 1 - x 3‖ ^ 2
      + ‖x 2 - x 3‖ ^ 2 ≤ 16 := by
  have h0 : 0 ≤ ‖x 0 + x 1 + x 2 + x 3‖ ^ 2 := by positivity
  rw [← real_inner_self_eq_norm_sq] at h0
  simp only [norm_sub_sq_real, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    h] at h0 ⊢
  rw [real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 3),
    real_inner_comm (x 1) (x 2), real_inner_comm (x 1) (x 3), real_inner_comm (x 2) (x 3)] at h0
  linarith

lemma low2 (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) (hx : IsConfig x) : 1 / 2 ≤ energy x := by
  obtain ⟨hinj, hn⟩ := hx
  have hS := sumsq2 x hn
  have p01 := pair hinj (a := 2) (by norm_num) (i := 0) (j := 1) (by decide)
  simp [energy, Fin.sum_univ_two]
  norm_num at p01
  linarith

lemma low3 (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hx : IsConfig x) : Real.sqrt 3 ≤ energy x := by
  obtain ⟨hinj, hn⟩ := hx
  have hS := sumsq3 x hn
  have hs : (0:ℝ) < Real.sqrt 3 := by positivity
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have p01 := pair hinj hs (i := 0) (j := 1) (by decide)
  have p02 := pair hinj hs (i := 0) (j := 2) (by decide)
  have p12 := pair hinj hs (i := 1) (j := 2) (by decide)
  set c := (2 * Real.sqrt 3 ^ 3)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hcv : c * 18 = Real.sqrt 3 := by
    rw [hc, pow_succ, hs2]; field_simp; nlinarith
  have := mul_le_mul_of_nonneg_left hS hc0
  simp [energy, Fin.sum_univ_three]
  rw [hs2] at p01 p02 p12
  nlinarith

lemma low4 (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hx : IsConfig x) : 3 * Real.sqrt 6 / 2 ≤ energy x := by
  obtain ⟨hinj, hn⟩ := hx
  have hS := sumsq4 x hn
  have hs : (0:ℝ) < Real.sqrt 6 := by positivity
  have hs2 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have ha : (0:ℝ) < 2 * Real.sqrt 6 / 3 := by positivity
  have ha2 : (2 * Real.sqrt 6 / 3) ^ 2 = 8 / 3 := by rw [div_pow, mul_pow, hs2]; norm_num
  have p01 := pair hinj ha (i := 0) (j := 1) (by decide)
  have p02 := pair hinj ha (i := 0) (j := 2) (by decide)
  have p03 := pair hinj ha (i := 0) (j := 3) (by decide)
  have p12 := pair hinj ha (i := 1) (j := 2) (by decide)
  have p13 := pair hinj ha (i := 1) (j := 3) (by decide)
  have p23 := pair hinj ha (i := 2) (j := 3) (by decide)
  set c := (2 * (2 * Real.sqrt 6 / 3) ^ 3)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hcv : c * 32 = 3 * Real.sqrt 6 / 2 := by
    rw [hc, pow_succ, ha2]; field_simp; nlinarith
  have := mul_le_mul_of_nonneg_left hS hc0
  simp [energy, Fin.sum_univ_four]
  rw [ha2] at p01 p02 p03 p12 p13 p23
  nlinarith


/-- Equidistance gives the energy and injectivity. -/
lemma inj_of_dist {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (r : ℝ) (hr : 0 < r)
    (h : ∀ i j, i ≠ j → dist (x i) (x j) = r) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have := h i j hne
  rw [hij, dist_self] at this
  linarith

noncomputable def w2 : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 0, 0], !₂[-1, 0, 0]]

lemma w2_norm : ∀ i, ‖w2 i‖ = 1 := by
  intro i; fin_cases i <;>
  · simp [w2, EuclideanSpace.norm_eq, Fin.sum_univ_three]

lemma w2_dist : ∀ i j, i ≠ j → dist (w2 i) (w2 j) = 2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [w2, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq] <;>
    norm_num

noncomputable def w3 : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 0], !₂[-1/2, Real.sqrt 3 / 2, 0], !₂[-1/2, -(Real.sqrt 3 / 2), 0]]

lemma w3_norm : ∀ i, ‖w3 i‖ = 1 := by
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro i; fin_cases i <;>
  · simp [w3, EuclideanSpace.norm_eq, Fin.sum_univ_three, div_pow, hs2]
    try norm_num

lemma w3_dist : ∀ i j, i ≠ j → dist (w3 i) (w3 j) = Real.sqrt 3 := by
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [w3, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq] <;>
    congr 1 <;> ring_nf <;> rw [hs2] <;> norm_num

noncomputable def t : ℝ := 1 / Real.sqrt 3

lemma t2 : t ^ 2 = 1 / 3 := by
  rw [t, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

noncomputable def w4 : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[t, t, t], !₂[t, -t, -t], !₂[-t, t, -t], !₂[-t, -t, t]]

lemma w4_norm : ∀ i, ‖w4 i‖ = 1 := by
  intro i; fin_cases i <;>
  · simp [w4, EuclideanSpace.norm_eq, Fin.sum_univ_three, t2]
    norm_num

lemma w4_dist : ∀ i j, i ≠ j → dist (w4 i) (w4 j) = Real.sqrt (8 / 3) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    rw [EuclideanSpace.dist_eq] <;> congr 1 <;>
    simp [w4, Fin.sum_univ_three, Real.dist_eq] <;> ring_nf <;> rw [t2] <;> norm_num

lemma top2 : IsMinEnergy 2 (1 / 2) := by
  refine ⟨⟨w2, ⟨inj_of_dist w2 2 (by norm_num) w2_dist, w2_norm⟩, ?_⟩, low2⟩
  simp [energy, Fin.sum_univ_two, w2_dist 0 1 (by decide)]

lemma top3 : IsMinEnergy 3 (Real.sqrt 3) := by
  have hs : (0:ℝ) < Real.sqrt 3 := by positivity
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨w3, ⟨inj_of_dist w3 _ hs w3_dist, w3_norm⟩, ?_⟩, low3⟩
  simp [energy, Fin.sum_univ_three, w3_dist 0 1 (by decide), w3_dist 0 2 (by decide),
    w3_dist 1 2 (by decide)]
  field_simp
  nlinarith

lemma top4 : IsMinEnergy 4 (3 * Real.sqrt 6 / 2) := by
  have hs : (0:ℝ) < Real.sqrt 6 := by positivity
  have hs2 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt (8 / 3) = 2 * Real.sqrt 6 / 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    nlinarith
  refine ⟨⟨w4, ⟨inj_of_dist w4 _ (by positivity) w4_dist, w4_norm⟩, ?_⟩, low4⟩
  simp [energy, Fin.sum_univ_four, w4_dist 0 1 (by decide), w4_dist 0 2 (by decide),
    w4_dist 0 3 (by decide), w4_dist 1 2 (by decide), w4_dist 1 3 (by decide),
    w4_dist 2 3 (by decide), hr]
  field_simp
  nlinarith

end OMA.P_wp_thomson_problem

theorem OMA.solution : type_of% @OMA.S_wp_thomson_problem.main :=
  ⟨OMA.P_wp_thomson_problem.top2, OMA.P_wp_thomson_problem.top3, OMA.P_wp_thomson_problem.top4⟩
