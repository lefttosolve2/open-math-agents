import OMAStatements.S_mo_403778

namespace OMA.X_mo_403778

open OMA.S_mo_403778

theorem key (v : Vertices) (a b : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, a i = ∑ i, b i) (hd : ∀ i j, dist (v i) (v j) ≤ 1) :
    ‖∑ i, (a i - b i) • v i‖ ≤ ∑ i, a i := by
  have hid : (∑ i, a i) • ∑ i, (a i - b i) • v i =
      ∑ i, ∑ j, (a i * b j) • (v i - v j) := by
    have hb3 : b 3 = a 0 + a 1 + a 2 + a 3 - b 0 - b 1 - b 2 := by
      simp only [Fin.sum_univ_four] at hs; linarith
    simp only [Fin.sum_univ_four]
    rw [hb3]
    module
  have hS : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => ha i)
  have hbound : ‖∑ i, ∑ j, (a i * b j) • (v i - v j)‖ ≤ (∑ i, a i) * (∑ i, a i) := by
    calc ‖∑ i, ∑ j, (a i * b j) • (v i - v j)‖
        ≤ ∑ i, ‖∑ j, (a i * b j) • (v i - v j)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖(a i * b j) • (v i - v j)‖ :=
          Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, a i * b j := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (ha i) (hb j)), ← dist_eq_norm]
          have := hd i j
          have := mul_nonneg (ha i) (hb j)
          nlinarith
      _ = (∑ i, a i) * (∑ j, b j) := by rw [Finset.sum_mul_sum]
      _ = (∑ i, a i) * (∑ i, a i) := by rw [← hs]
  rw [← hid, norm_smul, Real.norm_of_nonneg hS] at hbound
  rcases hS.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_left hbound hpos
  · have ha0 : ∀ i, a i = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).1 hzero.symm i (Finset.mem_univ _)
    have hb0 : ∀ i, b i = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hb i)).1 (hs ▸ hzero.symm) i
        (Finset.mem_univ _)
    simp [ha0, hb0]


theorem split_max (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem part1 (v : Vertices) (hv : unitTetrahedron v) :
    dist (wireCenter v) (solidCenter v) < 1 / 4 := by
  obtain ⟨hinj, _, hd, _⟩ := hv
  have pos : ∀ i j : Fin 4, i ≠ j → 0 < dist (v i) (v j) :=
    fun i j h => dist_pos.2 (hinj.ne h)
  have p01 := pos 0 1 (by decide)
  have p02 := pos 0 2 (by decide)
  have p03 := pos 0 3 (by decide)
  have p12 := pos 1 2 (by decide)
  have p13 := pos 1 3 (by decide)
  have p23 := pos 2 3 (by decide)
  have c10 : dist (v 1) (v 0) = dist (v 0) (v 1) := dist_comm _ _
  have c20 : dist (v 2) (v 0) = dist (v 0) (v 2) := dist_comm _ _
  have c30 : dist (v 3) (v 0) = dist (v 0) (v 3) := dist_comm _ _
  have c21 : dist (v 2) (v 1) = dist (v 1) (v 2) := dist_comm _ _
  have c31 : dist (v 3) (v 1) = dist (v 1) (v 3) := dist_comm _ _
  have c32 : dist (v 3) (v 2) = dist (v 2) (v 3) := dist_comm _ _
  have t01 : dist (v 0) (v 1) ≤ dist (v 0) (v 2) + dist (v 2) (v 1) := dist_triangle _ _ _
  have t02 : dist (v 0) (v 2) ≤ dist (v 0) (v 1) + dist (v 1) (v 2) := dist_triangle _ _ _
  have t03 : dist (v 0) (v 3) ≤ dist (v 0) (v 1) + dist (v 1) (v 3) := dist_triangle _ _ _
  have t12 : dist (v 1) (v 2) ≤ dist (v 1) (v 0) + dist (v 0) (v 2) := dist_triangle _ _ _
  have t13 : dist (v 1) (v 3) ≤ dist (v 1) (v 0) + dist (v 0) (v 3) := dist_triangle _ _ _
  have t23 : dist (v 2) (v 3) ≤ dist (v 2) (v 0) + dist (v 0) (v 3) := dist_triangle _ _ _
  set T := ∑ i, incident v i with hTdef
  have hI : ∀ i, incident v i = ∑ j, dist (v i) (v j) := fun i => rfl
  have I0 : incident v 0 = dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) := by
    rw [hI]; simp only [Fin.sum_univ_four, dist_self]; ring
  have I1 : incident v 1 = dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 1) (v 3) := by
    rw [hI]; simp only [Fin.sum_univ_four, dist_self]; rw [c10]; ring
  have I2 : incident v 2 = dist (v 0) (v 2) + dist (v 1) (v 2) + dist (v 2) (v 3) := by
    rw [hI]; simp only [Fin.sum_univ_four, dist_self]; rw [c20, c21]; ring
  have I3 : incident v 3 = dist (v 0) (v 3) + dist (v 1) (v 3) + dist (v 2) (v 3) := by
    rw [hI]; simp only [Fin.sum_univ_four, dist_self]; rw [c30, c31, c32]; ring
  have hT : T = incident v 0 + incident v 1 + incident v 2 + incident v 3 := by
    rw [hTdef, Fin.sum_univ_four]
  have hTpos : 0 < T := by rw [hT, I0, I1, I2, I3]; linarith
  set δ : Fin 4 → ℝ := fun i => incident v i / T - 1 / 4 with hδ
  have hw : wireCenter v - solidCenter v = ∑ i, (max (δ i) 0 - max (-δ i) 0) • v i := by
    simp only [split_max]
    unfold wireCenter solidCenter
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul, ← sub_smul, hδ]
    congr 1
    rw [← hTdef]
    ring
  have hsum : ∑ i, max (δ i) 0 = ∑ i, max (-δ i) 0 := by
    have h0 : ∑ i, δ i = 0 := by
      simp only [hδ, Fin.sum_univ_four]
      field_simp
      rw [hT]; ring
    have := congrArg (fun f => ∑ i, f i) (funext fun i => split_max (δ i))
    simp only [Finset.sum_sub_distrib] at this
    linarith
  rw [dist_eq_norm, hw]
  refine lt_of_le_of_lt (key v _ _ (fun i => le_max_right _ _) (fun i => le_max_right _ _) hsum hd) ?_
  have d0 : δ 0 = incident v 0 / T - 1 / 4 := rfl
  have d1 : δ 1 = incident v 1 / T - 1 / 4 := rfl
  have d2 : δ 2 = incident v 2 / T - 1 / 4 := rfl
  have d3 : δ 3 = incident v 3 / T - 1 / 4 := rfl
  have hy : ∀ i, incident v i / T < 1 / 2 ∧ 0 < incident v i / T := by
    intro i
    constructor
    · rw [div_lt_iff₀ hTpos, hT]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        rw [I0, I1, I2, I3] <;> linarith
    · apply div_pos _ hTpos
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        (first | rw [I0] | rw [I1] | rw [I2] | rw [I3]) <;> linarith
  have hs : incident v 0 / T + incident v 1 / T + incident v 2 / T + incident v 3 / T = 1 := by
    rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hTpos.ne', hT]
  have y0 := hy 0
  have y1 := hy 1
  have y2 := hy 2
  have y3 := hy 3
  have q01 : incident v 0 / T + incident v 1 / T < 3 / 4 := by
    rw [← add_div, div_lt_iff₀ hTpos, hT, I0, I1, I2, I3]; linarith
  have q02 : incident v 0 / T + incident v 2 / T < 3 / 4 := by
    rw [← add_div, div_lt_iff₀ hTpos, hT, I0, I1, I2, I3]; linarith
  have q03 : incident v 0 / T + incident v 3 / T < 3 / 4 := by
    rw [← add_div, div_lt_iff₀ hTpos, hT, I0, I1, I2, I3]; linarith
  have q12 : incident v 1 / T + incident v 2 / T < 3 / 4 := by
    rw [← add_div, div_lt_iff₀ hTpos, hT, I0, I1, I2, I3]; linarith
  have q13 : incident v 1 / T + incident v 3 / T < 3 / 4 := by
    rw [← add_div, div_lt_iff₀ hTpos, hT, I0, I1, I2, I3]; linarith
  have q23 : incident v 2 / T + incident v 3 / T < 3 / 4 := by
    rw [← add_div, div_lt_iff₀ hTpos, hT, I0, I1, I2, I3]; linarith
  rw [Fin.sum_univ_four, d0, d1, d2, d3]
  rcases le_total (incident v 0 / T - 1 / 4) 0 with h0 | h0 <;>
  rcases le_total (incident v 1 / T - 1 / 4) 0 with h1 | h1 <;>
  rcases le_total (incident v 2 / T - 1 / 4) 0 with h2 | h2 <;>
  rcases le_total (incident v 3 / T - 1 / 4) 0 with h3 | h3 <;>
  simp only [max_eq_left, max_eq_right, h0, h1, h2, h3] <;>
  linarith


noncomputable def V (h : ℝ) : Vertices :=
  ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[1 - h, h, 0], !₂[1 - h, 0, h]]

theorem dist_vec (a b c a' b' c' : ℝ) :
    dist (!₂[a, b, c] : Point) !₂[a', b', c'] = √((a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

theorem coord0 (x : Point) (s : Point) : |x 0 - s 0| ≤ dist x s := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (x - s) 0
  simpa [Real.norm_eq_abs] using this

theorem part2 (ε : ℝ) (hε : 0 < ε) : ∃ v : Vertices, unitTetrahedron v ∧
    1 / 4 - ε < dist (wireCenter v) (solidCenter v) := by
  set h := min ε 1 / 8 with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 / 8 := by rw [hh]; have := min_le_right ε 1; linarith
  have hhe : h ≤ ε / 8 := by rw [hh]; have := min_le_left ε 1; linarith
  set r := √((1 - h) ^ 2 + h ^ 2) with hr
  set q := √(2 * h ^ 2) with hq
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have rsq : r ^ 2 = (1 - h) ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have qsq : q ^ 2 = 2 * h ^ 2 := Real.sq_sqrt (by positivity)
  have r1 : r ≤ 1 := by nlinarith
  have qh : q ≤ 2 * h := by nlinarith
  have qpos : 0 < q := Real.sqrt_pos.2 (by positivity)
  have rpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have e01 : dist (V h 0) (V h 1) = 1 := by
    show dist (!₂[0, 0, 0] : Point) !₂[1, 0, 0] = 1
    rw [dist_vec]; norm_num
  have e02 : dist (V h 0) (V h 2) = r := by
    show dist (!₂[0, 0, 0] : Point) !₂[1 - h, h, 0] = r
    rw [dist_vec, hr]; congr 1; ring
  have e03 : dist (V h 0) (V h 3) = r := by
    show dist (!₂[0, 0, 0] : Point) !₂[1 - h, 0, h] = r
    rw [dist_vec, hr]; congr 1; ring
  have e12 : dist (V h 1) (V h 2) = q := by
    show dist (!₂[1, 0, 0] : Point) !₂[1 - h, h, 0] = q
    rw [dist_vec, hq]; congr 1; ring
  have e13 : dist (V h 1) (V h 3) = q := by
    show dist (!₂[1, 0, 0] : Point) !₂[1 - h, 0, h] = q
    rw [dist_vec, hq]; congr 1; ring
  have e23 : dist (V h 2) (V h 3) = q := by
    show dist (!₂[1 - h, h, 0] : Point) !₂[1 - h, 0, h] = q
    rw [dist_vec, hq]; congr 1; ring
  have hsym : ∀ i j, dist (V h i) (V h j) = dist (V h j) (V h i) := fun i j => dist_comm _ _
  have hall : ∀ i j : Fin 4, i ≠ j → 0 < dist (V h i) (V h j) ∧ dist (V h i) (V h j) ≤ 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
      | (rw [e01]; constructor <;> norm_num)
      | (rw [e02]; exact ⟨rpos, r1⟩)
      | (rw [e03]; exact ⟨rpos, r1⟩)
      | (rw [e12]; exact ⟨qpos, by linarith⟩)
      | (rw [e13]; exact ⟨qpos, by linarith⟩)
      | (rw [e23]; exact ⟨qpos, by linarith⟩)
      | (rw [hsym, e01]; constructor <;> norm_num)
      | (rw [hsym, e02]; exact ⟨rpos, r1⟩)
      | (rw [hsym, e03]; exact ⟨rpos, r1⟩)
      | (rw [hsym, e12]; exact ⟨qpos, by linarith⟩)
      | (rw [hsym, e13]; exact ⟨qpos, by linarith⟩)
      | (rw [hsym, e23]; exact ⟨qpos, by linarith⟩)
  refine ⟨V h, ⟨?_, ?_, ?_, ⟨0, 1, e01⟩⟩, ?_⟩
  · intro i j hij
    by_contra hne
    have := (hall i j hne).1
    rw [hij, dist_self] at this
    exact lt_irrefl _ this
  · unfold nondegenerate
    simp [V]
    positivity
  · intro i j
    by_cases hij : i = j
    · rw [hij, dist_self]; norm_num
    · exact (hall i j hij).2
  · have I0 : incident (V h) 0 = 1 + 2 * r := by
      unfold incident; rw [Fin.sum_univ_four, dist_self, e01, e02, e03]; ring
    have I1 : incident (V h) 1 = 1 + 2 * q := by
      unfold incident; rw [Fin.sum_univ_four, dist_self, hsym 1 0, e01, e12, e13]; ring
    have I2 : incident (V h) 2 = r + 2 * q := by
      unfold incident; rw [Fin.sum_univ_four, dist_self, hsym 2 0, hsym 2 1, e02, e12, e23]; ring
    have I3 : incident (V h) 3 = r + 2 * q := by
      unfold incident
      rw [Fin.sum_univ_four, dist_self, hsym 3 0, hsym 3 1, hsym 3 2, e03, e13, e23]; ring
    have w0 : wireCenter (V h) 0 =
        ((1 + 2 * q) + 2 * (r + 2 * q) * (1 - h)) / (2 + 4 * r + 6 * q) := by
      unfold wireCenter
      simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four, PiLp.add_apply, I0, I1, I2, I3]
      simp [V]
      field_simp
      ring
    have s0 : solidCenter (V h) 0 = (3 - 2 * h) / 4 := by
      unfold solidCenter
      simp [Fin.sum_univ_four, V]
      ring
    refine lt_of_lt_of_le ?_ (coord0 _ _)
    rw [w0, s0]
    have hD : 0 < 2 + 4 * r + 6 * q := by positivity
    have key2 : ((1 + 2 * q) + 2 * (r + 2 * q) * (1 - h)) / (2 + 4 * r + 6 * q) <
        (3 - 2 * h) / 4 - (1 / 4 - ε) := by
      rw [div_lt_iff₀ hD]
      nlinarith [mul_nonneg q0 hh0.le, mul_nonneg r0 hh0.le,
        mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) r0)
          (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) q0)) (by linarith : (0:ℝ) ≤ ε - h / 2)]
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem X_main :
    (∀ v : Vertices, unitTetrahedron v → dist (wireCenter v) (solidCenter v) < 1/4) ∧
    ∀ ε : ℝ, 0 < ε → ∃ v : Vertices, unitTetrahedron v ∧
      1/4 - ε < dist (wireCenter v) (solidCenter v) :=
  ⟨part1, part2⟩

end OMA.X_mo_403778

theorem OMA.solution : type_of% @OMA.S_mo_403778.main := OMA.X_mo_403778.X_main
