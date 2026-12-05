import OMAStatements.S_mo_455929

open Filter Topology

private noncomputable def a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem a_pos (n : ℕ) : 0 < a n := by unfold a; positivity

private theorem a_zero : Tendsto a atTop (𝓝 0) := by
  unfold a
  simpa only using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private noncomputable def base (x : ℝ) : ℝ := 2 * Real.sqrt (max x 0)

private noncomputable def drift (n : ℕ) (x : ℝ) : ℝ :=
  2 * Real.sqrt (max x 0 + a n ^ 2) - (if Even n then 2 * a n else 0)

private noncomputable def sol (n : ℕ) (t : ℝ) : ℝ := if Even n then 0 else t^2 + 2 * a n * t

private theorem root_lipschitz (n : ℕ) (x y : ℝ) :
    |Real.sqrt (max x 0 + a n ^ 2) - Real.sqrt (max y 0 + a n ^ 2)| ≤
      |x - y| / (2 * a n) := by
  let X := Real.sqrt (max x 0 + a n ^ 2)
  let Y := Real.sqrt (max y 0 + a n ^ 2)
  have hx : X ^ 2 = max x 0 + a n ^ 2 := Real.sq_sqrt (by positivity)
  have hy : Y ^ 2 = max y 0 + a n ^ 2 := Real.sq_sqrt (by positivity)
  have ha := a_pos n
  have hX : a n ≤ X := by
    dsimp [X]
    exact (Real.le_sqrt (le_of_lt ha) (by positivity)).2 (by linarith [le_max_right x 0])
  have hY : a n ≤ Y := by
    dsimp [Y]
    exact (Real.le_sqrt (le_of_lt ha) (by positivity)).2 (by linarith [le_max_right y 0])
  have he : (X - Y) * (X + Y) = max x 0 - max y 0 := by nlinarith
  change |X - Y| ≤ _
  rw [le_div_iff₀ (by positivity)]
  have hprod : |X - Y| * (X + Y) = |max x 0 - max y 0| := by
    rw [← abs_of_nonneg (show 0 ≤ X + Y by linarith), ← abs_mul, he]
  calc
    _ ≤ |X - Y| * (X + Y) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |max x 0 - max y 0| := hprod
    _ ≤ |x - y| := by
      rcases le_total 0 x with hxx | hxx <;> rcases le_total 0 y with hyy | hyy
      · rw [max_eq_left hxx, max_eq_left hyy]
      · rw [max_eq_left hxx, max_eq_right hyy, sub_zero, abs_of_nonneg hxx,
          abs_of_nonneg (show 0 ≤ x - y by linarith)]
        linarith
      · rw [max_eq_right hxx, max_eq_left hyy, zero_sub, abs_neg, abs_of_nonneg hyy,
          abs_of_nonpos (show x - y ≤ 0 by linarith)]
        linarith
      · rw [max_eq_right hxx, max_eq_right hyy, sub_self, abs_zero]
        exact abs_nonneg _

private theorem root_error (n : ℕ) (x : ℝ) :
    0 ≤ Real.sqrt (max x 0 + a n ^ 2) - Real.sqrt (max x 0) ∧
    Real.sqrt (max x 0 + a n ^ 2) - Real.sqrt (max x 0) ≤ a n := by
  let X := Real.sqrt (max x 0 + a n ^ 2)
  let Y := Real.sqrt (max x 0)
  have hX : X ^ 2 = max x 0 + a n ^ 2 := Real.sq_sqrt (by positivity)
  have hY : Y ^ 2 = max x 0 := Real.sq_sqrt (le_max_right _ _)
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hXY : Y ≤ X := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  change 0 ≤ X - Y ∧ X - Y ≤ a n
  refine ⟨sub_nonneg.mpr hXY, ?_⟩
  by_contra! h
  nlinarith [mul_pos (show 0 < X - Y - a n by linarith)
    (show 0 < X + Y + a n by linarith [a_pos n]),
    mul_nonneg hY0 (a_pos n).le]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_455929.main := by
  refine ⟨base, drift, sol, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨⟨(a n)⁻¹, inv_nonneg.mpr (a_pos n).le⟩, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simp only [Real.dist_eq, drift]
    rw [show 2 * Real.sqrt (max x 0 + a n ^ 2) - (if Even n then 2 * a n else 0) -
        (2 * Real.sqrt (max y 0 + a n ^ 2) - (if Even n then 2 * a n else 0)) =
        2 * (Real.sqrt (max x 0 + a n ^ 2) - Real.sqrt (max y 0 + a n ^ 2)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_left (root_lipschitz n x y) (by norm_num)).trans_eq ?_
    change 2 * (|x - y| / (2 * a n)) = (a n)⁻¹ * |x - y|
    field_simp [(a_pos n).ne']
  · intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp a_zero) (ε / 2) (by positivity)] with n hn x _
    have ha : a n < ε / 2 := by
      simpa [Real.dist_eq, abs_of_pos (a_pos n)] using hn
    rw [Real.dist_eq, abs_lt]
    obtain ⟨hl, hu⟩ := root_error n x
    by_cases h : Even n <;> simp only [drift, base, h, if_true, if_false] <;>
      constructor <;> linarith
  · intro n
    constructor
    · simp [sol]
    · intro t ht
      have ht0 : 0 ≤ t := ht.1
      by_cases h : Even n
      · have hroot : Real.sqrt (max (0 : ℝ) 0 + a n ^ 2) = a n := by
          simp [Real.sqrt_sq (a_pos n).le]
        have hs : sol n = fun _ => 0 := by funext x; simp [sol, h]
        rw [hs]
        simpa only [drift, h, if_true, hroot, sub_self] using
          (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℝ))
      · have hpoly : 0 ≤ t^2 + 2 * a n * t := by
          exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (a_pos n).le) ht0)
        have hroot : Real.sqrt (max (t^2 + 2 * a n * t) 0 + a n ^ 2) = t + a n := by
          rw [max_eq_left hpoly, show t^2 + 2 * a n * t + a n ^ 2 = (t + a n)^2 by ring,
            Real.sqrt_sq (add_nonneg ht0 (a_pos n).le)]
        have hd := ((hasDerivAt_id t).pow 2).add ((hasDerivAt_id t).const_mul (2 * a n))
        have hs : sol n = fun x => x^2 + 2 * a n * x := by
          funext x
          simp [sol, h]
        have hderiv : drift n (sol n t) = 2 * t + 2 * a n := by
          rw [hs]
          simp [drift, h, hroot]
          ring
        rw [hderiv, hs]
        convert! hd.hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1) using 1
        all_goals first | rfl | norm_num [id]
  · rintro ⟨y, hy⟩
    have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, by omega⟩
    have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, by omega⟩
    have heven (n : ℕ) : Even (2 * n) := ⟨n, by omega⟩
    have hodd (n : ℕ) : ¬ Even (2 * n + 1) := by
      rintro ⟨k, hk⟩
      omega
    have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 y) := by
      simpa [Function.comp_def, sol, heven] using hy.comp he
    have hy0 : y = 0 := tendsto_nhds_unique hzero tendsto_const_nhds
    have hone : Tendsto (fun n : ℕ => 1 + 2 * a (2 * n + 1)) atTop (𝓝 y) := by
      simpa [Function.comp_def, sol, hodd] using hy.comp ho
    have hone' : Tendsto (fun n : ℕ => 1 + 2 * a (2 * n + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((a_zero.comp ho).const_mul 2)
    have hy1 : y = 1 := tendsto_nhds_unique hone hone'
    linarith
