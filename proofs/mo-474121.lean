import OMAStatements.S_mo_474121

-- Problem: Is the norm of first or second level of of signature a convex function?
-- Upstream: formal-conjectures statements/mo-474121.lean:0 (declaration OMA.S_mo_474121.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_474121.main := by
  dsimp only [OMA.S_mo_474121.levelOne, OMA.S_mo_474121.oneNormSq,
    OMA.S_mo_474121.levelTwo, OMA.S_mo_474121.twoNormSq]
  constructor
  · intro d p
    constructor
    · refine ⟨convex_univ, fun x _ y _ t u ht hu _ => ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hmul : (t • x + u • y) i * p i = t * (x i * p i) + u * (y i * p i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hmul]
      have ht1 : |t * (x i * p i)| = t * |x i * p i| := by
        rw [abs_mul, abs_of_nonneg ht]
      have hu1 : |u * (y i * p i)| = u * |y i * p i| := by
        rw [abs_mul, abs_of_nonneg hu]
      exact (abs_add_le _ _).trans (add_le_add ht1.le hu1.le)
    · refine ⟨convex_univ, fun x _ y _ t u ht hu _ => ?_⟩
      simp only [smul_eq_mul]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      let vx : Fin d → ℝ := fun i => x i * p i
      let vy : Fin d → ℝ := fun i => y i * p i
      have hxnn : 0 ≤ ∑ i : Fin d, vx i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hynn : 0 ≤ ∑ i : Fin d, vy i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcs : (∑ i : Fin d, vx i * vy i) ^ 2 ≤
          (√(∑ i : Fin d, vx i ^ 2) * √(∑ i : Fin d, vy i ^ 2)) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) vx vy
        have hrhs : (√(∑ i : Fin d, vx i ^ 2) * √(∑ i : Fin d, vy i ^ 2)) ^ 2 =
            (∑ i : Fin d, vx i ^ 2) * (∑ i : Fin d, vy i ^ 2) := by
          calc
            (√(∑ i : Fin d, vx i ^ 2) * √(∑ i : Fin d, vy i ^ 2)) ^ 2
                = √(∑ i : Fin d, vx i ^ 2) ^ 2 * √(∑ i : Fin d, vy i ^ 2) ^ 2 := by ring
            _ = (∑ i : Fin d, vx i ^ 2) * (∑ i : Fin d, vy i ^ 2) := by
                  rw [Real.sq_sqrt hxnn, Real.sq_sqrt hynn]
        linarith
      have hdot : ∑ i : Fin d, vx i * vy i ≤
          √(∑ i : Fin d, vx i ^ 2) * √(∑ i : Fin d, vy i ^ 2) :=
        (abs_le_of_sq_le_sq' hcs (by positivity)).2
      have hlhs : ∑ i : Fin d, ((t • x + u • y) i * p i) ^ 2 =
          t ^ 2 * (∑ i : Fin d, vx i ^ 2) + 2 * t * u * (∑ i : Fin d, vx i * vy i) +
            u ^ 2 * (∑ i : Fin d, vy i ^ 2) := by
        have hstep : ∀ i : Fin d, ((t • x + u • y) i * p i) ^ 2 =
            t ^ 2 * vx i ^ 2 + 2 * t * u * (vx i * vy i) + u ^ 2 * vy i ^ 2 := by
          intro i
          simp only [vx, vy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hrhs2 : (t * √(∑ i : Fin d, vx i ^ 2) + u * √(∑ i : Fin d, vy i ^ 2)) ^ 2 =
          t ^ 2 * (∑ i : Fin d, vx i ^ 2) +
            2 * t * u * (√(∑ i : Fin d, vx i ^ 2) * √(∑ i : Fin d, vy i ^ 2)) +
            u ^ 2 * (∑ i : Fin d, vy i ^ 2) := by
        calc
          (t * √(∑ i : Fin d, vx i ^ 2) + u * √(∑ i : Fin d, vy i ^ 2)) ^ 2
              = t ^ 2 * √(∑ i : Fin d, vx i ^ 2) ^ 2 +
                  2 * t * u * (√(∑ i : Fin d, vx i ^ 2) * √(∑ i : Fin d, vy i ^ 2)) +
                  u ^ 2 * √(∑ i : Fin d, vy i ^ 2) ^ 2 := by ring
          _ = t ^ 2 * (∑ i : Fin d, vx i ^ 2) +
                2 * t * u * (√(∑ i : Fin d, vx i ^ 2) * √(∑ i : Fin d, vy i ^ 2)) +
                u ^ 2 * (∑ i : Fin d, vy i ^ 2) := by
                rw [Real.sq_sqrt hxnn, Real.sq_sqrt hynn]
      change ∑ i : Fin d, ((t • x + u • y) i * p i) ^ 2 ≤
        (t * √(∑ i : Fin d, vx i ^ 2) + u * √(∑ i : Fin d, vy i ^ 2)) ^ 2
      rw [hlhs, hrhs2]
      have hmul2 : 2 * t * u * (∑ i : Fin d, vx i * vy i) ≤
          2 * t * u * (√(∑ i : Fin d, vx i ^ 2) * √(∑ i : Fin d, vy i ^ 2)) :=
        mul_le_mul_of_nonneg_left hdot (by positivity)
      linarith
  · let p : Fin 4 → Fin 2 → ℝ := fun k i =>
      if k = 0 ∧ i = 0 then 1
      else if k = 1 ∧ i = 1 then 1
      else if k = 2 ∧ i = 0 then -1
      else if k = 3 ∧ i = 1 then -1
      else 0
    let S (i j : Fin 2) : ℝ :=
      ∑ k : Fin 4, (p k i * p k j / 2 + ∑ l with k < l, p k i * p l j)
    have hS00 : S 0 0 = 0 := by
      dsimp only [S]
      simp only [Finset.sum_filter, Fin.sum_univ_four, ← Fin.val_fin_lt, Fin.ext_iff, p]
      norm_num
    have hS01 : S 0 1 = 1 := by
      dsimp only [S]
      simp only [Finset.sum_filter, Fin.sum_univ_four, ← Fin.val_fin_lt, Fin.ext_iff, p]
      norm_num
    have hS10 : S 1 0 = -1 := by
      dsimp only [S]
      simp only [Finset.sum_filter, Fin.sum_univ_four, ← Fin.val_fin_lt, Fin.ext_iff, p]
      norm_num
    have hS11 : S 1 1 = 0 := by
      dsimp only [S]
      simp only [Finset.sum_filter, Fin.sum_univ_four, ← Fin.val_fin_lt, Fin.ext_iff, p]
      norm_num
    let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let y : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    refine ⟨p, ?_, ?_⟩
    · intro hconv
      rcases hconv with ⟨_, h⟩
      have hineq := h (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      change (∑ i : Fin 2, ∑ j : Fin 2,
          |((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i *
            ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) j * S i j|) ≤
        (1 / 2 : ℝ) • (∑ i : Fin 2, ∑ j : Fin 2, |x i * x j * S i j|) +
          (1 / 2 : ℝ) • (∑ i : Fin 2, ∑ j : Fin 2, |y i * y j * S i j|) at hineq
      simp only [smul_eq_mul, Fin.sum_univ_two, hS00, hS01, hS10, hS11,
        Pi.add_apply, Pi.smul_apply, x, y, Fin.ext_iff] at hineq
      norm_num at hineq
    · intro hconv
      rcases hconv with ⟨_, h⟩
      have hineq := h (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      change √(∑ i : Fin 2, ∑ j : Fin 2,
          (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i *
            ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) j * S i j) ^ 2) ≤
        (1 / 2 : ℝ) • √(∑ i : Fin 2, ∑ j : Fin 2, (x i * x j * S i j) ^ 2) +
          (1 / 2 : ℝ) • √(∑ i : Fin 2, ∑ j : Fin 2, (y i * y j * S i j) ^ 2) at hineq
      simp only [smul_eq_mul, Fin.sum_univ_two, hS00, hS01, hS10, hS11,
        Pi.add_apply, Pi.smul_apply, x, y, Fin.ext_iff] at hineq
      norm_num at hineq
      have hneg := (Real.sqrt_le_iff.mp hineq).2
      norm_num at hneg
