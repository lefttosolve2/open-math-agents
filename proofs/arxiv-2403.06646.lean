import OMAStatements.S_arxiv_2403_06646

open Filter Topology
open OMA.S_arxiv_2403_06646

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_06646.main := by
  intro N interior centers farthest hpos hsmall hfar
  let d : Fin N → Fin N → ℝ :=
    fun i j => distanceSquared (centers i) (centers (farthest j))
  let ν : ℕ → ℝ := fun k => (k : ℝ) + 2
  let c : ℕ → Fin N → Fin N → ℝ := fun k i j =>
    if interior i then d i j * (Real.log (d i j) / 2 + (ν k)⁻¹)
    else d i j ^ 2 * (Real.log (d i j) / 2)
  let cLimit : Fin N → Fin N → ℝ := fun i j =>
    if interior i then d i j * (Real.log (d i j) / 2)
    else d i j ^ 2 * (Real.log (d i j) / 2)
  let scaled : ℕ → Matrix (Fin N) (Fin N) ℝ :=
    fun k i j => (d i j / d i i) ^ k * c k i j
  let limit : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i => cLimit i i
  have hν : Tendsto (fun k => (ν k)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hc (i j : Fin N) : Tendsto (fun k => c k i j) atTop (𝓝 (cLimit i j)) := by
    by_cases hi : interior i
    · simpa [c, cLimit, hi] using
        (tendsto_const_nhds (x := d i j)).mul
          ((tendsto_const_nhds (x := Real.log (d i j) / 2)).add hν)
    · simp [c, cLimit, hi]
  have hscaled : Tendsto scaled atTop (𝓝 limit) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hij : i = j
    · subst j
      have hd : d i i ≠ 0 := ne_of_gt (hpos i)
      simpa [scaled, limit, hd] using hc i i
    · have h0 : 0 ≤ d i j := by
        unfold d distanceSquared
        positivity
      have h1 : d i j / d i i < 1 :=
        (div_lt_one (hpos i)).mpr (hfar i (farthest j) (fun h => hij (farthest.injective h).symm))
      have hp : Tendsto (fun k : ℕ => (d i j / d i i) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h0 (hpos i).le) h1
      simpa [scaled, limit, Matrix.diagonal_apply_ne _ hij] using hp.mul (hc i j)
  have hlimit : limit.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hd : d i i ≠ 0 := ne_of_gt (hpos i)
    have hlog : Real.log (d i i) / 2 ≠ 0 :=
      div_ne_zero (ne_of_lt (Real.log_neg (hpos i) (hsmall i))) (by norm_num)
    by_cases hi : interior i <;> simp [cLimit, hi, hd, hlog]
  have hdet : Tendsto (fun k => (scaled k).det) atTop (𝓝 limit.det) :=
    (by fun_prop : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => M.det)).tendsto
      limit |>.comp hscaled
  have hne : ∀ᶠ k in atTop, (scaled k).det ≠ 0 :=
    hdet.eventually (isOpen_ne.mem_nhds hlimit)
  filter_upwards [hne] with k hk
  intro hzero
  let rowFactor : Fin N → ℝ := fun i =>
    (d i i) ^ k * if interior i then 4 * (ν k) ^ 2 else 1
  have hrows : (Matrix.diagonal rowFactor) * scaled k =
      (kansa interior centers k).submatrix id farthest := by
    ext i j
    rw [Matrix.diagonal_mul]
    change rowFactor i * ((d i j / d i i) ^ k * c k i j) = _
    have key : (d i i) ^ k * (d i j / d i i) ^ k = (d i j) ^ k := by
      rw [← mul_pow, mul_div_cancel₀ (d i j) (ne_of_gt (hpos i))]
    simp only [Matrix.submatrix_apply, id_eq, kansa]
    change _ = if interior i then
      4 * (ν k) ^ 2 * (d i j) ^ (k + 1) * (Real.log (d i j) / 2 + (ν k)⁻¹)
      else (d i j) ^ (k + 2) * (Real.log (d i j) / 2)
    by_cases hi : interior i
    · simp only [rowFactor, c, hi, if_true, pow_succ]
      linear_combination (4 * (ν k) ^ 2 * (d i j) *
        (Real.log (d i j) / 2 + (ν k)⁻¹)) * key
    · simp only [rowFactor, c, hi, Bool.false_eq_true, if_false, mul_one, pow_add]
      linear_combination (d i j ^ 2 * (Real.log (d i j) / 2)) * key
  have hrowFactor : (Matrix.diagonal rowFactor).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply mul_ne_zero (pow_ne_zero _ (ne_of_gt (hpos i)))
    have hv : 0 < ν k := by dsimp [ν]; positivity
    by_cases hi : interior i <;> simp [hi, ne_of_gt hv]
  have hprod := congrArg Matrix.det hrows
  rw [Matrix.det_mul, Matrix.det_permute', hzero, mul_zero] at hprod
  exact hk ((mul_eq_zero.mp hprod).resolve_left hrowFactor)
