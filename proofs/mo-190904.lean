import OMAStatements.S_mo_190904

open Finset OMA.S_mo_190904

private theorem ratio_closed (x : ℕ) (hx : 0 < x) (k : ℕ) :
    ratio x k = (x : ℝ) * ((x : ℝ) + 1) /
      (((x : ℝ) + k) * ((x : ℝ) + k + 1)) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  induction k with
  | zero =>
      simp [ratio, mul_ne_zero hx'.ne' (by positivity : (x : ℝ) + 1 ≠ 0)]
  | succ k ih =>
      have step : ratio x (k + 1) = ratio x k *
          (((x : ℝ) + k) / ((x : ℝ) + 2 + k)) := by
        unfold ratio
        exact prod_range_succ _ _
      rw [step, ih]
      push_cast
      field_simp
      ring

private theorem zero_hypergeom (t : ℕ) : hypergeom 0 t = id := by
  funext u
  have vanish {k : ℕ} (hk : k ≠ 0) : ratio 0 k = 0 := by
    unfold ratio
    exact prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk)) (by norm_num)
  unfold hypergeom
  simp only [Nat.sub_zero, Nat.zero_add, pow_one, id_eq]
  have hs : ∑ k ∈ range (t + 1), ratio 0 k * (t.choose k : ℝ) * (-u) ^ k = 1 := by
    rw [sum_eq_single 0]
    · simp [ratio]
    · intro k _ hk
      simp [vanish hk]
    · simp
  simp [hs]

/-- After two derivatives the factorial ratio cancels, leaving a binomial power with
nonnegative factors on the required interval. -/
theorem OMA.solution : type_of% @OMA.S_mo_190904.main := by
  intro x t _
  cases x with
  | zero =>
    rw [zero_hypergeom]
    exact convexOn_id (convex_Ioo _ _)
  | succ y =>
    let m := t - (y + 1)
    let a : ℕ → ℝ := fun k => ratio (y + 1) k * (m.choose k : ℝ) * (-1) ^ k
    let f : ℝ → ℝ := fun u => ∑ k ∈ range (m + 1), a k * u ^ (y + k + 2)
    let f' : ℝ → ℝ := fun u =>
      ∑ k ∈ range (m + 1), (a k * ((y + k + 2 : ℕ) : ℝ)) * u ^ (y + k + 1)
    let f'' : ℝ → ℝ := fun u =>
      ∑ k ∈ range (m + 1), (a k * ((y + k + 2 : ℕ) : ℝ) * ((y + k + 1 : ℕ) : ℝ)) *
        u ^ (y + k)
    have hf : hypergeom (y + 1) t = f := by
      funext u
      change u ^ (y + 1 + 1) *
        (∑ k ∈ range (m + 1), ratio (y + 1) k * (m.choose k : ℝ) * (-u) ^ k) = _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      dsimp [a]
      rw [show y + k + 2 = y + 1 + 1 + k by omega, pow_add,
        show -u = (-1 : ℝ) * u by ring, mul_pow]
      ring
    have df (u : ℝ) : HasDerivAt f (f' u) u := by
      apply HasDerivAt.fun_sum
      intro k _
      simpa [mul_assoc] using (hasDerivAt_pow (y + k + 2) u).const_mul (a k)
    have ddf (u : ℝ) : HasDerivAt f' (f'' u) u := by
      apply HasDerivAt.fun_sum
      intro k _
      simpa [mul_assoc] using
        (hasDerivAt_pow (y + k + 1) u).const_mul (a k * ((y + k + 2 : ℕ) : ℝ))
    have formula (u : ℝ) : f'' u = ((y : ℝ) + 1) * ((y : ℝ) + 2) * u ^ y * (1 - u) ^ m := by
      have sums : ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (-u) ^ k = (1 - u) ^ m := by
        rw [show 1 - u = -u + 1 by ring, add_pow]
        apply sum_congr rfl
        intro k _
        simp [mul_comm]
      rw [← sums, mul_sum]
      apply sum_congr rfl
      intro k _
      dsimp [a]
      rw [ratio_closed (y + 1) (by omega), pow_add,
        show -u = (-1 : ℝ) * u by ring, mul_pow]
      push_cast
      field_simp <;> ring
    rw [hf]
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 1)
      ((continuous_iff_continuousAt.mpr fun u => (df u).continuousAt).continuousOn)
      (fun u _ => (df u).hasDerivWithinAt) (fun u _ => (ddf u).hasDerivWithinAt)
    intro u hu
    have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hu
    rw [formula]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hu'.1.le _))
      (pow_nonneg (sub_nonneg.mpr hu'.2.le) _)
