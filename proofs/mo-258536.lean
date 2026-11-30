import OMAStatements.S_mo_258536

open Finset Complex

private theorem cosine_product (n : ℕ) :
    ∏ i ∈ range n, (4 * Real.cos (Real.pi * ((i : ℝ) + 1) /
      ((n : ℝ) + n + 1)) ^ 2) = 1 := by
  let m := n + n + 1
  let ζ := exp (2 * (Real.pi : ℂ) * I / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := isPrimitiveRoot_exp m (by dsimp [m]; omega)
  have hpoly := X_pow_sub_C_eq_prod hζ (by dsimp [m]; omega)
    (one_pow m : (1 : ℂ) ^ m = 1)
  have hfull : (-1 : ℂ) ^ m - 1 = ∏ i ∈ range m, (-1 - ζ ^ i) := by
    simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod, mul_one] using congrArg (Polynomial.eval (-1 : ℂ)) hpoly
  have hodd : Odd m := ⟨n, by dsimp [m]; omega⟩
  have hsign : (-1 : ℂ) ^ m = -1 :=
    (neg_one_pow_eq_neg_one_iff_odd (by norm_num)).2 hodd
  rw [hsign] at hfull
  let f : ℕ → ℂ := fun i => -1 - ζ ^ (i + 1)
  have hf : ∏ i ∈ range (n + n), f i = 1 := by
    change (-1 : ℂ) - 1 = ∏ i ∈ range (n + n + 1), (-1 - ζ ^ i) at hfull
    rw [prod_range_succ'] at hfull
    simp only [pow_zero] at hfull
    apply mul_right_cancel₀ (show (-1 : ℂ) - 1 ≠ 0 by norm_num)
    simpa only [f, one_mul] using hfull.symm
  have hreflect :
      (∏ i ∈ range n, f (n + i)) = ∏ i ∈ range n, f (n + n - 1 - i) := by
    rw [← prod_range_reflect (fun i => f (n + i)) n]
    apply prod_congr rfl
    intro i hi
    rw [mem_range] at hi
    congr 1
    omega
  have hpair (i : ℕ) (hi : i < n) :
      f i * f (n + n - 1 - i) =
        ((4 * Real.cos (Real.pi * ((i : ℝ) + 1) / ((n : ℝ) + n + 1)) ^ 2 : ℝ) : ℂ) := by
    let t : ℝ := Real.pi * ((i : ℝ) + 1) / ((n : ℝ) + n + 1)
    let a := exp ((t : ℂ) * I)
    let b := exp (-(t : ℂ) * I)
    have hab : a * b = 1 := by
      dsimp [a, b]
      rw [← exp_add]
      simp
    have hz : ζ ^ (i + 1) = a ^ 2 := by
      dsimp [ζ, a]
      rw [← exp_nat_mul, ← exp_nat_mul]
      congr 1
      dsimp [t, m]
      push_cast
      ring
    have hmul : ζ ^ (i + 1) * ζ ^ (n + n - 1 - i + 1) = 1 := by
      rw [← pow_add, show (i + 1) + (n + n - 1 - i + 1) = m by dsimp [m]; omega]
      exact hζ.pow_eq_one
    have hz' : ζ ^ (n + n - 1 - i + 1) = b ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero _ (exp_ne_zero ((t : ℂ) * I)))
      rw [← hz, hmul, hz, ← mul_pow, hab, one_pow]
    have hcos : a + b = 2 * (Real.cos t : ℂ) := by
      rw [ofReal_cos, Complex.cos]
      dsimp [a, b]
      ring
    change (-1 - ζ ^ (i + 1)) * (-1 - ζ ^ (n + n - 1 - i + 1)) =
      ((4 * Real.cos t ^ 2 : ℝ) : ℂ)
    rw [hz, hz']
    push_cast
    calc
      (-1 - a ^ 2) * (-1 - b ^ 2) = (a + b) ^ 2 := by
        linear_combination (a * b - 1) * hab
      _ = 4 * (Real.cos t : ℂ) ^ 2 := by rw [hcos]; ring
      _ = 4 * Complex.cos (t : ℂ) ^ 2 := by rw [ofReal_cos]
  rw [prod_range_add, hreflect, ← prod_mul_distrib] at hf
  have hc : (∏ i ∈ range n,
      ((4 * Real.cos (Real.pi * ((i : ℝ) + 1) / ((n : ℝ) + n + 1)) ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← hf]
    exact prod_congr rfl fun i hi => (hpair i (mem_range.mp hi)).symm
  rw [← ofReal_prod] at hc
  exact_mod_cast hc

theorem OMA.solution : type_of% @OMA.S_mo_258536.main := by
  intro n
  rw [← cosine_product n]
  symm
  unfold OMA.S_mo_258536.K
  refine prod_nbij' (fun i _ => i + 1) (fun l => l 0 - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [Fintype.mem_piFinset]
    intro j
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro l hl
    have h := mem_Icc.mp (Fintype.mem_piFinset.mp hl 0)
    exact mem_range.mpr (by omega)
  · intro i hi
    simp
  · intro l hl
    have h := mem_Icc.mp (Fintype.mem_piFinset.mp hl 0)
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    omega
  · intro i hi
    simp only [Fin.sum_univ_one, Nat.cast_add, Nat.cast_one, two_mul]
