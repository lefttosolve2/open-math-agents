import OMAReductions.R_RiemannZetaValues_irrational_nine_R1_H1_R1
-- Credit: @Oceanswave

/-!
# Proof of `RiemannZetaValues.irrational_nine.R1.H1.R1.H1`

For every integer `k ≥ 2`, we prove that `riemannZeta (k : ℂ)` equals the real `p`-series
`x = ∑' n : ℕ, 1 / (n : ℝ) ^ k`, split both `x` and `η(k) = ∑' n : ℕ, (-1)^n / (n + 1)^k` into
even and odd indices via `tsum_even_add_odd` to derive Euler's identity
`η(k) = (1 - 2 / 2^k) * x`, and deduce `Transcendental ℚ x` from `Transcendental ℚ η(k)` since
`1 - 2 / 2^k ∈ ℚ` is algebraic over `ℚ`.
-/

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_nine_R1_H1_R1.H1 := by
  intro k hk hη
  have hk1 : 1 < k := by omega
  have hf : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr hk1
  let x : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k
  have hζx : riemannZeta (k : ℂ) = (x : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hk1]
    change (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ k) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k : ℝ) : ℂ)
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast
    rfl
  let a : ℕ → ℝ := fun n => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k
  let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ k
  have ha : Summable a :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) 1).mpr hf
  have hx_eq : x = ∑' n : ℕ, a n := by
    change (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k) = ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k
    rw [hf.tsum_eq_zero_add, Nat.cast_zero, zero_pow (by omega), div_zero, zero_add]
  have ha_even : Summable (fun m : ℕ => a (2 * m)) :=
    ha.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ha_odd : Summable (fun m : ℕ => a (2 * m + 1)) :=
    ha.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hb_even_eq : (fun m : ℕ => b (2 * m)) = fun m : ℕ => a (2 * m) := by
    ext m
    change (-1 : ℝ) ^ (2 * m) / ((2 * m + 1 : ℕ) : ℝ) ^ k = (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ k
    rw [pow_mul, neg_one_sq, one_pow]
  have hb_odd_eq : (fun m : ℕ => b (2 * m + 1)) = fun m : ℕ => -a (2 * m + 1) := by
    ext m
    change (-1 : ℝ) ^ (2 * m + 1) / ((2 * m + 1 + 1 : ℕ) : ℝ) ^ k =
      -((1 : ℝ) / ((2 * m + 1 + 1 : ℕ) : ℝ) ^ k)
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_div]
  have hb_even : Summable (fun m : ℕ => b (2 * m)) := by
    rw [hb_even_eq]
    exact ha_even
  have hb_odd : Summable (fun m : ℕ => b (2 * m + 1)) := by
    rw [hb_odd_eq]
    exact ha_odd.neg
  have ha_split : (∑' m : ℕ, a (2 * m)) + (∑' m : ℕ, a (2 * m + 1)) = x := by
    rw [hx_eq]
    exact tsum_even_add_odd ha_even ha_odd
  have hb_split : (∑' m : ℕ, a (2 * m)) - (∑' m : ℕ, a (2 * m + 1)) = ∑' n : ℕ, b n := by
    have h := tsum_even_add_odd hb_even hb_odd
    rw [hb_even_eq, hb_odd_eq, tsum_neg, ← sub_eq_add_neg] at h
    exact h
  have ha_odd_eq : (∑' m : ℕ, a (2 * m + 1)) = ((1 : ℝ) / (2 : ℝ) ^ k) * x := by
    rw [hx_eq, ← Summable.tsum_mul_left ((1 : ℝ) / (2 : ℝ) ^ k) ha]
    refine tsum_congr fun m => ?_
    change (1 : ℝ) / ((2 * m + 1 + 1 : ℕ) : ℝ) ^ k =
      ((1 : ℝ) / (2 : ℝ) ^ k) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ k)
    have hnat : ((2 * m + 1 + 1 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hnat, mul_pow]
    ring
  let q : ℚ := 1 - 2 / (2 : ℚ) ^ k
  have hη_eq : (∑' n : ℕ, b n) = (algebraMap ℚ ℝ q) * x := by
    have hqR : (algebraMap ℚ ℝ q) = 1 - 2 / (2 : ℝ) ^ k := by
      rw [eq_ratCast]
      dsimp [q]
      push_cast
      rfl
    calc
      (∑' n : ℕ, b n) = (∑' m : ℕ, a (2 * m)) - (∑' m : ℕ, a (2 * m + 1)) := hb_split.symm
      _ = (x - ∑' m : ℕ, a (2 * m + 1)) - (∑' m : ℕ, a (2 * m + 1)) := by linarith [ha_split]
      _ = x - 2 * (∑' m : ℕ, a (2 * m + 1)) := by ring
      _ = x - 2 * (((1 : ℝ) / (2 : ℝ) ^ k) * x) := by rw [ha_odd_eq]
      _ = (1 - 2 / (2 : ℝ) ^ k) * x := by ring
      _ = (algebraMap ℚ ℝ q) * x := by rw [hqR]
  refine ⟨x, ?_, hζx⟩
  intro halg
  have hprod : IsAlgebraic ℚ ((algebraMap ℚ ℝ q) * x) :=
    (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q).mul halg
  rw [← hη_eq] at hprod
  exact hη hprod
