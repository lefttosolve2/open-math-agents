import InfoTheory.Solutions.PoissonCapacityProof.ConditionalEntropy

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory.Problems.PoissonChannelDiscreteCapacity
open Filter

/-- Changing coordinates to the square root changes the usual standardized residual by
a quadratic remainder. Here `a` and `b` are the square roots of the count and intensity. -/
private theorem sqrtResidual_square_error {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    let r := (a ^ 2 - b ^ 2) / b
    |(2 * (a - b)) ^ 2 - r ^ 2| ≤ (3 / b) * |r| ^ 3 := by
  dsimp
  set r := (a ^ 2 - b ^ 2) / b
  have hr : r = (a - b) * ((a + b) / b) := by
    dsimp [r]
    field_simp
    ring
  have hrsub : r - 2 * (a - b) = (a - b) ^ 2 / b := by
    dsimp [r]
    field_simp
    ring
  have hrabs : |a - b| ≤ |r| := by
    rw [hr, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a + b) / b)]
    have h : 1 ≤ (a + b) / b := (le_div_iff₀ hb).2 (by linarith)
    simpa using mul_le_mul_of_nonneg_left h (abs_nonneg (a - b))
  have hrerr : |r - 2 * (a - b)| ≤ |r| ^ 2 / b := by
    rw [hrsub, abs_of_nonneg (by positivity : 0 ≤ (a - b) ^ 2 / b), ← sq_abs (a - b)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hrabs 2) hb.le
  have hradd : |r + 2 * (a - b)| ≤ 3 * |r| := by
    calc
      _ ≤ |r| + |2 * (a - b)| := abs_add_le ..
      _ = |r| + 2 * |a - b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := by linarith
  calc
    _ = |r - 2 * (a - b)| * |r + 2 * (a - b)| := by
      rw [← abs_mul, ← abs_neg ((2 * (a - b)) ^ 2 - r ^ 2)]
      congr 1
      ring
    _ ≤ (|r| ^ 2 / b) * (3 * |r|) :=
      mul_le_mul hrerr hradd (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A uniform pointwise error bound for any jitter in the unit count interval. -/
theorem poisson_jitter_square_error {x y u : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    let r := (y - x) / Real.sqrt x
    |(2 * Real.sqrt (y + u) - 2 * Real.sqrt x) ^ 2 - r ^ 2| ≤
      (16 / Real.sqrt x) * (1 + r ^ 2 + r ^ 4) := by
  dsimp
  set b := Real.sqrt x
  set a := Real.sqrt (y + u)
  set r := (y - x) / b
  set s := (y + u - x) / b
  have hx₀ : 0 < x := by linarith
  have hb : 0 < b := Real.sqrt_pos.2 hx₀
  have hb₁ : 1 ≤ b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hbb : b ^ 2 = x := Real.sq_sqrt hx₀.le
  have haa : a ^ 2 = y + u := Real.sq_sqrt (add_nonneg hy hu₀)
  have hsr : s - r = u / b := by dsimp [s, r]; ring
  have hsrabs : |s - r| ≤ 1 / b := by
    rw [hsr, abs_of_nonneg (div_nonneg hu₀ hb.le)]
    exact div_le_div_of_nonneg_right hu₁ hb.le
  have hsabs : |s| ≤ |r| + 1 := by
    calc
      |s| = |r + (s - r)| := by congr 1; ring
      _ ≤ |r| + |s - r| := abs_add_le ..
      _ ≤ |r| + 1 := by
        have hsmall : 1 / b ≤ 1 := (div_le_iff₀ hb).2 (by linarith)
        linarith
  have hnear : |(2 * a - 2 * b) ^ 2 - s ^ 2| ≤ (3 / b) * |s| ^ 3 := by
    have h := sqrtResidual_square_error ha hb
    dsimp at h
    rw [haa, hbb] at h
    rw [show 2 * a - 2 * b = 2 * (a - b) by ring]
    exact h
  have hfar : |s ^ 2 - r ^ 2| ≤ (1 / b) * (2 * |r| + 1) := by
    rw [show s ^ 2 - r ^ 2 = (s - r) * (s + r) by ring, abs_mul]
    apply mul_le_mul hsrabs _ (abs_nonneg _) (by positivity)
    have hadd := abs_add_le s r
    linarith
  have hcubic : (|r| + 1) ^ 3 ≤ 4 * (|r| ^ 3 + 1) := by
    have hfactor := mul_nonneg (by positivity : 0 ≤ |r| + 1) (sq_nonneg (|r| - 1))
    nlinarith only [hfactor]
  have hcube_even : 2 * |r| ^ 3 ≤ r ^ 2 + r ^ 4 := by
    have hfour : |r| ^ 4 = r ^ 4 := by
      calc
        _ = (|r| ^ 2) ^ 2 := by ring
        _ = (r ^ 2) ^ 2 := by rw [sq_abs]
        _ = _ := by ring
    rw [← hfour, ← sq_abs r]
    have hfactor := mul_nonneg (sq_nonneg |r|) (sq_nonneg (|r| - 1))
    nlinarith only [hfactor]
  have habs_even : 2 * |r| ≤ 1 + r ^ 2 := by
    rw [← sq_abs r]
    nlinarith only [sq_nonneg (|r| - 1)]
  calc
    _ = |((2 * a - 2 * b) ^ 2 - s ^ 2) + (s ^ 2 - r ^ 2)| := by congr 1; ring
    _ ≤ |(2 * a - 2 * b) ^ 2 - s ^ 2| + |s ^ 2 - r ^ 2| := abs_add_le ..
    _ ≤ (3 / b) * |s| ^ 3 + (1 / b) * (2 * |r| + 1) := add_le_add hnear hfar
    _ ≤ (3 / b) * (4 * (|r| ^ 3 + 1)) + (1 / b) * (2 * |r| + 1) := by
      gcongr
      exact (pow_le_pow_left₀ (abs_nonneg _) hsabs 3).trans hcubic
    _ ≤ (16 / b) * (1 + r ^ 2 + r ^ 4) := by
      rw [← sub_nonneg]
      have h : 0 ≤ (16 * (1 + r ^ 2 + r ^ 4) - (12 * (|r| ^ 3 + 1) + (2 * |r| + 1))) / b :=
        div_nonneg (by nlinarith only [hcube_even, habs_even, sq_nonneg r, pow_nonneg (sq_nonneg r) 2]) hb.le
      convert h using 1
      ring


/-- An averaged square-root residual bound follows from a pointwise comparison
with the standardized raw residual and the second and fourth central moments. -/
theorem sqrt_weighted_second_error {x : ℝ} {p : ℕ → ℝ} (hx : 1 ≤ x)
    (hp : ∀ y, 0 ≤ p y) (hm₀ : HasSum p 1)
    (hm₂ : HasSum (fun y ↦ p y * ((y : ℝ) - x) ^ 2) x)
    (hm₄ : HasSum (fun y ↦ p y * ((y : ℝ) - x) ^ 4) (x + 3 * x ^ 2))
    (z : ℕ → ℝ) (hz : ∀ y : ℕ,
      let r := ((y : ℝ) - x) / Real.sqrt x
      |z y - r ^ 2| ≤ (16 / Real.sqrt x) * (1 + r ^ 2 + r ^ 4)) :
    let f := fun y : ℕ ↦ p y * z y
    Summable f ∧ |(∑' y, f y) - 1| ≤ 96 / Real.sqrt x := by
  dsimp
  set b := Real.sqrt x
  set f := fun y : ℕ ↦ p y * z y
  set r := fun y : ℕ ↦ ((y : ℝ) - x) / b
  have hx₀ : 0 < x := by linarith
  have hb : 0 < b := Real.sqrt_pos.2 hx₀
  have hbb : b ^ 2 = x := Real.sq_sqrt hx₀.le
  have hb₄ : b ^ 4 = x ^ 2 := by rw [← hbb]; ring
  have h₂ : HasSum (fun y ↦ p y * r y ^ 2) 1 := by
    convert hm₂.mul_right (b ^ 2)⁻¹ using 1
    · funext y
      dsimp [r]
      rw [div_pow, div_eq_mul_inv]
      ring
    · rw [hbb, mul_inv_cancel₀ hx₀.ne']
  have h₄ : HasSum (fun y ↦ p y * r y ^ 4) (3 + x⁻¹) := by
    convert hm₄.mul_right (b ^ 4)⁻¹ using 1
    · funext y
      dsimp [r]
      rw [div_pow, div_eq_mul_inv]
      ring
    · rw [hb₄]
      field_simp
      ring
  let err := fun y ↦ f y - p y * r y ^ 2
  let bound := fun y ↦ p y * ((16 / b) * (1 + r y ^ 2 + r y ^ 4))
  have hbound : HasSum bound ((16 / b) * (5 + x⁻¹)) := by
    convert ((hm₀.add h₂).add h₄).mul_left (16 / b) using 1
    · funext y
      dsimp [bound]
      ring
    · ring
  have hpoint (y : ℕ) : ‖err y‖ ≤ bound y := by
    rw [Real.norm_eq_abs]
    dsimp [err, f, bound]
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp y)]
    exact mul_le_mul_of_nonneg_left (hz y) (hp y)
  have herr : Summable err := hbound.summable.of_norm_bounded hpoint
  have hsum : Summable f := by
    convert herr.add h₂.summable using 1
    funext y
    dsimp [err]
    ring
  refine ⟨hsum, ?_⟩
  have habs := norm_tsum_le_tsum_norm (hbound.summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hpoint)
  rw [← h₂.tsum_eq, ← hsum.tsum_sub h₂.summable]
  calc
    |∑' y, err y| = ‖∑' y, err y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' y, ‖err y‖ := habs
    _ ≤ ∑' y, bound y := Summable.tsum_le_tsum hpoint
      (hbound.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint) hbound.summable
    _ = (16 / b) * (5 + x⁻¹) := hbound.tsum_eq
    _ ≤ 96 / b := by
      have hInv : x⁻¹ ≤ 1 := by rw [← one_div]; exact (div_le_iff₀ hx₀).2 (by linarith)
      calc
        _ ≤ (16 / b) * (5 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring


/-- The width of count cell `y` after the variance-stabilizing transformation. -/
noncomputable def sqrtCountWidth (y : ℕ) : ℝ :=
  2 * (Real.sqrt ((y : ℝ) + 1) - Real.sqrt (y : ℝ))

theorem sqrtCountWidth_eq_div (y : ℕ) :
    sqrtCountWidth y = 2 / (Real.sqrt ((y : ℝ) + 1) + Real.sqrt (y : ℝ)) := by
  have h₀ : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have h₁ : 0 ≤ (y : ℝ) + 1 := by positivity
  have hd : 0 < Real.sqrt ((y : ℝ) + 1) + Real.sqrt (y : ℝ) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_nonneg _)
  apply (eq_div_iff hd.ne').2
  unfold sqrtCountWidth
  calc
    _ = 2 * ((Real.sqrt ((y : ℝ) + 1)) ^ 2 - (Real.sqrt (y : ℝ)) ^ 2) := by ring
    _ = 2 := by rw [Real.sq_sqrt h₀, Real.sq_sqrt h₁]; ring

theorem sqrtCountWidth_pos (y : ℕ) : 0 < sqrtCountWidth y := by
  rw [sqrtCountWidth_eq_div]
  exact div_pos (by norm_num)
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_nonneg _))

theorem sqrtCountWidth_le_two (y : ℕ) : sqrtCountWidth y ≤ 2 := by
  rw [sqrtCountWidth_eq_div]
  have h₁ : 1 ≤ Real.sqrt ((y : ℝ) + 1) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) y])
  have hd : 0 < Real.sqrt ((y : ℝ) + 1) + Real.sqrt (y : ℝ) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_nonneg _)
  apply (div_le_iff₀ hd).2
  linarith [Real.sqrt_nonneg (y : ℝ)]

/-- The transformed cell width has logarithm `-log(y)/2` up to a summably
controlled correction, with the count-zero cell included. -/
theorem sqrtCountWidth_log_error (y : ℕ) :
    |Real.log (sqrtCountWidth y) + Real.log (max (y : ℝ) 1) / 2| ≤
      1 / max (y : ℝ) 1 := by
  by_cases hy : y = 0
  · subst y
    norm_num [sqrtCountWidth, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hy₁ : 1 ≤ (y : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hy
  have hy₀ : 0 < (y : ℝ) := by linarith
  rw [max_eq_left hy₁]
  set a := Real.sqrt (y : ℝ)
  set b := Real.sqrt ((y : ℝ) + 1)
  have ha : 0 < a := Real.sqrt_pos.2 hy₀
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hb : 0 < b := ha.trans_le hab
  have hs : 0 < b + a := by positivity
  have heq :
      Real.log (sqrtCountWidth y) + Real.log (y : ℝ) / 2 =
        -Real.log ((b + a) / (2 * a)) := by
    rw [sqrtCountWidth_eq_div]
    change Real.log (2 / (b + a)) + Real.log (y : ℝ) / 2 =
      -Real.log ((b + a) / (2 * a))
    rw [← Real.log_sqrt hy₀.le]
    change Real.log (2 / (b + a)) + Real.log a = _
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hs.ne',
      Real.log_div hs.ne' (by positivity : 2 * a ≠ 0),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne']
    ring
  have hge : 1 ≤ (b + a) / (2 * a) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hle : (b + a) / (2 * a) ≤ b / a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith only [mul_le_mul_of_nonneg_right hab ha.le]
  rw [heq, abs_neg, abs_of_nonneg (Real.log_nonneg hge)]
  calc
    _ ≤ Real.log (b / a) := Real.log_le_log (by positivity) hle
    _ = Real.log (((y : ℝ) + 1) / (y : ℝ)) / 2 := by
      rw [Real.log_div hb.ne' ha.ne']
      dsimp [b, a]
      rw [Real.log_sqrt (by positivity : (0 : ℝ) ≤ (y : ℝ) + 1),
        Real.log_sqrt hy₀.le, Real.log_div (by positivity : (y : ℝ) + 1 ≠ 0) hy₀.ne']
      ring
    _ ≤ ((((y : ℝ) + 1) / (y : ℝ)) - 1) / 2 := by
      gcongr
      exact Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ 1 / (y : ℝ) := by
      have hinv : 0 ≤ 1 / (y : ℝ) := by positivity
      rw [add_div, div_self hy₀.ne']
      linarith


private theorem inv_max_count_le {x y : ℝ} (hx : 0 < x) :
    1 / max y 1 ≤ 2 / x + (4 / x ^ 2) * (y - x) ^ 2 := by
  have hm : 0 < max y 1 := (zero_lt_one' ℝ).trans_le (le_max_right y 1)
  by_cases h : x / 2 ≤ y
  · calc
      _ ≤ 1 / (x / 2) := one_div_le_one_div_of_le (by positivity) (h.trans (le_max_left y 1))
      _ = 2 / x := by ring
      _ ≤ _ := by
        have h₀ : 0 ≤ (4 / x ^ 2) * (y - x) ^ 2 := by positivity
        linarith
  · have hlt : y < x / 2 := lt_of_not_ge h
    calc
      _ ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) (le_max_right y 1)
      _ ≤ (4 / x ^ 2) * (y - x) ^ 2 := by
        norm_num
        rw [show (4 / x ^ 2) * (y - x) ^ 2 = (4 * (y - x) ^ 2) / x ^ 2 by ring]
        apply (le_div_iff₀ (by positivity)).2
        have hsq := pow_le_pow_left₀ (show 0 ≤ x / 2 by positivity)
          (show x / 2 ≤ x - y by linarith) 2
        nlinarith only [hsq]
      _ ≤ _ := by
        have h₀ : 0 ≤ 2 / x := by positivity
        linarith

/-- Averaging the logarithmic width correction only requires normalization and
the central second moment, and includes the probability of count zero. -/
theorem sqrtCountWidth_weighted_log_error {x : ℝ} {p : ℕ → ℝ} (hx : 0 < x)
    (hp : ∀ y, 0 ≤ p y) (hm₀ : HasSum p 1)
    (hm₂ : HasSum (fun y ↦ p y * ((y : ℝ) - x) ^ 2) x) :
    let e := fun y : ℕ ↦ p y *
      (Real.log (sqrtCountWidth y) + Real.log (max (y : ℝ) 1) / 2)
    Summable e ∧ |∑' y, e y| ≤ 6 / x := by
  dsimp
  set e := fun y : ℕ ↦ p y *
    (Real.log (sqrtCountWidth y) + Real.log (max (y : ℝ) 1) / 2)
  let bound := fun y : ℕ ↦ (2 / x) * p y + (4 / x ^ 2) * (p y * ((y : ℝ) - x) ^ 2)
  have hsum : HasSum bound (6 / x) := by
    convert (hm₀.mul_left (2 / x)).add (hm₂.mul_left (4 / x ^ 2)) using 1
    field_simp
    ring
  have hpoint (y : ℕ) : ‖e y‖ ≤ bound y := by
    rw [Real.norm_eq_abs]
    dsimp [e, bound]
    rw [abs_mul, abs_of_nonneg (hp y)]
    calc
      _ ≤ p y * (1 / max (y : ℝ) 1) :=
        mul_le_mul_of_nonneg_left (sqrtCountWidth_log_error y) (hp y)
      _ ≤ p y * (2 / x + (4 / x ^ 2) * ((y : ℝ) - x) ^ 2) :=
        mul_le_mul_of_nonneg_left (inv_max_count_le hx) (hp y)
      _ = _ := by ring
  refine ⟨hsum.summable.of_norm_bounded hpoint, ?_⟩
  have he := hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  calc
    |∑' y, e y| = ‖∑' y, e y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' y, ‖e y‖ := norm_tsum_le_tsum_norm he
    _ ≤ ∑' y, bound y := Summable.tsum_le_tsum hpoint he hsum.summable
    _ = _ := hsum.tsum_eq


theorem poisson_jitter_second_error {x : ℝ} (hx : 1 ≤ x) (u : ℕ → ℝ)
    (hu₀ : ∀ y, 0 ≤ u y) (hu₁ : ∀ y, u y ≤ 1) :
    let f := fun y : ℕ ↦ poissonTrans 0 x y *
      (2 * Real.sqrt ((y : ℝ) + u y) - 2 * Real.sqrt x) ^ 2
    Summable f ∧ |(∑' y, f y) - 1| ≤ 96 / Real.sqrt x := by
  have h : 0 ≤ x := by linarith
  exact sqrt_weighted_second_error hx (poisson_nonneg h) (poisson_hasSum_one h)
    (poisson_hasSum_variance h) (poisson_hasSum_fourthCentral h) _
    (fun y ↦ poisson_jitter_square_error hx (Nat.cast_nonneg y) (hu₀ y) (hu₁ y))

/-- The second moment about `2 sqrt x` tends to one uniformly over per-cell
jitter choices. The jitter may also depend on the intensity. -/
theorem poisson_jitter_second_tendsto (u : ℝ → ℕ → ℝ)
    (hu₀ : ∀ x y, 0 ≤ u x y) (hu₁ : ∀ x y, u x y ≤ 1) :
    Tendsto (fun x : ℝ ↦ ∑' y : ℕ, poissonTrans 0 x y *
      (2 * Real.sqrt ((y : ℝ) + u x y) - 2 * Real.sqrt x) ^ 2) atTop (nhds 1) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hl := Real.tendsto_sqrt_atTop.eventually_gt_atTop (96 / ε)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl] with x hx h
  rw [Real.dist_eq]
  exact (poisson_jitter_second_error hx (u x) (hu₀ x) (hu₁ x)).2.trans_lt
    ((div_lt_iff₀ (Real.sqrt_pos.2 (by linarith))).2
      (by simpa [mul_comm] using (div_lt_iff₀ hε).1 h))

theorem poisson_jitter_log_width_error {x : ℝ} (hx : 0 < x) :
    let e := fun y : ℕ ↦ poissonTrans 0 x y *
      (Real.log (sqrtCountWidth y) + Real.log (max (y : ℝ) 1) / 2)
    Summable e ∧ |∑' y, e y| ≤ 6 / x :=
  sqrtCountWidth_weighted_log_error hx (poisson_nonneg hx.le) (poisson_hasSum_one hx.le)
    (poisson_hasSum_variance hx.le)

theorem poisson_log_sqrtCountWidth_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun y : ℕ ↦ poissonTrans 0 x y * Real.log (sqrtCountWidth y)) := by
  let p := poissonTrans 0 x
  have hbound : Summable (fun y : ℕ ↦ p y + p y * (y : ℝ)) :=
    (poisson_hasSum_one hx).summable.add (poisson_hasSum_mean hx).summable
  apply hbound.of_norm_bounded
  intro y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson_nonneg hx y)]
  have hm : 1 ≤ max (y : ℝ) 1 := le_max_right _ _
  have hn : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have hM : max (y : ℝ) 1 ≤ (y : ℝ) + 1 := max_le (by linarith) (by linarith)
  have hlog₀ : 0 ≤ Real.log (max (y : ℝ) 1) := Real.log_nonneg hm
  have hlog : Real.log (max (y : ℝ) 1) ≤ (y : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < max (y : ℝ) 1)
    linarith
  have hinv : 1 / max (y : ℝ) 1 ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have herr := abs_le.1 (sqrtCountWidth_log_error y)
  have habs : |Real.log (sqrtCountWidth y)| ≤ 1 + (y : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
  calc
    _ ≤ p y * (1 + (y : ℝ)) := mul_le_mul_of_nonneg_left habs (poisson_nonneg hx y)
    _ = _ := by ring

/-- The logarithmic cell width cancels the growth of Poisson count entropy. -/
theorem poisson_cell_log_width_tendsto :
    Tendsto (fun x : ℝ ↦ (∑' y : ℕ, poissonTrans 0 x y *
      Real.log (sqrtCountWidth y)) + Real.log x / 2) atTop (nhds 0) := by
  let e := fun (x : ℝ) (y : ℕ) ↦ poissonTrans 0 x y *
    (Real.log (sqrtCountWidth y) + Real.log (max (y : ℝ) 1) / 2)
  let r := fun (x : ℝ) (y : ℕ) ↦ poissonTrans 0 x y * Real.log (max (y : ℝ) 1 / x)
  have he : Tendsto (fun x ↦ ∑' y, e x y) atTop (nhds 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hl : ∀ᶠ x : ℝ in atTop, 6 / ε < x := eventually_gt_atTop _
    filter_upwards [hl] with x hx
    have h₀ : 0 < x := (by positivity : 0 < 6 / ε).trans hx
    rw [Real.dist_eq, sub_zero]
    exact (poisson_jitter_log_width_error h₀).2.trans_lt
      ((div_lt_iff₀ h₀).2 (by simpa [mul_comm] using (div_lt_iff₀ hε).1 hx))
  have hr : Tendsto (fun x ↦ ∑' y, r x y) atTop (nhds 0) := poisson_log_ratio_tendsto
  have h := he.sub (hr.div_const 2)
  rw [zero_div, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx₀ : 0 < x := by linarith
  have he_sum := (poisson_jitter_log_width_error hx₀).1
  have hr_sum : Summable (r x) := ((poisson_abs_log_ratio_sum_le hx).1).of_norm_bounded
    (fun y ↦ by dsimp [r]; simp only [abs_mul, abs_of_nonneg (poisson_nonneg hx₀.le y), le_refl])
  have hw_sum := poisson_log_sqrtCountWidth_summable hx₀.le
  have hp_sum := (poisson_hasSum_one hx₀.le).mul_right (Real.log x / 2)
  change (∑' y, e x y) - (∑' y, r x y) / 2 =
    (∑' y, poissonTrans 0 x y * Real.log (sqrtCountWidth y)) + Real.log x / 2
  have hterm (y : ℕ) :
      poissonTrans 0 x y * Real.log (sqrtCountWidth y) + poissonTrans 0 x y * (Real.log x / 2) =
        e x y - r x y / 2 := by
    have hm : 0 < max (y : ℝ) 1 := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_right _ _)
    dsimp [e, r]
    rw [Real.log_div hm.ne' hx₀.ne']
    ring
  simpa only [one_mul] using
    ((he_sum.hasSum.sub (hr_sum.hasSum.div_const 2)).congr_fun hterm).unique
      (hw_sum.hasSum.add hp_sum)

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
