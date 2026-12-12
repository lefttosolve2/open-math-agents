import OMAStatements.S_oeis_a234604

/-!
A distinct two-cycle has normalized coordinates `x = t * exp (-y)` and
`y = t * exp (-x)`, where `x < 1`. For `t ≥ 32`, a bootstrap then bounds
`x` by `t * exp (-15*t/16)`. Comparing the two exponents gives an explicit
interval containing the upper member of the cycle.
-/

namespace OMA.R_oeis_a234604_R1

open Real
open OMA.S_oeis_a234604 (t F)

private theorem one_sub_exp_neg (x : ℝ) : 1 - exp (-x) ≤ x := by
  linarith [add_one_le_exp (-x)]

private theorem exp_neg_error {x : ℝ} (hx : 0 ≤ x) :
    x - (1 - exp (-x)) ≤ x ^ 2 := by
  have hp : 0 < 1 + x := by linarith
  have h : exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hp (by linarith [add_one_le_exp x])
  have hc : x - 1 + 1 / (1 + x) ≤ x ^ 2 := by
    have ht : 0 ≤ x ^ 3 := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    nlinarith only [ht]
  linarith

private theorem exp_shift_le {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    exp (c - a) - exp (c - b) ≤ exp c * (b - a) := by
  rw [show c - b = (c - a) + (-(b - a)) by ring, exp_add]
  rw [← mul_one_sub]
  have h : 0 ≤ 1 - exp (-(b - a)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) h).trans
    (mul_le_mul_of_nonneg_left (one_sub_exp_neg _) (exp_pos _).le)

private theorem small_coordinate {t x y : ℝ} (ht : 32 ≤ t) (hxy : x < y)
    (hx : x = t * exp (-y)) (hy : y = t * exp (-x)) :
    0 < x ∧ x ≤ t * exp (-(15 * t / 16)) := by
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x < 1 := by
    have hprod : y = x * exp (y - x) := by
      calc
        y = t * exp (-x) := hy
        _ = t * (exp (-y) * exp (y - x)) := by
          rw [← exp_add, show -x = -y + (y - x) by ring]
        _ = x * exp (y - x) := by rw [← mul_assoc, ← hx]
    by_contra! hge
    have he := add_one_lt_exp (show y - x ≠ 0 by linarith)
    have hdiff : 0 ≤ y - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right hge hdiff
    have hstrict := mul_lt_mul_of_pos_left he hx0
    nlinarith only [hprod, hmul, hstrict]
  have hyThird : t / 3 ≤ y := by
    rw [hy]
    have he : (1 / 3 : ℝ) ≤ exp (-x) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (exp_pos _) <|
        (exp_le_exp.mpr hx1.le).trans exp_one_lt_three.le
    linarith only [mul_le_mul_of_nonneg_left he ht0.le]
  have ht3 : 32 ^ 3 ≤ t ^ 3 := by gcongr
  have hpow : 16 * t ≤ exp (t / 3) := by
    calc
      16 * t ≤ t * (t ^ 3 / 1944) := by
        have hh : (16 : ℝ) ≤ t ^ 3 / 1944 := by linarith only [ht3]
        simpa only [mul_comm t 16] using mul_le_mul_of_nonneg_left hh ht0.le
      _ = (t / 3) ^ 4 / (Nat.factorial 4 : ℝ) := by norm_num; ring_nf
      _ ≤ exp (t / 3) := pow_div_factorial_le_exp (t / 3) (by positivity) 4
  have hxSmall : x ≤ 1 / 16 := by
    rw [hx, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos y)).mpr
    have h := hpow.trans (exp_le_exp.mpr hyThird)
    linarith
  have hyLarge : 15 * t / 16 ≤ y := by
    rw [hy]
    have he : 15 / 16 ≤ exp (-x) := by linarith [one_sub_exp_neg x]
    linarith only [mul_le_mul_of_nonneg_left he ht0.le]
  refine ⟨hx0, ?_⟩
  rw [hx]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) ht0.le

private theorem exponent_error {t x y : ℝ} (ht : 32 ≤ t) (hxy : x < y)
    (hx : x = t * exp (-y)) (hy : y = t * exp (-x)) :
    |(t - y) - t ^ 2 * exp (t ^ 2 * exp (-t) - t)| ≤
      5 * t ^ 4 * exp (-(15 * t / 8)) := by
  let d := t - y
  let z := t ^ 2 * exp (-t)
  have ht0 : 0 < t := by linarith
  obtain ⟨hx0, hxb⟩ := small_coordinate ht hxy hx hy
  have hdForm : d = t * (1 - exp (-x)) := by dsimp [d]; rw [hy]; ring
  have hd0 : 0 ≤ d := by
    rw [hdForm]
    exact mul_nonneg ht0.le (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  have hdUpper : d ≤ t * x := by
    rw [hdForm]
    exact mul_le_mul_of_nonneg_left (one_sub_exp_neg x) ht0.le
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by
    dsimp [z]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    have ht3 : t ^ 2 ≤ t ^ 3 / 6 := by
      calc
        t ^ 2 ≤ t ^ 2 * (t / 6) := by
          have h : 1 ≤ t / 6 := by linarith
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h (sq_nonneg t)
        _ = _ := by ring
    have hseries := pow_div_factorial_le_exp t ht0.le 3
    norm_num at hseries ⊢
    exact ht3.trans hseries
  have hzForm : z = t * x * exp (-d) := by
    symm
    calc
      t * x * exp (-d) = t * (t * exp (-y)) * exp (-d) := by rw [hx]
      _ = (t * t) * (exp (-y) * exp (-d)) := by ring
      _ = z := by
        rw [← exp_add]
        dsimp [d, z]
        rw [show -y + -(t - y) = -t by ring]
        ring
  have hzUpper : z ≤ t * x := by
    rw [hzForm]
    have he : exp (-d) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (mul_nonneg ht0.le hx0.le)
  have hdzUpper : d - z ≤ t ^ 2 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (one_sub_exp_neg d) (mul_nonneg ht0.le hx0.le)
    rw [mul_one_sub, ← hzForm] at h
    have h' := mul_le_mul_of_nonneg_left hdUpper (mul_nonneg ht0.le hx0.le)
    nlinarith only [h, h', hdUpper]
  have hdzLower : -(t * x ^ 2) ≤ d - z := by
    have h := mul_le_mul_of_nonneg_left (exp_neg_error hx0.le) ht0.le
    nlinarith only [h, hdForm, hzUpper]
  have hze : 0 ≤ z * exp z - z := by
    have he := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr hz0) hz0
    linarith
  have hzeUpper : z * exp z - z ≤ 3 * z ^ 2 := by
    have he : exp z ≤ 3 := (exp_le_exp.mpr hz1).trans exp_one_lt_three.le
    have h := mul_le_mul_of_nonneg_left (one_sub_exp_neg z) (exp_pos z).le
    rw [mul_one_sub, Real.exp_neg, mul_inv_cancel₀ (exp_ne_zero _)] at h
    have h' := mul_le_mul_of_nonneg_left h hz0
    have h'' := mul_le_mul_of_nonneg_right he (sq_nonneg z)
    nlinarith only [h', h'']
  have hzz : z ^ 2 ≤ t ^ 2 * x ^ 2 := by
    calc
      z ^ 2 ≤ (t * x) ^ 2 := by gcongr
      _ = _ := by ring
  have htX : t * x ^ 2 ≤ t ^ 2 * x ^ 2 := by
    have htSq : t ≤ t ^ 2 := by
      nlinarith only [mul_nonneg ht0.le (show 0 ≤ t - 1 by linarith)]
    exact mul_le_mul_of_nonneg_right htSq (sq_nonneg x)
  have hxx : t ^ 2 * x ^ 2 ≤ t ^ 4 * exp (-(15 * t / 8)) := by
    calc
      t ^ 2 * x ^ 2 ≤ t ^ 2 * (t * exp (-(15 * t / 16))) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  have heq : t ^ 2 * exp (t ^ 2 * exp (-t) - t) = z * exp z := by
    change t ^ 2 * exp (z - t) = z * exp z
    rw [sub_eq_add_neg, exp_add]
    unfold z
    ring
  rw [heq]
  change |d - z * exp z| ≤ _
  have hnonneg : 0 ≤ t ^ 4 * exp (-(15 * t / 8)) := by positivity
  exact abs_le.mpr ⟨by linarith only [hdzLower, hzeUpper, hzz, htX, hxx, hnonneg],
    by linarith only [hdzUpper, hze, hxx, hnonneg]⟩

/-- The explicit error in the upper member of a distinct cycle. -/
theorem cycle_error {n : ℕ} (hn : 96 ≤ n) {l u : ℝ} (hl : 0 < l) (hlu : l < u)
    (hel : exp (1 + n / u) = l) (heu : exp (1 + n / l) = u) :
    |u - F n| ≤ 5 * t n ^ 4 * exp (1 - 7 * t n / 8) := by
  let x := (n : ℝ) / u
  let y := (n : ℝ) / l
  let c := t n
  let d := c - y
  let D := c ^ 2 * exp (c ^ 2 * exp (-c) - c)
  have hu : 0 < u := hl.trans hlu
  have hn' : (96 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 32 ≤ c := by
    change 32 ≤ (n : ℝ) / exp 1
    apply (le_div_iff₀ (exp_pos _)).mpr
    linarith [exp_one_lt_three]
  have hxy : x < y := by
    exact div_lt_div_of_pos_left (by linarith : 0 < (n : ℝ)) hl hlu
  have hx : x = c * exp (-y) := by
    change (n : ℝ) / u = ((n : ℝ) / exp 1) * exp (-(n / l))
    rw [← heu, exp_add, Real.exp_neg, div_mul_eq_div_div, div_eq_mul_inv ((n : ℝ) / exp 1)]
  have hy : y = c * exp (-x) := by
    change (n : ℝ) / l = ((n : ℝ) / exp 1) * exp (-(n / u))
    rw [← hel, exp_add, Real.exp_neg, div_mul_eq_div_div, div_eq_mul_inv ((n : ℝ) / exp 1)]
  have he := exponent_error hc hxy hx hy
  change |d - D| ≤ _ at he
  have hd : 0 ≤ d := by
    change 0 ≤ c - y
    rw [hy]
    have hx0 : 0 ≤ x := by dsimp only [x]; positivity
    have he' := exp_le_one_iff.mpr (neg_nonpos.mpr hx0)
    linarith [mul_le_mul_of_nonneg_left he' (show 0 ≤ c by linarith)]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have uf : u = exp (1 + c - d) := by rw [← heu]; congr 1; dsimp [d,y]; ring
  have ff : F n = exp (1 + c - D) := by
    unfold F
    change exp (-exp (c ^ 2 / exp c - c) * c ^ 2 + c + 1) = _
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    dsimp [D]
    ring
  rw [uf, ff]
  have hscale : exp (1 + c) * (5 * c ^ 4 * exp (-(15 * c / 8))) =
      5 * c ^ 4 * exp (1 - 7 * c / 8) := by
    calc
      _ = 5 * c ^ 4 * (exp (1 + c) * exp (-(15 * c / 8))) := by ring
      _ = _ := by rw [← exp_add]; congr 2; ring
  change _ ≤ 5 * c ^ 4 * exp (1 - 7 * c / 8)
  rw [← hscale]
  by_cases h : d ≤ D
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))]
    exact (exp_shift_le hd h).trans (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp he).1]) (exp_pos _).le)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))]
    exact (exp_shift_le hD (le_of_not_ge h)).trans
      (mul_le_mul_of_nonneg_left (abs_le.mp he).2 (exp_pos _).le)

/-- The finite range before the uniform error estimate applies. -/
def H1 : Prop := ∀ n : ℕ, 13 < n → n < 96 → ∀ l u : ℝ, 0 < l → l < u →
  exp (1 + n / u) = l → exp (1 + n / l) = u → ⌊u⌋ = ⌊F n⌋

/-- Both endpoints of the certified interval stay in the same unit cell. -/
def H2 : Prop := ∀ n : ℕ, 96 ≤ n →
  let ε := 5 * t n ^ 4 * exp (1 - 7 * t n / 8)
  (⌊F n⌋ : ℝ) ≤ F n - ε ∧ F n + ε < (⌊F n⌋ : ℝ) + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234604.main := by
  intro hsmall hlarge n hn l u hl hlu hel heu
  by_cases hs : n < 96
  · exact hsmall n hn hs l u hl hlu hel heu
  · have h := hlarge n (by omega)
    have he := abs_le.mp (cycle_error (by omega) hl hlu hel heu)
    dsimp only at h
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith [h.1, h.2, he.1, he.2]

end OMA.R_oeis_a234604_R1
