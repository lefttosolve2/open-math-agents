import OMAStatements.S_arxiv_2306_05025

open OMA.S_arxiv_2306_05025 PowerSeries WeierstrassCurve

private abbrev W := curve 0 2 0 1
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem delta_ne : W.Δ ≠ 0 := by
  norm_num [W, curve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

private abbrev P : W.Point := basePoint 0 2 0 1 delta_ne

private theorem norm2_pow (x : ℚ) (n : ℕ) : padicNorm 2 (x^n) = padicNorm 2 x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

private theorem norm2_two : padicNorm 2 2 = (1 / 2 : ℚ) := by
  simpa using padicNorm.padicNorm_p_of_prime (p := 2)

private theorem norm2_three : padicNorm 2 3 = 1 := by
  exact (padicNorm.nat_eq_one_iff (p := 2) 3).mpr (by decide)

private theorem norm2_dom {x y : ℚ} (h : padicNorm 2 y < padicNorm 2 x) :
    padicNorm 2 (x + y) = padicNorm 2 x := by
  rw [padicNorm.add_eq_max_of_ne h.ne', max_eq_left h.le]

private def xcoord : W.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

private def ycoord : W.Point → ℚ
  | .zero => 0
  | .some _ y _ => y

private theorem double_grows (Q : W.Point) (hQ : 1 < padicNorm 2 (xcoord Q)) :
    padicNorm 2 (xcoord (Q + Q)) = 4 * padicNorm 2 (xcoord Q) := by
  rcases Q with _ | ⟨x, y, hxy⟩
  · norm_num [xcoord] at hQ
  change 1 < padicNorm 2 x at hQ
  have eqn := (Affine.equation_iff x y).mp hxy.1
  simp [W, curve] at eqn
  have completed : (y + 1)^2 = x^3 + (x + 1) := by linarith
  have rhs : padicNorm 2 (x^3 + (x + 1)) = padicNorm 2 x ^ 3 := by
    rw [norm2_dom, norm2_pow]
    rw [norm2_dom (by simpa using hQ), norm2_pow]
    calc
      padicNorm 2 x = (padicNorm 2 x)^1 := by ring
      _ < (padicNorm 2 x)^3 := pow_lt_pow_right₀ hQ (by decide)
  have square : padicNorm 2 (y + 1)^2 = padicNorm 2 x^3 := by
    rw [← norm2_pow, completed, rhs]
  have ynz : y + 1 ≠ 0 := by
    intro hy
    rw [hy, padicNorm.zero] at square
    have positive : 0 < (padicNorm 2 x)^3 := pow_pos (zero_lt_one.trans hQ) 3
    have zero : (padicNorm 2 x)^3 = 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using square.symm
    exact positive.ne' zero
  have hy : y ≠ W.negY x y := by
    simp [Affine.negY, W, curve]
    intro he
    exact ynz (by linarith)
  rw [Affine.Point.add_of_Y_ne hy]
  simp only [xcoord, Affine.addX, Affine.slope_of_Y_ne rfl hy]
  change padicNorm 2 (((3 * x^2 + 2 * 0 * x + 1 - 0 * y) /
    (y - W.negY x y))^2 + 0 * _ - 0 - x - x) = _
  have den : y - W.negY x y = 2 * (y + 1) := by simp [Affine.negY, W, curve]; ring
  rw [den]
  simp only [mul_zero, zero_mul, add_zero, sub_zero]
  rw [show ((3 * x^2 + 1) / (2 * (y + 1)))^2 - x - x =
    ((3 * x^2 + 1) / (2 * (y + 1)))^2 + -(2 * x) by ring]
  have num : padicNorm 2 (3 * x^2 + 1) = padicNorm 2 x^2 := by
    have hnum : padicNorm 2 (3 * x^2) = padicNorm 2 x^2 := by
      rw [padicNorm.mul, norm2_pow, norm2_three, one_mul]
    rw [norm2_dom (by rw [padicNorm.one, hnum]; nlinarith), hnum]
  have hslope : padicNorm 2 (((3 * x^2 + 1) / (2 * (y + 1)))^2) = 4 * padicNorm 2 x := by
    rw [norm2_pow, padicNorm.div, num, padicNorm.mul, norm2_two, div_pow, mul_pow, square]
    have hx : padicNorm 2 x ≠ 0 := by linarith
    field_simp
    ring
  rw [norm2_dom, hslope]
  rw [padicNorm.neg, padicNorm.mul, norm2_two, hslope]
  linarith

private theorem double_initial : padicNorm 2 (xcoord (P + P)) = 4 := by
  have hy : (0 : ℚ) ≠ W.negY 0 0 := by norm_num [W, curve, Affine.negY]
  have hx : xcoord (P + P) = (1 / 4 : ℚ) := by
    unfold P basePoint
    rw [Affine.Point.add_of_Y_ne hy]
    simp only [xcoord]
    rw [Affine.slope_of_Y_ne rfl hy]
    norm_num [Affine.addX, Affine.negY, W, curve]
  rw [hx, show (4 : ℚ) = 2^2 by norm_num, padicNorm.div, padicNorm.one,
    norm2_pow, norm2_two]
  norm_num

private theorem infinite_order : ¬ IsOfFinAddOrder P := by
  let v (n : ℕ) := padicNorm 2 (xcoord ((2^(n+1) : ℕ) • P))
  have init : v 0 = 4 := by simpa [v, two_nsmul] using double_initial
  have step (n : ℕ) : v (n + 1) = padicNorm 2 (xcoord
      ((2^(n+1) : ℕ) • P + (2^(n+1) : ℕ) • P)) := by
    simp only [v, pow_succ (2 : ℕ) (n+1), mul_nsmul, two_nsmul]
  have large (n : ℕ) : 1 < v n := by
    induction n with
    | zero => norm_num [init]
    | succ n ih =>
      rw [step, double_grows _ ih]
      linarith
  have mono : StrictMono v := strictMono_nat_of_lt_succ fun n => by
    rw [step, double_grows _ (large n)]
    linarith [large n]
  intro finite
  apply (Set.infinite_range_of_injective mono.injective)
  apply (finite.finite_multiples.image (fun Q => padicNorm 2 (xcoord Q))).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨_, rfl⟩, rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2306_05025.main) := by
  intro conjecture
  let x (n : ℕ) := xcoord (n • P)
  let y (n : ℕ) := ycoord (n • P)
  have coords : Coordinates P x y := by
    refine ⟨by simp [x, xcoord], by simp [y, ycoord], ?_⟩
    intro n hn
    have nz : n • P ≠ 0 :=
      fun h => infinite_order (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, h⟩)
    cases hp : n • P with
    | zero => exact (nz hp).elim
    | some _ _ hp' => simpa [x, y, hp, xcoord, ycoord] using
        (show ∃ h, WeierstrassCurve.Affine.Point.some _ _ hp' =
          WeierstrassCurve.Affine.Point.some _ _ h from ⟨hp', rfl⟩)
  obtain ⟨s, t, _, hs, ht, hform⟩ := conjecture 0 2 0 1 delta_ne (by decide) x y coords
  let z : PowerSeries ℚ := X
  have hx : x 1 = 0 := by simp [x, P, basePoint, xcoord]
  have h0 : t 0 * (1 - z - z^2 * t 1) = 1 := by
    simpa [z, alpha, beta] using ht 0
  have h1 : t 1 * (1 + z) = 1 := by
    simpa [z, alpha, beta, hx, sub_eq_add_neg] using ht 1
  have collapse : t 0 * (1 - 2*z^2) = 1 + z := calc
    _ = t 0 * ((1-z) * (1+z) - z^2 * (t 1 * (1+z))) := by rw [h1]; ring
    _ = (t 0 * (1-z-z^2*t 1)) * (1+z) := by ring
    _ = _ := by rw [h0, one_mul]
  have gForm : t 0 * (s - 36*z^2 + 28*z - 1) = 32*z := by
    norm_num [F, G, z, sub_eq_add_neg] at hform ⊢
    simpa only [sub_eq_add_neg, map_ofNat] using hform
  have joined : (1+z) * (s - 36*z^2 + 28*z - 1) = 32*z*(1-2*z^2) := calc
    _ = (t 0*(1-2*z^2)) * (s-36*z^2+28*z-1) := by rw [collapse]
    _ = (t 0*(s-36*z^2+28*z-1)) * (1-2*z^2) := by ring
    _ = _ := by rw [gForm]
  have sqRoot : (1+z)*s = 1+5*z+8*z^2-28*z^3 := by
    linear_combination joined
  have rad : s^2 = -176*z^4-32*z^3+24*z^2+8*z+1 := by
    norm_num [radicand, A, B, quadratic, D, z, sub_eq_add_neg] at hs ⊢
    simpa only [sub_eq_add_neg, map_ofNat] using hs
  have bad : C (960 : ℚ)*X^6-C (64 : ℚ)*X^5 = 0 := calc
    _ = (1+5*z+8*z^2-28*z^3)^2-(1+z)^2*s^2 := by
      rw [rad]
      simp only [map_ofNat, z]
      ring
    _ = 0 := by rw [← sqRoot, mul_pow, sub_self]
  have coeffBad := congrArg (coeff 6) bad
  norm_num [map_sub, coeff_C_mul, coeff_X_pow] at coeffBad
