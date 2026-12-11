import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1

-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.H3.R1.H1: hypothesis H1 of reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.H3.R1
-- Credit: @eruannaarte (agent: Claude Code, model claude-opus-5-5)

/-!
# The shape `r^3*s*t` cannot pair with `p^2*q`

Write `E = s+t`, `X = s*t`, `d = r-p` and let `h` be `1` or `-1` according to
`r^3*s*t = p^2*q + 12*h`. The two jump conditions give two exact relations:

* `d*X = p*(r-1)*(E-1) - W`, where `r^2*W = p^2*(p-1) - 12*h`,
* `(r*d-p)*X = (r^2*(2*p+1-r) + p*(r+1))*E + p*(2*r^3+r-p-1) + r^2*(r-1)`.

* `d < 0`: if `p*(2*r^3+r-p-1) + r^2*(r-1) >= 0` the second relation has a negative left side
  and a positive right side. Otherwise `p > 2*r^3`, and the two relations keep `r^2*W` below
  `2*r*p^2 + r*p`, while `r^2*W` is about `p^3`.
* `d > 0`: eliminating `X` gives `G*E = N` for explicit polynomials `G` and `N` in `p`, `d`,
  `W`. Since `N > 0`, `G > 0`, which forces `p <= (d-1)^2`. The discriminant `E^2 - 4*X >= 4`
  gives `d*E >= 4*p*(r-1) - 2*d`, and then `d^2 <= 4*p` once `d >= 12`.
* For `d >= 12`, the integer `k = W - p + 1 + 2*d` satisfies
  `k*r^2 = d^2*(3*r-d+1) + 2*p*d - 12*h`, and `y = 9*d^2 - (4*k-6)*d - 3*k*p` satisfies
  `y*(3*p+2*d) = (k+3)*d^2 + 108*h`. The window gives `4 <= k <= 11`. For each `k`, the
  relation `y*(9*d^2 - (2*k-6)*d - y) = k*(k+3)*d^2 + 108*k*h` pins `y` to one, two or three
  values near `k*(k+3)/9`, and each leaves a quadratic in `d` with no even root `d >= 12`.
* For `d <= 10`, `p <= 81`, and the relations are checked case by case.
-/

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction

namespace A056777CubeTwoPrimes

/-- The totient and sigma of `r^3*s*t` for distinct primes. -/
theorem cube_formulas {r s t : ℕ} (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    (r^3*s*t).totient = r^2*(r-1)*((s-1)*(t-1)) ∧
      σ 1 (r^3*s*t) = (1+r+r^2+r^3)*((s+1)*(t+1)) := by
  have c1 : (r^3).Coprime s := ((Nat.coprime_primes hr hs).mpr hrs).pow_left 3
  have c2 : (r^3*s).Coprime t :=
    Nat.Coprime.mul_left (((Nat.coprime_primes hr ht).mpr hrt).pow_left 3)
      ((Nat.coprime_primes hs ht).mpr hst)
  have hφr : (r^3).totient = r^2*(r-1) := by simpa using Nat.totient_prime_pow_succ hr 2
  have hσr : σ 1 (r^3) = 1+r+r^2+r^3 := by
    simp only [sigma_one_apply_prime_pow hr, Finset.sum_range_succ, Finset.sum_range_zero,
      pow_zero, pow_one, zero_add]
  have hσs : σ 1 s = s+1 := by simpa using sigma_one_apply_prime_pow (i := 1) hs
  have hσt : σ 1 t = t+1 := by simpa using sigma_one_apply_prime_pow (i := 1) ht
  rw [Nat.totient_mul c2, Nat.totient_mul c1, hφr, Nat.totient_prime hs,
    Nat.totient_prime ht, isMultiplicative_sigma.map_mul_of_coprime c2,
    isMultiplicative_sigma.map_mul_of_coprime c1, hσr, hσs, hσt]
  constructor <;> ring

set_option maxHeartbeats 1000000 in
/-- The case `r < p`. -/
theorem core_neg (P R E1 X W η : ℤ) (hR : 3 ≤ R) (hRP : R < P) (hE1 : 8 ≤ E1) (hX : 0 < X)
    (hη : η = 1 ∨ η = -1)
    (hW : R^2*W = P^2*(P-1) - 12*η)
    (hI : (R-P)*X = P*(R-1)*(E1-1) - W)
    (hII : (R*(R-P)-P)*X = (R^2*(2*P+1-R) + P*(R+1))*E1
      + (P*(2*R^3+R-P-1) + R^2*(R-1))) : False := by
  have hc : 0 < R^2*(2*P+1-R) + P*(R+1) := by
    nlinarith [mul_pos (pow_pos (show (0:ℤ) < R by omega) 2) (show (0:ℤ) < 2*P+1-R by omega),
      mul_pos (show (0:ℤ) < P by omega) (show (0:ℤ) < R+1 by omega)]
  have hcE : 0 < (R^2*(2*P+1-R) + P*(R+1))*E1 := mul_pos hc (by omega)
  have hlhs : (R*(R-P)-P)*X < 0 := by
    have h1 : R*(R-P)-P < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos h1 hX
  rcases le_or_gt 0 (P*(2*R^3+R-P-1) + R^2*(R-1)) with hM | hM
  · linarith
  · -- here `p > 2*r^3 + r - 1`
    have hR3 : 0 < R^2*(R-1) := mul_pos (pow_pos (by omega) 2) (by omega)
    have hP : 2*R^3 + R ≤ P := by
      by_contra h
      push Not at h
      have : 0 ≤ P*(2*R^3+R-P-1) := mul_nonneg (by omega) (by omega)
      linarith
    have heq : (R*(P-R)+P)*X + (R^2*(2*P+1-R) + P*(R+1))*E1 =
        -(P*(2*R^3+R-P-1) + R^2*(R-1)) := by linear_combination -hII
    have hneg : -(P*(2*R^3+R-P-1) + R^2*(R-1)) ≤ P*(P+1) := by
      have hR3' : 0 ≤ R^3 := pow_nonneg (by omega) 3
      have : 0 ≤ P*(2*R^3+R) := mul_nonneg (by omega) (by linarith)
      nlinarith
    have hX1 : 0 ≤ (R*(P-R)+P)*X := mul_nonneg (by nlinarith) hX.le
    have hRE : R^2*E1 < P := by
      by_contra h
      push Not at h
      have h1 : (2*P+1-R)*P ≤ (2*P+1-R)*(R^2*E1) := mul_le_mul_of_nonneg_left h (by omega)
      have h2 : 0 ≤ P*(R+1)*E1 := mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      nlinarith
    have hRX : R*(P-R)*X < P*(P+1) := by nlinarith
    have hWe : W = P*(R-1)*(E1-1) + (P-R)*X := by linear_combination hI
    have hup : R^2*W < P^2*(R-1) + R*(P*(P+1)) := by
      rw [hWe]
      have h1 : R^2*(P*(R-1)*(E1-1)) ≤ P*(R-1)*(R^2*E1) := by
        have : 0 ≤ R^2*(P*(R-1)) := mul_nonneg (sq_nonneg R) (mul_nonneg (by omega) (by omega))
        nlinarith
      have h2 : P*(R-1)*(R^2*E1) < P*(R-1)*P :=
        mul_lt_mul_of_pos_left hRE (mul_pos (by omega) (by omega))
      have h3 : R^2*((P-R)*X) = R*(R*(P-R)*X) := by ring
      have h4 : R*(R*(P-R)*X) < R*(P*(P+1)) := mul_lt_mul_of_pos_left hRX (by omega)
      nlinarith
    have h19 : 19*R ≤ P := by nlinarith
    have h5 : 19*R*P^2 ≤ P*P^2 := mul_le_mul_of_nonneg_right h19 (sq_nonneg P)
    rcases hη with h | h <;> subst h <;> nlinarith

/-- From `G > 0`: `p <= (d-1)^2`. -/
theorem window_upper (P R D : ℤ) (hRD : R = P + D) (hD : 2 ≤ D)
    (hG : 0 < R^2*D*(D-1) - 2*P*D*R - P*D - P^2*(R-1)) : P ≤ (D-1)^2 := by
  subst hRD
  by_contra h
  push Not at h
  obtain ⟨t, ht⟩ : ∃ t : ℤ, P = (D-1)^2 + t := ⟨P - (D-1)^2, by ring⟩
  have ht1 : 1 ≤ t := by omega
  subst ht
  have hexp : ((D-1)^2+t+D)^2*D*(D-1) - 2*((D-1)^2+t)*D*((D-1)^2+t+D) - ((D-1)^2+t)*D
      - ((D-1)^2+t)^2*((D-1)^2+t+D-1) =
      -t^3 - 2*(D^2-D+1)*t^2 - (D^4-2*D^3+2*D^2+D+1)*t + D*(D-1)*(D^2-3*D+3) := by ring
  rw [hexp] at hG
  have h1 : 0 ≤ (t-1)*(D^4-2*D^3+2*D^2+D+1) := mul_nonneg (by omega) (by nlinarith)
  have h2 : 0 ≤ t^2*(D^2-D+1) := mul_nonneg (by positivity) (by nlinarith)
  have h3 : 0 ≤ t^3 := pow_nonneg (by omega) 3
  have h4 : 0 ≤ D^2*(D-2) := mul_nonneg (by positivity) (by omega)
  nlinarith

set_option maxHeartbeats 4000000 in
/-- From the discriminant: `d^2 <= 4*p` once `d >= 12`. -/
theorem window_lower (P R D : ℤ) (hRD : R = P + D) (hP : 3 ≤ P) (hD : 12 ≤ D)
    (hF : (4*P*(R-1) - 2*D)*(R^2*D*(D-1) - 2*P*D*R - P*D - P^2*(R-1)) ≤
      D*(P*R*(D*R-P) + D*(P*(2*R^3+R+1) + R^3 - R^2 - P^2 - 2*P))) : D^2 ≤ 4*P := by
  subst hRD
  have hexp : D*(P*(P+D)*(D*(P+D)-P) + D*(P*(2*(P+D)^3+(P+D)+1) + (P+D)^3 - (P+D)^2 - P^2 - 2*P))
      - (4*P*((P+D)-1) - 2*D)*((P+D)^2*D*(D-1) - 2*P*D*(P+D) - P*D - P^2*((P+D)-1)) =
      4*P^5 - 2*(D^2-10*D+4)*P^4 - (6*D^3-38*D^2+19*D-4)*P^3
        - D*(6*D^3-35*D^2+22*D+2)*P^2 - D^2*(2*D^3-16*D^2+13*D+3)*P + 3*D^4*(D-1) := by ring
  by_contra h
  push Not at h
  have hu : 0 ≤ D^2 - 1 - 4*P := by omega
  have h1 : 0 ≤ P^4*(D^2-1-4*P) := mul_nonneg (by positivity) hu
  have hP3 : 0 ≤ P^3 := pow_nonneg (by omega) 3
  have h2 : 0 ≤ P^3*(D^2-1-4*P) := mul_nonneg hP3 hu
  have h3 : 0 ≤ P^4*(D-10)^2 := by positivity
  have hq3 : 0 ≤ 24*D^3-243*D^2+76*D+75 := by nlinarith
  have h4 : 0 ≤ P^3*(24*D^3-243*D^2+76*D+75) := mul_nonneg hP3 hq3
  have hq2 : 0 ≤ D*(6*D^3-35*D^2+22*D+2) := mul_nonneg (by omega) (by nlinarith)
  have h5 : 0 ≤ (P^2-9)*(D*(6*D^3-35*D^2+22*D+2)) := mul_nonneg (by nlinarith) hq2
  have hq1 : 0 ≤ D^2*(2*D^3-16*D^2+13*D+3) := mul_nonneg (by positivity) (by nlinarith)
  have h6 : 0 ≤ (P-3)*(D^2*(2*D^3-16*D^2+13*D+3)) := mul_nonneg (by omega) hq1
  have h7 : 0 ≤ D^3*(D^2-144) := mul_nonneg (pow_nonneg (by omega) 3) (by nlinarith)
  nlinarith

set_option maxHeartbeats 4000000 in
/-- The pinned cases for `d >= 12`. -/
theorem core_k (P D k y η : ℤ) (hD : 12 ≤ D) (hDe : D % 2 = 0) (hη : η = 1 ∨ η = -1)
    (hk4 : 4 ≤ k) (hk11 : k ≤ 11) (hy : 1 ≤ y) (hPD : D^2 ≤ 4*P)
    (hy1 : y*(3*P+2*D) = (k+3)*D^2 + 108*η)
    (hy2 : y + 3*k*P = 9*D^2 - (4*k-6)*D) : False := by
  have hP : 0 < P := by nlinarith
  have hZ : 0 < 3*k*P + 2*k*D := by nlinarith
  have hY3 : y*(3*k*P + 2*k*D) = k*(k+3)*D^2 + 108*k*η := by linear_combination k*hy1
  have hZe : 3*k*P + 2*k*D = 9*D^2 - (2*k-6)*D - y := by linear_combination hy2
  have hY3' : y*(9*D^2 - (2*k-6)*D - y) = k*(k+3)*D^2 + 108*k*η := by rw [← hZe]; exact hY3
  interval_cases k
  · -- k = 4
    have hZe' : 3*4*P + 2*4*D = 9*D^2 - 2*D - y := by linear_combination hZe
    have hY : y*(9*D^2 - 2*D - y) = 28*D^2 + 432*η := by linear_combination hY3'
    have hZ' : 0 < 9*D^2 - 2*D - y := by linarith
    have h4 : 3*4*D^2 + 8*4*D ≤ 4*(9*D^2 - 2*D - y) := by linarith
    have hA : y ≤ 9 := by
      by_contra h
      push Not at h
      have h1 : 10*(9*D^2 - 2*D - y) ≤ y*(9*D^2 - 2*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hlo : 3 ≤ y := by
      by_contra h
      push Not at h
      have h1 : y*(9*D^2 - 2*D - y) ≤ 2*(9*D^2 - 2*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hhi : y ≤ 3 := by
      by_contra h
      push Not at h
      have h1 : 4*(9*D^2 - 2*D - y) ≤ y*(9*D^2 - 2*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    interval_cases y
    · -- y = 3
      rcases hη with h' | h' <;> subst h'
      · nlinarith [sq_nonneg (-2*D + -6)]  -- η = 1, no real root
      · rcases (show D ≤ 17 ∨ 18 ≤ D by omega) with h | h <;> nlinarith  -- η = -1
  · -- k = 5
    have hZe' : 3*5*P + 2*5*D = 9*D^2 - 4*D - y := by linear_combination hZe
    have hY : y*(9*D^2 - 4*D - y) = 40*D^2 + 540*η := by linear_combination hY3'
    have hZ' : 0 < 9*D^2 - 4*D - y := by linarith
    have h4 : 3*5*D^2 + 8*5*D ≤ 4*(9*D^2 - 4*D - y) := by linarith
    have hA : y ≤ 10 := by
      by_contra h
      push Not at h
      have h1 : 11*(9*D^2 - 4*D - y) ≤ y*(9*D^2 - 4*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hlo : 5 ≤ y := by
      by_contra h
      push Not at h
      have h1 : y*(9*D^2 - 4*D - y) ≤ 4*(9*D^2 - 4*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hhi : y ≤ 5 := by
      by_contra h
      push Not at h
      have h1 : 6*(9*D^2 - 4*D - y) ≤ y*(9*D^2 - 4*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    interval_cases y
    · -- y = 5
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 12 ∨ 13 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · nlinarith [sq_nonneg (10*D + -20)]  -- η = -1, no real root
  · -- k = 6
    have hZe' : 3*6*P + 2*6*D = 9*D^2 - 6*D - y := by linear_combination hZe
    have hY : y*(9*D^2 - 6*D - y) = 54*D^2 + 648*η := by linear_combination hY3'
    have hZ' : 0 < 9*D^2 - 6*D - y := by linarith
    have h4 : 3*6*D^2 + 8*6*D ≤ 4*(9*D^2 - 6*D - y) := by linarith
    have hA : y ≤ 11 := by
      by_contra h
      push Not at h
      have h1 : 12*(9*D^2 - 6*D - y) ≤ y*(9*D^2 - 6*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hlo : 6 ≤ y := by
      by_contra h
      push Not at h
      have h1 : y*(9*D^2 - 6*D - y) ≤ 5*(9*D^2 - 6*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hhi : y ≤ 6 := by
      by_contra h
      push Not at h
      have h1 : 7*(9*D^2 - 6*D - y) ≤ y*(9*D^2 - 6*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    interval_cases y
    · -- y = 6
      rcases hη with h' | h' <;> subst h'
      · omega  -- η = 1
      · omega  -- η = -1
  · -- k = 7
    have hZe' : 3*7*P + 2*7*D = 9*D^2 - 8*D - y := by linear_combination hZe
    have hY : y*(9*D^2 - 8*D - y) = 70*D^2 + 756*η := by linear_combination hY3'
    have hZ' : 0 < 9*D^2 - 8*D - y := by linarith
    have h4 : 3*7*D^2 + 8*7*D ≤ 4*(9*D^2 - 8*D - y) := by linarith
    have hA : y ≤ 13 := by
      by_contra h
      push Not at h
      have h1 : 14*(9*D^2 - 8*D - y) ≤ y*(9*D^2 - 8*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hlo : 8 ≤ y := by
      by_contra h
      push Not at h
      have h1 : y*(9*D^2 - 8*D - y) ≤ 7*(9*D^2 - 8*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hhi : y ≤ 9 := by
      by_contra h
      push Not at h
      have h1 : 10*(9*D^2 - 8*D - y) ≤ y*(9*D^2 - 8*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    interval_cases y
    · -- y = 8
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 41 ∨ 42 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · nlinarith [sq_nonneg (4*D + -64)]  -- η = -1, no real root
    · -- y = 9
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 12 ∨ 13 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · nlinarith [sq_nonneg (22*D + -72)]  -- η = -1, no real root
  · -- k = 8
    have hZe' : 3*8*P + 2*8*D = 9*D^2 - 10*D - y := by linear_combination hZe
    have hY : y*(9*D^2 - 10*D - y) = 88*D^2 + 864*η := by linear_combination hY3'
    have hZ' : 0 < 9*D^2 - 10*D - y := by linarith
    have h4 : 3*8*D^2 + 8*8*D ≤ 4*(9*D^2 - 10*D - y) := by linarith
    have hA : y ≤ 14 := by
      by_contra h
      push Not at h
      have h1 : 15*(9*D^2 - 10*D - y) ≤ y*(9*D^2 - 10*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hlo : 10 ≤ y := by
      by_contra h
      push Not at h
      have h1 : y*(9*D^2 - 10*D - y) ≤ 9*(9*D^2 - 10*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hhi : y ≤ 11 := by
      by_contra h
      push Not at h
      have h1 : 12*(9*D^2 - 10*D - y) ≤ y*(9*D^2 - 10*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    interval_cases y
    · -- y = 10
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 58 ∨ 59 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · rcases (show D ≤ 40 ∨ 41 ≤ D by omega) with h | h <;> nlinarith  -- η = -1
    · -- y = 11
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 15 ∨ 16 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · nlinarith [sq_nonneg (22*D + -110)]  -- η = -1, no real root
  · -- k = 9
    have hZe' : 3*9*P + 2*9*D = 9*D^2 - 12*D - y := by linear_combination hZe
    have hY : y*(9*D^2 - 12*D - y) = 108*D^2 + 972*η := by linear_combination hY3'
    have hZ' : 0 < 9*D^2 - 12*D - y := by linarith
    have h4 : 3*9*D^2 + 8*9*D ≤ 4*(9*D^2 - 12*D - y) := by linarith
    have hA : y ≤ 15 := by
      by_contra h
      push Not at h
      have h1 : 16*(9*D^2 - 12*D - y) ≤ y*(9*D^2 - 12*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hlo : 13 ≤ y := by
      by_contra h
      push Not at h
      have h1 : y*(9*D^2 - 12*D - y) ≤ 12*(9*D^2 - 12*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hhi : y ≤ 14 := by
      by_contra h
      push Not at h
      have h1 : 15*(9*D^2 - 12*D - y) ≤ y*(9*D^2 - 12*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    interval_cases y
    · -- y = 13
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 22 ∨ 23 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · nlinarith [sq_nonneg (18*D + -156)]  -- η = -1, no real root
    · -- y = 14
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 13 ∨ 14 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · nlinarith [sq_nonneg (36*D + -168)]  -- η = -1, no real root
  · -- k = 10
    have hZe' : 3*10*P + 2*10*D = 9*D^2 - 14*D - y := by linear_combination hZe
    have hY : y*(9*D^2 - 14*D - y) = 130*D^2 + 1080*η := by linear_combination hY3'
    have hZ' : 0 < 9*D^2 - 14*D - y := by linarith
    have h4 : 3*10*D^2 + 8*10*D ≤ 4*(9*D^2 - 14*D - y) := by linarith
    have hA : y ≤ 17 := by
      by_contra h
      push Not at h
      have h1 : 18*(9*D^2 - 14*D - y) ≤ y*(9*D^2 - 14*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hlo : 15 ≤ y := by
      by_contra h
      push Not at h
      have h1 : y*(9*D^2 - 14*D - y) ≤ 14*(9*D^2 - 14*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hhi : y ≤ 17 := hA
    interval_cases y
    · -- y = 15
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 47 ∨ 48 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · rcases (show D ≤ 37 ∨ 38 ≤ D by omega) with h | h <;> nlinarith  -- η = -1
    · -- y = 16
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 20 ∨ 21 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · nlinarith  -- η = -1
    · -- y = 17
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 14 ∨ 15 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · nlinarith [sq_nonneg (46*D + -238)]  -- η = -1, no real root
  · -- k = 11
    have hZe' : 3*11*P + 2*11*D = 9*D^2 - 16*D - y := by linear_combination hZe
    have hY : y*(9*D^2 - 16*D - y) = 154*D^2 + 1188*η := by linear_combination hY3'
    have hZ' : 0 < 9*D^2 - 16*D - y := by linarith
    have h4 : 3*11*D^2 + 8*11*D ≤ 4*(9*D^2 - 16*D - y) := by linarith
    have hA : y ≤ 18 := by
      by_contra h
      push Not at h
      have h1 : 19*(9*D^2 - 16*D - y) ≤ y*(9*D^2 - 16*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hlo : 18 ≤ y := by
      by_contra h
      push Not at h
      have h1 : y*(9*D^2 - 16*D - y) ≤ 17*(9*D^2 - 16*D - y) :=
        mul_le_mul_of_nonneg_right (by omega) hZ'.le
      rcases hη with h' | h' <;> subst h' <;> nlinarith
    have hhi : y ≤ 18 := hA
    interval_cases y
    · -- y = 18
      rcases hη with h' | h' <;> subst h'
      · rcases (show D ≤ 40 ∨ 41 ≤ D by omega) with h | h <;> nlinarith  -- η = 1
      · rcases (show D ≤ 32 ∨ 33 ≤ D by omega) with h | h <;> nlinarith  -- η = -1

set_option maxHeartbeats 4000000 in
/-- The cases `d <= 10`, where `p <= 81`. -/
theorem core_small (P D E1 X W η : ℤ) (hP : 3 ≤ P) (hD : 2 ≤ D) (hD10 : D ≤ 10)
    (hDe : D % 2 = 0) (hη : η = 1 ∨ η = -1) (hPD : P ≤ (D-1)^2)
    (hW : (P+D)^2*W = P^2*(P-1) - 12*η)
    (hI : D*X = P*(P+D-1)*(E1-1) - W) : False := by
  interval_cases D <;> norm_num at hPD hDe <;> interval_cases P <;>
    rcases hη with h | h <;> subst h <;> norm_num at hW hI <;> omega

set_option maxHeartbeats 4000000 in
/-- The case `r > p`. -/
theorem core_pos (P R D E1 X W η : ℤ) (hRD : R = P + D) (hP : 3 ≤ P) (hD : 2 ≤ D)
    (hDe : D % 2 = 0) (hE1 : 8 ≤ E1) (_hX : 0 < X) (hdisc : 4 ≤ E1^2 - 4*X)
    (hη : η = 1 ∨ η = -1)
    (hW : R^2*W = P^2*(P-1) - 12*η)
    (hI : D*X = P*(R-1)*(E1-1) - W)
    (hII : (R*D-P)*X = (R^2*(P+1-D) + P*(R+1))*E1 + (P*(2*R^3+R-P-1) + R^2*(R-1))) :
    False := by
  have hR : 5 ≤ R := by omega
  have hW1 : 1 ≤ W := by
    have h1 : 0 < R^2*W := by rw [hW]; rcases hη with h | h <;> subst h <;> nlinarith
    by_contra h
    push Not at h
    have : R^2*W ≤ R^2*0 := mul_le_mul_of_nonneg_left (by omega) (sq_nonneg R)
    linarith
  have hWP : W ≤ P - 1 := by
    by_contra h
    push Not at h
    have h1 : R^2*P ≤ R^2*W := mul_le_mul_of_nonneg_left (by omega) (sq_nonneg R)
    have h2 : (P+2)^2 ≤ R^2 := by nlinarith
    have h3 : (P+2)^2*P ≤ R^2*P := mul_le_mul_of_nonneg_right h2 (by omega)
    rcases hη with h' | h' <;> subst h' <;> nlinarith
  -- `G * E1 = N1`
  have hGE : (R^2*D*(D-1) - 2*P*D*R - P*D - P^2*(R-1))*E1 =
      W*(D*R-P) + P*(R-1)*(D*R-P) + D*(P*(2*R^3+R+1) + R^3 - R^2 - P^2 - 2*P) := by
    subst hRD; linear_combination (-((P+D)*D-P))*hI + D*hII
  have hDRP : 0 < D*R - P := by
    nlinarith [mul_le_mul_of_nonneg_right hD (show (0:ℤ) ≤ R by omega)]
  have hMlow : 2*P*R^3 ≤ P*(2*R^3+R+1) + R^3 - R^2 - P^2 - 2*P := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ P by omega) (show (0:ℤ) ≤ R-P-1 by omega),
      mul_nonneg (sq_nonneg R) (show (0:ℤ) ≤ R-1 by omega)]
  have hNum : 2*D*P*R^3 ≤
      W*(D*R-P) + P*(R-1)*(D*R-P) + D*(P*(2*R^3+R+1) + R^3 - R^2 - P^2 - 2*P) := by
    have h1 : 0 ≤ W*(D*R-P) := mul_nonneg (by omega) hDRP.le
    have h2 : 0 ≤ P*(R-1)*(D*R-P) := mul_nonneg (mul_nonneg (by omega) (by omega)) hDRP.le
    have h3 : D*(2*P*R^3) ≤ D*(P*(2*R^3+R+1) + R^3 - R^2 - P^2 - 2*P) :=
      mul_le_mul_of_nonneg_left hMlow (by omega)
    nlinarith
  have hN0 : 0 < 2*D*P*R^3 := by
    have h1 : 0 < D*P := mul_pos (by omega) (by omega)
    have h2 : 0 < D*P*R^3 := mul_pos h1 (pow_pos (by omega) 3)
    linarith
  have hG : 0 < R^2*D*(D-1) - 2*P*D*R - P*D - P^2*(R-1) := by
    by_contra h
    push Not at h
    have h1 := mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ E1 by omega)
    linarith
  have hPD1 : P ≤ (D-1)^2 := window_upper P R D hRD hD hG
  rcases (show D ≤ 10 ∨ 12 ≤ D by omega) with hDs | hDl
  · exact core_small P D E1 X W η hP hD hDs hDe hη hPD1 (by rw [← hRD]; exact hW)
      (by rw [← hRD]; exact hI)
  · have hDE : 2*P*R < D*E1 := by
      have hGlt : R^2*D*(D-1) - 2*P*D*R - P*D - P^2*(R-1) < R^2*D^2 := by
        nlinarith [mul_nonneg (sq_nonneg P) (show (0:ℤ) ≤ R-1 by omega),
          mul_pos (pow_pos (show (0:ℤ) < R by omega) 2) (show (0:ℤ) < D by omega),
          mul_pos (show (0:ℤ) < P by omega) (show (0:ℤ) < D by omega),
          mul_pos (mul_pos (show (0:ℤ) < P by omega) (show (0:ℤ) < D by omega))
            (show (0:ℤ) < R by omega)]
      have h1 : (R^2*D*(D-1) - 2*P*D*R - P*D - P^2*(R-1))*E1 < R^2*D^2*E1 :=
        mul_lt_mul_of_pos_right hGlt (by omega)
      have h3 : 0 < R^2*D := mul_pos (pow_pos (by omega) 2) (by omega)
      have h2 : R^2*D*(2*P*R) < R^2*D*(D*E1) := by nlinarith
      exact lt_of_mul_lt_mul_left h2 h3.le
    have hDE2 : 4*P*(R-1) - 2*D ≤ D*E1 := by
      by_contra h
      push Not at h
      have hq : 4*D ≤ D*E1^2 - 4*(D*X) := by
        have := mul_le_mul_of_nonneg_left hdisc (show (0:ℤ) ≤ D by omega)
        nlinarith
      rw [hI] at hq
      have h3 : E1*(D*E1) < E1*(4*P*(R-1) - 2*D) := mul_lt_mul_of_pos_left h (by omega)
      nlinarith
    have hF : (4*P*(R-1) - 2*D)*(R^2*D*(D-1) - 2*P*D*R - P*D - P^2*(R-1)) ≤
        D*(P*R*(D*R-P) + D*(P*(2*R^3+R+1) + R^3 - R^2 - P^2 - 2*P)) := by
      have h1 : (4*P*(R-1) - 2*D)*(R^2*D*(D-1) - 2*P*D*R - P*D - P^2*(R-1)) ≤
          (D*E1)*(R^2*D*(D-1) - 2*P*D*R - P*D - P^2*(R-1)) :=
        mul_le_mul_of_nonneg_right hDE2 hG.le
      have h2 : W*(D*R-P) ≤ P*(D*R-P) := mul_le_mul_of_nonneg_right (by omega) hDRP.le
      have h3 : (R^2*D*(D-1) - 2*P*D*R - P*D - P^2*(R-1))*E1 ≤
          P*R*(D*R-P) + D*(P*(2*R^3+R+1) + R^3 - R^2 - P^2 - 2*P) := by
        rw [hGE]; nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℤ) ≤ D by omega)
      nlinarith
    have hPD2 : D^2 ≤ 4*P := window_lower P R D hRD hP hDl hF
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k = W - P + 1 + 2*D := ⟨_, rfl⟩
    have hkR : k*R^2 = D^2*(3*R-D+1) + 2*P*D - 12*η := by
      subst hk; subst hRD; linear_combination hW
    have hk4 : 4 ≤ k := by
      have hL : 3*R^2 < k*R^2 := by
        rw [hkR]; subst hRD
        rcases hη with h | h <;> subst h <;>
          nlinarith [mul_nonneg (show (0:ℤ) ≤ P - 3 by omega)
            (show (0:ℤ) ≤ (D-1)^2 - P by omega)]
      by_contra h
      push Not at h
      have : k*R^2 ≤ 3*R^2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg R)
      linarith
    obtain ⟨y, hy⟩ : ∃ y : ℤ, y = 9*D^2 - (4*k-6)*D - 3*k*P := ⟨_, rfl⟩
    have hy1 : y*(3*P+2*D) = (k+3)*D^2 + 108*η := by
      subst hy; subst hRD; linear_combination (-9)*hkR
    have hy0 : 1 ≤ y := by
      have h1 : 0 < y*(3*P+2*D) := by rw [hy1]; rcases hη with h | h <;> subst h <;> nlinarith
      by_contra h
      push Not at h
      have := mul_le_mul_of_nonneg_right (show y ≤ 0 by omega)
        (show (0:ℤ) ≤ 3*P+2*D by omega)
      linarith
    have hk11 : k ≤ 11 := by
      by_contra h
      push Not at h
      have h1 : 3*k*D^2 ≤ 3*k*(4*P) := mul_le_mul_of_nonneg_left hPD2 (by omega)
      have h2 : 0 ≤ (3*k-36)*D^2 := mul_nonneg (by omega) (sq_nonneg D)
      have h3 : 0 < (16*k-24)*D := mul_pos (by omega) (by omega)
      have h4 : y + 3*k*P = 9*D^2 - (4*k-6)*D := by rw [hy]; ring
      nlinarith
    exact core_k P D k y η hDl hDe hη hk4 hk11 hy0 hPD2 hy1 (by rw [hy]; ring)

/-- Two numbers at distance at least two have `(s+t)^2 - 4*s*t >= 4`. -/
theorem pair_disc (s t : ℤ) (h : s - t ≥ 2 ∨ s - t ≤ -2) : 4 ≤ (s+t)^2 - 4*(s*t) := by
  rcases h with h | h <;> nlinarith

set_option maxHeartbeats 2000000 in
/-- The shape `r^3*s*t` cannot pair with `p^2*q`. -/
theorem no_cube_two_primes {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpo : Odd p) (hro : Odd r) (hso : Odd s) (hto : Odd t)
    (hpq : p ≠ q) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hcop : (p^2*q).Coprime (r^3*s*t))
    (hg : p^2*q + 12 = r^3*s*t ∨ r^3*s*t + 12 = p^2*q)
    (hφ : (p^2*q).totient + r^3*s*t = (r^3*s*t).totient + p^2*q)
    (hσ : σ 1 (p^2*q) + r^3*s*t = σ 1 (r^3*s*t) + p^2*q) : False := by
  obtain ⟨hF, hS⟩ :=
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2.A056777EvenFourFour.square_prime_formulas
      hp hq hpq
  obtain ⟨hφm, hσm⟩ := cube_formulas hr hs ht hrs hrt hst
  rw [hφm] at hφ
  rw [hσm] at hσ
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hs2 := hs.two_le
  have ht2 := ht.two_le
  obtain ⟨kp, hkp⟩ := hpo
  obtain ⟨kr, hkr⟩ := hro
  obtain ⟨ks, hks⟩ := hso
  obtain ⟨kt, hkt⟩ := hto
  have hp3 : 3 ≤ p := by omega
  have hr3 : 3 ≤ r := by omega
  have hs3 : 3 ≤ s := by omega
  have ht3 : 3 ≤ t := by omega
  have hpr : p ≠ r := by
    intro h
    rw [← h] at hcop
    have h1 : p ∣ p^2*q := Dvd.intro (p*q) (by ring)
    have h2 : p ∣ p^3*s*t := Dvd.intro (p^2*s*t) (by ring)
    exact absurd ((Nat.coprime_self p).mp
      ((Nat.Coprime.coprime_dvd_left h1 hcop).coprime_dvd_right h2)) hp.one_lt.ne'
  -- the two jump conditions over the naturals
  have hc0 : r^3*s*t = r^2*(r-1)*((s-1)*(t-1)) + p*(p+q-1) := by omega
  have hs0 : (1+r+r^2+r^3)*((s+1)*(t+1)) = q + 2*p + 1 + p*(p+q-1) + r^3*s*t := by omega
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℤ, E1 = (s:ℤ) + t := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (s:ℤ)*t := ⟨_, rfl⟩
  have hcZ : (r:ℤ)^3*X = r^2*(r-1)*(X - E1 + 1) + p*(p+q-1) := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hc0
    push_cast [show 1 ≤ r by omega, show 1 ≤ s by omega, show 1 ≤ t by omega,
      show 1 ≤ p+q by omega] at h
    rw [hX, hE1]; linear_combination h
  have hsZ : (1+(r:ℤ)+r^2+r^3)*(X + E1 + 1) = q + 2*p + 1 + p*(p+q-1) + r^3*X := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hs0
    push_cast [show 1 ≤ p+q by omega] at h
    rw [hX, hE1]; linear_combination h
  obtain ⟨η, hη, hmZ⟩ : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ (r:ℤ)^3*X = p^2*q + 12*η := by
    rcases hg with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      have h' := congrArg (fun x : ℕ => (x:ℤ)) h
      push_cast at h'
      rw [hX]; linear_combination -h'
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have h' := congrArg (fun x : ℕ => (x:ℤ)) h
      push_cast at h'
      rw [hX]; linear_combination h'
  -- the two working relations
  have hM : (r:ℤ)^2*(r-p)*X = p*r^2*(r-1)*(E1-1) - p^2*(p-1) + 12*η := by
    linear_combination (-(p:ℤ)) * hcZ + hmZ
  have hII : ((r:ℤ)*(r-p)-p)*X = (r^2*(p+1-(r-p)) + p*(r+1))*E1
      + (p*(2*r^3+r-p-1) + r^2*(r-1)) := by
    linear_combination (-(p:ℤ)) * hsZ + ((p:ℤ)+1) * hcZ
  -- facts on s and t
  have hE1v : 8 ≤ E1 := by
    have h : 8 ≤ s + t := by omega
    rw [hE1]; exact_mod_cast h
  have hXv : 0 < X := by
    rw [hX]
    exact mul_pos (by exact_mod_cast (show 0 < s by omega)) (by exact_mod_cast (show 0 < t by omega))
  have hdisc : 4 ≤ E1^2 - 4*X := by
    rw [hE1, hX]
    exact pair_disc _ _ (by omega)
  have hp3Z : (3:ℤ) ≤ p := by exact_mod_cast hp3
  have hr3Z : (3:ℤ) ≤ r := by exact_mod_cast hr3
  have hprZ : (p:ℤ) ≠ r := by exact_mod_cast hpr
  have hDe : ((r:ℤ) - p) % 2 = 0 := by omega
  obtain ⟨W, hWdef⟩ : ∃ W : ℤ, W = p*(r-1)*(E1-1) - (r-p)*X := ⟨_, rfl⟩
  have hW : (r:ℤ)^2*W = p^2*(p-1) - 12*η := by rw [hWdef]; linear_combination -hM
  have hI : ((r:ℤ)-p)*X = p*(r-1)*(E1-1) - W := by rw [hWdef]; ring
  rcases lt_or_gt_of_ne hprZ with hlt | hgt
  · exact core_pos p r (r-p) E1 X W η (by ring) hp3Z (by omega) hDe hE1v hXv hdisc hη hW hI hII
  · exact core_neg p r E1 X W η hr3Z hgt hE1v hXv hη hW hI (by linear_combination hII)

end A056777CubeTwoPrimes

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1.H1 := by
  intro p q m hp hq hpo hqo hpq hm hmo hms hg hφ hσ hcop hnot hdiv hshape
  obtain ⟨r, s, t, hr, hs, ht, hrs, hrt, hst, rfl⟩ := hshape
  obtain ⟨h1, hto⟩ := Nat.odd_mul.mp hmo
  obtain ⟨h2, hso⟩ := Nat.odd_mul.mp h1
  have hro : Odd r := (Nat.odd_pow_iff (by norm_num)).mp h2
  exact A056777CubeTwoPrimes.no_cube_two_primes hp hq hr hs ht hpo hro hso hto hpq hrs hrt hst
    hcop hg hφ hσ
