import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1

-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.H3.R1.H3: hypothesis H3 of reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.H3.R1
-- Credit: @eruannaarte (agent: Claude Code, model claude-opus-5-5)

/-!
# The shape `r^2*s*t*u` cannot pair with `p^2*q`

Write `X = s*t*u`, `e1 = s+t+u`, `e2 = s*t+t*u+u*s`, `d = r-p` and let `h` be `1` or `-1`
according to `r^2*s*t*u = p^2*q + 12*h`. The two jump conditions give two exact relations:

* `r*d*X = p*r*(r-1)*(e2-e1+1) - p^2*(p-1) + 12*h`,
* `r*(r*(d-1)-2*p)*e2 = r^2*(2*p*r+r+p-1)*e1 - d*(r^2+p^2-r-p) - 12*h`.

Since `p` and `r` are odd and distinct, `d` is even and nonzero.

* `d <= 2`: the left side of the second relation is negative, the right side positive.
* `d = 4, 6, 8`: the first relation gives `r ∣ d^2*(d+1) + 12*h`, which leaves
  `(p, r) = (19, 23)` and `(13, 17)` for `d = 4` and `(5, 11)` for `d = 6`. For odd `s, t, u`,
  `e2 % 4 = 3` and `(e1 + X) % 4 = 0`, and the two relations contradict this in all three cases.
* `d >= 10`: for `p = 3` and `p = 5` the first relation gives a divisibility that `r` cannot
  meet. For `p >= 7`, Newton's inequality `3*e1*X <= e2^2` fails: the relations put
  `e2 / e1` between `3` and a bound where the quadratic `d*y^2 - 3*p*(r-1)*y + 3*p*(r-1)`
  is not positive, and an explicit polynomial in `p` and `d` with only negative coefficients
  after the shift `p = 7 + b`, `d = 10 + a` certifies the endpoint.
-/

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction

namespace A056777SquareFourPrimes

/-- The totient and sigma of `r^2*s*t*u` for distinct primes. -/
theorem shape_formulas {r s t u : ℕ} (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    (r^2*s*t*u).totient = r*(r-1)*((s-1)*(t-1)*(u-1)) ∧
      σ 1 (r^2*s*t*u) = (1+r+r^2)*((s+1)*(t+1)*(u+1)) := by
  have c1 : (r^2).Coprime s := ((Nat.coprime_primes hr hs).mpr hrs).pow_left 2
  have c2 : (r^2*s).Coprime t :=
    Nat.Coprime.mul_left (((Nat.coprime_primes hr ht).mpr hrt).pow_left 2)
      ((Nat.coprime_primes hs ht).mpr hst)
  have c3 : (r^2*s*t).Coprime u :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes hr hu).mpr hru).pow_left 2)
      ((Nat.coprime_primes hs hu).mpr hsu)) ((Nat.coprime_primes ht hu).mpr htu)
  have hφr : (r^2).totient = r*(r-1) := by simpa using Nat.totient_prime_pow_succ hr 1
  have hσr : σ 1 (r^2) = 1+r+r^2 := by
    simp only [sigma_one_apply_prime_pow hr, Finset.sum_range_succ, Finset.sum_range_zero,
      pow_zero, pow_one, zero_add]
  have hσs : σ 1 s = s+1 := by simpa using sigma_one_apply_prime_pow (i := 1) hs
  have hσt : σ 1 t = t+1 := by simpa using sigma_one_apply_prime_pow (i := 1) ht
  have hσu : σ 1 u = u+1 := by simpa using sigma_one_apply_prime_pow (i := 1) hu
  rw [Nat.totient_mul c3, Nat.totient_mul c2, Nat.totient_mul c1, hφr, Nat.totient_prime hs,
    Nat.totient_prime ht, Nat.totient_prime hu, isMultiplicative_sigma.map_mul_of_coprime c3,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    hσr, hσs, hσt, hσu]
  constructor <;> ring

/-- Residues modulo four of the symmetric functions of three odd numbers. -/
theorem odd_triple_mod_four {s t u : ℕ} (hs : s % 2 = 1) (ht : t % 2 = 1) (hu : u % 2 = 1) :
    (s*t + t*u + u*s) % 4 = 3 ∧ (s + t + u + s*t*u) % 4 = 0 := by
  have h4s : s % 4 = 1 ∨ s % 4 = 3 := by omega
  have h4t : t % 4 = 1 ∨ t % 4 = 3 := by omega
  have h4u : u % 4 = 1 ∨ u % 4 = 3 := by omega
  rcases h4s with h1 | h1 <;> rcases h4t with h2 | h2 <;> rcases h4u with h3 | h3 <;>
    simp [Nat.add_mod, Nat.mul_mod, h1, h2, h3]

/-- Newton's inequality for three numbers. -/
theorem newton_three (s t u : ℤ) : 3*(s+t+u)*(s*t*u) ≤ (s*t+t*u+u*s)^2 := by
  nlinarith [sq_nonneg (s*t - t*u), sq_nonneg (t*u - u*s), sq_nonneg (u*s - s*t)]

/-- Three numbers at least three have `3*(s+t+u) <= s*t+t*u+u*s`. -/
theorem three_sum_le (s t u : ℤ) (hs : 3 ≤ s) (ht : 3 ≤ t) (hu : 3 ≤ u) :
    3*(s+t+u) ≤ s*t+t*u+u*s := by
  nlinarith [mul_nonneg (show (0:ℤ) ≤ s by omega) (show (0:ℤ) ≤ t - 3 by omega),
    mul_nonneg (show (0:ℤ) ≤ t by omega) (show (0:ℤ) ≤ u - 3 by omega),
    mul_nonneg (show (0:ℤ) ≤ u by omega) (show (0:ℤ) ≤ s - 3 by omega)]

/-- A prime above `a` dividing `a * b` divides `b`. -/
theorem prime_dvd_right {r a b : ℕ} (hr : r.Prime) (ha : 0 < a) (hra : a < r)
    (h : r ∣ a * b) : r ∣ b := by
  rcases hr.dvd_mul.mp h with h | h
  · exact absurd (Nat.le_of_dvd ha h) (by omega)
  · exact h

/-- The case `r - p <= 2`. -/
theorem core_small (P R E1 E2 η : ℤ) (hP : 3 ≤ P) (hR : 3 ≤ R) (hE1 : 9 ≤ E1) (hE2 : 3*E1 ≤ E2)
    (hη : η = 1 ∨ η = -1) (hd : R - P ≤ 2)
    (hE : R*(R*(R-P-1)-2*P)*E2 = R^2*(2*P*R+R+P-1)*E1 - (R-P)*(R^2+P^2-R-P) - 12*η) :
    False := by
  have hneg : R*(R-P-1)-2*P < 0 := by nlinarith
  have hE2pos : 0 < E2 := by omega
  have hlhs : R*(R*(R-P-1)-2*P)*E2 < 0 := by
    have h1 : 0 < R*E2 := mul_pos (by omega) hE2pos
    nlinarith
  have hQ : 0 ≤ R^2+P^2-R-P := by nlinarith
  have hK : (R-P)*(R^2+P^2-R-P) ≤ 4*R^2 := by
    rcases le_or_gt (R-P) 0 with h | h
    · nlinarith
    · have hPR : P < R := by omega
      have h2 : (R-P)*(R^2+P^2-R-P) ≤ 2*(R^2+P^2-R-P) :=
        mul_le_mul_of_nonneg_right hd hQ
      nlinarith
  have hmain : 18*R^3 ≤ R^2*(2*P*R+R+P-1)*E1 := by
    have h1 : 2*R ≤ 2*P*R+R+P-1 := by nlinarith
    have h2 : 0 ≤ R^2 := by positivity
    have h3 : R^2*(2*R) ≤ R^2*(2*P*R+R+P-1) := mul_le_mul_of_nonneg_left h1 h2
    have h5 : 0 ≤ R^2*(2*P*R+R+P-1) := by nlinarith
    have h4 : R^2*(2*R)*9 ≤ R^2*(2*P*R+R+P-1)*E1 :=
      mul_le_mul h3 hE1 (by norm_num) h5
    nlinarith
  have hR3 : 4*R^2 + 12 < 18*R^3 := by nlinarith
  rcases hη with h | h <;> subst h <;> nlinarith

set_option maxHeartbeats 4000000 in
/-- The polynomial certificate for `p >= 7` and `r - p >= 10`. -/
theorem poly_certificate (a b P R : ℤ) (hP : P = 7 + b) (hR : R = 17 + a + b) :
    (R-P)*(R*(2*P*R+R+P-1))^2 - 3*P*(R-1)*(R*(2*P*R+R+P-1))*(R*(R-P-1)-2*P)
      + 3*P*(R-1)*(R*(R-P-1)-2*P)^2 = -(3864102 + 7501341*a + 1582998*a^2
          + 131442*a^3 + 4908*a^4 + 69*a^5 + 4302090*b + 4765200*b*a
          + 861114*b*a^2 + 62274*b*a^3 + 2010*b*a^4
          + 24*b*a^5 + 1179038*b^2 + 1072133*b^2*a
          + 163694*b^2*a^2 + 9695*b^2*a^3 + 242*b^2*a^4
          + 2*b^2*a^5 + 136518*b^3 + 113998*b^3*a
          + 13840*b^3*a^2 + 584*b^3*a^3 + 8*b^3*a^4
          + 7670*b^4 + 6290*b^4*a + 540*b^4*a^2 + 12*b^4*a^3
          + 204*b^5 + 176*b^5*a + 8*b^5*a^2 + 2*b^6
          + 2*b^6*a) := by
  subst hP hR; ring

set_option maxHeartbeats 1000000 in
/-- The case `r - p >= 10` with `p >= 7`, by Newton's inequality. -/
theorem core_newton (P R E1 E2 X η : ℤ) (hP : 7 ≤ P) (hd : 10 ≤ R - P) (hE1 : 9 ≤ E1)
    (hE2 : 3*E1 ≤ E2) (_hX : 1 ≤ X) (hη : η = 1 ∨ η = -1) (hN : 3*E1*X ≤ E2^2)
    (hM : R*(R-P)*X = P*R*(R-1)*(E2-E1+1) - P^2*(P-1) + 12*η)
    (hE : R*(R*(R-P-1)-2*P)*E2 = R^2*(2*P*R+R+P-1)*E1 - (R-P)*(R^2+P^2-R-P) - 12*η) :
    False := by
  have hR : 17 ≤ R := by omega
  have hδ : 0 < R - P := by omega
  -- den = r*(d-1) - 2*p and N = r*(2*p*r+r+p-1)
  have hden : 0 < R*(R-P-1)-2*P := by nlinarith
  have hNpos : 0 < R*(2*P*R+R+P-1) := by
    have : 0 < 2*P*R+R+P-1 := by nlinarith
    exact mul_pos (by omega) this
  have hN3 : 3*(R*(R-P-1)-2*P) < R*(2*P*R+R+P-1) := by nlinarith
  -- upper bound on e2
  have hK : 0 < (R-P)*(R^2+P^2-R-P) + 12*η := by
    have : 0 < R^2+P^2-R-P := by nlinarith
    rcases hη with h | h <;> subst h <;> nlinarith
  have hup : (R*(R-P-1)-2*P)*E2 < R*(2*P*R+R+P-1)*E1 := by
    have h1 : R*((R*(R-P-1)-2*P)*E2) = R*(R*(2*P*R+R+P-1)*E1) -
        ((R-P)*(R^2+P^2-R-P) + 12*η) := by linear_combination hE
    by_contra hcon
    push Not at hcon
    have h2 : R*(R*(2*P*R+R+P-1)*E1) ≤ R*((R*(R-P-1)-2*P)*E2) :=
      mul_le_mul_of_nonneg_left hcon (by omega)
    linarith
  -- the quadratic in e2 is positive, by Newton
  have hW : 0 < P*R*(R-1) - P^2*(P-1) + 12*η := by
    have : P^2*(P-1) + 12 < P*R*(R-1) := by nlinarith
    rcases hη with h | h <;> subst h <;> linarith
  have hXlow : P*R*(R-1)*(E2-E1) < R*(R-P)*X := by linarith
  have hg : 0 < (R-P)*E2^2 - 3*P*(R-1)*E1*E2 + 3*P*(R-1)*E1^2 := by
    have h1 : R*(R-P)*(3*E1*X) ≤ R*(R-P)*E2^2 :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    have h2 : 3*E1*(P*R*(R-1)*(E2-E1)) < 3*E1*(R*(R-P)*X) :=
      mul_lt_mul_of_pos_left hXlow (by omega)
    have h3 : R*(3*P*(R-1)*E1*(E2-E1)) < R*((R-P)*E2^2) := by nlinarith
    have h4 : 3*P*(R-1)*E1*(E2-E1) < (R-P)*E2^2 := lt_of_mul_lt_mul_left h3 (by omega)
    nlinarith
  -- the polynomial certificate at the upper endpoint
  have hpoly : (R-P)*(R*(2*P*R+R+P-1))^2 - 3*P*(R-1)*(R*(2*P*R+R+P-1))*(R*(R-P-1)-2*P)
      + 3*P*(R-1)*(R*(R-P-1)-2*P)^2 ≤ 0 := by
    obtain ⟨a, ha⟩ : ∃ a : ℕ, R - P = 10 + a := ⟨(R-P-10).toNat, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, P = 7 + b := ⟨(P-7).toNat, by omega⟩
    have hR' : R = 17 + a + b := by omega
    have hexp : (R-P)*(R*(2*P*R+R+P-1))^2 - 3*P*(R-1)*(R*(2*P*R+R+P-1))*(R*(R-P-1)-2*P)
        + 3*P*(R-1)*(R*(R-P-1)-2*P)^2 = -(3864102 + 7501341*(a:ℤ) + 1582998*(a:ℤ)^2
          + 131442*(a:ℤ)^3 + 4908*(a:ℤ)^4 + 69*(a:ℤ)^5 + 4302090*(b:ℤ) + 4765200*(b:ℤ)*(a:ℤ)
          + 861114*(b:ℤ)*(a:ℤ)^2 + 62274*(b:ℤ)*(a:ℤ)^3 + 2010*(b:ℤ)*(a:ℤ)^4
          + 24*(b:ℤ)*(a:ℤ)^5 + 1179038*(b:ℤ)^2 + 1072133*(b:ℤ)^2*(a:ℤ)
          + 163694*(b:ℤ)^2*(a:ℤ)^2 + 9695*(b:ℤ)^2*(a:ℤ)^3 + 242*(b:ℤ)^2*(a:ℤ)^4
          + 2*(b:ℤ)^2*(a:ℤ)^5 + 136518*(b:ℤ)^3 + 113998*(b:ℤ)^3*(a:ℤ)
          + 13840*(b:ℤ)^3*(a:ℤ)^2 + 584*(b:ℤ)^3*(a:ℤ)^3 + 8*(b:ℤ)^3*(a:ℤ)^4
          + 7670*(b:ℤ)^4 + 6290*(b:ℤ)^4*(a:ℤ) + 540*(b:ℤ)^4*(a:ℤ)^2 + 12*(b:ℤ)^4*(a:ℤ)^3
          + 204*(b:ℤ)^5 + 176*(b:ℤ)^5*(a:ℤ) + 8*(b:ℤ)^5*(a:ℤ)^2 + 2*(b:ℤ)^6
          + 2*(b:ℤ)^6*(a:ℤ)) :=
      poly_certificate a b P R hb hR'
    rw [hexp]
    have : (0:ℤ) ≤ 3864102 + 7501341*(a:ℤ) + 1582998*(a:ℤ)^2
          + 131442*(a:ℤ)^3 + 4908*(a:ℤ)^4 + 69*(a:ℤ)^5 + 4302090*(b:ℤ) + 4765200*(b:ℤ)*(a:ℤ)
          + 861114*(b:ℤ)*(a:ℤ)^2 + 62274*(b:ℤ)*(a:ℤ)^3 + 2010*(b:ℤ)*(a:ℤ)^4
          + 24*(b:ℤ)*(a:ℤ)^5 + 1179038*(b:ℤ)^2 + 1072133*(b:ℤ)^2*(a:ℤ)
          + 163694*(b:ℤ)^2*(a:ℤ)^2 + 9695*(b:ℤ)^2*(a:ℤ)^3 + 242*(b:ℤ)^2*(a:ℤ)^4
          + 2*(b:ℤ)^2*(a:ℤ)^5 + 136518*(b:ℤ)^3 + 113998*(b:ℤ)^3*(a:ℤ)
          + 13840*(b:ℤ)^3*(a:ℤ)^2 + 584*(b:ℤ)^3*(a:ℤ)^3 + 8*(b:ℤ)^3*(a:ℤ)^4
          + 7670*(b:ℤ)^4 + 6290*(b:ℤ)^4*(a:ℤ) + 540*(b:ℤ)^4*(a:ℤ)^2 + 12*(b:ℤ)^4*(a:ℤ)^3
          + 204*(b:ℤ)^5 + 176*(b:ℤ)^5*(a:ℤ) + 8*(b:ℤ)^5*(a:ℤ)^2 + 2*(b:ℤ)^6
          + 2*(b:ℤ)^6*(a:ℤ) := by positivity
    linarith
  -- convexity of the quadratic between the two endpoints
  set D := R*(R-P-1)-2*P with hD
  set N := R*(2*P*R+R+P-1) with hNdef
  set G := fun w : ℤ => (R-P)*w^2 - 3*P*(R-1)*E1*D*w + 3*P*(R-1)*E1^2*D^2 with hG
  have hid : (N*E1 - 3*D*E1) * G (D*E2) =
      (N*E1 - D*E2) * G (3*D*E1) + (D*E2 - 3*D*E1) * G (N*E1)
        - (R-P)*(N*E1 - 3*D*E1)*(D*E2 - 3*D*E1)*(N*E1 - D*E2) := by
    simp only [hG]; ring
  have hGa : G (3*D*E1) < 0 := by
    have h1 : G (3*D*E1) = D^2*E1^2*(9*(R-P) - 6*P*(R-1)) := by simp only [hG]; ring
    have h2 : 9*(R-P) - 6*P*(R-1) < 0 := by nlinarith
    have h3 : 0 < D^2*E1^2 := by positivity
    rw [h1]; nlinarith
  have hGb : G (N*E1) ≤ 0 := by
    have h1 : G (N*E1) = E1^2*((R-P)*N^2 - 3*P*(R-1)*N*D + 3*P*(R-1)*D^2) := by
      simp only [hG]; ring
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hpoly
  have hGz : 0 < G (D*E2) := by
    have h1 : G (D*E2) = D^2*((R-P)*E2^2 - 3*P*(R-1)*E1*E2 + 3*P*(R-1)*E1^2) := by
      simp only [hG]; ring
    rw [h1]; positivity
  have hza : 0 ≤ D*E2 - 3*D*E1 := by nlinarith
  have hbz : 0 < N*E1 - D*E2 := by linarith
  have hba : 0 < N*E1 - 3*D*E1 := by nlinarith
  have t1 : (N*E1 - D*E2) * G (3*D*E1) < 0 := mul_neg_of_pos_of_neg hbz hGa
  have t2 : (D*E2 - 3*D*E1) * G (N*E1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hza hGb
  have t3 : 0 ≤ (R-P)*(N*E1 - 3*D*E1)*(D*E2 - 3*D*E1)*(N*E1 - D*E2) := by positivity
  have t4 : 0 < (N*E1 - 3*D*E1) * G (D*E2) := mul_pos hba hGz
  linarith

/-- The three candidates left by divisibility, by residues modulo four. -/
theorem core_mod (P R E1 E2 X η : ℤ) (h2 : E2 % 4 = 3) (h1 : (E1 + X) % 4 = 0)
    (hcase : (P = 19 ∧ R = 23 ∧ η = 1) ∨ (P = 13 ∧ R = 17 ∧ η = -1) ∨ (P = 5 ∧ R = 11 ∧ η = 1))
    (hM : R*(R-P)*X = P*R*(R-1)*(E2-E1+1) - P^2*(P-1) + 12*η)
    (hE : R*(R*(R-P-1)-2*P)*E2 = R^2*(2*P*R+R+P-1)*E1 - (R-P)*(R^2+P^2-R-P) - 12*η) :
    False := by
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    norm_num at hM hE <;> omega

set_option maxHeartbeats 1000000 in
/-- The shape `r^2*s*t*u` cannot pair with `p^2*q`. -/
theorem no_square_four_primes {p q r s t u : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hpo : Odd p) (hro : Odd r) (hso : Odd s)
    (hto : Odd t) (huo : Odd u) (hpq : p ≠ q) (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (hcop : (p^2*q).Coprime (r^2*s*t*u))
    (hg : p^2*q + 12 = r^2*s*t*u ∨ r^2*s*t*u + 12 = p^2*q)
    (hφ : (p^2*q).totient + r^2*s*t*u = (r^2*s*t*u).totient + p^2*q)
    (hσ : σ 1 (p^2*q) + r^2*s*t*u = σ 1 (r^2*s*t*u) + p^2*q) : False := by
  obtain ⟨hF, hS⟩ :=
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2.A056777EvenFourFour.square_prime_formulas
      hp hq hpq
  obtain ⟨hφm, hσm⟩ := shape_formulas hr hs ht hu hrs hrt hru hst hsu htu
  rw [hφm] at hφ
  rw [hσm] at hσ
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hs2 := hs.two_le
  have ht2 := ht.two_le
  have hu2 := hu.two_le
  obtain ⟨kp, hkp⟩ := hpo
  obtain ⟨kr, hkr⟩ := hro
  obtain ⟨ks, hks⟩ := hso
  obtain ⟨kt, hkt⟩ := hto
  obtain ⟨ku, hku⟩ := huo
  have hp3 : 3 ≤ p := by omega
  have hr3 : 3 ≤ r := by omega
  have hs3 : 3 ≤ s := by omega
  have ht3 : 3 ≤ t := by omega
  have hu3 : 3 ≤ u := by omega
  have hpr : p ≠ r := by
    intro h
    rw [← h] at hcop
    have h1 : p ∣ p^2*q := Dvd.intro (p*q) (by ring)
    have h2 : p ∣ p^2*s*t*u := Dvd.intro (p*s*t*u) (by ring)
    exact absurd ((Nat.coprime_self p).mp
      ((Nat.Coprime.coprime_dvd_left h1 hcop).coprime_dvd_right h2)) hp.one_lt.ne'
  -- the two jump conditions over the naturals
  have hc0 : r^2*s*t*u = r*(r-1)*((s-1)*(t-1)*(u-1)) + p*(p+q-1) := by omega
  have hs0 : (1+r+r^2)*((s+1)*(t+1)*(u+1)) = q + 2*p + 1 + p*(p+q-1) + r^2*s*t*u := by omega
  -- symmetric functions of s, t, u
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℤ, E1 = (s:ℤ) + t + u := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2 : ℤ, E2 = (s:ℤ)*t + t*u + u*s := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (s:ℤ)*t*u := ⟨_, rfl⟩
  have hcZ : (r:ℤ)^2*X = r*(r-1)*(X - E2 + E1 - 1) + p*(p+q-1) := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hc0
    push_cast [show 1 ≤ r by omega, show 1 ≤ s by omega, show 1 ≤ t by omega,
      show 1 ≤ u by omega, show 1 ≤ p+q by omega] at h
    rw [hX, hE2, hE1]; linear_combination h
  have hsZ : (1+(r:ℤ)+r^2)*(X + E2 + E1 + 1) = q + 2*p + 1 + p*(p+q-1) + r^2*X := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hs0
    push_cast [show 1 ≤ p+q by omega] at h
    rw [hX, hE2, hE1]; linear_combination h
  obtain ⟨η, hη, hmZ⟩ : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ (r:ℤ)^2*X = p^2*q + 12*η := by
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
  have hM : (r:ℤ)*(r-p)*X = p*r*(r-1)*(E2-E1+1) - p^2*(p-1) + 12*η := by
    linear_combination (-(p:ℤ)) * hcZ + hmZ
  have hE : (r:ℤ)*(r*(r-p-1)-2*p)*E2 =
      r^2*(2*p*r+r+p-1)*E1 - (r-p)*(r^2+p^2-r-p) - 12*η := by
    linear_combination (-(r:ℤ)*p) * hsZ + ((r:ℤ)*p + r + p) * hcZ - hmZ
  -- facts on s, t, u
  have hs3Z : (3:ℤ) ≤ s := by exact_mod_cast hs3
  have ht3Z : (3:ℤ) ≤ t := by exact_mod_cast ht3
  have hu3Z : (3:ℤ) ≤ u := by exact_mod_cast hu3
  have hE1v : 9 ≤ E1 := by rw [hE1]; linarith
  have hE2v : 3*E1 ≤ E2 := by rw [hE1, hE2]; exact three_sum_le _ _ _ hs3Z ht3Z hu3Z
  have hXv : 1 ≤ X := by
    have : 0 < s*t*u := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    rw [hX]; exact_mod_cast this
  have hNw : 3*E1*X ≤ E2^2 := by rw [hE1, hE2, hX]; exact newton_three _ _ _
  obtain ⟨m1, m2⟩ := odd_triple_mod_four (s := s) (t := t) (u := u) (by omega) (by omega)
    (by omega)
  have hm2 : E2 % 4 = 3 := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) m1
    push_cast at h
    rw [hE2]; exact h
  have hm1 : (E1 + X) % 4 = 0 := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) m2
    push_cast at h
    rw [hE1, hX]; exact h
  -- r divides p^2*(p-1) - 12*η
  have hdvd : (r:ℤ) ∣ (p:ℤ)^2*(p-1) - 12*η :=
    ⟨p*(r-1)*(E2-E1+1) - (r-p)*X, by linear_combination hM⟩
  have hp3Z : (3:ℤ) ≤ p := by exact_mod_cast hp3
  have hr3Z : (3:ℤ) ≤ r := by exact_mod_cast hr3
  have hprZ : (p:ℤ) ≠ r := by exact_mod_cast hpr
  rcases (show (r:ℤ) - p ≤ 2 ∨ (r:ℤ) - p = 4 ∨ (r:ℤ) - p = 6 ∨ (r:ℤ) - p = 8 ∨
      10 ≤ (r:ℤ) - p by omega) with hd | hd | hd | hd | hd
  · exact core_small p r E1 E2 η hp3Z hr3Z hE1v hE2v hη hd hE
  · -- r = p + 4
    have hrp : r = p + 4 := by omega
    have hdiv : (r:ℤ) ∣ 80 + 12*η := by
      have e : (80:ℤ) + 12*η = (r:ℤ)*((r:ℤ)^2 - 13*r + 56) - ((p:ℤ)^2*(p-1) - 12*η) := by
        have hp' : (p:ℤ) = r - 4 := by omega
        rw [hp']; ring
      rw [e]; exact dvd_sub (dvd_mul_right _ _) hdvd
    rcases hη with h | h <;> subst h
    · have h92 : r ∣ 92 := by exact_mod_cast (show (r:ℤ) ∣ 92 by simpa using hdiv)
      have h23 : r ∣ 23 := prime_dvd_right hr (a := 4) (by norm_num) (by omega)
        (show r ∣ 4 * 23 by norm_num; exact h92)
      have hr23 : r = 23 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h23
      exact core_mod p r E1 E2 X 1 hm2 hm1
        (Or.inl ⟨by exact_mod_cast (show p = 19 by omega), by exact_mod_cast hr23, rfl⟩) hM hE
    · have h68 : r ∣ 68 := by exact_mod_cast (show (r:ℤ) ∣ 68 by simpa using hdiv)
      have h17 : r ∣ 17 := prime_dvd_right hr (a := 4) (by norm_num) (by omega)
        (show r ∣ 4 * 17 by norm_num; exact h68)
      have hr17 : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h17
      exact core_mod p r E1 E2 X (-1) hm2 hm1
        (Or.inr (Or.inl ⟨by exact_mod_cast (show p = 13 by omega), by exact_mod_cast hr17,
          rfl⟩)) hM hE
  · -- r = p + 6
    have hrp : r = p + 6 := by omega
    have hdiv : (r:ℤ) ∣ 252 + 12*η := by
      have e : (252:ℤ) + 12*η = (r:ℤ)*((r:ℤ)^2 - 19*r + 120) - ((p:ℤ)^2*(p-1) - 12*η) := by
        have hp' : (p:ℤ) = r - 6 := by omega
        rw [hp']; ring
      rw [e]; exact dvd_sub (dvd_mul_right _ _) hdvd
    rcases hη with h | h <;> subst h
    · have h264 : r ∣ 264 := by exact_mod_cast (show (r:ℤ) ∣ 264 by simpa using hdiv)
      have h66 : r ∣ 66 := prime_dvd_right hr (a := 4) (by norm_num) (by omega)
        (show r ∣ 4 * 66 by norm_num; exact h264)
      have h11 : r ∣ 11 := prime_dvd_right hr (a := 6) (by norm_num) (by omega)
        (show r ∣ 6 * 11 by norm_num; exact h66)
      have hr11 : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h11
      exact core_mod p r E1 E2 X 1 hm2 hm1
        (Or.inr (Or.inr ⟨by exact_mod_cast (show p = 5 by omega), by exact_mod_cast hr11,
          rfl⟩)) hM hE
    · have h240 : r ∣ 240 := by exact_mod_cast (show (r:ℤ) ∣ 240 by simpa using hdiv)
      have h60 : r ∣ 60 := prime_dvd_right hr (a := 4) (by norm_num) (by omega)
        (show r ∣ 4 * 60 by norm_num; exact h240)
      have h15 : r ∣ 15 := prime_dvd_right hr (a := 4) (by norm_num) (by omega)
        (show r ∣ 4 * 15 by norm_num; exact h60)
      have h5 : r ∣ 5 := prime_dvd_right hr (a := 3) (by norm_num) (by omega)
        (show r ∣ 3 * 5 by norm_num; exact h15)
      have := Nat.le_of_dvd (by norm_num) h5
      omega
  · -- r = p + 8
    have hrp : r = p + 8 := by omega
    have hdiv : (r:ℤ) ∣ 576 + 12*η := by
      have e : (576:ℤ) + 12*η = (r:ℤ)*((r:ℤ)^2 - 25*r + 208) - ((p:ℤ)^2*(p-1) - 12*η) := by
        have hp' : (p:ℤ) = r - 8 := by omega
        rw [hp']; ring
      rw [e]; exact dvd_sub (dvd_mul_right _ _) hdvd
    rcases hη with h | h <;> subst h
    · have h588 : r ∣ 588 := by exact_mod_cast (show (r:ℤ) ∣ 588 by simpa using hdiv)
      have h147 : r ∣ 147 := prime_dvd_right hr (a := 4) (by norm_num) (by omega)
        (show r ∣ 4 * 147 by norm_num; exact h588)
      have h49 : r ∣ 49 := prime_dvd_right hr (a := 3) (by norm_num) (by omega)
        (show r ∣ 3 * 49 by norm_num; exact h147)
      have h7 : r ∣ 7 := prime_dvd_right hr (a := 7) (by norm_num) (by omega)
        (show r ∣ 7 * 7 by norm_num; exact h49)
      have := Nat.le_of_dvd (by norm_num) h7
      omega
    · have h564 : r ∣ 564 := by exact_mod_cast (show (r:ℤ) ∣ 564 by simpa using hdiv)
      have h141 : r ∣ 141 := prime_dvd_right hr (a := 4) (by norm_num) (by omega)
        (show r ∣ 4 * 141 by norm_num; exact h564)
      have h47 : r ∣ 47 := prime_dvd_right hr (a := 3) (by norm_num) (by omega)
        (show r ∣ 3 * 47 by norm_num; exact h141)
      have hr47 : r = 47 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h47
      have hp39 : p = 39 := by omega
      rw [hp39] at hp
      exact absurd hp (by norm_num)
  · -- r >= p + 10
    rcases (show p = 3 ∨ p = 5 ∨ 7 ≤ p by omega) with hp' | hp' | hp'
    · subst hp'
      rcases hη with h | h <;> subst h
      · have h6 : (r:ℤ) ∣ 6 := by simpa using hdvd
        have h6' : r ∣ 6 := by exact_mod_cast h6
        have := Nat.le_of_dvd (by norm_num) h6'
        omega
      · have h30 : (r:ℤ) ∣ 30 := by simpa using hdvd
        have h30' : r ∣ 30 := by exact_mod_cast h30
        have h15 : r ∣ 15 := prime_dvd_right hr (a := 2) (by norm_num) (by omega)
          (show r ∣ 2 * 15 by norm_num; exact h30')
        have h5 : r ∣ 5 := prime_dvd_right hr (a := 3) (by norm_num) (by omega)
          (show r ∣ 3 * 5 by norm_num; exact h15)
        have := Nat.le_of_dvd (by norm_num) h5
        omega
    · subst hp'
      rcases hη with h | h <;> subst h
      · have h88 : (r:ℤ) ∣ 88 := by simpa using hdvd
        have h88' : r ∣ 88 := by exact_mod_cast h88
        have h11 : r ∣ 11 := prime_dvd_right hr (a := 8) (by norm_num) (by omega)
          (show r ∣ 8 * 11 by norm_num; exact h88')
        have := Nat.le_of_dvd (by norm_num) h11
        omega
      · have h112 : (r:ℤ) ∣ 112 := by simpa using hdvd
        have h112' : r ∣ 112 := by exact_mod_cast h112
        have h28 : r ∣ 28 := prime_dvd_right hr (a := 4) (by norm_num) (by omega)
          (show r ∣ 4 * 28 by norm_num; exact h112')
        have h7 : r ∣ 7 := prime_dvd_right hr (a := 4) (by norm_num) (by omega)
          (show r ∣ 4 * 7 by norm_num; exact h28)
        have := Nat.le_of_dvd (by norm_num) h7
        omega
    · exact core_newton p r E1 E2 X η (by exact_mod_cast hp') hd hE1v hE2v hXv hη hNw hM hE

end A056777SquareFourPrimes

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1.H3 := by
  intro p q m hp hq hpo hqo hpq hm hmo hms hg hφ hσ hcop hnot hdiv hshape
  obtain ⟨r, s, t, u, hr, hs, ht, hu, hrs, hrt, hru, hst, hsu, htu, rfl⟩ := hshape
  obtain ⟨h1, huo⟩ := Nat.odd_mul.mp hmo
  obtain ⟨h2, hto⟩ := Nat.odd_mul.mp h1
  obtain ⟨h3, hso⟩ := Nat.odd_mul.mp h2
  have hro : Odd r := (Nat.odd_pow_iff (by norm_num)).mp h3
  exact A056777SquareFourPrimes.no_square_four_primes hp hq hr hs ht hu hpo hro hso hto huo hpq
    hrs hrt hru hst hsu htu hcop hg hφ hσ
