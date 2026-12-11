import OMAReductions.R_mo_278747_R1
import Mathlib

/-!
# mo-278747.R1.H1: no odd number is represented

Bremner–MacLeod, "An unusual cubic representation problem", Ann. Math. Inform. 43 (2014) 29–41,
Theorem 4.1 + Theorem 5.1. Write `N = 2M - 3`.

* A positive solution `(a, b, c)` gives integers `P = -8M(a + b + 2c) < 0`,
  `Q = (2M - 1)(a + b) - c > 0` and `R = 8M(a - b)(4M - 1)` with
  `P (P² + A P Q + B Q²) = R² Q`, where `A = 16M² - 24M - 3` and `B = 64M`. This is the point
  `x = P/Q < 0` on `y² = x(x² + Ax + B)`; the identity is `-64(2M)²(4M - 1)²` times the cubic.
* `descent`: `x = -u r²/s²` with `u` squarefree, `u ∣ B`, `r, s` coprime, and
  `-u r⁴ + A r² s² + e s⁴ = w²` with `-u e = B`.
* If `u` is odd, or `u = 2u'` with `M` even, then quadratic reciprocity gives `J(-u | 4M - 1) = -1`.
  At a prime `ℓ ∣ 4M - 1` with `-u` a non-residue, `A ≡ -8`, `A² - 4(-u)e ≡ 0` and
  `(2(-u)r² - 8s²)² ≡ 4(-u)w²` force `ℓ ∣ r` and `ℓ ∣ s` (`mod_prime`).
* If `u = 2u'` with `M` odd, then `e = 32m` with `m` odd and the quartic has no 2-adic solution
  (`two_adic`, congruences mod 4, 32 and 64).
-/

open NumberTheorySymbols

namespace MO278747H1

/-- Clearing the three positive denominators. -/
theorem cubic_of_rep {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (a : ℚ) / ((b : ℚ) + c) + (b : ℚ) / ((a : ℚ) + c) + (c : ℚ) / ((a : ℚ) + b) = (n : ℚ)) :
    (a : ℤ) * ((a + b) * (a + c)) + b * ((a + b) * (b + c)) + c * ((a + c) * (b + c)) =
      n * ((b + c) * ((a + c) * (a + b))) := by
  have hbc : (b : ℚ) + c ≠ 0 := by positivity
  have hac : (a : ℚ) + c ≠ 0 := by positivity
  have hab : (a : ℚ) + b ≠ 0 := by positivity
  rw [div_add_div _ _ hbc hac, div_add_div _ _ (mul_ne_zero hbc hac) hab,
    div_eq_iff (mul_ne_zero (mul_ne_zero hbc hac) hab)] at h
  have : (((a : ℤ) * ((a + b) * (a + c)) + b * ((a + b) * (b + c)) + c * ((a + c) * (b + c)) : ℤ) : ℚ) =
      (((n : ℤ) * ((b + c) * ((a + c) * (a + b))) : ℤ) : ℚ) := by
    push_cast; linear_combination h
  exact_mod_cast this

/-- A solution of a homogeneous quartic gives one with coprime `r, s`. -/
theorem quartic_coprime {d A e r s w : ℤ} (hs : s ≠ 0)
    (h : d * r ^ 4 + A * r ^ 2 * s ^ 2 + e * s ^ 4 = w ^ 2) :
    ∃ r' s' w' : ℤ, IsCoprime r' s' ∧ d * r' ^ 4 + A * r' ^ 2 * s' ^ 2 + e * s' ^ 4 = w' ^ 2 := by
  have hcop := isCoprime_div_gcd_div_gcd (p := r) hs
  have hg0 : GCDMonoid.gcd r s ≠ 0 := gcd_ne_zero_of_right hs
  have hr := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left r s)
  have hs' := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right r s)
  generalize GCDMonoid.gcd r s = g at hcop hg0 hr hs'
  generalize r / g = r' at hcop hr
  generalize s / g = s' at hcop hs'
  subst hr hs'
  have key : (g ^ 2) ^ 2 * (d * r' ^ 4 + A * r' ^ 2 * s' ^ 2 + e * s' ^ 4) = w ^ 2 := by
    rw [← h]; ring
  obtain ⟨w', hw⟩ : g ^ 2 ∣ w := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨_, key.symm⟩
  refine ⟨r', s', w', hcop, mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hg0)) ?_⟩
  rw [key, hw]; ring

/-- 2-isogeny descent: a point with `x = P/Q < 0` on `y² = x(x² + Ax + B)` gives a solution of
`-u r⁴ + A r² s² + e s⁴ = w²` with `u` squarefree, `-u * e = B` and `r, s` coprime. -/
theorem descent {A B P Q R : ℤ} (hPQ : P * Q < 0)
    (h : P * (P ^ 2 + A * P * Q + B * Q ^ 2) = R ^ 2 * Q) :
    ∃ u : ℕ, Squarefree u ∧ ∃ e r s w : ℤ, -(u : ℤ) * e = B ∧ IsCoprime r s ∧
      -(u : ℤ) * r ^ 4 + A * r ^ 2 * s ^ 2 + e * s ^ 4 = w ^ 2 := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hPQ
  have hcop := isCoprime_div_gcd_div_gcd (p := P) hQ
  have hg0 : GCDMonoid.gcd P Q ≠ 0 := gcd_ne_zero_of_right hQ
  have hPp := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left P Q)
  have hQq := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right P Q)
  generalize GCDMonoid.gcd P Q = g at hcop hg0 hPp hQq
  generalize P / g = p at hcop hPp
  generalize Q / g = q at hcop hQq
  subst hPp hQq
  have hpq : p * q < 0 := by
    have hg2 : 0 < g ^ 2 := by positivity
    have : g ^ 2 * (p * q) < 0 := by linarith [show g ^ 2 * (p * q) = g * p * (g * q) by ring]
    exact neg_of_mul_neg_right this hg2.le
  have hq0 : q ≠ 0 := by rintro rfl; simp at hpq
  have h2 : g ^ 2 * (p * (p ^ 2 + A * p * q + B * q ^ 2)) = R ^ 2 * q := by
    have h' : g * (g ^ 2 * (p * (p ^ 2 + A * p * q + B * q ^ 2)) - R ^ 2 * q) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd h0 hg0
    · linarith
  obtain ⟨c, hc⟩ : ∃ c, p * q * (p ^ 2 + A * p * q + B * q ^ 2) = c ^ 2 := by
    have h3 : g ^ 2 * (p * q * (p ^ 2 + A * p * q + B * q ^ 2)) = (R * q) ^ 2 := by
      linear_combination q * h2
    obtain ⟨c, hc⟩ : g ∣ R * q := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨_, h3.symm⟩
    refine ⟨c, mul_left_cancel₀ (pow_ne_zero 2 hg0) ?_⟩
    rw [h3, hc]; ring
  obtain ⟨u, m, hum, hu⟩ := Nat.sq_mul_squarefree (p * q).natAbs
  have hpq_eq : p * q = -(u : ℤ) * (m : ℤ) ^ 2 := by
    have h1 : ((p * q).natAbs : ℤ) = -(p * q) := by
      rw [Int.natCast_natAbs, abs_of_neg hpq]
    have h4 : ((m ^ 2 * u : ℕ) : ℤ) = -(p * q) := by rw [hum, h1]
    push_cast at h4
    linear_combination h4
  have hm0 : (m : ℤ) ≠ 0 := by
    intro h0
    have : p * q = 0 := by rw [hpq_eq, h0]; ring
    rw [this] at hpq; exact lt_irrefl 0 hpq
  have hu0 : (u : ℤ) ≠ 0 := by
    intro h0
    have : p * q = 0 := by rw [hpq_eq, h0]; ring
    rw [this] at hpq; exact lt_irrefl 0 hpq
  have husq : Squarefree (u : ℤ) := Int.squarefree_natCast.2 hu
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, -(u : ℤ) * (p ^ 2 + A * p * q + B * q ^ 2) = w₀ ^ 2 := by
    have h5 : (m : ℤ) ^ 2 * (-(u : ℤ) * (p ^ 2 + A * p * q + B * q ^ 2)) = c ^ 2 := by
      rw [← hc, hpq_eq]; ring
    obtain ⟨w₀, hw⟩ : (m : ℤ) ∣ c := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨_, h5.symm⟩
    refine ⟨w₀, mul_left_cancel₀ (pow_ne_zero 2 hm0) ?_⟩
    rw [h5, hw]; ring
  obtain ⟨w₁, hw₁⟩ : (u : ℤ) ∣ w₀ := by
    rw [← husq.dvd_pow_iff_dvd two_ne_zero]
    exact ⟨-(p ^ 2 + A * p * q + B * q ^ 2), by rw [← hw₀]; ring⟩
  have hH : p ^ 2 + A * p * q + B * q ^ 2 = -(u : ℤ) * w₁ ^ 2 := by
    apply mul_left_cancel₀ hu0
    have h6 : -(u : ℤ) * (p ^ 2 + A * p * q + B * q ^ 2) = ((u : ℤ) * w₁) ^ 2 := by
      rw [hw₀, hw₁]
    linear_combination -h6
  have hHq : IsCoprime (p ^ 2 + A * p * q + B * q ^ 2) q := by
    have e : p ^ 2 + A * p * q + B * q ^ 2 = p ^ 2 + (A * p + B * q) * q := by ring
    rw [e]; exact hcop.pow_left.add_mul_right_left _
  have huq : IsCoprime (u : ℤ) q :=
    hHq.of_isCoprime_of_dvd_left ⟨-w₁ ^ 2, by rw [hH]; ring⟩
  have hup : (u : ℤ) ∣ p := huq.dvd_of_dvd_mul_right ⟨-(m : ℤ) ^ 2, by rw [hpq_eq]; ring⟩
  obtain ⟨e', he'⟩ : (u : ℤ) ∣ B := by
    have h7 : (u : ℤ) ∣ B * q ^ 2 := by
      have e : B * q ^ 2 = (p ^ 2 + A * p * q + B * q ^ 2) - p * (p + A * q) := by ring
      rw [e]; exact dvd_sub ⟨-w₁ ^ 2, by rw [hH]; ring⟩ (dvd_mul_of_dvd_left hup _)
    exact huq.pow_right.dvd_of_dvd_mul_right h7
  have hquart : -(u : ℤ) * (m : ℤ) ^ 4 + A * (m : ℤ) ^ 2 * q ^ 2 + (-e') * q ^ 4 = (q * w₁) ^ 2 := by
    apply mul_left_cancel₀ hu0
    linear_combination (p * q - u * m ^ 2 + A * q ^ 2) * hpq_eq + q ^ 4 * he' - q ^ 2 * hH
  obtain ⟨r, s, w, hrs, hq4⟩ := quartic_coprime hq0 hquart
  exact ⟨u, hu, -e', r, s, w, by rw [he']; ring, hrs, hq4⟩


/-- `J(u | 4M - 1) = 1` for odd `u ∣ M` (quadratic reciprocity, `4M - 1 ≡ -1 mod u`). -/
theorem jac_odd {M u : ℕ} (hM : 1 ≤ M) (hu : u % 2 = 1) (huM : u ∣ M) :
    J((u : ℤ) | 4 * M - 1) = 1 := by
  have hb : (4 * M - 1) % 4 = 3 := by omega
  have hbodd : Odd (4 * M - 1) := Nat.odd_iff.2 (by omega)
  have hmod : ((4 * M - 1 : ℕ) : ℤ) % (u : ℤ) = (-1) % (u : ℤ) := by
    obtain ⟨k, hk⟩ := huM
    have e : ((4 * M - 1 : ℕ) : ℤ) = -1 + u * (4 * k) := by
      rw [Nat.cast_sub (by omega), hk]; push_cast; ring
    rw [e, Int.add_mul_emod_self_left]
  have hJ1 : J(((4 * M - 1 : ℕ) : ℤ) | u) = J(-1 | u) := jacobiSym.mod_left' hmod
  have hJ2 : J(-1 | u) = ZMod.χ₄ u := jacobiSym.at_neg_one (Nat.odd_iff.2 hu)
  rcases (by omega : u % 4 = 1 ∨ u % 4 = 3) with h1 | h3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hbodd, hJ1, hJ2,
      ZMod.χ₄_nat_one_mod_four h1]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hb, hJ1, hJ2,
      ZMod.χ₄_nat_three_mod_four h3]
    norm_num

/-- A Jacobi symbol `-1` gives a prime divisor where the numerator is not a square. -/
theorem exists_prime {n : ℕ} {a : ℤ} (h : J(a | n) = -1) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ n ∧ ¬ IsSquare (a : ZMod ℓ) := by
  obtain ⟨ℓ, hℓ, hdvd, hJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one h
  have := Fact.mk hℓ
  refine ⟨ℓ, hℓ, hdvd, ?_⟩
  rw [← legendreSym.eq_neg_one_iff, jacobiSym.legendreSym.to_jacobiSym]
  exact hJ

/-- The quartic has no solution modulo a prime `ℓ ∣ 4M - 1` at which `d` is not a square. -/
theorem mod_prime {M ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hdvd : ℓ ∣ 4 * M - 1) (hM : 1 ≤ M)
    {d e r s w : ℤ} (hns : ¬ IsSquare (d : ZMod ℓ)) (hde : d * e = 64 * M) (hrs : IsCoprime r s)
    (h : d * r ^ 4 + (16 * (M : ℤ) ^ 2 - 24 * M - 3) * r ^ 2 * s ^ 2 + e * s ^ 4 = w ^ 2) :
    False := by
  have h4M : 4 * (M : ZMod ℓ) = 1 := by
    have h0 : ((4 * M - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [Nat.cast_sub (by omega)] at h0
    push_cast at h0
    linear_combination h0
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have h2' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h2'
    have := (Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).1 h2'
    subst this
    omega
  have hc := congrArg (Int.cast : ℤ → ZMod ℓ) h
  have hdc := congrArg (Int.cast : ℤ → ZMod ℓ) hde
  push_cast at hc hdc
  have key : (2 * (d : ZMod ℓ) * (r : ZMod ℓ) ^ 2 - 8 * (s : ZMod ℓ) ^ 2) ^ 2 =
      4 * (d : ZMod ℓ) * (w : ZMod ℓ) ^ 2 := by
    linear_combination (4 * (d : ZMod ℓ)) * hc - 4 * (s : ZMod ℓ) ^ 4 * hdc +
      (-4 * (d : ZMod ℓ) * (r : ZMod ℓ) ^ 2 * (s : ZMod ℓ) ^ 2 * (4 * (M : ZMod ℓ) - 5) -
        64 * (s : ZMod ℓ) ^ 4) * h4M
  have hw : (w : ZMod ℓ) = 0 := by
    by_contra hw
    apply hns
    refine ⟨(2 * (d : ZMod ℓ) * (r : ZMod ℓ) ^ 2 - 8 * (s : ZMod ℓ) ^ 2) / (2 * (w : ZMod ℓ)), ?_⟩
    field_simp
    linear_combination -key
  rw [hw] at key
  have h3 : (d : ZMod ℓ) * (r : ZMod ℓ) ^ 2 = 4 * (s : ZMod ℓ) ^ 2 := by
    have h5 : 2 * (d : ZMod ℓ) * (r : ZMod ℓ) ^ 2 - 8 * (s : ZMod ℓ) ^ 2 = 0 := by
      simpa using key
    have h6 : (2 : ZMod ℓ) * ((d : ZMod ℓ) * (r : ZMod ℓ) ^ 2 - 4 * (s : ZMod ℓ) ^ 2) = 0 := by
      linear_combination h5
    linear_combination (mul_eq_zero.1 h6).resolve_left h2
  have hr : (r : ZMod ℓ) = 0 := by
    by_contra hr
    apply hns
    refine ⟨2 * (s : ZMod ℓ) / (r : ZMod ℓ), ?_⟩
    field_simp
    linear_combination h3
  rw [hr] at h3
  have hs : (s : ZMod ℓ) = 0 := by
    have h7 : (2 : ZMod ℓ) * 2 * (s : ZMod ℓ) ^ 2 = 0 := by linear_combination -h3
    simpa [h2] using h7
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hr hs
  have := hrs.isUnit_of_dvd' hr hs
  rw [Int.isUnit_iff] at this
  have h1 := hℓ.out.one_lt
  omega

theorem zmod_of_emod {n : ℕ} {a c : ℤ} (h : a % (n : ℤ) = c) : (a : ZMod n) = (c : ZMod n) := by
  rw [← ZMod.intCast_mod a n, h]

theorem sq_mod_four_ne_two (w : ℤ) (h : w ^ 2 % 4 = 2) : False := by
  have := zmod_of_emod (n := 4) (a := w ^ 2) (c := 2) (by exact_mod_cast h)
  push_cast at this
  revert this
  generalize (w : ZMod 4) = x
  revert x
  decide

theorem sq_mod_four_ne_three (w : ℤ) (h : w ^ 2 % 4 = 3) : False := by
  have := zmod_of_emod (n := 4) (a := w ^ 2) (c := 3) (by exact_mod_cast h)
  push_cast at this
  revert this
  generalize (w : ZMod 4) = x
  revert x
  decide

theorem sq_mod_32 (w : ℤ) (h : w ^ 2 % 32 = 20) : False := by
  have := zmod_of_emod (n := 32) (a := w ^ 2) (c := 20) (by exact_mod_cast h)
  push_cast at this
  revert this
  generalize (w : ZMod 32) = x
  revert x
  decide

theorem sq_mod_64 (w y : ℤ) (h : (w ^ 2 - 16 * y ^ 2) % 64 = 32) : False := by
  have := zmod_of_emod (n := 64) (a := w ^ 2 - 16 * y ^ 2) (c := 32) (by exact_mod_cast h)
  push_cast at this
  revert this
  generalize (w : ZMod 64) = x
  generalize (y : ZMod 64) = z
  revert x z
  decide +kernel

/-- 2-adic case: `d = -2u'` with `u'` odd and `M` odd. -/
theorem two_adic {M u' : ℕ} (hMo : M % 2 = 1) (hu' : u' % 2 = 1) {e r s w : ℤ}
    (hue : -(2 * (u' : ℤ)) * e = 64 * M) (hrs : IsCoprime r s)
    (h : -(2 * (u' : ℤ)) * r ^ 4 + (16 * (M : ℤ) ^ 2 - 24 * M - 3) * r ^ 2 * s ^ 2 + e * s ^ 4 =
      w ^ 2) : False := by
  have h32 : (32 : ℤ) ∣ e := by
    have hc : IsCoprime (32 : ℤ) (u' : ℤ) := by
      have h2 : IsCoprime (2 : ℤ) (u' : ℤ) := (Int.prime_two.coprime_iff_not_dvd).2 (by omega)
      simpa using h2.pow_left (m := 5)
    refine hc.dvd_of_dvd_mul_left ⟨-M, ?_⟩
    have h2 : (2 : ℤ) * ((u' : ℤ) * e) = 2 * (32 * -(M : ℤ)) := by linear_combination -hue
    exact mul_left_cancel₀ two_ne_zero h2
  obtain ⟨m, rfl⟩ := h32
  have hm : m % 2 = 1 := by
    have h1 : 64 * ((u' : ℤ) * m + M) = 0 := by linear_combination -hue
    have h3 : (u' : ℤ) * m = -M := by omega
    have h4 : Odd ((u' : ℤ) * m) := by rw [h3]; exact (Int.odd_iff.2 (by omega)).neg
    exact Int.odd_iff.1 (Int.odd_mul.1 h4).2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (u' : ℤ) = 2 * k + 1 := ⟨u' / 2, by omega⟩
  rw [hk] at h
  have hnot2 : ¬ ((2 : ℤ) ∣ r ∧ (2 : ℤ) ∣ s) := by
    rintro ⟨h1, h2⟩
    have := hrs.isUnit_of_dvd' h1 h2
    rw [Int.isUnit_iff] at this
    omega
  have hs : s % 2 = 1 := by
    by_contra hs0
    have hr1 : r % 2 = 1 := by
      by_contra hr0
      exact hnot2 ⟨by omega, by omega⟩
    obtain ⟨s₀, rfl⟩ : ∃ s₀, s = 2 * s₀ := ⟨s / 2, by omega⟩
    obtain ⟨r₀, rfl⟩ : ∃ r₀, r = 2 * r₀ + 1 := ⟨r / 2, by omega⟩
    apply sq_mod_four_ne_two w
    ring_nf at h
    omega
  have hr : r % 2 = 0 := by
    by_contra hr1
    obtain ⟨s₀, rfl⟩ : ∃ s₀, s = 2 * s₀ + 1 := ⟨s / 2, by omega⟩
    obtain ⟨r₀, rfl⟩ : ∃ r₀, r = 2 * r₀ + 1 := ⟨r / 2, by omega⟩
    apply sq_mod_four_ne_three w
    ring_nf at h
    omega
  obtain ⟨s₀, rfl⟩ : ∃ s₀, s = 2 * s₀ + 1 := ⟨s / 2, by omega⟩
  obtain ⟨r₁, rfl⟩ : ∃ r₁, r = 2 * r₁ := ⟨r / 2, by omega⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t₂, s₀ * (s₀ + 1) = 2 * t₂ := by
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self s₀
    exact ⟨t, by rw [ht]; ring⟩
  have e2 : (2 * s₀ + 1) ^ 2 = 8 * t₂ + 1 := by linear_combination 4 * ht₂
  have hr1 : r₁ % 2 = 0 := by
    by_contra h1
    obtain ⟨a₁, rfl⟩ : ∃ a₁, r₁ = 2 * a₁ + 1 := ⟨r₁ / 2, by omega⟩
    obtain ⟨t₁, ht₁⟩ : ∃ t₁, a₁ * (a₁ + 1) = 2 * t₁ := by
      obtain ⟨t, ht⟩ := Int.even_mul_succ_self a₁
      exact ⟨t, by rw [ht]; ring⟩
    have e1 : (2 * a₁ + 1) ^ 2 = 8 * t₁ + 1 := by linear_combination 4 * ht₁
    have h' : -(2 * (2 * k + 1)) * (16 * ((2 * a₁ + 1) ^ 2) ^ 2) +
        (16 * (M : ℤ) ^ 2 - 24 * M - 3) * (4 * (2 * a₁ + 1) ^ 2) * (2 * s₀ + 1) ^ 2 +
        32 * m * ((2 * s₀ + 1) ^ 2) ^ 2 = w ^ 2 := by
      rw [← h]; ring
    rw [e1, e2] at h'
    apply sq_mod_32 w
    ring_nf at h'
    omega
  obtain ⟨r₂, rfl⟩ : ∃ r₂, r₁ = 2 * r₂ := ⟨r₁ / 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
  have h' : -(2 * (2 * k + 1)) * (256 * r₂ ^ 4) +
      (16 * (M : ℤ) ^ 2 - 24 * M - 3) * (16 * r₂ ^ 2) * (2 * s₀ + 1) ^ 2 +
      32 * (2 * j + 1) * ((2 * s₀ + 1) ^ 2) ^ 2 = w ^ 2 := by
    rw [← h]; ring
  rw [e2] at h'
  apply sq_mod_64 w r₂
  ring_nf at h'
  omega


/-- For odd `N = 2M - 3` the quartic of the descent has no solution with `d < 0`. -/
theorem no_quartic {M u : ℕ} (hM : 2 ≤ M) (hu : Squarefree u) {e r s w : ℤ}
    (hue : -(u : ℤ) * e = 64 * M) (hrs : IsCoprime r s)
    (h : -(u : ℤ) * r ^ 4 + (16 * (M : ℤ) ^ 2 - 24 * M - 3) * r ^ 2 * s ^ 2 + e * s ^ 4 = w ^ 2) :
    False := by
  have hb : (4 * M - 1) % 4 = 3 := by omega
  have hbodd : Odd (4 * M - 1) := Nat.odd_iff.2 (by omega)
  have hu64 : u ∣ 64 * M := by
    have : (u : ℤ) ∣ ((64 * M : ℕ) : ℤ) := ⟨-e, by push_cast; linear_combination -hue⟩
    exact_mod_cast this
  rcases Nat.even_or_odd u with ⟨u', hu'⟩ | hodd
  · have hu2 : u = 2 * u' := by omega
    have hu'odd : u' % 2 = 1 := by
      by_contra h2
      have h4 : 2 * 2 ∣ u := ⟨u' / 2, by omega⟩
      have := hu 2 h4
      simp at this
    have hu'M : u' ∣ M := by
      have h1 : u' ∣ 32 * M := by
        have : 2 * u' ∣ 2 * (32 * M) := by rw [← hu2]; convert hu64 using 1; ring
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
      have hc : Nat.Coprime u' 32 := by
        have : Nat.Coprime u' 2 :=
          Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
        simpa using this.pow_right 5
      exact hc.dvd_of_dvd_mul_left h1
    subst hu2
    push_cast at hue h
    rcases Nat.even_or_odd M with hMe | hMo
    · have hJ : J(-(2 * (u' : ℤ)) | 4 * M - 1) = -1 := by
        rw [jacobiSym.neg _ hbodd, jacobiSym.mul_left, jacobiSym.at_two hbodd,
          jac_odd (by omega) hu'odd hu'M, ZMod.χ₄_nat_three_mod_four hb,
          ZMod.χ₈_nat_eq_if_mod_eight]
        have h8 : (4 * M - 1) % 8 = 7 := by obtain ⟨k, hk⟩ := hMe; omega
        simp [h8, show (4 * M - 1) % 2 = 1 by omega]
      obtain ⟨ℓ, hℓ, hdvd, hns⟩ := exists_prime hJ
      have := Fact.mk hℓ
      exact mod_prime hdvd (by omega) hns hue hrs h
    · exact two_adic (Nat.odd_iff.1 hMo) hu'odd hue hrs h
  · have huM : u ∣ M := by
      have hc : Nat.Coprime u 64 := by
        have : Nat.Coprime u 2 :=
          Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
            (by rcases hodd with ⟨k, hk⟩; omega))
        simpa using this.pow_right 6
      exact hc.dvd_of_dvd_mul_left hu64
    have hJ : J(-(u : ℤ) | 4 * M - 1) = -1 := by
      rw [jacobiSym.neg _ hbodd, jac_odd (by omega) (Nat.odd_iff.1 hodd) huM,
        ZMod.χ₄_nat_three_mod_four hb]
      norm_num
    obtain ⟨ℓ, hℓ, hdvd, hns⟩ := exists_prime hJ
    have := Fact.mk hℓ
    exact mod_prime hdvd (by omega) hns hue hrs h

/-- Bremner–MacLeod: no odd number is represented. -/
theorem H1 : ∀ n : ℕ, n % 2 = 1 → ¬ OMA.S_mo_278747.HasRepresentation n := by
  rintro n hn ⟨-, a, b, c, ha, hb, hc, h⟩
  have hcub := cubic_of_rep ha hb hc h
  obtain ⟨M, hM⟩ : ∃ M : ℕ, n + 3 = 2 * M := ⟨(n + 3) / 2, by omega⟩
  have hM2 : 2 ≤ M := by omega
  have hN : (n : ℤ) = 2 * M - 3 := by omega
  rw [hN] at hcub
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have hM' : (2 : ℤ) ≤ M := by exact_mod_cast hM2
  have hlt : (c : ℤ) < (2 * M - 3) * (a + b) := by
    have h1 : (0 : ℤ) < a * ((a + b) * (a + c)) := by positivity
    have h2 : (0 : ℤ) < b * ((a + b) * (b + c)) := by positivity
    have h3 : (0 : ℤ) < (a + c) * (b + c) := by positivity
    have e : (2 * (M : ℤ) - 3) * (a + b) * ((a + c) * (b + c)) =
        a * ((a + b) * (a + c)) + b * ((a + b) * (b + c)) + c * ((a + c) * (b + c)) := by
      linear_combination -hcub
    have : (c : ℤ) * ((a + c) * (b + c)) < (2 * M - 3) * (a + b) * ((a + c) * (b + c)) := by
      rw [e]; linarith
    exact lt_of_mul_lt_mul_right this h3.le
  have hPQ : (-(8 * (M : ℤ)) * (a + b + 2 * c)) * ((2 * M - 1) * (a + b) - c) < 0 := by
    have hQ : (0 : ℤ) < (2 * M - 1) * (a + b) - c := by
      have e : (2 * (M : ℤ) - 1) * (a + b) - c = ((2 * M - 3) * (a + b) - c) + 2 * (a + b) := by
        ring
      rw [e]; linarith
    have hP : 0 < 8 * (M : ℤ) * (a + b + 2 * c) := by positivity
    nlinarith
  have hid : (-(8 * (M : ℤ)) * (a + b + 2 * c)) *
      ((-(8 * (M : ℤ)) * (a + b + 2 * c)) ^ 2 +
        (16 * (M : ℤ) ^ 2 - 24 * M - 3) * (-(8 * (M : ℤ)) * (a + b + 2 * c)) *
          ((2 * M - 1) * (a + b) - c) + 64 * M * ((2 * M - 1) * (a + b) - c) ^ 2) =
      (8 * M * (a - b) * (4 * M - 1)) ^ 2 * ((2 * M - 1) * (a + b) - c) := by
    linear_combination (-64 * (2 * (M : ℤ)) ^ 2 * (4 * M - 1) ^ 2) * hcub
  obtain ⟨u, hu, e, r, s, w, hue, hrs, hq⟩ := descent hPQ hid
  exact no_quartic hM2 hu hue hrs hq

end MO278747H1


theorem OMA.solution : OMA.R_mo_278747_R1.H1 := MO278747H1.H1
