import OMAReductions.R_oeis_a376338_R1_H2_R4_H2_R1
import Mathlib

-- Reduction oeis-a376338.R1.H2.R4.H2.R1.H3.R1 of step oeis-a376338.R1.H2.R4.H2.R1.H3
-- Credit: @para1lel
-- Parity restrictions and the 199 certificate adapted from @ordinarybob,
-- reductions/oeis-a376338.R1.H2.R3.lean (#141272), with @Value-DD #609411.
-- The input is @TheBeems' companion equation. The log comparison extends
-- the one in #267915 to an initial block of factors and a nontrivial cofactor.

namespace OMA.R_oeis_a376338_R1_H2_R4_H2_R1_H3_R1

open Finset OMA.S_oeis_a376338

/-- An even exponent lies in a finite interval depending on the base alone. -/
def H1 : Prop := ∀ p a : ℕ, p.Prime → 7 ≤ p → Even a → 2 ≤ a → 2^128 * a ≤ p+1 →
    let m := 2*p^a+1
    let k := m.primeFactors.card
    137 ≤ k → 2^(k+1) ∣ p+1 → a ≤ 2^(k-127) →
    (∀ q ∈ m.primeFactors, q%8 = 1 ∨ q%8 = 3) →
    m.gcd m.totient ∣ (5*p-1).gcd (5^a+2) → (p-1)*p^(a-1) ≠ 2*m.totient+2

/-- For odd exponents a single candidate is computed from the base and factor count. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 7 ≤ p → p%16 = 3 → 89 ≤ k →
    let a := ∑ j ∈ (Icc 2 (2^(k-79))).filter
      (fun j : ℕ => j%2 = 1 ∧ (p-1)*p^(j-1) ≡ 2 [MOD 2^(k+1)]), j
    let m := 2*p^a+1
    2 ≤ a → m.primeFactors.card = k →
    (∀ q ∈ m.primeFactors, q = 3 ∨ q%3 = 2) →
    m.gcd m.totient ∣ (5*p-1).gcd (5^a+2) → (p-1)*p^(a-1) ≠ 2*m.totient+2

theorem term_equation {number : ℕ} (term : IsTerm number) :
    number.totient = 2 * ((number + 1).totient + 1) := by
  have equation := term.2
  exact_mod_cast (show (number.totient : ℚ) = 2 * ((number + 1).totient + 1 : ℚ) by linarith)

theorem scale_totient (base factor : ℕ) :
    (factor * base).totient ≤ factor * base.totient := by
  refine induction_on_primes (motive := fun value => (value * base).totient ≤ value * base.totient)
    (by simp) (by simp) ?_ factor
  intro prime count primality prior
  rw [mul_assoc, mul_assoc]
  by_cases divides : prime ∣ count * base
  · rw [Nat.totient_mul_of_prime_of_dvd primality divides]
    exact Nat.mul_le_mul_left _ prior
  · rw [Nat.totient_mul_of_prime_of_not_dvd primality divides]
    exact Nat.mul_le_mul (by omega) prior

theorem even_power_equation {prime exponent : ℕ} (primality : prime.Prime) (odd : prime ≠ 2)
    (term : IsTerm (2 * prime ^ (exponent + 1))) :
    prime ^ exponent * (prime - 1) = 2 * ((2 * prime ^ (exponent + 1) + 1).totient + 1) := by
  have result := term_equation term
  rwa [Nat.totient_two_mul_of_odd (show Odd (prime ^ (exponent + 1)) from (primality.odd_of_ne_two odd).pow),
    Nat.totient_prime_pow_succ primality] at result

theorem two_power_divides_totient {number : ℕ} (odd : Odd number) :
    2 ^ number.primeFactors.card ∣ number.totient := by
  have product := Finset.prod_dvd_prod_of_dvd (s := number.primeFactors) (fun _ : ℕ => 2)
    (fun divisor : ℕ => divisor - 1) (by
      intro divisor belongs
      have prime := Nat.prime_of_mem_primeFactors belongs
      have distinct : divisor ≠ 2 := fun equal => odd.not_two_dvd_nat (equal ▸ Nat.dvd_of_mem_primeFactors belongs)
      have parity := Nat.odd_iff.mp (prime.odd_of_ne_two distinct)
      omega)
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact (show 2 ^ number.primeFactors.card ∣ ∏ divisor ∈ number.primeFactors, (divisor - 1) by simpa using product).trans
    (dvd_mul_left _ _)

theorem square_exponent_restrictions {prime halfExponent : ℕ} (primality : prime.Prime) (odd : prime ≠ 2)
    (positive : 0 < halfExponent) (term : IsTerm (2 * prime ^ (2 * halfExponent))) :
    (∀ divisor ∈ (2 * prime ^ (2 * halfExponent) + 1).primeFactors,
      divisor % 8 = 1 ∨ divisor % 8 = 3) ∧
    2 ^ ((2 * prime ^ (2 * halfExponent) + 1).primeFactors.card + 1) ∣ prime + 1 := by
  let number := 2 * prime ^ (2 * halfExponent) + 1
  have numberOdd : Odd number := ⟨_, rfl⟩
  constructor
  · intro divisor belongs
    have other := Nat.prime_of_mem_primeFactors belongs
    let : Fact divisor.Prime := ⟨other⟩
    have divides := Nat.dvd_of_mem_primeFactors belongs
    have distinct : divisor ≠ 2 := fun equal => numberOdd.not_two_dvd_nat (equal ▸ divides)
    apply (ZMod.exists_sq_eq_neg_two_iff distinct).mp
    have vanish := (ZMod.natCast_eq_zero_iff _ divisor).2 divides
    push_cast at vanish
    rw [show 2 * halfExponent = halfExponent * 2 by omega, pow_mul] at vanish
    refine ⟨2 * (prime : ZMod divisor) ^ halfExponent, ?_⟩
    linear_combination -2 * vanish
  · let previous := 2 * (halfExponent - 1) + 1
    have successor : 2 * halfExponent = previous + 1 := by dsimp [previous]; omega
    have equation : prime ^ previous * (prime - 1) = 2 * (number.totient + 1) := by
      simpa [number, successor] using even_power_equation primality odd (show IsTerm (2 * prime ^ (previous + 1)) by rwa [← successor])
    have oddPrevious : Odd previous := ⟨halfExponent - 1, rfl⟩
    obtain ⟨count, split⟩ : prime + 1 ∣ prime ^ previous + 1 := by
      simpa using oddPrevious.nat_add_dvd_pow_add_pow prime 1
    have multiplied := congrArg (fun value : ℕ => value * (prime - 1)) split
    change (prime ^ previous + 1) * (prime - 1) = ((prime + 1) * count) * (prime - 1) at multiplied
    have decomposition : 2 * number.totient = (prime + 1) * (count * (prime - 1) - 1) := by
      rw [Nat.mul_sub, Nat.mul_one]
      have expanded : (prime + 1) * (count * (prime - 1)) = prime + 1 + 2 * number.totient := by
        zify [primality.one_le] at multiplied equation ⊢
        linarith only [multiplied, equation]
      omega
    have primeOdd := Nat.odd_iff.mp (primality.odd_of_ne_two odd)
    have countEven : 2 ∣ count * (prime - 1) := dvd_mul_of_dvd_right (by omega) _
    have factorPos : 0 < count * (prime - 1) := by
      have nonzero : count ≠ 0 := by rintro rfl; simp at split
      exact Nat.mul_pos (by omega) (by have := primality.two_le; omega)
    have coprime := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (show (count * (prime - 1) - 1) % 2 = 1 by omega))).pow_left
      (number.primeFactors.card + 1)
    apply coprime.dvd_of_dvd_mul_right
    rw [← decomposition, pow_succ']
    exact Nat.mul_dvd_mul_left 2 (two_power_divides_totient numberOdd)

theorem odd_exponent_restrictions {prime halfExponent : ℕ} (primality : prime.Prime) (odd : prime ≠ 2)
    (term : IsTerm (2 * prime ^ (2 * halfExponent + 1))) :
    ∀ divisor ∈ (2 * prime ^ (2 * halfExponent + 1) + 1).primeFactors, divisor = 3 ∨ divisor % 3 = 2 := by
  let number := 2 * prime ^ (2 * halfExponent + 1) + 1
  have eqn : prime ^ (2 * halfExponent) * (prime - 1) = 2 * (number.totient + 1) := even_power_equation primality odd term
  have notThree : ¬ 3 ∣ number.totient := by
    intro divides
    have large := primality.two_le
    by_cases zero : prime % 3 = 0
    · have eqPrime : prime = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three primality).mp (by omega)).symm
      subst prime
      cases halfExponent with
      | zero => norm_num [number, show Nat.totient 7 = 6 by decide] at eqn
      | succ height =>
        have factor : 3 ∣ 3 ^ (2 * (height + 1)) := dvd_pow_self 3 (by omega)
        norm_num at eqn; omega
    have bound := Nat.mod_lt prime (by decide : 0 < 3)
    have square : prime ^ 2 % 3 = 1 := by
      rw [pow_two, Nat.mul_mod]; interval_cases remainder : prime % 3 <;> omega
    have power : prime ^ (2 * halfExponent) % 3 = 1 := by rw [pow_mul, Nat.pow_mod, square, one_pow]; decide
    have residue := congrArg (fun value : ℕ => value % 3) eqn
    change (prime ^ (2 * halfExponent) * (prime - 1)) % 3 = (2 * (number.totient + 1)) % 3 at residue
    rw [Nat.mul_mod, power, one_mul, Nat.mod_mod] at residue
    omega
  intro divisor belongs
  have other := Nat.prime_of_mem_primeFactors belongs
  have factor := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors belongs)
  rw [Nat.totient_prime other] at factor
  by_cases three : 3 ∣ divisor
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three other).mp three).symm
  · have notOne : ¬ 3 ∣ divisor - 1 := fun d => notThree (d.trans factor)
    exact Or.inr (by omega)

theorem odd_exponent_base {prime height : ℕ} (primality : prime.Prime) (odd : prime ≠ 2)
    (term : IsTerm (2 * prime ^ (2 * height + 1))) (size : 3 ≤ (2 * prime ^ (2 * height + 1) + 1).primeFactors.card) :
    prime % 16 = 3 ∧ (height = 0 → 2 ^ ((2 * prime ^ (2 * height + 1) + 1).primeFactors.card + 1) ∣ prime - 3) := by
  let number := 2 * prime ^ (2 * height + 1) + 1
  have equation : prime ^ (2 * height) * (prime - 1) = 2 * (number.totient + 1) := even_power_equation primality odd term
  have total := two_power_divides_totient (show Odd number from ⟨_, rfl⟩)
  obtain ⟨offset, parity⟩ := primality.odd_of_ne_two odd
  have eight : 8 ∣ number.totient := (Nat.pow_dvd_pow 2 size).trans total
  constructor
  · have bound := Nat.mod_lt prime (by decide : 0 < 8)
    have square : prime ^ 2 % 8 = 1 := by rw [pow_two, Nat.mul_mod]; interval_cases remainder : prime % 8 <;> omega
    have power : prime ^ (2 * height) % 8 = 1 := by rw [pow_mul, Nat.pow_mod, square, one_pow]; decide
    have split : prime ^ (2 * height) = 8 * (prime ^ (2 * height) / 8) + 1 := by omega
    have expanded : prime ^ (2 * height) * (prime - 1) = 16 * ((prime ^ (2 * height) / 8) * offset) + (prime - 1) := calc
      _ = (8 * (prime ^ (2 * height) / 8) + 1) * (2 * offset) := by rw [← split]; congr 1; omega
      _ = _ := by rw [show prime - 1 = 2 * offset by omega]; ring
    omega
  · rintro rfl
    rw [mul_zero, pow_zero, one_mul] at equation
    change 2 ^ (number.primeFactors.card + 1) ∣ prime - 3
    rw [show prime - 3 = 2 * number.totient by omega, pow_succ']
    exact Nat.mul_dvd_mul_left 2 total

theorem quarter_certificate {number slack : ℕ} (initial : Finset ℕ) (positive : 0 < number)
    (small : ∀ divisor ∈ initial, divisor.Prime ∧ divisor ≤ 199)
    (outside : ∀ divisor ∈ number.primeFactors, divisor ∉ initial → 199 ≤ divisor)
    (size : number.primeFactors.card ≤ initial.card + slack)
    (certificate : (∏ divisor ∈ initial, divisor) * 199 ^ slack <
      4 * (∏ divisor ∈ initial, (divisor - 1)) * 198 ^ slack) : number < 4 * number.totient := by
  let weight := fun divisor : ℕ => 1 - (divisor : ℚ)⁻¹
  let cutoff : ℚ := 198 / 199
  have cross : (∏ divisor ∈ initial, weight divisor) * (∏ divisor ∈ initial, (divisor : ℚ)) =
      ∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro divisor belongs
    have prime := (small divisor belongs).1
    dsimp [weight]; rw [Nat.cast_sub prime.one_le, Nat.cast_one, sub_mul, one_mul,
      inv_mul_cancel₀ (by exact_mod_cast prime.ne_zero : (divisor : ℚ) ≠ 0)]
  have converted : (∏ divisor ∈ initial, (divisor : ℚ)) * 199 ^ slack <
      4 * (∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ)) * 198 ^ slack := by
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr certificate
  have exactLower : 1 / 4 < (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack := by
    have positiveProd : (0 : ℚ) < ∏ divisor ∈ initial, (divisor : ℚ) := prod_pos fun divisor belongs => by
      exact_mod_cast (small divisor belongs).1.pos
    apply (mul_lt_mul_iff_left₀ (show (0 : ℚ) < (∏ divisor ∈ initial, (divisor : ℚ)) * 199 ^ slack by positivity)).mp
    have regroup : ((∏ divisor ∈ initial, weight divisor) * cutoff ^ slack) * ((∏ divisor ∈ initial, (divisor : ℚ)) * 199 ^ slack) =
        ((∏ divisor ∈ initial, weight divisor) * ∏ divisor ∈ initial, (divisor : ℚ)) * (cutoff ^ slack * 199 ^ slack) := by ring
    rw [regroup, cross, ← mul_pow, show cutoff * 199 = 198 by norm_num [cutoff]]
    linarith only [converted]
  have mono {first second : ℕ} (above : 0 < first) (ordered : first ≤ second) : weight first ≤ weight second := by
    dsimp [weight]; apply sub_le_sub_left
    simpa [one_div] using one_div_le_one_div_of_le (by exact_mod_cast above : 0 < (first : ℚ))
      (by exact_mod_cast ordered : (first : ℚ) ≤ second)
  have nonneg {divisor : ℕ} (pos : 0 < divisor) : 0 ≤ weight divisor := by
    simpa [weight] using mono (by decide : 0 < 1) pos
  have extraSize : (number.primeFactors \ initial).card ≤ (initial \ number.primeFactors).card + slack := by
    have left := card_sdiff_add_card_inter initial number.primeFactors
    have right := card_sdiff_add_card_inter number.primeFactors initial
    rw [inter_comm] at right; omega
  have missingBound : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) ≤ cutoff ^ (initial \ number.primeFactors).card := by
    calc
      _ ≤ ∏ _divisor ∈ initial \ number.primeFactors, cutoff := by
        apply prod_le_prod
        · intro divisor mem; exact nonneg (small divisor (mem_sdiff.mp mem).1).1.pos
        · intro divisor mem
          obtain ⟨prime, bound⟩ := small divisor (mem_sdiff.mp mem).1
          exact (mono prime.pos bound).trans_eq (by norm_num [cutoff, weight])
      _ = _ := by simp
  have lowerDiff : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) * cutoff ^ slack ≤
      ∏ divisor ∈ number.primeFactors \ initial, weight divisor := calc
    _ ≤ cutoff ^ (initial \ number.primeFactors).card * cutoff ^ slack :=
      mul_le_mul_of_nonneg_right missingBound (pow_nonneg (by norm_num [cutoff]) slack)
    _ = cutoff ^ ((initial \ number.primeFactors).card + slack) := by rw [pow_add]
    _ ≤ cutoff ^ (number.primeFactors \ initial).card :=
      pow_le_pow_of_le_one (by norm_num [cutoff]) (by norm_num [cutoff]) extraSize
    _ = ∏ _divisor ∈ number.primeFactors \ initial, cutoff := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => by norm_num [cutoff])
      intro divisor mem
      have bound := outside divisor (mem_sdiff.mp mem).1 (mem_sdiff.mp mem).2
      exact (show cutoff = weight 199 by norm_num [cutoff, weight]).trans_le (mono (by decide) bound)
  have lower : (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack ≤ ∏ divisor ∈ number.primeFactors, weight divisor := by
    rw [← prod_inter_mul_prod_sdiff initial number.primeFactors, ← prod_inter_mul_prod_sdiff number.primeFactors initial,
      inter_comm number.primeFactors initial, mul_assoc]
    exact mul_le_mul_of_nonneg_left lowerDiff (prod_nonneg fun divisor mem =>
      nonneg (Nat.pos_of_mem_primeFactors (mem_inter.mp mem).2))
  have product := exactLower.trans_le lower
  have formula := Nat.totient_eq_mul_prod_factors number
  change (number.totient : ℚ) = number * ∏ divisor ∈ number.primeFactors, weight divisor at formula
  have multiplied := mul_lt_mul_of_pos_left product (by exact_mod_cast positive : (0 : ℚ) < number)
  exact_mod_cast (show (number : ℚ) < 4 * number.totient by linarith only [formula, multiplied])


theorem euler_tangent (p g : ℝ) (hp : 1 < p) (hg : 1 < g) :
    Real.log (p / g) ≤ (p - 1) * Real.log (((p - 1) / p) / ((g - 1) / g)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hg₀ : 0 < g := zero_lt_one.trans hg
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have hg₁ : 0 < g - 1 := sub_pos.mpr hg
  calc
    Real.log (p / g) ≤ p / g - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = (p - 1) * (1 - (((p - 1) / p) / ((g - 1) / g))⁻¹) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (by positivity)) hp₁.le

/-- A first crossing below the model ratio with a strictly positive integer gap is impossible. The tangent
inequality would also make the product smaller, contradicting the integer gap. -/
theorem extend_euler (a b x y p g : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hp : 1 < p) (hg : 1 < g)
    (hi : Real.log ((a : ℝ) / x) ≤ (p - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))))
    (hd : a * p + 1 ≤ b * (p-1)) (he : x * g + 1 = y * (g-1)) :
    a * p * (y * (g-1)) ≤ b * (p-1) * (x * g) ∧
    ∀ z : ℕ, p ≤ z → Real.log (((a * p : ℕ) : ℝ) / (x * g : ℕ)) ≤
      (z - 1 : ℝ) * Real.log ((((b * (p-1) : ℕ) : ℝ) / (a * p : ℕ)) /
        (((y * (g-1) : ℕ) : ℝ) / (x * g : ℕ))) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hg' : 1 < (g : ℝ) := by exact_mod_cast hg
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hg1 : 0 < (g : ℝ) - 1 := by linarith
  have hlog := add_le_add hi (euler_tangent p g hp' hg')
  rw [← mul_add, ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)] at hlog
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm] at hlog
  generalize hA : a * p = A, hB : b * (p-1) = B, hX : x * g = X, hY : y * (g-1) = Y at *
  have hl : Real.log ((A : ℝ) / X) ≤ (p - 1 : ℝ) * Real.log (((B : ℝ) / A) / (Y / (X : ℝ))) := by
    rw [← hA, ← hB, ← hX, ← hY]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ g)]
    exact hlog
  have hA0 : 0 < A := hA ▸ Nat.mul_pos ha (by omega)
  have hX0 : 0 < X := hX ▸ Nat.mul_pos hx (by omega)
  have hB0 : 0 < B := by omega
  have hY0 : 0 < Y := by omega
  have ratio : A * Y ≤ B * X := by
    by_contra! h
    have hs : X < A := by
      rw [← he] at h
      nlinarith [Nat.mul_le_mul_right X hd]
    have hn : ((B : ℝ) / A) / (Y / (X : ℝ)) < 1 := by
      rw [div_lt_one (by positivity), div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
      exact_mod_cast h
    exact (not_lt_of_ge (Real.log_nonneg ((one_le_div (by positivity)).mpr
      (by exact_mod_cast hs.le)))) (hl.trans_lt (mul_neg_of_pos_of_neg hp1 (Real.log_neg (by positivity) hn)))
  refine ⟨ratio, fun z hz => hl.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (show (p : ℝ) ≤ z by exact_mod_cast hz) le_rfl) (Real.log_nonneg ?_))⟩
  · rw [one_le_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
    exact_mod_cast ratio
theorem last_euler (a b x y p g : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hp : 1 < p) (hg : 1 < g)
    (hi : Real.log ((a : ℝ) / x) ≤ (p - 1 : ℝ) * Real.log (((b : ℝ) / a) / (y / (x : ℝ))))
    (hd : b*(p-1) < a*p) (he : x*g+1 = y*(g-1)) : a*p < x*g := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hg' : 1 < (g : ℝ) := by exact_mod_cast hg
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hg1 : 0 < (g : ℝ) - 1 := by linarith
  have hlog := add_le_add hi (euler_tangent p g hp' hg')
  rw [← mul_add, ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)] at hlog
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm] at hlog
  generalize hA : a * p = A, hB : b * (p-1) = B, hX : x * g = X, hY : y * (g-1) = Y at *
  have hl : Real.log ((A : ℝ) / X) ≤ (p - 1 : ℝ) * Real.log (((B : ℝ) / A) / (Y / (X : ℝ))) := by
    rw [← hA, ← hB, ← hX, ← hY]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ g)]
    exact hlog
  have hA0 : 0 < A := hA ▸ Nat.mul_pos ha (by omega)
  have hX0 : 0 < X := hX ▸ Nat.mul_pos hx (by omega)
  have hB0 : 0 < B := hB ▸ Nat.mul_pos hb (by omega)
  have hY0 : 0 < Y := by omega
  have hn : ((B : ℝ) / A) / (Y / (X : ℝ)) < 1 := by
    rw [div_lt_one (by positivity), div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (Y : ℝ)]
    exact_mod_cast (Nat.mul_lt_mul_of_pos_right hd hX0).trans_le
      (Nat.mul_le_mul_left A (by omega : X ≤ Y))
  by_contra! hf
  exact (not_lt_of_ge (Real.log_nonneg ((one_le_div (by positivity)).mpr
    (by exact_mod_cast hf)))) (hl.trans_lt (mul_neg_of_pos_of_neg hp1 (Real.log_neg (by positivity) hn)))

private theorem initial_tangent_step (x y z : ℕ) (hy : 1 < y) (hxy : y ≤ x) (hxz : x ≤ z) :
    (z : ℝ) * Real.log x - (z - 1 : ℝ) * Real.log (x - 1 : ℕ) ≤
      (z : ℝ) * Real.log y - (z - 1 : ℝ) * Real.log (y - 1 : ℕ) := by
  have hy' : 1 < (y : ℝ) := by exact_mod_cast hy
  have hxy' : (y : ℝ) ≤ x := by exact_mod_cast hxy
  have hx' := hy'.trans_le hxy'
  have hx₀ := zero_lt_one.trans hx'
  have hy₀ := zero_lt_one.trans hy'
  have hx₁ := sub_pos.mpr hx'
  have hy₁ := sub_pos.mpr hy'
  have hnonneg : 0 ≤ Real.log ((((x : ℝ) - 1) / x) / (((y : ℝ) - 1) / y)) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity), div_le_div_iff₀ hy₀ hx₀]
    linarith only [hxy']
  have h := (euler_tangent x y hx' hy').trans
    (mul_le_mul_of_nonneg_right (sub_le_sub (by exact_mod_cast hxz : (x : ℝ) ≤ z) le_rfl) hnonneg)
  rw [Real.log_div hx₀.ne' hy₀.ne', Real.log_div (by positivity) (by positivity),
    Real.log_div hx₁.ne' hx₀.ne', Real.log_div hy₁.ne' hy₀.ne'] at h
  rw [Nat.cast_sub (hy.le.trans hxy), Nat.cast_sub hy.le, Nat.cast_one]
  linarith only [h]

private theorem initial_tangent_product (z : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, 1 < q) :
    (∑ q ∈ s, ((z : ℝ) * Real.log q - (z - 1 : ℝ) * Real.log (q - 1 : ℕ))) =
      (z : ℝ) * Real.log (∏ q ∈ s, q : ℕ) - (z - 1 : ℝ) * Real.log (∏ q ∈ s, (q - 1) : ℕ) := by
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, Nat.cast_prod, Nat.cast_prod,
    Real.log_prod, Real.log_prod]
  · exact fun q hq => Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (hs q hq)).ne'
  · exact fun q hq => Nat.cast_ne_zero.mpr (zero_lt_one.trans (hs q hq)).ne'

private theorem initial_tangent_compare (z L : ℕ) (s u : Finset ℕ) (hl : 0 < L)
    (hs : ∀ q ∈ s, 1 < q ∧ q ≤ z) (hu : ∀ q ∈ u, 1 < q ∧ q ≤ 199)
    (hgap : ∀ q ∈ s, q ∉ u → 199 ≤ q) (hc : s.card = u.card + L) :
    ((z : ℝ) * Real.log (∏ q ∈ s, q : ℕ) - (z - 1 : ℝ) * Real.log (∏ q ∈ s, (q - 1) : ℕ)) -
      ((z : ℝ) * Real.log (∏ q ∈ u, q : ℕ) - (z - 1 : ℝ) * Real.log (∏ q ∈ u, (q - 1) : ℕ)) ≤
      L * ((z : ℝ) * Real.log 199 - (z - 1 : ℝ) * Real.log 198) := by
  have hcard : (s \ u).card = (u \ s).card + L := by
    have hs' := card_sdiff_add_card_inter s u
    have hu' := card_sdiff_add_card_inter u s
    rw [inter_comm] at hu'
    omega
  have hz : 199 ≤ z := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (s \ u).card by omega)
    obtain ⟨hqs, hqu⟩ := mem_sdiff.mp hq
    exact (hgap q hqs hqu).trans (hs q hqs).2
  let f (q : ℕ) := (z : ℝ) * Real.log q - (z - 1 : ℝ) * Real.log (q - 1 : ℕ)
  have hs' : (∑ q ∈ s \ u, f q) ≤ ∑ _q ∈ s \ u, f 199 := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hqs, hqu⟩ := mem_sdiff.mp hq
    exact initial_tangent_step q 199 z (by decide) (hgap q hqs hqu) (hs q hqs).2
  have hu' : (∑ _q ∈ u \ s, f 199) ≤ ∑ q ∈ u \ s, f q := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := hu q (mem_sdiff.mp hq).1
    exact initial_tangent_step 199 q z hq₁ hq₂ hz
  have ht : (∑ q ∈ s, f q) - (∑ q ∈ u, f q) ≤ L * f 199 := by
    rw [← sum_sdiff_sub_sum_sdiff]
    refine (sub_le_sub hs' hu').trans ?_
    rw [sum_const, sum_const, hcard, add_smul, add_sub_cancel_left, nsmul_eq_mul]
  unfold f at ht
  rw [initial_tangent_product z s (fun q hq => (hs q hq).1),
    initial_tangent_product z u (fun q hq => (hu q hq).1)] at ht
  norm_num only at ht
  exact ht

theorem initial_tangent (p z L : ℕ) (s u : Finset ℕ) (hp : 7 ≤ p) (hl : 0 < L)
    (hs : ∀ q ∈ s, 1 < q ∧ q ≤ z) (hu : ∀ q ∈ u, 1 < q ∧ q ≤ 199)
    (hgap : ∀ q ∈ s, q ∉ u → 199 ≤ q) (hc : s.card = u.card + L)
    (hcert : (∏ q ∈ u, q)*199^L < 4*(∏ q ∈ u, (q-1))*198^L) :
    let a := (p-1)*(∏ q ∈ s, q)
    let b := 4*p*(∏ q ∈ s, (q-1))
    let y := 4*p*(∏ q ∈ u, (q-1))*198^L
    Real.log ((a:ℝ)/(y-1:ℕ)) ≤ (z-1:ℝ)*Real.log (((b:ℝ)/a)/(y/((y-1:ℕ):ℝ))) := by
  intro a b y
  let c := (p - 1) * (∏ q ∈ u, q) * 199^L
  have hp₀ : 0 < p := by omega
  have hp₁ : 0 < p - 1 := by omega
  have hs₀ : 0 < ∏ q ∈ s, q := prod_pos fun q hq => zero_lt_one.trans (hs q hq).1
  have hs₁ : 0 < ∏ q ∈ s, (q - 1) := prod_pos fun q hq => Nat.sub_pos_of_lt (hs q hq).1
  have hu₀ : 0 < ∏ q ∈ u, q := prod_pos fun q hq => zero_lt_one.trans (hu q hq).1
  have hu₁ : 0 < ∏ q ∈ u, (q - 1) := prod_pos fun q hq => Nat.sub_pos_of_lt (hu q hq).1
  have hcy : c ≤ y - 1 := by
    apply Nat.le_sub_one_of_lt
    calc
      c ≤ p * ((∏ q ∈ u, q) * 199^L) := by
        rw [show c = (p - 1) * ((∏ q ∈ u, q) * 199^L) from mul_assoc _ _ _]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < p * (4 * (∏ q ∈ u, (q - 1)) * 198^L) := Nat.mul_lt_mul_of_pos_left hcert hp₀
      _ = y := by unfold y; ring
  have hc₀ : 0 < c := by unfold c; positivity
  have hy₁ := hc₀.trans_le hcy
  have hy₀ : 0 < y := by omega
  have ha₀ : 0 < a := by unfold a; positivity
  have hb₀ : 0 < b := by unfold b; positivity
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hc₀ : 0 < (c : ℝ)) (Nat.cast_le.mpr hcy))
    (Nat.cast_nonneg (α := ℝ) z)
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  suffices h : (z : ℝ) * Real.log a - (z - 1 : ℝ) * Real.log b ≤
      (z : ℝ) * Real.log c - (z - 1 : ℝ) * Real.log y by
    linarith only [h, hlog]
  unfold a b c y
  simp (disch := positivity) only [Nat.cast_mul, Nat.cast_pow, Real.log_mul, Real.log_pow]
  norm_num only
  linarith only [initial_tangent_compare z L s u hl hs hu hgap hc]


/-- Once the first N factors satisfy the tangent inequality, use the
successive squares of Y as the model and stop at the last crossing. -/
theorem model_bound (p N Y : ℕ) (hp : 7 ≤ p) (hn : 1 ≤ N) (hy : 1 < Y)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 2 < i) (hk : N < s.card)
    (hinit : ∀ t ⊆ s, t.card = N → ∀ z : ℕ, (∀ i ∈ t, i ≤ z) →
      let a := (p-1) * ∏ i ∈ t, i
      let b := 4*p * ∏ i ∈ t, (i-1)
      Real.log ((a:ℝ)/(Y-1:ℕ)) ≤ (z-1:ℝ) * Real.log (((b:ℝ)/a)/(Y/((Y-1:ℕ):ℝ))))
    (hfinal : 4*p * (∏ i ∈ s, (i-1)) < (p-1) * ∏ i ∈ s, i)
    (hexcess : (p-1) * (∏ i ∈ s, i) ≤ 4*p * (∏ i ∈ s, (i-1)) + 5*p) :
    (p-1) * (∏ i ∈ s, i) < Y ^ (2^(s.card-N)) := by
  have hiter (t : Finset ℕ) (ht : t ⊆ s) (hsize : N ≤ t.card)
      (hgap : (p-1) * (∏ i ∈ t, i) < 4*p * (∏ i ∈ t, (i-1))) :
      ∀ z : ℕ, (∀ i ∈ t, i ≤ z) →
      let a := (p-1) * ∏ i ∈ t, i
      let b := 4*p * ∏ i ∈ t, (i-1)
      let y := Y ^ (2^(t.card-N))
      Real.log ((a:ℝ)/(y-1:ℕ)) ≤ (z-1:ℝ) * Real.log (((b:ℝ)/a)/(y/((y-1:ℕ):ℝ))) := by
    induction t using Finset.induction_on_max with
    | empty => simp at hsize; omega
    | insert q t hmax ih =>
      have hnot : q ∉ t := fun h => lt_irrefl q (hmax _ h)
      by_cases heq : (insert q t).card = N
      · simpa only [heq, Nat.sub_self, pow_zero, pow_one] using hinit _ ht heq
      have hcard := card_insert_of_notMem hnot
      have ht' : t ⊆ s := (subset_insert _ _).trans ht
      have hq : 1 < q := lt_trans (by decide : 1 < 2) (hs q (ht (mem_insert_self _ _)))
      rw [prod_insert hnot, prod_insert hnot, mul_comm q, mul_comm (q-1), ← mul_assoc, ← mul_assoc] at hgap
      let a := (p-1) * ∏ i ∈ t, i
      let b := 4*p * ∏ i ∈ t, (i-1)
      let y := Y ^ (2^(t.card-N))
      have hy' : 1 < y := Nat.one_lt_pow (by positivity) hy
      have ha : 0 < a := Nat.mul_pos (by omega) (prod_pos fun i hi => Nat.zero_lt_of_lt (hs i (ht' hi)))
      have hab : a < b := Nat.lt_of_mul_lt_mul_right
        (hgap.trans_le (Nat.mul_le_mul_left b (Nat.sub_le q 1)))
      have hi := ih ht' (by omega) hab q (fun i h => (hmax i h).le)
      have hc : (insert q t).card - N = t.card - N + 1 := by omega
      have he : (y-1)*(y+1)+1 = y*(y+1-1) := by
        rw [Nat.add_sub_cancel]; nlinarith only [Nat.sub_add_cancel hy'.le]
      have he' := he
      rw [Nat.add_sub_cancel] at he'
      intro z hz
      have hh := (extend_euler a b (y-1) y q (y+1) ha (ha.trans hab) (by omega) (by omega)
        hq (by omega) hi hgap he).2 z (hz q (mem_insert_self _ _))
      have hy2 : Y ^ (2 ^ ((insert q t).card-N)) = y*y := by
        rw [hc, pow_succ 2, pow_mul, sq]
      dsimp only
      rw [prod_insert hnot, prod_insert hnot, mul_comm q, mul_comm (q-1), ← mul_assoc, ← mul_assoc,
        hy2, show y*y-1 = (y-1)*(y+1) by omega]
      rw [Nat.add_sub_cancel] at hh
      exact hh
  have hne : s.Nonempty := card_pos.mp (by omega)
  let q := s.max' hne
  have hq : q ∈ s := max'_mem _ _
  let t := s.erase q
  have ht : t ⊆ s := erase_subset _ _
  have hcard : t.card = s.card-1 := card_erase_of_mem hq
  let a := (p-1) * ∏ i ∈ t, i
  let b := 4*p * ∏ i ∈ t, (i-1)
  let y := Y ^ (2^(t.card-N))
  have hA : a*q = (p-1) * ∏ i ∈ s, i := by
    dsimp only [a,t]; rw [mul_assoc, prod_erase_mul _ (fun i => i) hq]
  have hB : b*(q-1) = 4*p * ∏ i ∈ s, (i-1) := by
    dsimp only [b,t]; rw [mul_assoc, prod_erase_mul _ (fun i => i-1) hq]
  rw [← hA, ← hB] at hfinal hexcess
  have hb : 5*p < b := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by omega)
    have hi2 := hs i (ht hi)
    have hd : i-1 ∣ ∏ j ∈ t, (j-1) := dvd_prod_of_mem (fun j => j-1) hi
    have hpos : 0 < ∏ j ∈ t, (j-1) := prod_pos fun j hj => by have := hs j (ht hj); omega
    have hval := Nat.le_of_dvd hpos hd
    exact lt_of_lt_of_le (show 5*p < 4*p * 2 by omega)
      (Nat.mul_le_mul_left (4*p) ((show 2 ≤ i-1 by omega).trans hval))
  have ha : 0 < a := Nat.mul_pos (by omega) (prod_pos fun i hi => Nat.zero_lt_of_lt (hs i (ht hi)))
  have hab : a < b := by
    by_contra! h
    have hm := Nat.mul_le_mul_right q h
    have hq1 := hs q hq
    have : b*q = b*(q-1)+b := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hi := hiter t ht (by omega) hab q (fun i hi => le_max' s i (ht hi))
  have hy' : 1 < y := Nat.one_lt_pow (by positivity) hy
  have he : (y-1)*(y+1)+1 = y*(y+1-1) := by
    rw [Nat.add_sub_cancel]; nlinarith only [Nat.sub_add_cancel hy'.le]
  have hlast := last_euler a b (y-1) y q (y+1) ha (ha.trans hab) (by omega) (by omega)
    (lt_trans (by decide : 1 < 2) (hs q hq)) (by omega) hi hfinal he
  rw [← hA, show s.card-N = t.card-N+1 by omega, pow_succ 2, pow_mul, sq]
  rw [Nat.add_sub_cancel] at he
  change a*q < y*y
  omega


/-- The cofactor left after taking the radical divides the excess 5p−1.
In particular the comparison can ignore repeated factors. -/
theorem exponent_bound (p a m N Y : ℕ) (hp : 7 ≤ p) (ha : 2 ≤ a)
    (hm : m = 2*p^a+1) (he : (p-1)*p^(a-1) = 2*m.totient+2)
    (hn : 9 ≤ N) (hy : 1 < Y) (hyb : Y ≤ p^510) (hk : N < m.primeFactors.card)
    (hinit : ∀ t ⊆ m.primeFactors, t.card = N → ∀ z : ℕ, (∀ i ∈ t, i ≤ z) →
      let A := (p-1) * ∏ i ∈ t, i
      let B := 4*p * ∏ i ∈ t, (i-1)
      Real.log ((A:ℝ)/(Y-1:ℕ)) ≤ (z-1:ℝ) * Real.log (((B:ℝ)/A)/(Y/((Y-1:ℕ):ℝ)))) :
    a ≤ 2^(m.primeFactors.card-(N-9)) := by
  let R := ∏ q ∈ m.primeFactors, q
  let D := m/R
  let A := (p-1)*R
  let B := 4*p * ∏ q ∈ m.primeFactors, (q-1)
  have hR : D*R = m := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd _)
  have hD : 0 < D := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hR; omega
  have heq : D*A+1 = D*B + 5*p := by
    have h1 : D*A = (p-1)*m := by dsimp only [A]; rw [mul_left_comm, hR]
    have h2 : D*B = 4*p*m.totient := by rw [Nat.totient_eq_div_primeFactors_mul]; dsimp only [B,D,R]; ring
    rw [h1,h2]
    conv_lhs => rw [hm, show p^a = p^(a-1)*p by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    nlinarith only [congrArg (fun x => 2*p*x) he, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hfinal : B < A := Nat.lt_of_mul_lt_mul_left (a := D) (by omega)
  have hd : D ≤ 5*p := by
    have := Nat.mul_le_mul_left D (show B+1 ≤ A from hfinal)
    rw [mul_add_one] at this; omega
  have hexcess : A ≤ B+5*p := by
    apply Nat.le_of_mul_le_mul_left _ hD
    rw [mul_add]; have := Nat.mul_le_mul_right (5*p) hD; omega
  have hs (i : ℕ) (hi : i ∈ m.primeFactors) : 2 < i := by
    have hpr := (Nat.prime_of_mem_primeFactors hi).two_le
    have hn : i ≠ 2 := by
      rintro rfl
      have := Nat.dvd_of_mem_primeFactors hi
      omega
    omega
  have hr : R ≤ Y^(2^(m.primeFactors.card-N)) := by
    have h := model_bound p N Y hp (by omega) hy m.primeFactors hs hk hinit hfinal hexcess
    exact (Nat.le_mul_of_pos_left R (show 0 < p-1 by omega)).trans h.le
  let n := 2^(m.primeFactors.card-N)
  have hn' : 0 < n := by unfold n; positivity
  have hpow : p^a ≤ p^(512*n) := calc
    p^a ≤ m := by omega
    _ = D*R := hR.symm
    _ ≤ p^2 * (p^510)^n := Nat.mul_le_mul (by nlinarith only [hd,hp])
      (hr.trans (Nat.pow_le_pow_left hyb n))
    _ = p^(2 + 510*n) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h := (Nat.pow_le_pow_iff_right (show 1 < p by omega)).mp hpow
  rw [show m.primeFactors.card-(N-9) = 9+(m.primeFactors.card-N) by omega, pow_add]
  exact h


theorem controlled (p a m L N : ℕ) (hp : 7 ≤ p) (ha : 2 ≤ a)
    (hm : m = 2*p^a+1) (he : (p-1)*p^(a-1) = 2*m.totient+2)
    (allowed : ℕ → Prop) [DecidablePred allowed]
    (hres : ∀ q ∈ m.primeFactors, allowed q) (hL : 0 < L) (hN : 9 ≤ N)
    (hc : let u := (range 200).filter fun q => q.Prime ∧ q ≠ 2 ∧ allowed q
      u.card + L = N ∧ (∏ q ∈ u, q)*199^L < 4*(∏ q ∈ u, (q-1))*198^L ∧
        4*(∏ q ∈ u, (q-1))*198^L ≤ 7^509) :
    N < m.primeFactors.card ∧ a ≤ 2^(m.primeFactors.card-(N-9)) := by
  let u := (range 200).filter fun q => q.Prime ∧ q ≠ 2 ∧ allowed q
  let Y := 4*p*(∏ q ∈ u, (q-1))*198^L
  obtain ⟨hcard, hcert, hupper⟩ := hc
  have hu (q : ℕ) (hq : q ∈ u) : q.Prime ∧ q ≤ 199 := by
    obtain ⟨hr,hpr,_⟩ := mem_filter.mp hq
    exact ⟨hpr, by have := mem_range.mp hr; omega⟩
  have hout (q : ℕ) (hq : q ∈ m.primeFactors) (ho : q ∉ u) : 199 ≤ q := by
    by_contra! h
    have hq2 : q ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hq; omega
    exact ho (mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hq, hq2, hres q hq⟩)
  have hsize : N < m.primeFactors.card := by
    by_contra! h
    rw [← hcard] at h
    have := quarter_certificate (slack := L) u (show 0 < m by omega) hu hout h hcert
    have hmul := Nat.mul_le_mul_right (p^(a-1)) (Nat.sub_le p 1)
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ a by omega)] at hmul
    omega
  have hY : Y = p * (4*(∏ q ∈ u, (q-1))*198^L) := by dsimp only [Y]; ring
  have hY1 : 1 < Y := by
    rw [hY]
    have hpos : 0 < 4*(∏ q ∈ u, (q-1))*198^L := Nat.zero_lt_of_lt hcert
    exact lt_of_lt_of_le (show 1 < p by omega) (Nat.le_mul_of_pos_right p hpos)
  have hY2 : Y ≤ p^510 := by
    rw [hY,pow_succ' p 509]
    exact Nat.mul_le_mul_left p (hupper.trans (Nat.pow_le_pow_left hp 509))
  refine ⟨hsize, exponent_bound p a m N Y hp ha hm he hN hY1 hY2 hsize ?_⟩
  intro t ht htN z hz
  exact initial_tangent p z L t u hp hL
    (fun q hq => ⟨(Nat.prime_of_mem_primeFactors (ht hq)).one_lt, hz q hq⟩)
    (fun q hq => ⟨(hu q hq).1.one_lt, (hu q hq).2⟩)
    (fun q hq => hout q (ht hq)) (htN.trans hcard.symm) hcert

theorem odd_unique (p k a b : ℕ) (hp : p % 16 = 3) (hk : 89 ≤ k)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (oa : Odd a) (ob : Odd b)
    (ua : a ≤ 2^(k-79)) (ub : b ≤ 2^(k-79))
    (da : (p-1)*p^(a-1) ≡ 2 [MOD 2^(k+1)])
    (db : (p-1)*p^(b-1) ≡ 2 [MOD 2^(k+1)]) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a hb ha ob oa ub ua db da (by omega)).symm
  by_contra hne
  have hd : 0 < b - a := by omega
  have he : Even (b - a) := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at oa ob
    omega
  have hpow : 1 < p ^ (b - a) := Nat.one_lt_pow hd.ne' (by omega)
  have hmod : 1 ≡ p ^ (b - a) [MOD 2^k] := by
    have h := da.mul_right (p ^ (b - a))
    rw [mul_assoc, ← pow_add, show a - 1 + (b - a) = b - 1 by omega] at h
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by decide)
    rw [mul_one, ← pow_succ']
    exact db.symm.trans h
  have hv : k ≤ padicValNat 2 (p ^ (b - a) - 1) := by
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hpow.le).mp hmod
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      omega
    rw [hq, padicValNat.mul (by positivity) hq0, padicValNat.prime_pow]
    exact Nat.le_add_right _ _
  have hplus : padicValNat 2 (p + 1) < 3 := by
    by_contra! h
    have : 8 ∣ p + 1 := Nat.pow_dvd_of_le_of_pow_dvd h pow_padicValNat_dvd
    omega
  have hminus : padicValNat 2 (p - 1) < 2 := by
    by_contra! h
    have : 4 ∣ p - 1 := Nat.pow_dvd_of_le_of_pow_dvd h pow_padicValNat_dvd
    omega
  have hlte := padicValNat.pow_two_sub_one (x := p) (by omega) (by omega) hd.ne' he
  have hbig : 2^(k-79) ≤ b - a :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k - 79 ≤ padicValNat 2 (b - a) by omega)).trans
      (Nat.le_of_dvd hd pow_padicValNat_dvd)
  omega


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H2_R1.H3 := by
  intro h1 h2 p a hp hp3 hp4 ha m hg hd he
  have hp7 : 7 ≤ p := by omega
  have hp2 : p ≠ 2 := by omega
  have ht : IsTerm (2*p^a) := by
    have hpos : 0 < p^a := by positivity
    refine ⟨by omega, ?_⟩
    rw [Nat.totient_two_mul_of_odd (show Odd (p^a) from (hp.odd_of_ne_two hp2).pow),
        Nat.totient_prime_pow hp (by omega), mul_comm _ (p-1), he]
    push_cast
    change (2*(m.totient : ℚ)+2)/2-1 = m.totient
    ring
  let k := m.primeFactors.card
  rcases Nat.even_or_odd a with heven | hodd
  · obtain ⟨j,hj⟩ := heven
    have hja : a = 2*j := by omega
    have hres := square_exponent_restrictions hp hp2 (show 0 < j by omega) (hja ▸ ht)
    rw [← hja] at hres
    obtain ⟨hcount, hb⟩ := controlled p a m 116 136 hp7 ha rfl he
      (fun q => q%8 = 1 ∨ q%8 = 3) hres.1 (by decide) (by decide) (by decide +kernel)
    have hl : 2^128*a ≤ p+1 := calc
      _ ≤ 2^128*2^(k-127) := Nat.mul_le_mul_left _ hb
      _ = 2^(k+1) := by rw [← pow_add]; congr 1; change 136 < k at hcount; omega
      _ ≤ _ := Nat.le_of_dvd (by omega) hres.2
    exact h1 p a hp hp7 ⟨j,hj⟩ ha hl hcount hres.2 hb hres.1 hg he
  · obtain ⟨j,hj⟩ := hodd
    have hres := odd_exponent_restrictions (halfExponent := j) hp hp2 (hj ▸ ht)
    rw [← hj] at hres
    obtain ⟨hcount, hb⟩ := controlled p a m 64 88 hp7 ha rfl he
      (fun q => q = 3 ∨ q%3 = 2) hres (by decide) (by decide) (by decide +kernel)
    have hp16 := (odd_exponent_base (height := j) hp hp2 (hj ▸ ht) (by
      rw [← hj]; exact le_trans (by decide : 3 ≤ 89) hcount)).1
    have hm : (p-1)*p^(a-1) ≡ 2 [MOD 2^(k+1)] := by
      rw [he]
      have h : 2^(k+1) ∣ 2*m.totient := by rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 hd
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h).add_right 2
    have heq : (∑ i ∈ (Icc 2 (2^(k-79))).filter
        (fun i : ℕ => i%2 = 1 ∧ (p-1)*p^(i-1) ≡ 2 [MOD 2^(k+1)]), i) = a := by
      rw [sum_eq_single_of_mem a (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,hb⟩, by omega, hm⟩)]
      intro i hi hne
      obtain ⟨hi,hio,him⟩ := mem_filter.mp hi
      exact (hne (odd_unique p k i a hp16 hcount (mem_Icc.mp hi).1 ha
        (Nat.odd_iff.mpr hio) ⟨j,hj⟩ (mem_Icc.mp hi).2 hb him hm)).elim
    have h := h2 p k hp hp7 hp16 hcount
    dsimp only at h
    rw [heq] at h
    exact h ha rfl hres hg he

end OMA.R_oeis_a376338_R1_H2_R4_H2_R1_H3_R1

