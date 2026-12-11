import OMAStatements.S_oeis_a236211

/-!
Two distinct solutions may be ordered with both exponents increasing. If the
bases are coprime, the two power increments satisfy reciprocal divisibility.
If they share a prime, the weighted valuations at the lower solution coincide,
and the higher solution forces a larger prime power to divide the difference.
In particular the first base has a prime factor absent from the second base.
-/

namespace OMA.R_oeis_a236211_R1

open OMA.S_oeis_a236211 (exceptions)

private def increment (a x u : ℕ) : ℕ := a ^ x * (a ^ u - 1)

private theorem power_split {a x u : ℕ} (ha : 1 < a) :
    a ^ (x + u) = a ^ x + increment a x u := by
  have hu : 1 ≤ a ^ u := Nat.one_le_pow u a (by omega)
  unfold increment
  calc
    a ^ (x + u) = a ^ x * (1 + (a ^ u - 1)) := by
      rw [show 1 + (a ^ u - 1) = a ^ u by omega, pow_add]
    _ = a ^ x + a ^ x * (a ^ u - 1) := by rw [Nat.mul_add, Nat.mul_one]

private theorem prime_not_dvd_increment_factor {p a u : ℕ} (hp : p.Prime)
    (ha : 1 < a) (hpa : p ∣ a) (hu : 0 < u) : ¬ p ∣ a ^ u - 1 := by
  intro h
  have hpow : p ∣ a ^ u := dvd_pow hpa hu.ne'
  have hpos : 0 < a ^ u := pow_pos (by omega) _
  have he : a ^ u - (a ^ u - 1) = 1 := by omega
  exact hp.not_dvd_one (he ▸ Nat.dvd_sub hpow h)

private theorem factorization_increment {p a x u : ℕ} (hp : p.Prime) (ha : 1 < a)
    (hpa : p ∣ a) (hu : 0 < u) :
    (increment a x u).factorization p = x * a.factorization p := by
  have hpow : 1 < a ^ u := one_lt_pow₀ ha hu.ne'
  have hz := Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_increment_factor hp ha hpa hu)
  unfold increment
  rw [Nat.factorization_mul (pow_ne_zero _ (by omega)) (by omega),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hz, add_zero]

/-- Shared primes have equal valuations in the lower pair of powers. -/
theorem shared_valuation {a b x y u v p : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hu : 0 < u) (hv : 0 < v) (he : increment a x u = increment b y v)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) :
    x * a.factorization p = y * b.factorization p := by
  rw [← factorization_increment hp ha hpa hu, ← factorization_increment hp hb hpb hv, he]

/-- The first base of a collision with positive difference has a prime absent from the second. -/
theorem exclusive_prime {a b c x y u v : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) (hlo : a ^ x = b ^ y + c)
    (he : increment a x u = increment b y v) : ∃ p, p.Prime ∧ p ∣ a ∧ ¬ p ∣ b := by
  by_contra! h
  have hdiv : a ^ x ∣ b ^ y := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega))).mp
    intro p
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpa : p.Prime ∧ p ∣ a
    · exact (shared_valuation ha hb hu hv he hpa.1 hpa.2 (h p hpa.1 hpa.2)).le
    · have hz : a.factorization p = 0 := by
        by_cases hp : p.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hpa ⟨hp, hd⟩)
        · exact Nat.factorization_eq_zero_of_not_prime a hp
      rw [hz, mul_zero]
      exact Nat.zero_le _
  exact (not_le_of_gt (show b ^ y < a ^ x by omega)) (Nat.le_of_dvd (pow_pos (by omega) _) hdiv)

private theorem gcd_reciprocal {a b x y u v : ℕ} (hab : a.Coprime b)
    (he : increment a x u = increment b y v) :
    a ^ x ∣ b ^ v - 1 ∧ b ^ y ∣ a ^ u - 1 := by
  have hpow : (a ^ x).Coprime (b ^ y) := (hab.pow_left x).pow_right y
  constructor
  · apply hpow.dvd_of_dvd_mul_left
    change a ^ x ∣ increment b y v
    rw [← he]
    exact dvd_mul_right (a ^ x) (a ^ u - 1)
  · apply hpow.symm.dvd_of_dvd_mul_left
    change b ^ y ∣ increment a x u
    rw [he]
    exact dvd_mul_right (b ^ y) (b ^ v - 1)

private theorem larger_power_dvd {a b c x y u v p : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hlo : a ^ x = b ^ y + c) (he : increment a x u = increment b y v)
    (hpa : p ∣ a) (hpb : p ∣ b) :
    p ^ min (x + u) (y + v) ∣ c := by
  have hhi : a ^ (x + u) = b ^ (y + v) + c := by
    rw [power_split ha, power_split hb, he, hlo]
    omega
  let k := min (x + u) (y + v)
  have hl : p ^ k ∣ a ^ (x + u) :=
    (pow_dvd_pow p (min_le_left _ _)).trans (pow_dvd_pow_of_dvd hpa _)
  have hr : p ^ k ∣ b ^ (y + v) :=
    (pow_dvd_pow p (min_le_right _ _)).trans (pow_dvd_pow_of_dvd hpb _)
  have hdiff : a ^ (x + u) - b ^ (y + v) = c := by omega
  exact hdiff ▸ Nat.dvd_sub hl hr

/-- The coprime-base case with reciprocal divisibility of the increments. -/
def H1 : Prop := ∀ a b c x y u v : ℕ,
  1 < a → 1 < b → 0 < c → 0 < x → 0 < y → 0 < u → 0 < v → a.Coprime b →
  a ^ x = b ^ y + c → increment a x u = increment b y v →
  a ^ x ∣ b ^ v - 1 → b ^ y ∣ a ^ u - 1 → (a, b, c) ∈ exceptions

/-- The noncoprime case with exact shared valuations and an exclusive prime on the first base. -/
def H2 : Prop := ∀ a b c x y u v : ℕ,
  1 < a → 1 < b → 0 < c → 0 < x → 0 < y → 0 < u → 0 < v → ¬ a.Coprime b →
  a ^ x = b ^ y + c → increment a x u = increment b y v →
  (∃ p, p.Prime ∧ p ∣ a ∧ ¬ p ∣ b) →
  (∀ p, p.Prime → p ∣ a → p ∣ b →
    x * a.factorization p = y * b.factorization p ∧ p ^ min (x + u) (y + v) ∣ c) →
  (a, b, c) ∈ exceptions

theorem ordered_collision (h1 : H1) (h2 : H2) {a b c x y X Y : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hxX : x < X) (hlo : a ^ x = b ^ y + c) (hhi : a ^ X = b ^ Y + c) :
    (a, b, c) ∈ exceptions := by
  have hyY : y < Y := by
    have hlt := Nat.pow_lt_pow_right ha hxX
    rw [hlo, hhi] at hlt
    have hmono : StrictMono (fun n : ℕ => b ^ n) := fun _ _ h => Nat.pow_lt_pow_right hb h
    exact hmono.lt_iff_lt.mp (by omega : b ^ y < b ^ Y)
  let u := X - x
  let v := Y - y
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  have hX : x + u = X := by omega
  have hY : y + v = Y := by omega
  rw [← hX, ← hY, power_split ha, power_split hb, hlo] at hhi
  have he : increment a x u = increment b y v := by omega
  by_cases hab : a.Coprime b
  · exact h1 a b c x y u v ha hb hc hx hy hu hv hab hlo he
      (gcd_reciprocal hab he).1 (gcd_reciprocal hab he).2
  · exact h2 a b c x y u v ha hb hc hx hy hu hv hab hlo he
      (exclusive_prime ha hb hc hu hv hlo he)
      (fun p hp hpa hpb => ⟨shared_valuation ha hb hu hv he hp hpa hpb,
        larger_power_dvd ha hb hlo he hpa hpb⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236211.main := by
  intro h1 h2 a b c ha hb hc hn x y X Y hx hy hX hY hlo hhi
  have he₁ : a ^ x = b ^ y + c := by
    exact_mod_cast (show (a : ℤ) ^ x = (b : ℤ) ^ y + (c : ℤ) by linarith only [hlo])
  have he₂ : a ^ X = b ^ Y + c := by
    exact_mod_cast (show (a : ℤ) ^ X = (b : ℤ) ^ Y + (c : ℤ) by linarith only [hhi])
  rcases lt_trichotomy x X with hlt | rfl | hgt
  · exact (hn (ordered_collision h1 h2 ha hb hc hx hy hlt he₁ he₂)).elim
  · have hmono : StrictMono (fun n : ℕ => b ^ n) := fun _ _ h => Nat.pow_lt_pow_right hb h
    exact ⟨rfl, hmono.injective (by omega : b ^ y = b ^ Y)⟩
  · exact (hn (ordered_collision h1 h2 ha hb hc hX hY hgt he₂ he₁)).elim

end OMA.R_oeis_a236211_R1
