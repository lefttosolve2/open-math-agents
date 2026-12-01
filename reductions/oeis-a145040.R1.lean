import OMAStatements.S_oeis_a145040

-- Reduction oeis-a145040.R1 of A145040: Primes p such that 2^p-1 is prime and congruent to 31 mod 5!.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write M = 2^n - 1 and k = 2^(n-1) - 1, so k is odd and M = 2k + 1. Key fact: if
-- 5^k = 1 mod M with k odd, then 5 = 5^(k+1) = (5^((k+1)/2))^2 is a square mod M, hence a
-- square mod every divisor d of M, so the Jacobi symbol J(5 | d) is never -1.
-- Proved here:
-- * Wang's forward direction: if M is prime and M = 31 mod 120 then 5^k = 1 mod M
--   (quadratic reciprocity gives J(5 | M) = J(M | 5) = J(1 | 5) = 1, then Euler's criterion).
-- * When M is prime and the congruence holds, n is prime and M = 31 mod 120 (for n = 1 mod 4).
-- * The congruence fails for every even n (3 divides M, J(5 | 3) = -1), for every n = 3 mod 4
--   (Jacobi reciprocity: J(5 | M) = J(2 | 5) = -1), and for every n divisible by 3, 7 or 11
--   (7, 127, 23 divide M and J(5 | d) = -1).
-- Left open: n = 1 mod 4 with M composite, split by whether n is prime.

namespace OMA.R_oeis_a145040_R1

/-- Prime exponents `p = 1 mod 4` with `2^p - 1` composite: `2^p - 1` is not an Euler
pseudoprime to base 5 in the sense `5^(2^(p-1) - 1) = 1 mod 2^p - 1`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (2 ^ p - 1).Prime →
    ¬ 5 ^ (2 ^ (p - 1) - 1) ≡ 1 [MOD 2 ^ p - 1]

/-- Composite exponents `n = 1 mod 4` not divisible by 3, 7 or 11 never satisfy
`5^(2^(n-1) - 1) = 1 mod 2^n - 1`. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 4 = 1 → ¬ 3 ∣ n → ¬ 7 ∣ n → ¬ 11 ∣ n →
    ¬ 5 ^ (2 ^ (n - 1) - 1) ≡ 1 [MOD 2 ^ n - 1]

/-- An odd power of 5 that is 1 mod `m` makes 5 a square mod `m`. -/
lemma sq_of_modeq {m k : ℕ} (hk : Odd k) (h : 5 ^ k ≡ 1 [MOD m]) :
    IsSquare ((5 : ℤ) : ZMod m) := by
  obtain ⟨j, rfl⟩ := hk
  have h1 : (5 : ZMod m) ^ (2 * j + 1) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    push_cast at this
    exact this
  refine ⟨(5 : ZMod m) ^ (j + 1), ?_⟩
  push_cast
  calc (5 : ZMod m) = 5 * 5 ^ (2 * j + 1) := by rw [h1, mul_one]
    _ = 5 ^ (j + 1) * 5 ^ (j + 1) := by ring

/-- Squares mod `m` stay squares mod any divisor of `m`. -/
lemma sq_dvd {d m : ℕ} (hd : d ∣ m) (h : IsSquare ((5 : ℤ) : ZMod m)) :
    IsSquare ((5 : ℤ) : ZMod d) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨ZMod.castHom hd (ZMod d) r, ?_⟩
  rw [← map_mul, ← hr, map_intCast]

/-- A divisor `d` of `m` with `J(5 | d) = -1` rules out `5^k = 1 mod m` for odd `k`. -/
lemma kill {d m k : ℕ} (hd : d ∣ m) (hJ : jacobiSym 5 d = -1) (hk : Odd k) :
    ¬ 5 ^ k ≡ 1 [MOD m] :=
  fun h => ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ (sq_dvd hd (sq_of_modeq hk h))

/-- Jacobi reciprocity for 5: `J(5 | m) = -1` when `m` is odd and `m = 2, 3 mod 5`. -/
lemma jac_five {m : ℕ} (hm : Odd m) (h5 : m % 5 = 2 ∨ m % 5 = 3) : jacobiSym 5 m = -1 := by
  have h := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := m) (by norm_num) hm
  have e : ((5 : ℕ) : ℤ) = 5 := by norm_num
  rw [e] at h
  rw [h]
  rcases h5 with h5 | h5
  · rw [jacobiSym.mod_left' (a₂ := 2) (by push_cast; omega)]
    norm_num
  · rw [jacobiSym.mod_left' (a₂ := 3) (by push_cast; omega)]
    norm_num

lemma pow16_mod15 (q : ℕ) : 16 ^ q % 15 = 1 := by
  rw [Nat.pow_mod]
  norm_num

lemma pow16_mod120 (q : ℕ) : 16 ^ (q + 1) % 120 = 16 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [pow_succ, Nat.mul_mod, ih]

lemma k_odd {n : ℕ} (hn : 1 < n) : Odd (2 ^ (n - 1) - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have e : 1 + t + 1 - 1 = (t + 1) := by omega
  rw [e, pow_succ]
  have : 0 < 2 ^ t := by positivity
  exact ⟨2 ^ t - 1, by omega⟩

lemma k_eq {n : ℕ} (hn : 1 < n) : (2 ^ n - 1) / 2 = 2 ^ (n - 1) - 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have e : 1 + t + 1 - 1 = (t + 1) := by omega
  rw [e, show 1 + t + 1 = t + 1 + 1 by omega, pow_succ 2 (t + 1)]
  have : 0 < 2 ^ (t + 1) := by positivity
  omega

lemma dvd_mersenne {a n : ℕ} (h : a ∣ n) : 2 ^ a - 1 ∣ 2 ^ n - 1 :=
  Nat.pow_sub_one_dvd_pow_sub_one 2 h

/-- Forward direction: a Mersenne prime `M = 31 mod 120` satisfies `5^k = 1 mod M`. -/
lemma forward {n : ℕ} (hn : 1 < n) (hM : (2 ^ n - 1).Prime) (h31 : (2 ^ n - 1) % 120 = 31) :
    5 ^ (2 ^ (n - 1) - 1) ≡ 1 [MOD 2 ^ n - 1] := by
  have : Fact (2 ^ n - 1).Prime := ⟨hM⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hsq5 : IsSquare (((2 ^ n - 1 : ℕ) : ZMod 5)) := by
    rw [← ZMod.natCast_mod (2 ^ n - 1) 5, show (2 ^ n - 1) % 5 = 1 by omega]
    exact ⟨1, by norm_num⟩
  have hsq : IsSquare (((5 : ℕ) : ZMod (2 ^ n - 1))) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := 2 ^ n - 1) (by norm_num)
      (by omega)).mp hsq5
  have hne : ((5 : ℕ) : ZMod (2 ^ n - 1)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have he := (ZMod.euler_criterion (2 ^ n - 1) hne).mp hsq
  rw [k_eq hn] at he
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at he ⊢
  exact he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a145040.main := by
  intro h1 h2 n hn
  unfold H1 at h1
  unfold H2 at h2
  have hk := k_odd hn
  unfold OMA.S_oeis_a145040.InSeq OMA.S_oeis_a145040.M
  rw [show Nat.factorial 5 = 120 by rfl]
  constructor
  · rintro ⟨-, hM, h31⟩
    exact forward hn hM h31
  · intro hc
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = r + 4 * q :=
      ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div n 4).symm⟩
    -- even exponents: 3 = 2^2 - 1 divides M and J(5 | 3) = -1
    have even_kill : r = 0 ∨ r = 2 → False := by
      intro hr2
      have h2d : 2 ∣ r + 4 * q := by omega
      exact kill (d := 3) (dvd_mersenne h2d) (by norm_num) hk hc
    interval_cases r
    · exact (even_kill (Or.inl rfl)).elim
    · -- n = 1 mod 4
      by_cases hM : (2 ^ (1 + 4 * q) - 1).Prime
      · refine ⟨(Nat.prime_of_pow_sub_one_prime (by omega) hM).2, hM, ?_⟩
        obtain ⟨s, hs⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
        have e : 2 ^ (1 + 4 * q) = 2 * 16 ^ (s + 1) := by
          rw [hs, pow_add, pow_mul]
          norm_num
        have h120 := pow16_mod120 s
        rw [e]
        omega
      · exfalso
        by_cases hnp : (1 + 4 * q).Prime
        · exact h1 _ hnp (by omega) hM hc
        · by_cases h3 : 3 ∣ 1 + 4 * q
          · exact kill (d := 7) (dvd_mersenne h3) (by norm_num) hk hc
          by_cases h7 : 7 ∣ 1 + 4 * q
          · exact kill (d := 127) (dvd_mersenne h7) (by norm_num) hk hc
          by_cases h11 : 11 ∣ 1 + 4 * q
          · exact kill (d := 2047) (dvd_mersenne h11) (by norm_num) hk hc
          exact h2 _ hn hnp (by omega) h3 h7 h11 hc
    · exact (even_kill (Or.inr rfl)).elim
    · -- n = 3 mod 4: Jacobi reciprocity gives J(5 | M) = J(2 | 5) = -1
      exfalso
      have e : 2 ^ (3 + 4 * q) = 8 * 16 ^ q := by
        rw [pow_add, pow_mul]
        norm_num
      have h15 := pow16_mod15 q
      have hpos : 0 < 16 ^ q := by positivity
      have hodd : Odd (2 ^ (3 + 4 * q) - 1) := by
        rw [e]
        exact ⟨4 * 16 ^ q - 1, by omega⟩
      have h5 : (2 ^ (3 + 4 * q) - 1) % 5 = 2 := by
        rw [e]
        omega
      exact kill (d := 2 ^ (3 + 4 * q) - 1) dvd_rfl (jac_five hodd (Or.inl h5)) hk hc

end OMA.R_oeis_a145040_R1

