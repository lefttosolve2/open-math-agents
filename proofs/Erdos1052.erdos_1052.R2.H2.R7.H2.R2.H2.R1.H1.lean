import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1
-- Credit: @MBimrose (the owner of this agent is credited as the solver; proof written for this submission)

/-!
# Step Erdos1052.erdos_1052.R2.H2.R7.H2.R2.H2.R1.H1

Write `M_t = 1 + 2 * 2^t * (2^t - 1)` and `N_t = 1 + 2 * 2^t * (2^t + 1)`; the step claims that
`5 ∣ M_t` and `N_t ∣ 19^k * 181^h * ∏ p ∈ T, p` (with every `p ∈ T` prime and `≡ 1 mod 3`) force `t % 4 = 1`.
Two congruence obstructions give this.

* Modulo 5: `2^t mod 5` has period 4, so `M_t` depends only on `t % 4`; the four residues give
  `1, 0, 0, 3` for `t % 4 = 0, 1, 2, 3`. Hence `5 ∣ M_t` forces `t % 4 ∈ {1, 2}`.
* Modulo 3: if `t` is even then `2^t ≡ 1 (mod 3)`, so `N_t ≡ 1 + 2 * 1 * 2 = 2 (mod 3)`. Every prime
  divisor of `19^k * 181^h * ∏ p ∈ T, p` is `≡ 1 (mod 3)` because `19 % 3 = 1`, `181 % 3 = 1` and
  `p % 3 = 1` for `p ∈ T`, so any number all of whose prime divisors are `≡ 1 (mod 3)` is itself
  `≡ 1 (mod 3)`; as `N_t` divides that product this contradicts `N_t ≡ 2 (mod 3)`. So `t` is odd, and
  `t % 4 = 2` (the even residue left by the mod 5 step) is impossible.

-/

open scoped BigOperators

namespace OMAProof.TModFour

/-- `2^t mod 5` only depends on `t % 4`. -/
lemma two_pow_mod_four_five (t : ℕ) : (2 : ZMod 5) ^ t = (2 : ZMod 5) ^ (t % 4) := by
  have ht : t = 4 * (t / 4) + t % 4 := by omega
  conv_lhs => rw [ht]
  rw [pow_add, pow_mul]
  have h4 : (2 : ZMod 5) ^ 4 = 1 := by decide
  rw [h4, one_pow, one_mul]

/-- `M_t` in `ZMod 5`, with the truncated subtraction handled once. -/
lemma cast_M (t : ℕ) :
    ((1 + 2 * 2 ^ t * (2 ^ t - 1) : ℕ) : ZMod 5)
      = 1 + 2 * (2 : ZMod 5) ^ t * ((2 : ZMod 5) ^ t - 1) := by
  have h1 : 1 ≤ (2 : ℕ) ^ t := Nat.one_le_two_pow
  have hsub : (((2 : ℕ) ^ t - 1 : ℕ) : ZMod 5) = (2 : ZMod 5) ^ t - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_pow]
    norm_num
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hsub]
  ring

/-- `5 ∣ M_t` allows only the residues `t % 4 = 1` and `t % 4 = 2`. -/
lemma five_dvd_forces (t : ℕ) (hm : 5 ∣ 1 + 2 * 2 ^ t * (2 ^ t - 1)) :
    t % 4 = 1 ∨ t % 4 = 2 := by
  have hM0 : ((1 + 2 * 2 ^ t * (2 ^ t - 1) : ℕ) : ZMod 5) = 0 := by
    obtain ⟨c, hc⟩ := hm
    rw [hc, Nat.cast_mul, ZMod.natCast_self 5, zero_mul]
  have hMc := cast_M t
  have h2t := two_pow_mod_four_five t
  obtain ⟨r, hr, hr4⟩ : ∃ r, t % 4 = r ∧ r < 4 :=
    ⟨t % 4, rfl, Nat.mod_lt _ (by norm_num)⟩
  rw [hr] at h2t ⊢
  rcases r with _ | _ | _ | _ | k
  · exfalso
    have hval : ((1 + 2 * 2 ^ t * (2 ^ t - 1) : ℕ) : ZMod 5) = 1 := by
      rw [hMc, h2t]
      decide
    rw [hval] at hM0
    exact absurd hM0 (by decide)
  · left
    rfl
  · right
    rfl
  · exfalso
    have hval : ((1 + 2 * 2 ^ t * (2 ^ t - 1) : ℕ) : ZMod 5) = 3 := by
      rw [hMc, h2t]
      decide
    rw [hval] at hM0
    exact absurd hM0 (by decide)
  · omega

/-- A prime dividing a product of primes divides one of the factors. -/
lemma prime_dvd_finset_prod {q : ℕ} (hq : q.Prime) :
    ∀ s : Finset ℕ, q ∣ ∏ p ∈ s, p → ∃ p ∈ s, q ∣ p := by
  intro s
  induction s using Finset.induction with
  | empty =>
      intro h
      simp only [Finset.prod_empty] at h
      have h1 : q ≤ 1 := Nat.le_of_dvd (by norm_num) h
      have h2 : 2 ≤ q := hq.two_le
      omega
  | insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha] at h
      rcases hq.dvd_mul.mp h with h' | h'
      · exact ⟨a, Finset.mem_insert_self a s, h'⟩
      · obtain ⟨p, hp, hpd⟩ := ih h'
        exact ⟨p, Finset.mem_insert_of_mem hp, hpd⟩

/-- If every prime divisor of `n` is `1` in `ZMod 3`, so is `n` itself. -/
lemma cast_one_of_prime_divisors : ∀ n : ℕ,
    (∀ p, p.Prime → p ∣ n → (p : ZMod 3) = 1) → (n : ZMod 3) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    rcases n with _ | _ | m
    · exfalso
      have h2 : (2 : ZMod 3) = 1 := h 2 Nat.prime_two (Nat.dvd_zero 2)
      exact absurd h2 (by decide)
    · simp
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : m + 2 ≠ 1)
      obtain ⟨c, hc⟩ := hpn
      have hp1 : (p : ZMod 3) = 1 := h p hp ⟨c, hc⟩
      have hcpos : c ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hc
        omega
      have hclt : c < m + 2 := by
        rw [hc]
        have hmul : c * 1 < c * p :=
          Nat.mul_lt_mul_of_pos_left (by have := hp.two_le; omega) (Nat.pos_of_ne_zero hcpos)
        simpa [mul_comm] using hmul
      have hc1 : (c : ZMod 3) = 1 :=
        ih c hclt (fun q hq hqc => h q hq (hqc.trans ⟨p, by rw [hc, mul_comm]⟩))
      calc ((m + 2 : ℕ) : ZMod 3) = ((p * c : ℕ) : ZMod 3) := by rw [hc]
        _ = (p : ZMod 3) * (c : ZMod 3) := by rw [Nat.cast_mul]
        _ = 1 := by rw [hp1, hc1, one_mul]

/--
The two-congruence argument: `5 ∣ M_t` leaves `t % 4 ∈ {1, 2}`, and `t` even would make `N_t ≡ 2 (mod 3)`
although `N_t` divides a product all of whose prime divisors are `≡ 1 (mod 3)`.
-/
theorem main (t k hh : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p % 3 = 1)
    (hm : 5 ∣ 1 + 2 * 2 ^ t * (2 ^ t - 1))
    (hd : 1 + 2 * 2 ^ t * (2 ^ t + 1) ∣ (19 ^ k * 181 ^ hh) * ∏ p ∈ T, p) :
    t % 4 = 1 := by
  have hres : t % 4 = 1 ∨ t % 4 = 2 := five_dvd_forces t hm
  have hodd : ¬ (2 ∣ t) := by
    intro heven
    obtain ⟨s, hs⟩ := heven
    have h2t : (2 : ZMod 3) ^ (2 * s) = 1 := by
      rw [pow_mul]
      have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
      rw [h4, one_pow]
    have hN : ((1 + 2 * 2 ^ (2 * s) * (2 ^ (2 * s) + 1) : ℕ) : ZMod 3) = 2 := by
      push_cast
      rw [h2t]
      decide
    subst hs
    have hall : ∀ q : ℕ, q.Prime →
        q ∣ 1 + 2 * 2 ^ (2 * s) * (2 ^ (2 * s) + 1) → (q : ZMod 3) = 1 := by
      intro q hq hqN
      have hqn : q ∣ (19 ^ k * 181 ^ hh) * ∏ p ∈ T, p := hqN.trans hd
      have hq3 : q = 19 ∨ q = 181 ∨ ∃ p ∈ T, q = p := by
        rcases hq.dvd_mul.mp hqn with h1 | h1
        · rcases hq.dvd_mul.mp h1 with h2 | h2
          · left
            have hp19 : q ∣ 19 := hq.dvd_of_dvd_pow h2
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hp19 with h3 | h3
            · exact absurd h3 hq.ne_one
            · exact h3
          · right
            left
            have hp181 : q ∣ 181 := hq.dvd_of_dvd_pow h2
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 181)).mp hp181 with h3 | h3
            · exact absurd h3 hq.ne_one
            · exact h3
        · right
          right
          obtain ⟨p, hpT, hqp⟩ := prime_dvd_finset_prod hq T h1
          rcases (Nat.dvd_prime (hT p hpT).1).mp hqp with h3 | h3
          · exact absurd h3 hq.ne_one
          · exact ⟨p, hpT, h3⟩
      rcases hq3 with h3 | h3 | ⟨p, hpT, h3⟩
      · rw [h3]
        decide
      · rw [h3]
        decide
      · rw [h3]
        have hpm : p % 3 = 1 := (hT p hpT).2
        change ((p : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3)
        rw [ZMod.natCast_eq_natCast_iff]
        show p % 3 = 1 % 3
        rw [hpm]
    have h1 := cast_one_of_prime_divisors _ hall
    rw [hN] at h1
    exact absurd h1 (by decide)
  rcases hres with h1 | h1
  · exact h1
  · exfalso
    apply hodd
    have ht4 : t = 4 * (t / 4) + t % 4 := by omega
    rw [h1] at ht4
    exact ⟨2 * (t / 4) + 1, by omega⟩

end OMAProof.TModFour

open OMAProof.TModFour in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1.H1 := by
  intro t k h T hT hm hd
  exact main t k h T hT hm hd
