import OMAStatements.S_oeis_a388012

/-!
For a number with abundancy 5/3, the odd-square reduction can be
strengthened by exact local valuations and multiplicative-order
obstructions. The divisor-sum factors supply two distinct primes
congruent to 1 modulo 5. The exponent at 3 avoids 46 divisibility
classes because the prime factors they force are already too abundant.
-/
-- Credit: @magnusbjorklof
open ArithmeticFunction Finset
namespace OMA.R_oeis_a388012_R3

-- Odd-square argument and divisor injection by @DevinWatson, adapted from PR #112765.
-- Source: https://github.com/DevinWatson/open-math-agents/blob/c09e1189c1eee73803d8be653f2f285897245e71/reductions/oeis-a388012.R1.lean
/-- For odd `q`, the sum `1 + q + … + q ^ e` has the parity of `e + 1`. -/
private theorem geom_parity {q : ℕ} (hq : q % 2 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), q ^ i) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hq, Nat.one_pow]
    omega

/-- The divisors `e * c` with `e ∣ d` show `σ(d) * c ≤ σ(d * c)`. -/
private theorem sigma_mul_le (d c : ℕ) (hd : 0 < d) (hc : 0 < c) :
    sigma 1 d * c ≤ sigma 1 (d * c) := by
  rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
  have himg : ∑ x ∈ d.divisors.image (fun e => e * c), x = ∑ e ∈ d.divisors, e * c :=
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hc h)
  rw [← himg]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  exact Nat.mem_divisors.mpr
    ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors he) c, (Nat.mul_pos hd hc).ne'⟩

/-- An odd number whose sum of divisors is odd is a perfect square. -/
private theorem sq_of_odd_sigma : ∀ n : ℕ, n % 2 = 1 → sigma 1 n % 2 = 1 → ∃ s : ℕ, n = s * s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hs
    by_cases h1 : n = 1
    · exact ⟨1, by rw [h1]⟩
    have hn0 : n ≠ 0 := by omega
    obtain ⟨q, hq, hqn⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ n :=
      ⟨n.minFac, Nat.minFac_prime h1, Nat.minFac_dvd n⟩
    obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 q hq.ne_one
    have hcop : Nat.Coprime (q ^ e) m :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).mpr hm)
    have hmul : sigma 1 (q ^ e * m) = sigma 1 (q ^ e) * sigma 1 m :=
      isMultiplicative_sigma.map_mul_of_coprime hcop
    have he : e ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hnm
      exact hm (hnm ▸ hqn)
    subst hnm
    rw [hmul] at hs
    have hodd : Odd (sigma 1 (q ^ e)) ∧ Odd (sigma 1 m) := Nat.odd_mul.mp (Nat.odd_iff.mpr hs)
    have hnodd : Odd (q ^ e) ∧ Odd m := Nat.odd_mul.mp (Nat.odd_iff.mpr hn)
    have hq2 : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h2 | h2
      · exfalso
        have h3 : 2 ∣ q ^ e * m := by
          rw [← h2]
          exact hqn
        omega
      · exact h2
    have hm1 : m % 2 = 1 := Nat.odd_iff.mp hnodd.2
    have hlt : m < q ^ e * m := by
      have h2 : 2 ≤ q ^ e :=
        calc 2 ≤ q := hq.two_le
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos (by omega)
      have h3 : 2 * m ≤ q ^ e * m := Nat.mul_le_mul_right m h2
      omega
    obtain ⟨t, ht⟩ := ih m hlt hm1 (Nat.odd_iff.mp hodd.2)
    have hpar := geom_parity hq2 e
    rw [← sigma_one_apply_prime_pow hq] at hpar
    have hs1 := Nat.odd_iff.mp hodd.1
    obtain ⟨f, hf⟩ : ∃ f : ℕ, e = f + f := ⟨e / 2, by omega⟩
    refine ⟨q ^ f * t, ?_⟩
    rw [hf, pow_add, ht]
    ring

/-- `σ(6) = 12`. -/
private theorem sigma_six : sigma 1 6 = 12 := by
  rw [sigma_one_apply]
  decide

/-- `σ(5) = 6`. -/
private theorem sigma_five : sigma 1 5 = 6 := by
  rw [sigma_one_apply]
  decide

/-- `σ(225) = 403`. -/
private theorem sigma_225 : sigma 1 225 = 403 := by
  have e : (225 : ℕ) = 3 ^ 2 * 5 ^ 2 := by norm_num
  have hcop : Nat.Coprime (3 ^ 2) (5 ^ 2) := by norm_num
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_five]
  decide

/-- Exact valuations and the two distinct prime divisors above 5. -/
def H1 : Prop := ∀ s : ℕ, s≠0 → ¬ 5 ∣ s → 3*sigma 1 (s^2)=5*s^2 →
    (∀ p t : ℕ, p.Prime → Odd p → p-1=2^t →
      (if p=3 then 1 else 0) +
        (∑ q ∈ s.primeFactors, if q ≡ 1 [MOD p] then (2*s.factorization q+1).factorization p else 0) =
      (if p=5 then 1 else 0) + 2*s.factorization p) ∧
    (∃ r ∈ s.primeFactors, r ≡ 1 [MOD 5] ∧ (2*s.factorization r+1).factorization 5=1 ∧
      (∀ q ∈ s.primeFactors, q≠r → q ≡ 1 [MOD 5] → ¬ 5 ∣ (2*s.factorization q+1)) ∧
      ∃ q ∈ s.primeFactors, q≠r ∧ q ≡ 1 [MOD 5] ∧ q ∣ (∑ i ∈ range 5, r^i))

/-- Forbidden divisors of the length of the geometric sum at 3. -/
def H2 : Prop := ∀ s : ℕ, 3 ∣ s → s≠0 → 3*sigma 1 (s^2)=5*s^2 →
    ∀ d ∈ ([15, 33, 35, 55, 115, 145, 205, 207, 483, 783, 897, 1235, 1311, 1625, 2001, 2015, 2139, 2829, 2967, 3243, 3445, 3567, 3657, 4071, 4209, 4611, 5035, 5395, 5727, 5785, 6141, 6625, 6969, 7107, 7345, 7521, 7749, 7797, 7885, 8215, 8455, 8515, 9039, 10735, 11395, 11937] : List ℕ), ¬ d ∣ 2*s.factorization 3+1

/-- The remaining odd perfect numbers with Euler factor exactly 5. -/
def H3 : Prop := ∀ s : ℕ, Odd s → 3 ∣ s → ¬ 5 ∣ s → ¬ 7 ∣ s →
    ((∀ p t : ℕ, p.Prime → Odd p → p-1=2^t →
      (if p=3 then 1 else 0) +
        (∑ q ∈ s.primeFactors, if q ≡ 1 [MOD p] then (2*s.factorization q+1).factorization p else 0) =
      (if p=5 then 1 else 0) + 2*s.factorization p) ∧
    (∃ r ∈ s.primeFactors, r ≡ 1 [MOD 5] ∧ (2*s.factorization r+1).factorization 5=1 ∧
      (∀ q ∈ s.primeFactors, q≠r → q ≡ 1 [MOD 5] → ¬ 5 ∣ (2*s.factorization q+1)) ∧
      ∃ q ∈ s.primeFactors, q≠r ∧ q ≡ 1 [MOD 5] ∧ q ∣ (∑ i ∈ range 5, r^i))) →
    (∀ d ∈ ([15, 33, 35, 55, 115, 145, 205, 207, 483, 783, 897, 1235, 1311, 1625, 2001, 2015, 2139, 2829, 2967, 3243, 3445, 3567, 3657, 4071, 4209, 4611, 5035, 5395, 5727, 5785, 6141, 6625, 6969, 7107, 7345, 7521, 7749, 7797, 7885, 8215, 8455, 8515, 9039, 10735, 11395, 11937] : List ℕ), ¬ d ∣ 2*s.factorization 3+1) →
    sigma 1 (5*s^2) ≠ 2*(5*s^2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a388012.main := by
  intro valuations orders residual hex
  obtain ⟨k, hk1, hk⟩ := hex
  -- `k` is odd
  have hodd : k % 2 = 1 := by
    by_contra hc
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k = 6 * j := ⟨k / 6, by omega⟩
    have hle := sigma_mul_le 6 j (by norm_num) (by omega)
    rw [sigma_six, ← hj] at hle
    omega
  -- so `σ(k)` is odd and `k` is a square
  have hsig : sigma 1 k % 2 = 1 := by omega
  obtain ⟨s, hs⟩ := sq_of_odd_sigma k hodd hsig
  have hs3 : 3 ∣ s := by
    have h3 : 3 ∣ s * s := by
      rw [← hs]
      omega
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h <;> exact h
  have hs2 : s % 2 = 1 := by
    by_contra hc
    obtain ⟨u, hu⟩ : ∃ u : ℕ, s = 2 * u := ⟨s / 2, by omega⟩
    have h4 : k = 2 * (u * s) := by
      rw [hs]
      nth_rewrite 1 [hu]
      ring
    omega
  have hs5 : ¬ 5 ∣ s := by
    intro h5
    obtain ⟨x, hx⟩ : ∃ x : ℕ, s = 15 * x := ⟨s / 15, by omega⟩
    have hk225 : k = 225 * (x * x) := by
      rw [hs, hx]
      ring
    have hxpos : 0 < x * x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · rw [h0] at hk225
        omega
      · exact Nat.mul_pos h0 h0
    have hle := sigma_mul_le 225 (x * x) (by norm_num) hxpos
    rw [sigma_225, ← hk225] at hle
    omega
  -- `5 * s ^ 2` is perfect
  have hk2 : k = s ^ 2 := by
    rw [hs]
    ring
  have hcop : Nat.Coprime 5 (s ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hs5)
  have hperf : sigma 1 (5 * s ^ 2) = 2 * (5 * s ^ 2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_five, ← hk2]
    omega
  have hs7 : ¬7 ∣ s := by
    intro hit
    obtain ⟨x,hx⟩ : ∃ x : ℕ, s=21*x := ⟨s/21,by omega⟩
    have d : k=441*(x*x) := by rw [hs,hx]; ring
    have pos : 0 < x*x := by by_contra! h; omega
    have lower := sigma_mul_le 441 (x*x) (by decide) pos
    have val : sigma 1 441=741 := by rw [sigma_one_apply]; decide
    rw [val,← d] at lower
    omega
  have eq : 3*sigma 1 (s^2)=5*s^2 := hk2 ▸ hk
  have nz : s≠0 := by rintro rfl; simp at hs2
  exact residual s (Nat.odd_iff.mpr hs2) hs3 hs5 hs7
    (valuations s nz hs5 eq) (orders s hs3 nz eq) hperf

end OMA.R_oeis_a388012_R3
