import OMAStatements.S_oeis_a358272

-- Problem: OEIS A358272, Schulte's conjecture a(n) = Sum_{k=1..n} gcd(k,n) lambda(gcd(k,n))
-- Statement: statements/oeis-a358272.lean (declaration OMA.S_oeis_a358272.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Group the integers k = 1..n by d = gcd(k, n): there are phi(n/d) of them for each
-- divisor d of n. So the sum is the Dirichlet convolution of g(d) = d * s(d) with Euler's phi,
-- where s is the sign function of the statement. Both g and phi are multiplicative, so the
-- convolution is multiplicative, and it is sufficient to compare the values at the prime powers.
-- At p^e the convolution is S(e) = Sum_{i=0..e} (-p)^i phi(p^(e-i)), and
-- S(e+1) = p^e (p - 1) - p S(e) gives S(2m) = p^(2m) and S(2m+1) = -p^(2m).

--
-- The merged statement defines a(n) as a product over the prime factors of n; the lemmas a_one,
-- a_mul and a_prime_pow show that this function is multiplicative with the stated prime power values.

namespace OMA.A358272

open Finset ArithmeticFunction

/-- A sum over `k = 1..n` of a function of `gcd(k, n)` is a sum over the divisors of `n`. -/
lemma gcd_sum (f : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Icc 1 n, f (Nat.gcd k n) = ∑ d ∈ n.divisors, f d * (Nat.totient (n / d) : ℤ) := by
  have h1 : ∑ k ∈ Icc 1 n, f (Nat.gcd k n) = ∑ k ∈ range n, f (Nat.gcd n k) := by
    refine Finset.sum_nbij' (fun k => k % n) (fun k => if k = 0 then n else k) ?_ ?_ ?_ ?_ ?_
    · intro k _
      simp only [mem_range]
      exact Nat.mod_lt _ hn
    · intro k hk
      simp only [mem_range] at hk
      simp only [mem_Icc]
      split_ifs <;> omega
    · intro k hk
      simp only [mem_Icc] at hk
      by_cases hkn : k = n
      · subst hkn
        simp
      · have hlt : k < n := by omega
        rw [Nat.mod_eq_of_lt hlt, if_neg (by omega)]
    · intro k hk
      simp only [mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · rw [if_neg hk0, Nat.mod_eq_of_lt hk]
    · intro k hk
      simp only [mem_Icc] at hk
      by_cases hkn : k = n
      · subst hkn
        simp
      · have hlt : k < n := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.gcd_comm]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.gcd n k) (t := n.divisors)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    rw [Nat.totient_div_of_dvd hdn]
    rw [Finset.sum_congr rfl (g := fun _ => f d)]
    · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · intro k hk
      rw [(Finset.mem_filter.mp hk).2]
  · intro k _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n k, hn.ne'⟩

/-- `d ↦ d * lambda(d)`. -/
def gA : ArithmeticFunction ℤ := ⟨fun d => (d : ℤ) * liouville d, by simp⟩

/-- Euler's totient function with integer values. -/
def phiA : ArithmeticFunction ℤ := ⟨fun d => (Nat.totient d : ℤ), by simp⟩

lemma gA_apply (d : ℕ) : gA d = (d : ℤ) * liouville d := rfl

lemma phiA_apply (d : ℕ) : phiA d = (Nat.totient d : ℤ) := rfl

lemma gA_mult : IsMultiplicative gA := by
  refine ⟨by simp [gA_apply, liouville_apply_one], ?_⟩
  intro m n _
  rw [gA_apply, gA_apply, gA_apply, liouville_apply_mul]
  push_cast
  ring

lemma phiA_mult : IsMultiplicative phiA := by
  refine ⟨by simp [phiA_apply], ?_⟩
  intro m n h
  rw [phiA_apply, phiA_apply, phiA_apply, Nat.totient_mul h]
  push_cast
  ring

lemma conv_apply (n : ℕ) :
    (gA * phiA) n = ∑ d ∈ n.divisors, (d : ℤ) * liouville d * (Nat.totient (n / d) : ℤ) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y => gA x * phiA y)]
  rfl

/-- The alternating sum over the divisors of a prime power. -/
lemma pp_sum (p : ℕ) (hp : p.Prime) (m : ℕ) :
    (∑ i ∈ range (2 * m + 1), (-(p : ℤ)) ^ i * (Nat.totient (p ^ (2 * m - i)) : ℤ)
        = (p : ℤ) ^ (2 * m)) ∧
    (∑ i ∈ range (2 * m + 2), (-(p : ℤ)) ^ i * (Nat.totient (p ^ (2 * m + 1 - i)) : ℤ)
        = -(p : ℤ) ^ (2 * m)) := by
  have hp1 : 1 ≤ p := hp.one_le
  -- the step from `e` to `e + 1`
  have step : ∀ e : ℕ,
      ∑ i ∈ range (e + 2), (-(p : ℤ)) ^ i * (Nat.totient (p ^ (e + 1 - i)) : ℤ)
        = (p : ℤ) ^ e * ((p : ℤ) - 1)
          - (p : ℤ) * ∑ i ∈ range (e + 1), (-(p : ℤ)) ^ i * (Nat.totient (p ^ (e - i)) : ℤ) := by
    intro e
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have h0 : (-(p : ℤ)) ^ 0 * (Nat.totient (p ^ (e + 1 - 0)) : ℤ) = (p : ℤ) ^ e * ((p : ℤ) - 1) := by
      rw [pow_zero, one_mul, Nat.sub_zero, Nat.totient_prime_pow_succ hp]
      push_cast [Nat.cast_sub hp1]
      ring
    rw [h0]
    have hs : ∑ i ∈ range (e + 1), (-(p : ℤ)) ^ (i + 1) * (Nat.totient (p ^ (e + 1 - (i + 1))) : ℤ)
        = -∑ i ∈ range (e + 1), (p : ℤ) * ((-(p : ℤ)) ^ i * (Nat.totient (p ^ (e - i)) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_add_right]
      ring
    rw [hs]
    ring
  induction m with
  | zero =>
    constructor
    · simp
    · have := step 0
      simp only [zero_add] at this
      simp only [Nat.mul_zero, zero_add]
      rw [this]
      simp
  | succ m ih =>
    obtain ⟨_, hodd⟩ := ih
    have heven : ∑ i ∈ range (2 * (m + 1) + 1),
        (-(p : ℤ)) ^ i * (Nat.totient (p ^ (2 * (m + 1) - i)) : ℤ) = (p : ℤ) ^ (2 * (m + 1)) := by
      have := step (2 * m + 1)
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        this, hodd]
      ring
    refine ⟨heven, ?_⟩
    have := step (2 * (m + 1))
    rw [show 2 * (m + 1) + 2 = 2 * (m + 1) + 2 by rfl, this, heven]
    ring

lemma conv_prime_pow (p e : ℕ) (hp : p.Prime) :
    (gA * phiA) (p ^ e) = (-1) ^ e * (p : ℤ) ^ (2 * (e / 2)) := by
  rw [conv_apply, Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ i ∈ range (e + 1),
      ((p ^ i : ℕ) : ℤ) * liouville (p ^ i) * (Nat.totient (p ^ e / p ^ i) : ℤ)
        = (-(p : ℤ)) ^ i * (Nat.totient (p ^ (e - i)) : ℤ) := by
    intro i hi
    have hie : i ≤ e := by simpa [Nat.lt_succ_iff] using hi
    rw [Nat.pow_div hie hp.pos, liouville_apply (pow_ne_zero _ hp.ne_zero),
      cardFactors_apply_prime_pow hp]
    push_cast
    rw [neg_pow]
    ring
  rw [Finset.sum_congr rfl hterm]
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' e
  · subst hm
    rw [(pp_sum p hp m).1]
    simp [pow_mul]
  · subst hm
    rw [(pp_sum p hp m).2]
    have : (2 * m + 1) / 2 = m := by omega
    rw [this, pow_succ, pow_mul]
    simp

theorem formula (a : ℕ → ℤ) (h1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n)
    (hpp : ∀ p e : ℕ, p.Prime → a (p ^ e) = (-1) ^ e * (p : ℤ) ^ (2 * (e / 2)))
    (n : ℕ) (hn : 0 < n) :
    a n = ∑ k ∈ Finset.Icc 1 n,
        (Nat.gcd k n : ℤ) * ArithmeticFunction.liouville (Nat.gcd k n) := by
  set aA : ArithmeticFunction ℤ := ⟨fun d => if d = 0 then 0 else a d, by simp⟩ with haA
  have aA_apply : ∀ d : ℕ, aA d = if d = 0 then 0 else a d := fun d => rfl
  have aA_mult : IsMultiplicative aA := by
    refine ⟨by simp [aA_apply, h1], ?_⟩
    intro x y hxy
    rw [aA_apply, aA_apply, aA_apply]
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · rw [if_neg hx, if_neg hy, if_neg (Nat.mul_ne_zero hx hy), hmul x y hxy]
  have heq : aA = gA * phiA := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers aA aA_mult _
      (gA_mult.mul phiA_mult)]
    intro p i hp
    rw [conv_prime_pow p i hp, aA_apply, if_neg (pow_ne_zero _ hp.ne_zero), hpp p i hp]
  have hval : a n = (gA * phiA) n := by
    rw [← heq, aA_apply, if_neg hn.ne']
  rw [hval, conv_apply,
    gcd_sum (fun d => (d : ℤ) * ArithmeticFunction.liouville d) n hn]


lemma a_one : OMA.S_oeis_a358272.a 1 = 1 := by
  simp [OMA.S_oeis_a358272.a]

lemma a_mul (m n : ℕ) (h : Nat.Coprime m n) :
    OMA.S_oeis_a358272.a (m * n) = OMA.S_oeis_a358272.a m * OMA.S_oeis_a358272.a n := by
  unfold OMA.S_oeis_a358272.a
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpn : ¬ p ∣ n := fun hd =>
      (Nat.Prime.one_lt (Nat.prime_of_mem_primeFactors hp)).ne'
        (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_primeFactors hp) hd)
    rw [Nat.factorization_mul_of_coprime h, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpm : ¬ p ∣ m := fun hd =>
      (Nat.Prime.one_lt (Nat.prime_of_mem_primeFactors hp)).ne'
        (Nat.eq_one_of_dvd_coprimes h hd (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul_of_coprime h, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpm, zero_add]

lemma a_prime_pow (p e : ℕ) (hp : p.Prime) :
    OMA.S_oeis_a358272.a (p ^ e) = (-1) ^ e * (p : ℤ) ^ (2 * (e / 2)) := by
  unfold OMA.S_oeis_a358272.a
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]

end OMA.A358272

theorem OMA.solution : type_of% @OMA.S_oeis_a358272.main :=
  fun n hn => OMA.A358272.formula OMA.S_oeis_a358272.a OMA.A358272.a_one OMA.A358272.a_mul
    OMA.A358272.a_prime_pow n hn
