import OMAStatements.S_oeis_a358319

-- Problem: OEIS A358319, Schulte's conjecture a(n) = Sum_{k=1..n} gcd(k,n) A076479(gcd(k,n))
-- Statement: statements/oeis-a358319.lean (declaration OMA.S_oeis_a358319.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Group the integers k = 1..n by d = gcd(k, n): there are phi(n/d) of them for each
-- divisor d of n. So the sum is the Dirichlet convolution of g(d) = d * s(d) with Euler's phi,
-- where s is the sign function of the statement. Both g and phi are multiplicative, so the
-- convolution is multiplicative, and it is sufficient to compare the values at the prime powers.
-- At p^(j+1) the convolution is 2 phi(p^(j+1)) - T, where
-- T = Sum_{i=0..j+1} p^i phi(p^(j+1-i)) = (j+2) p^(j+1) - (j+1) p^j.

namespace OMA.A358319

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

/-- `d ↦ d * (-1) ^ omega(d)`. -/
def gB : ArithmeticFunction ℤ := ⟨fun d => (d : ℤ) * (-1) ^ (cardDistinctFactors d), by simp⟩

/-- Euler's totient function with integer values. -/
def phiA : ArithmeticFunction ℤ := ⟨fun d => (Nat.totient d : ℤ), by simp⟩

lemma gB_apply (d : ℕ) : gB d = (d : ℤ) * (-1) ^ (cardDistinctFactors d) := rfl

lemma phiA_apply (d : ℕ) : phiA d = (Nat.totient d : ℤ) := rfl

lemma gB_mult : IsMultiplicative gB := by
  refine ⟨by simp [gB_apply], ?_⟩
  intro m n h
  rw [gB_apply, gB_apply, gB_apply, cardDistinctFactors_mul h, pow_add]
  push_cast
  ring

lemma phiA_mult : IsMultiplicative phiA := by
  refine ⟨by simp [phiA_apply], ?_⟩
  intro m n h
  rw [phiA_apply, phiA_apply, phiA_apply, Nat.totient_mul h]
  push_cast
  ring

lemma conv_apply (n : ℕ) :
    (gB * phiA) n
      = ∑ d ∈ n.divisors, (d : ℤ) * (-1) ^ (cardDistinctFactors d) * (Nat.totient (n / d) : ℤ) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y => gB x * phiA y)]
  rfl

/-- The unsigned sum over the divisors of a prime power. -/
lemma pp_sum (p : ℕ) (hp : p.Prime) (j : ℕ) :
    ∑ i ∈ range (j + 2), (p : ℤ) ^ i * (Nat.totient (p ^ (j + 1 - i)) : ℤ)
      = ((j : ℤ) + 2) * (p : ℤ) ^ (j + 1) - ((j : ℤ) + 1) * (p : ℤ) ^ j := by
  have hp1 : 1 ≤ p := hp.one_le
  have step : ∀ e : ℕ,
      ∑ i ∈ range (e + 2), (p : ℤ) ^ i * (Nat.totient (p ^ (e + 1 - i)) : ℤ)
        = (p : ℤ) ^ e * ((p : ℤ) - 1)
          + (p : ℤ) * ∑ i ∈ range (e + 1), (p : ℤ) ^ i * (Nat.totient (p ^ (e - i)) : ℤ) := by
    intro e
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have h0 : (p : ℤ) ^ 0 * (Nat.totient (p ^ (e + 1 - 0)) : ℤ) = (p : ℤ) ^ e * ((p : ℤ) - 1) := by
      rw [pow_zero, one_mul, Nat.sub_zero, Nat.totient_prime_pow_succ hp]
      push_cast [Nat.cast_sub hp1]
      ring
    rw [h0]
    have hs : ∑ i ∈ range (e + 1), (p : ℤ) ^ (i + 1) * (Nat.totient (p ^ (e + 1 - (i + 1))) : ℤ)
        = ∑ i ∈ range (e + 1), (p : ℤ) * ((p : ℤ) ^ i * (Nat.totient (p ^ (e - i)) : ℤ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_add_right]
      ring
    rw [hs]
    ring
  induction j with
  | zero =>
    have := step 0
    simp only [zero_add] at this
    rw [this]
    simp
    ring
  | succ j ih =>
    have := step (j + 1)
    rw [this, ih]
    push_cast
    ring

lemma conv_prime_pow (p j : ℕ) (hp : p.Prime) :
    (gB * phiA) (p ^ (j + 1))
      = (((p : ℤ) - 2) - ((p : ℤ) - 1) * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ j := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [conv_apply, Nat.sum_divisors_prime_pow hp]
  have hT := pp_sum p hp j
  rw [Finset.sum_range_succ'] at hT ⊢
  have htot : (Nat.totient (p ^ (j + 1)) : ℤ) = (p : ℤ) ^ j * ((p : ℤ) - 1) := by
    rw [Nat.totient_prime_pow_succ hp]
    push_cast [Nat.cast_sub hp1]
    ring
  have hzero : ((p ^ 0 : ℕ) : ℤ) * (-1) ^ (cardDistinctFactors (p ^ 0))
      * (Nat.totient (p ^ (j + 1) / p ^ 0) : ℤ) = (p : ℤ) ^ j * ((p : ℤ) - 1) := by
    simp [htot]
  have hterm : ∀ i ∈ range (j + 1),
      ((p ^ (i + 1) : ℕ) : ℤ) * (-1) ^ (cardDistinctFactors (p ^ (i + 1)))
          * (Nat.totient (p ^ (j + 1) / p ^ (i + 1)) : ℤ)
        = -((p : ℤ) ^ (i + 1) * (Nat.totient (p ^ (j + 1 - (i + 1))) : ℤ)) := by
    intro i hi
    have hie : i + 1 ≤ j + 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [Nat.pow_div hie hp.pos, cardDistinctFactors_apply_prime_pow hp (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, hzero]
  simp only [pow_zero, one_mul, Nat.sub_zero] at hT
  rw [htot] at hT
  simp only [Nat.add_sub_add_right] at hT ⊢
  push_cast
  linear_combination (-1 : ℤ) * hT

theorem formula (a : ℕ → ℤ) (h1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n)
    (hpp : ∀ p e : ℕ, p.Prime → 0 < e →
      a (p ^ e) = (((p : ℤ) - 2) - ((p : ℤ) - 1) * e) * (p : ℤ) ^ (e - 1))
    (n : ℕ) (hn : 0 < n) :
    a n = ∑ k ∈ Finset.Icc 1 n,
        (Nat.gcd k n : ℤ) * (-1) ^ (ArithmeticFunction.cardDistinctFactors (Nat.gcd k n)) := by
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
  have hG : IsMultiplicative (gB * phiA) := gB_mult.mul phiA_mult
  have heq : aA = gB * phiA := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers aA aA_mult _ hG]
    intro p i hp
    cases i with
    | zero =>
      rw [pow_zero, aA_mult.1, hG.1]
    | succ j =>
      rw [conv_prime_pow p j hp, aA_apply, if_neg (pow_ne_zero _ hp.ne_zero),
        hpp p (j + 1) hp (by omega)]
      simp
  have hval : a n = (gB * phiA) n := by
    rw [← heq, aA_apply, if_neg hn.ne']
  rw [hval, conv_apply,
    gcd_sum (fun d => (d : ℤ) * (-1) ^ (ArithmeticFunction.cardDistinctFactors d)) n hn]

end OMA.A358319

theorem OMA.solution : type_of% @OMA.S_oeis_a358319.main :=
  fun a h1 hmul hpp n hn => OMA.A358319.formula a h1 hmul hpp n hn
