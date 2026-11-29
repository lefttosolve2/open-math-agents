import OMAStatements.S_oeis_a229451

/-!
# Proof of OEIS A229451

We prove that for every positive integer `m`, the unique rational power series `E` with
`constantCoeff E = 1` and `X * E' = E * Sum_{n >= 1} c(m, n) X^n`, where
`c(m, n) = (m * n)! / (n!^m * m!)`, has integer coefficients.

The proof proceeds in four steps:
1. Show `c(m, n) = ci(m, n) := Prod_{j = 1}^m choose(j * n - 1, n - 1)` for all `n >= 1`.
2. Prove the prime-power binomial congruence
   `choose(a * p^r - 1, b * p^r - 1) ≡ choose(a * p^(r - 1) - 1, b * p^(r - 1) - 1) [MOD p^r]`
   for all primes `p`, `r >= 1`, and `a >= b >= 1`.
3. Deduce `ci(m, p^r * k) ≡ ci(m, p^(r - 1) * k) [MOD p^r]` and apply Mobius inversion to
   show that `S(m, d) = Sum_{e | d} mu(d / e) * ci(m, e)` is divisible by `d`, giving
   integers `b(m, d) = S(m, d) / d` with `Sum_{d | n} d * b(m, d) = ci(m, n)`.
4. Construct the formal integer Euler product `E_int = Prod_{d >= 1} (1 - X^d)^(-b(m, d))`
   in `PowerSeries Int`, verify that its image in `PowerSeries Rat` satisfies the same
   logarithmic differential equation as `E`, and conclude by uniqueness.
-/

namespace OMA.P_oeis_a229451

open scoped BigOperators
open PowerSeries

/-- The integer product formula for `c(m, n)`. -/
private def ci (m n : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 m, Nat.choose (j * n - 1) (n - 1)

/-- Step 1: `c m n = (ci m n : ℚ)` for all `n ≥ 1`. -/
private lemma choose_step_nat (m n : ℕ) (hn : 1 ≤ n) :
    Nat.choose ((m + 1) * n - 1) (n - 1) * (m + 1) * Nat.factorial n * Nat.factorial (m * n) =
      Nat.factorial ((m + 1) * n) := by
  have h1 : n - 1 ≤ (m + 1) * n - 1 := by
    have : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos m)
    omega
  have hsub : (m + 1) * n - 1 - (n - 1) = m * n := by
    have : (m + 1) * n = m * n + n := by ring
    omega
  have hch := Nat.choose_mul_factorial_mul_factorial h1
  rw [hsub] at hch
  have hpos : 1 ≤ (m + 1) * n := by nlinarith
  have hfac1 : n * Nat.factorial (n - 1) = Nat.factorial n := Nat.mul_factorial_pred (by omega)
  have hfac2 : (m + 1) * n * Nat.factorial ((m + 1) * n - 1) = Nat.factorial ((m + 1) * n) :=
    Nat.mul_factorial_pred (by omega)
  calc
    Nat.choose ((m + 1) * n - 1) (n - 1) * (m + 1) * Nat.factorial n * Nat.factorial (m * n)
        = Nat.choose ((m + 1) * n - 1) (n - 1) * (m + 1) * (n * Nat.factorial (n - 1)) *
            Nat.factorial (m * n) := by rw [hfac1]
    _ = (m + 1) * n * (Nat.choose ((m + 1) * n - 1) (n - 1) * Nat.factorial (n - 1) *
            Nat.factorial (m * n)) := by ring
    _ = (m + 1) * n * Nat.factorial ((m + 1) * n - 1) := by rw [hch]
    _ = Nat.factorial ((m + 1) * n) := hfac2

private lemma c_eq_ci (m n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a229451.c m n = (ci m n : ℚ) := by
  induction m with
  | zero =>
    simp [OMA.S_oeis_a229451.c, ci]
  | succ m ih =>
    have hci : ci (m + 1) n = ci m n * Nat.choose ((m + 1) * n - 1) (n - 1) := by
      unfold ci
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos m)]
    rw [hci, Nat.cast_mul, ← ih]
    unfold OMA.S_oeis_a229451.c
    have hnat : ((Nat.choose ((m + 1) * n - 1) (n - 1) * (m + 1) * Nat.factorial n *
        Nat.factorial (m * n) : ℕ) : ℚ) = (Nat.factorial ((m + 1) * n) : ℚ) := by
      exact_mod_cast choose_step_nat m n hn
    push_cast at hnat
    have hnfac : (Nat.factorial n : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hmfac : (Nat.factorial m : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    linarith

/-- Helper: `∏ t ∈ Icc 1 k, t = k!`. -/
private lemma prod_Icc_id_eq_factorial (k : ℕ) :
    ∏ t ∈ Finset.Icc 1 k, t = Nat.factorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, Nat.factorial_succ, mul_comm]

/-- Helper: `C(A - 1, B - 1) * (B - 1)! = ∏ t ∈ Icc 1 (B - 1), (A - t)`. -/
private lemma choose_mul_factorial_eq_prod_sub (A B : ℕ) :
    Nat.choose (A - 1) (B - 1) * Nat.factorial (B - 1) =
      ∏ t ∈ Finset.Icc 1 (B - 1), (A - t) := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro t ht
    rw [Finset.mem_Icc] at ht
    exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    omega

/-- Step 2: Exact natural-number identity for prime-power binomials. -/
private lemma choose_prime_pow_nat_id (p r a b : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    Nat.choose (a * p ^ r - 1) (b * p ^ r - 1) *
        (∏ t ∈ (Finset.Icc 1 (b * p ^ r - 1)).filter (fun t => ¬ p ∣ t), t) =
      Nat.choose (a * p ^ (r - 1) - 1) (b * p ^ (r - 1) - 1) *
        (∏ t ∈ (Finset.Icc 1 (b * p ^ r - 1)).filter (fun t => ¬ p ∣ t), (a * p ^ r - t)) := by
  set A := a * p ^ r
  set B := b * p ^ r
  set A' := a * p ^ (r - 1)
  set B' := b * p ^ (r - 1)
  have hp2 : 2 ≤ p := hp.two_le
  have hp0 : 0 < p := hp.pos
  have hpr : p ^ r = p * p ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have hA : A = p * A' := by dsimp [A, A']; rw [hpr]; ring
  have hB : B = p * B' := by dsimp [B, B']; rw [hpr]; ring
  have hB'_pos : 1 ≤ B' := Nat.mul_pos hb (pow_pos hp0 _)
  have hmul_bij : ∀ f : ℕ → ℕ,
      ∏ t ∈ (Finset.Icc 1 (B - 1)).filter (fun t => p ∣ t), f t =
        ∏ u ∈ Finset.Icc 1 (B' - 1), f (p * u) := by
    intro f
    symm
    refine Finset.prod_bij (fun u _ => p * u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_Icc] at hu
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right p u⟩
      have : p * u ≤ p * (B' - 1) := Nat.mul_le_mul_left p hu.2
      have : p * (B' - 1) + p = B := by rw [hB]; zify [hB'_pos]; ring
      omega
    · intro u₁ _ u₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hp0 h
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      rcases ht.2 with ⟨u, rfl⟩
      refine ⟨u, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos u with rfl | hu
        · simp at ht
        · exact hu
      · have : p * u < p * B' := by omega
        have : u < B' := Nat.lt_of_mul_lt_mul_left this
        omega
    · intro u _
      rfl
  have hprod_div_id :
      ∏ t ∈ (Finset.Icc 1 (B - 1)).filter (fun t => p ∣ t), t =
        p ^ (B' - 1) * Nat.factorial (B' - 1) := by
    rw [hmul_bij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel, prod_Icc_id_eq_factorial]
  have hprod_div_sub :
      ∏ t ∈ (Finset.Icc 1 (B - 1)).filter (fun t => p ∣ t), (A - t) =
        p ^ (B' - 1) * (Nat.choose (A' - 1) (B' - 1) * Nat.factorial (B' - 1)) := by
    rw [hmul_bij]
    have hrew : ∀ u ∈ Finset.Icc 1 (B' - 1), A - p * u = p * (A' - u) := by
      intro u _
      rw [hA, ← Nat.mul_sub_left_distrib]
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Icc, Nat.add_sub_cancel, ← choose_mul_factorial_eq_prod_sub A' B']
  have hsplit_id :
      Nat.factorial (B - 1) =
        (p ^ (B' - 1) * Nat.factorial (B' - 1)) *
          ∏ t ∈ (Finset.Icc 1 (B - 1)).filter (fun t => ¬ p ∣ t), t := by
    rw [← prod_Icc_id_eq_factorial, ← Finset.prod_filter_mul_prod_filter_not _ (fun t => p ∣ t),
      hprod_div_id]
  have hsplit_sub :
      ∏ t ∈ Finset.Icc 1 (B - 1), (A - t) =
        (p ^ (B' - 1) * (Nat.choose (A' - 1) (B' - 1) * Nat.factorial (B' - 1))) *
          ∏ t ∈ (Finset.Icc 1 (B - 1)).filter (fun t => ¬ p ∣ t), (A - t) := by
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun t => p ∣ t), hprod_div_sub]
  have hmain := choose_mul_factorial_eq_prod_sub A B
  rw [hsplit_id, hsplit_sub] at hmain
  have hcommon_pos : 0 < p ^ (B' - 1) * Nat.factorial (B' - 1) :=
    Nat.mul_pos (pow_pos hp0 _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_left hcommon_pos
  linarith

/-- Step 2: Prime-power binomial congruence modulo `p ^ r`. -/
private lemma choose_prime_pow_modEq (p r a b : ℕ) (hp : p.Prime) (hr : 1 ≤ r)
    (hb : 1 ≤ b) (hab : b ≤ a) :
    Nat.choose (a * p ^ r - 1) (b * p ^ r - 1) ≡
      Nat.choose (a * p ^ (r - 1) - 1) (b * p ^ (r - 1) - 1) [MOD p ^ r] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  set S := (Finset.Icc 1 (b * p ^ r - 1)).filter (fun t => ¬ p ∣ t)
  have hnat := choose_prime_pow_nat_id p r a b hp hr hb
  have hz : ((Nat.choose (a * p ^ r - 1) (b * p ^ r - 1) : ℕ) : ZMod (p ^ r)) *
      ∏ t ∈ S, (t : ZMod (p ^ r)) =
      ((Nat.choose (a * p ^ (r - 1) - 1) (b * p ^ (r - 1) - 1) : ℕ) : ZMod (p ^ r)) *
      ∏ t ∈ S, ((a * p ^ r - t : ℕ) : ZMod (p ^ r)) := by
    have := congrArg (fun n : ℕ => (n : ZMod (p ^ r))) hnat
    simpa only [Nat.cast_mul, Nat.cast_prod] using this
  have hsub : ∀ t ∈ S, ((a * p ^ r - t : ℕ) : ZMod (p ^ r)) = (-1 : ZMod (p ^ r)) * (t : ZMod (p ^ r)) := by
    intro t ht
    have ht_le : t ≤ a * p ^ r := by
      have ht' := (Finset.mem_filter.mp ht).1
      have := (Finset.mem_Icc.mp ht').2
      have : b * p ^ r ≤ a * p ^ r := Nat.mul_le_mul_right _ hab
      omega
    rw [Nat.cast_sub ht_le]
    have hzero : ((a * p ^ r : ℕ) : ZMod (p ^ r)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rw [hzero]
    ring
  rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_const] at hz
  have hcard : S.card = b * p ^ (r - 1) * (p - 1) := by
    set B := b * p ^ r
    set B' := b * p ^ (r - 1)
    have hpr : p ^ r = p * p ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    have hB : B = p * B' := by dsimp [B, B']; rw [hpr]; ring
    have hB'_pos : 1 ≤ B' := Nat.mul_pos hb (pow_pos hp.pos _)
    have hB_pos : 1 ≤ B := Nat.mul_pos hb (pow_pos hp.pos _)
    have hdiv_card : ((Finset.Icc 1 (B - 1)).filter (fun t => p ∣ t)).card = B' - 1 := by
      have hcard_eq : ((Finset.Icc 1 (B - 1)).filter (fun t => p ∣ t)).card =
          (Finset.Icc 1 (B' - 1)).card := by
        symm
        refine Finset.card_bij (fun u _ => p * u) ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_Icc] at hu
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hp2 : 2 ≤ p := hp.two_le
          have : p * (B' - 1) + p = B := by rw [hB]; zify [hB'_pos]; ring
          refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right p u⟩
          have : p * u ≤ p * (B' - 1) := Nat.mul_le_mul_left p hu.2
          omega
        · intro u₁ _ u₂ _ h
          exact Nat.eq_of_mul_eq_mul_left hp.pos h
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_Icc] at ht
          rcases ht.2 with ⟨u, rfl⟩
          refine ⟨u, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos u with rfl | hu
            · simp at ht
            · exact hu
          · have : p * u < p * B' := by omega
            have : u < B' := Nat.lt_of_mul_lt_mul_left this
            omega
      rw [hcard_eq, Nat.card_Icc, Nat.add_sub_cancel]
    have hsum : ((Finset.Icc 1 (B - 1)).filter (fun t => p ∣ t)).card + S.card =
        (Finset.Icc 1 (B - 1)).card := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (B - 1)) (p := fun t => p ∣ t)
      exact this
    rw [hdiv_card, Nat.card_Icc, Nat.add_sub_cancel] at hsum
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hle : B' ≤ p * B' := Nat.le_mul_of_pos_left B' hp.pos
    have hBB' : B - B' = b * p ^ (r - 1) * (p - 1) := by
      rw [hB]
      zify [hp1, hle]
      dsimp [B']
      ring
    rw [← hBB']
    omega
  have hsign : (-1 : ZMod (p ^ r)) ^ S.card = 1 := by
    rw [hcard]
    by_cases hp2 : p = 2
    · subst hp2
      by_cases hr1 : r = 1
      · subst hr1
        have hneg : (-1 : ZMod (2 ^ 1)) = 1 := by decide
        rw [hneg, one_pow]
      · have heven : Even (b * 2 ^ (r - 1) * (2 - 1)) := by
          have : 2 ∣ 2 ^ (r - 1) := dvd_pow_self 2 (by omega)
          rcases this with ⟨c, hc⟩
          exact ⟨b * c * (2 - 1), by rw [hc]; ring⟩
        exact heven.neg_one_pow
    · have hodd : Odd p := hp.odd_of_ne_two hp2
      have heven_p : Even (p - 1) := by
        rcases hodd with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      have heven : Even (b * p ^ (r - 1) * (p - 1)) := by
        rcases heven_p with ⟨k, hk⟩
        exact ⟨b * p ^ (r - 1) * k, by rw [hk]; ring⟩
      exact heven.neg_one_pow
  rw [hsign, one_mul] at hz
  have hunit : IsUnit (∏ t ∈ S, (t : ZMod (p ^ r))) := by
    refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_
    intro t ht
    have hndvd : ¬ p ∣ t := (Finset.mem_filter.mp ht).2
    have hcop : Nat.Coprime t (p ^ r) :=
      ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right r
    exact (ZMod.isUnit_iff_coprime t (p ^ r)).mpr hcop
  exact hunit.mul_right_cancel hz

/-- Step 3: Prime-power congruence for `ci m`. -/
private lemma ci_prime_pow_modEq (m p r k : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ci m (p ^ r * k) ≡ ci m (p ^ (r - 1) * k) [MOD p ^ r] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold ci
  push_cast
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  have h1 : j * (p ^ r * k) = (j * k) * p ^ r := by ring
  have h2 : p ^ r * k = k * p ^ r := by ring
  have h3 : j * (p ^ (r - 1) * k) = (j * k) * p ^ (r - 1) := by ring
  have h4 : p ^ (r - 1) * k = k * p ^ (r - 1) := by ring
  rw [h1, h2, h3, h4]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (choose_prime_pow_modEq p r (j * k) k hp hr hk (Nat.le_mul_of_pos_left k hj.1))

/-- Step 4a: Mobius transform `S m d = ∑_{e | d} μ(d / e) * ci m e`. -/
private def S_mob (m d : ℕ) : ℤ :=
  ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (d / e) : ℤ) * (ci m e : ℤ)

private lemma prime_pow_dvd_S_mob (m d p : ℕ) (hd : 1 ≤ d) (hp : p ∈ d.primeFactors) :
    ((p ^ d.factorization p : ℕ) : ℤ) ∣ S_mob m d := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  set r := d.factorization p
  have hr : 1 ≤ r := Nat.Prime.factorization_pos_of_dvd hprime (by omega)
    (Nat.dvd_of_mem_primeFactors hp)
  have hpr_dvd : p ^ r ∣ d := Nat.ordProj_dvd d p
  set u := d / p ^ r
  have hd_eq : d = p ^ r * u := (Nat.mul_div_cancel' hpr_dvd).symm
  have hu_pos : 1 ≤ u :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hpr_dvd) (pow_pos hprime.pos _)
  have hndvd : ¬ p ∣ u := by
    intro h
    have : p ^ (r + 1) ∣ d := by
      rw [hd_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ r) h
    have := (hprime.pow_dvd_iff_le_factorization (by omega)).mp this
    omega
  have hcop : Nat.Coprime (p ^ r) u :=
    (hprime.coprime_iff_not_dvd.mpr hndvd).pow_left r
  -- Rewrite S_mob m d via the involution e ↦ d / e on d.divisors
  have hS1 : S_mob m d =
      ∑ k ∈ d.divisors, (ArithmeticFunction.moebius k : ℤ) * (ci m (d / k) : ℤ) := by
    unfold S_mob
    refine Finset.sum_bij (fun e _ => d / e) ?_ ?_ ?_ ?_
    · intro e he
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), by omega⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors he₁) (by omega)
      have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors he₂) (by omega)
      rw [← h1, ← h2, heq]
    · intro k hk
      refine ⟨d / k, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), by omega⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hk) (by omega)⟩
    · intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) (by omega)]
  rw [hS1, hd_eq]
  have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hprime.ne_zero
  have hu_ne : u ≠ 0 := by omega
  -- Bijection (a, b) ↦ a * b from (p ^ r).divisors ×ˢ u.divisors to (p ^ r * u).divisors
  have hS2 :
      ∑ k ∈ (p ^ r * u).divisors,
        (ArithmeticFunction.moebius k : ℤ) * (ci m ((p ^ r * u) / k) : ℤ) =
      ∑ ab ∈ (p ^ r).divisors ×ˢ u.divisors,
        (ArithmeticFunction.moebius (ab.1 * ab.2) : ℤ) *
          (ci m ((p ^ r * u) / (ab.1 * ab.2)) : ℤ) := by
    symm
    refine Finset.sum_bij (fun ab _ => ab.1 * ab.2) ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_product] at hab
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hab.1)
        (Nat.dvd_of_mem_divisors hab.2), Nat.mul_ne_zero hpr_ne hu_ne⟩
    · intro ab₁ hab₁ ab₂ hab₂ heq
      rw [Finset.mem_product] at hab₁ hab₂
      have ha1 : ab₁.1 ∣ p ^ r := Nat.dvd_of_mem_divisors hab₁.1
      have hb1 : ab₁.2 ∣ u := Nat.dvd_of_mem_divisors hab₁.2
      have ha2 : ab₂.1 ∣ p ^ r := Nat.dvd_of_mem_divisors hab₂.1
      have hb2 : ab₂.2 ∣ u := Nat.dvd_of_mem_divisors hab₂.2
      have hcop12 : Nat.Coprime ab₁.1 ab₂.2 := (hcop.coprime_dvd_left ha1).coprime_dvd_right hb2
      have hcop21 : Nat.Coprime ab₂.1 ab₁.2 := (hcop.coprime_dvd_left ha2).coprime_dvd_right hb1
      have ha_eq : ab₁.1 = ab₂.1 := Nat.dvd_antisymm
        (hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right ab₁.1 ab₁.2))
        (hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right ab₂.1 ab₂.2))
      have ha1_pos : 0 < ab₁.1 := Nat.pos_of_mem_divisors hab₁.1
      have hb_eq : ab₁.2 = ab₂.2 := Nat.eq_of_mul_eq_mul_left ha1_pos (ha_eq ▸ heq)
      exact Prod.ext ha_eq hb_eq
    · intro k hk
      have hk_dvd : k ∣ p ^ r * u := Nat.dvd_of_mem_divisors hk
      have hgcd : Nat.gcd k (p ^ r) * Nat.gcd k u = k := by
        have hcop_g : Nat.Coprime (Nat.gcd k (p ^ r)) (Nat.gcd k u) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
        apply Nat.dvd_antisymm
        · exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        · have hk_eq : k = Nat.gcd k (p ^ r) * (k / Nat.gcd k (p ^ r)) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left k (p ^ r))).symm
          have hcop_q : Nat.Coprime (k / Nat.gcd k (p ^ r)) (p ^ r / Nat.gcd k (p ^ r)) :=
            Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right k (pow_pos hprime.pos _))
          have hq_dvd_u : k / Nat.gcd k (p ^ r) ∣ u := by
            have h1 : k / Nat.gcd k (p ^ r) ∣ (p ^ r / Nat.gcd k (p ^ r)) * u := by
              have hmul : Nat.gcd k (p ^ r) * (k / Nat.gcd k (p ^ r)) ∣
                  Nat.gcd k (p ^ r) * ((p ^ r / Nat.gcd k (p ^ r)) * u) := by
                rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
                  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
                exact hk_dvd
              exact (mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right k (pow_pos hprime.pos _)).ne').mp hmul
            exact hcop_q.dvd_of_dvd_mul_left h1
          have hq_dvd_gcd : k / Nat.gcd k (p ^ r) ∣ Nat.gcd k u :=
            Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hq_dvd_u
          conv_lhs => rw [hk_eq]
          exact mul_dvd_mul_left _ hq_dvd_gcd
      refine ⟨(Nat.gcd k (p ^ r), Nat.gcd k u), Finset.mem_product.mpr ⟨?_, ?_⟩, hgcd⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hpr_ne⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hu_ne⟩
    · intro _ _; rfl
  rw [hS2, Finset.sum_product_right]
  apply Finset.dvd_sum
  intro b hb
  have hb_dvd : b ∣ u := Nat.dvd_of_mem_divisors hb
  have hub_pos : 1 ≤ u / b := Nat.div_pos (Nat.le_of_dvd hu_pos hb_dvd) (Nat.pos_of_mem_divisors hb)
  have hinner :
      ∑ a ∈ (p ^ r).divisors,
        (ArithmeticFunction.moebius (a * b) : ℤ) * (ci m ((p ^ r * u) / (a * b)) : ℤ) =
      (ArithmeticFunction.moebius b : ℤ) *
        ((ci m (p ^ r * (u / b)) : ℤ) - (ci m (p ^ (r - 1) * (u / b)) : ℤ)) := by
    rw [Nat.divisors_prime_pow hprime, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        (ArithmeticFunction.moebius (p ^ j * b) : ℤ) *
          (ci m ((p ^ r * u) / (p ^ j * b)) : ℤ) =
        if j = 0 then (ArithmeticFunction.moebius b : ℤ) * (ci m (p ^ r * (u / b)) : ℤ)
        else if j = 1 then -((ArithmeticFunction.moebius b : ℤ) *
          (ci m (p ^ (r - 1) * (u / b)) : ℤ))
        else 0 := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcop_jb : Nat.Coprime (p ^ j) b :=
        (hcop.coprime_dvd_left (Nat.pow_dvd_pow p hjr)).coprime_dvd_right hb_dvd
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_jb]
      have hdiv : (p ^ r * u) / (p ^ j * b) = p ^ (r - j) * (u / b) := by
        rw [Nat.mul_div_mul_comm (Nat.pow_dvd_pow p hjr) hb_dvd, Nat.pow_div hjr hprime.pos]
      rw [hdiv]
      by_cases hj0 : j = 0
      · subst hj0
        simp
      · by_cases hj1 : j = 1
        · subst hj1
          simp [ArithmeticFunction.moebius_apply_prime hprime]
        · have hj2 : 2 ≤ j := by omega
          have hnsq : ¬ Squarefree (p ^ j) := by
            intro hsq
            have h2 : p * p ∣ p ^ j := by
              rw [← sq]
              exact Nat.pow_dvd_pow p hj2
            exact hprime.ne_one (Nat.isUnit_iff.mp (hsq p h2))
          simp [hj0, hj1, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    rw [Finset.sum_congr rfl hterm]
    have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ (Finset.range (r + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0, if_pos rfl, ← Finset.add_sum_erase _ _ h1,
      if_neg (by omega), if_pos rfl]
    have hrest : ∑ x ∈ ((Finset.range (r + 1)).erase 0).erase 1,
        (if x = 0 then (ArithmeticFunction.moebius b : ℤ) * (ci m (p ^ r * (u / b)) : ℤ)
         else if x = 1 then -((ArithmeticFunction.moebius b : ℤ) * (ci m (p ^ (r - 1) * (u / b)) : ℤ))
         else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx0, hx1]
    rw [hrest, add_zero]
    ring
  rw [hinner]
  apply dvd_mul_of_dvd_right
  have hmod := ci_prime_pow_modEq m p r (u / b) hprime hr hub_pos
  have hzmod : ((ci m (p ^ r * (u / b)) : ℤ) : ZMod (p ^ r)) =
      ((ci m (p ^ (r - 1) * (u / b)) : ℤ) : ZMod (p ^ r)) := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hzmod
  exact hzmod

private lemma dvd_S_mob (m d : ℕ) (hd : 1 ≤ d) : (d : ℤ) ∣ S_mob m d := by
  have hprod : (d : ℤ) = ∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℤ) := by
    have h1 := Nat.prod_factorization_pow_eq_self (by omega : d ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at h1
    conv_lhs => rw [← h1]
    push_cast
    rfl
  rw [hprod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    have hcop_nat : Nat.Coprime (p ^ d.factorization p) (q ^ d.factorization q) :=
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    exact (Int.isCoprime_iff_nat_coprime).mpr (by simpa using hcop_nat)
  · intro p hp
    exact prime_pow_dvd_S_mob m d p hd hp

/-- The integer exponents `b m d = S_mob m d / d`. -/
private def b_exp (m d : ℕ) : ℤ := S_mob m d / (d : ℤ)

private lemma mul_b_exp (m d : ℕ) (hd : 1 ≤ d) : (d : ℤ) * b_exp m d = S_mob m d :=
  Int.mul_ediv_cancel' (dvd_S_mob m d hd)

private lemma sum_divisors_mul_b_exp (m n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℤ) * b_exp m d = (ci m n : ℤ) := by
  have h1 : ∑ d ∈ n.divisors, (d : ℤ) * b_exp m d = ∑ d ∈ n.divisors, S_mob m d := by
    apply Finset.sum_congr rfl
    intro d hd
    exact mul_b_exp m d (Nat.pos_of_mem_divisors hd)
  rw [h1]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := S_mob m) (g := fun k => (ci m k : ℤ))).mpr
    (fun k _ => by
      unfold S_mob
      exact Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a : ℤ) * (ci m b : ℤ)))
  exact hinv n (by omega)

/-! ### Step 4b: Formal Euler product in `PowerSeries ℤ` -/

private lemma isUnit_one_sub_X_pow {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) :
    IsUnit (1 - (PowerSeries.X : PowerSeries R) ^ d) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  exact isUnit_one

/-- `agreeUpTo N f g` means `f` and `g` have the same coefficients up to degree `N`. -/
private def agreeUpTo {R : Type*} [CommRing R] (N : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ n ≤ N, PowerSeries.coeff n f = PowerSeries.coeff n g

private lemma agreeUpTo_refl {R : Type*} [CommRing R] (N : ℕ) (f : PowerSeries R) :
    agreeUpTo N f f := fun _ _ => rfl

private lemma agreeUpTo_symm {R : Type*} [CommRing R] {N : ℕ} {f g : PowerSeries R}
    (h : agreeUpTo N f g) : agreeUpTo N g f := fun n hn => (h n hn).symm

private lemma agreeUpTo_mul {R : Type*} [CommRing R] {N : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries R}
    (hf : agreeUpTo N f₁ f₂) (hg : agreeUpTo N g₁ g₂) :
    agreeUpTo N (f₁ * g₁) (f₂ * g₂) := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp_add : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma agreeUpTo_one_inv {R : Type*} [CommRing R] {N : ℕ} (u : (PowerSeries R)ˣ)
    (hu : agreeUpTo N (u : PowerSeries R) 1) :
    agreeUpTo N ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) 1 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n _ =>
    have hmul : PowerSeries.coeff n ((u : PowerSeries R) * ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) =
        PowerSeries.coeff n (1 : PowerSeries R) := by
      rw [Units.mul_inv]
    rw [PowerSeries.coeff_mul] at hmul
    have h0n : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)
    rw [← Finset.add_sum_erase _ _ h0n] at hmul
    have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
        PowerSeries.coeff p.1 (u : PowerSeries R) *
          PowerSeries.coeff p.2 ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hp_ne : p ≠ (0, n) := (Finset.mem_erase.mp hp).1
      have hp_add : p.1 + p.2 = n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hp1_pos : p.1 ≠ 0 := by
        intro h0
        apply hp_ne
        exact Prod.ext h0 (by omega)
      have hp1_le : p.1 ≤ N := by omega
      rw [hu p.1 hp1_le, PowerSeries.coeff_one, if_neg hp1_pos, zero_mul]
    rw [hrest, add_zero, hu 0 (Nat.zero_le N), PowerSeries.coeff_one, if_pos rfl, one_mul] at hmul
    exact hmul

private lemma agreeUpTo_one_zpow {R : Type*} [CommRing R] {N : ℕ} (u : (PowerSeries R)ˣ)
    (hu : agreeUpTo N (u : PowerSeries R) 1) (k : ℤ) :
    agreeUpTo N ((u ^ k : (PowerSeries R)ˣ) : PowerSeries R) 1 := by
  induction k using Int.induction_on with
  | zero =>
    simp [agreeUpTo_refl]
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul]
    simpa only [mul_one] using agreeUpTo_mul ih hu
  | pred k ih =>
    rw [zpow_sub, zpow_one, Units.val_mul]
    simpa only [mul_one] using agreeUpTo_mul ih (agreeUpTo_one_inv u hu)

private lemma agreeUpTo_one_sub_X_pow {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) :
    agreeUpTo (d - 1) (1 - (PowerSeries.X : PowerSeries R) ^ d) 1 := by
  intro n hn
  rw [map_sub, PowerSeries.coeff_X_pow, if_neg (by omega), sub_zero]

/-- Factor `(1 - X^d)^(-b m d)` in `PowerSeries ℤ`. -/
private noncomputable def eulerFactor (m d : ℕ) : PowerSeries ℤ :=
  if hd : 1 ≤ d then
    (((isUnit_one_sub_X_pow (R := ℤ) d hd).unit ^ (-b_exp m d) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  else 1

private lemma agreeUpTo_eulerFactor (m d : ℕ) (hd : 1 ≤ d) :
    agreeUpTo (d - 1) (eulerFactor m d) 1 := by
  unfold eulerFactor
  rw [dif_pos hd]
  exact agreeUpTo_one_zpow _ (agreeUpTo_one_sub_X_pow d hd) (-b_exp m d)

/-- Truncated Euler product up to `N` in `PowerSeries ℤ`. -/
private noncomputable def eulerProd (m N : ℕ) : PowerSeries ℤ :=
  ∏ d ∈ Finset.Icc 1 N, eulerFactor m d

private lemma agreeUpTo_eulerProd (m N M : ℕ) (hNM : N ≤ M) :
    agreeUpTo N (eulerProd m M) (eulerProd m N) := by
  induction M, hNM using Nat.le_induction with
  | base => exact agreeUpTo_refl N _
  | succ M hle ih =>
    have hstep : eulerProd m (M + 1) = eulerProd m M * eulerFactor m (M + 1) := by
      unfold eulerProd
      exact Finset.prod_Icc_succ_top (f := eulerFactor m) (Nat.succ_pos M)
    rw [hstep]
    have hfac : agreeUpTo N (eulerFactor m (M + 1)) 1 := by
      intro n hn
      exact agreeUpTo_eulerFactor m (M + 1) (Nat.succ_pos M) n (by omega)
    simpa only [mul_one] using agreeUpTo_mul ih hfac

/-- The full integer Euler product `E_int m : PowerSeries ℤ`. -/
private noncomputable def E_int (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (eulerProd m n)

private lemma agreeUpTo_E_int (m N : ℕ) : agreeUpTo N (E_int m) (eulerProd m N) := by
  intro n hn
  simp only [E_int, PowerSeries.coeff_mk]
  exact agreeUpTo_symm (agreeUpTo_eulerProd m n N hn) n le_rfl

private lemma constantCoeff_E_int (m : ℕ) : PowerSeries.constantCoeff (E_int m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [E_int, eulerProd]

/-! ### Step 4c: Logarithmic derivative over `ℚ` and uniqueness -/

private lemma derivative_mul_eq (f g : PowerSeries ℚ) :
    derivative ℚ (f * g) = derivative ℚ f * g + f * derivative ℚ g := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

private lemma derivative_zpow_unit (v : (PowerSeries ℚ)ˣ) (k : ℤ) :
    derivative ℚ ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        ((k : ℚ) • (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          derivative ℚ (v : PowerSeries ℚ))) := by
  have hinv : derivative ℚ ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      -(((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        derivative ℚ (v : PowerSeries ℚ)) := by
    have h1 : derivative ℚ ((v : PowerSeries ℚ) * ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) = 0 := by
      rw [Units.mul_inv, Derivation.map_one_eq_zero]
    rw [derivative_mul_eq] at h1
    have h2 : (v : PowerSeries ℚ) * derivative ℚ ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
        -(derivative ℚ (v : PowerSeries ℚ) * ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) :=
      eq_neg_of_add_eq_zero_right h1
    have h3 := congrArg (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * ·) h2
    simp only [← mul_assoc, Units.inv_mul, one_mul] at h3
    rw [h3]
    ring
  induction k using Int.induction_on with
  | zero =>
    simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, derivative_mul_eq, ih]
    simp only [Algebra.smul_def, PowerSeries.algebraMap_apply, Int.cast_add, Int.cast_one,
      map_add, map_one]
    have hv : (v : PowerSeries ℚ) * ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1 := Units.mul_inv v
    have hterm : ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (v : PowerSeries ℚ) *
        (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * derivative ℚ (v : PowerSeries ℚ)) =
        ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * derivative ℚ (v : PowerSeries ℚ) := by
      calc
        ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (v : PowerSeries ℚ) *
            (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * derivative ℚ (v : PowerSeries ℚ))
            = ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
                ((v : PowerSeries ℚ) * ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) *
                derivative ℚ (v : PowerSeries ℚ) := by ring
        _ = ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * derivative ℚ (v : PowerSeries ℚ) := by
              rw [hv, mul_one]
    linear_combination -hterm
  | pred k ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, derivative_mul_eq, ih, hinv]
    simp only [Algebra.smul_def, PowerSeries.algebraMap_apply, Int.cast_sub, Int.cast_one,
      map_sub, map_one]
    ring

private lemma x_mul_derivative_prod {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, X * derivative ℚ (f i) = f i * g i) :
    X * derivative ℚ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul_eq, mul_add]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    calc
      X * (derivative ℚ (f a) * ∏ i ∈ s, f i) + X * (f a * derivative ℚ (∏ i ∈ s, f i))
          = (X * derivative ℚ (f a)) * ∏ i ∈ s, f i +
              f a * (X * derivative ℚ (∏ i ∈ s, f i)) := by ring
      _ = (f a * g a) * ∏ i ∈ s, f i + f a * ((∏ i ∈ s, f i) * ∑ i ∈ s, g i) := by
            rw [ha', hs']
      _ = f a * (∏ i ∈ s, f i) * (g a + ∑ i ∈ s, g i) := by ring

private lemma inv_one_sub_X_pow_eq (d : ℕ) (hd : 1 ≤ d) :
    (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0 := by
  set u := (isUnit_one_sub_X_pow (R := ℚ) d hd).unit
  set G : PowerSeries ℚ := PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0
  have hmul : (u : PowerSeries ℚ) * G = 1 := by
    ext n
    change PowerSeries.coeff n ((1 - (X : PowerSeries ℚ) ^ d) * G) = PowerSeries.coeff n (1 : PowerSeries ℚ)
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    by_cases hn0 : n = 0
    · subst hn0
      simp [G, show ¬ d ≤ 0 by omega]
    · rw [PowerSeries.coeff_one, if_neg hn0]
      simp only [G, PowerSeries.coeff_mk]
      by_cases hdn : d ≤ n
      · rw [if_pos hdn]
        have hdvd : d ∣ n ↔ d ∣ (n - d) := by
          constructor
          · intro h; exact Nat.dvd_sub h (dvd_refl d)
          · intro h
            have := dvd_add h (dvd_refl d)
            rwa [Nat.sub_add_cancel hdn] at this
        by_cases h : d ∣ n
        · rw [if_pos h, if_pos (hdvd.mp h), sub_self]
        · rw [if_neg h, if_neg (mt hdvd.mpr h), sub_self]
      · rw [if_neg hdn, sub_zero]
        have hndvd : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (by omega) h)
        rw [if_neg hndvd]
  have := congrArg (((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * ·) hmul
  simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_one] using this.symm

private lemma coeff_X_pow_mul_inv (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    PowerSeries.coeff n ((X : PowerSeries ℚ) ^ d *
      (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) =
      if d ∣ n then (1 : ℚ) else 0 := by
  rw [inv_one_sub_X_pow_eq d hd, PowerSeries.coeff_X_pow_mul']
  by_cases hdn : d ≤ n
  · rw [if_pos hdn, PowerSeries.coeff_mk]
    have hdvd : d ∣ (n - d) ↔ d ∣ n := by
      constructor
      · intro h; have := dvd_add h (dvd_refl d); rwa [Nat.sub_add_cancel hdn] at this
      · intro h; exact Nat.dvd_sub h (dvd_refl d)
    simp [hdvd]
  · rw [if_neg hdn]
    have hndvd : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (by omega) h)
    rw [if_neg hndvd]

private lemma castQ_eulerFactor (m d : ℕ) (hd : 1 ≤ d) :
    PowerSeries.map (Int.castRingHom ℚ) (eulerFactor m d) =
      (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit ^ (-b_exp m d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  unfold eulerFactor
  rw [dif_pos hd]
  set f := PowerSeries.map (Int.castRingHom ℚ)
  set uZ := (isUnit_one_sub_X_pow (R := ℤ) d hd).unit
  set uQ := (isUnit_one_sub_X_pow (R := ℚ) d hd).unit
  have hmap : Units.map (f : PowerSeries ℤ →* PowerSeries ℚ) uZ = uQ := by
    ext : 1
    change f (1 - (X : PowerSeries ℤ) ^ d) = 1 - (X : PowerSeries ℚ) ^ d
    simp [f]
  have hzpow : Units.map (f : PowerSeries ℤ →* PowerSeries ℚ) (uZ ^ (-b_exp m d)) =
      uQ ^ (-b_exp m d) := by
    rw [map_zpow, hmap]
  exact congrArg Units.val hzpow

private lemma x_mul_derivative_castQ_eulerFactor (m d : ℕ) (hd : 1 ≤ d) :
    X * derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) (eulerFactor m d)) =
      PowerSeries.map (Int.castRingHom ℚ) (eulerFactor m d) *
        (((d : ℚ) * (b_exp m d : ℚ)) •
          ((X : PowerSeries ℚ) ^ d *
            (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ))) := by
  rw [castQ_eulerFactor m d hd]
  set v := (isUnit_one_sub_X_pow (R := ℚ) d hd).unit
  rw [derivative_zpow_unit v (-b_exp m d)]
  have hdv : derivative ℚ (v : PowerSeries ℚ) = -(PowerSeries.C (d : ℚ) * (X : PowerSeries ℚ) ^ (d - 1)) := by
    change derivative ℚ (1 - (X : PowerSeries ℚ) ^ d) = _
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz_pow,
      PowerSeries.derivative_X, smul_eq_mul, mul_one, nsmul_eq_mul, ← map_natCast PowerSeries.C]
  have hXdv : X * derivative ℚ (v : PowerSeries ℚ) = -(PowerSeries.C (d : ℚ) * (X : PowerSeries ℚ) ^ d) := by
    rw [hdv, mul_neg]
    congr 1
    calc
      X * (PowerSeries.C (d : ℚ) * (X : PowerSeries ℚ) ^ (d - 1))
          = PowerSeries.C (d : ℚ) * (X * (X : PowerSeries ℚ) ^ (d - 1)) := by ring
      _ = PowerSeries.C (d : ℚ) * (X : PowerSeries ℚ) ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel hd]
  simp only [Algebra.smul_def, PowerSeries.algebraMap_apply, Int.cast_neg, map_neg, map_mul]
  calc
    X * (((v ^ (-b_exp m d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        (-(PowerSeries.C (b_exp m d : ℚ)) * (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          derivative ℚ (v : PowerSeries ℚ))))
        = ((v ^ (-b_exp m d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
            (-(PowerSeries.C (b_exp m d : ℚ)) * (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
              (X * derivative ℚ (v : PowerSeries ℚ)))) := by ring
    _ = ((v ^ (-b_exp m d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          (-(PowerSeries.C (b_exp m d : ℚ)) * (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
            -(PowerSeries.C (d : ℚ) * (X : PowerSeries ℚ) ^ d))) := by rw [hXdv]
    _ = ((v ^ (-b_exp m d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          (PowerSeries.C (d : ℚ) * PowerSeries.C (b_exp m d : ℚ) *
            ((X : PowerSeries ℚ) ^ d * (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)))) := by ring

private lemma coeff_X_mul_derivative (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (X * derivative ℚ F) = (n : ℚ) * PowerSeries.coeff n F := by
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private lemma E_int_satisfies_ode (m : ℕ) :
    X * derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) (E_int m)) =
      PowerSeries.map (Int.castRingHom ℚ) (E_int m) *
        (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else OMA.S_oeis_a229451.c m n) := by
  set f := PowerSeries.map (Int.castRingHom ℚ)
  set C_m : PowerSeries ℚ :=
    PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else OMA.S_oeis_a229451.c m n
  ext N
  have hagree : agreeUpTo N (f (E_int m)) (f (eulerProd m N)) := by
    intro n hn
    simp only [f, PowerSeries.coeff_map, eq_intCast]
    rw [agreeUpTo_E_int m N n hn]
  have hLHS : PowerSeries.coeff N (X * derivative ℚ (f (E_int m))) =
      PowerSeries.coeff N (X * derivative ℚ (f (eulerProd m N))) := by
    rw [coeff_X_mul_derivative, coeff_X_mul_derivative, hagree N le_rfl]
  have hRHS : PowerSeries.coeff N (f (E_int m) * C_m) =
      PowerSeries.coeff N (f (eulerProd m N) * C_m) :=
    agreeUpTo_mul hagree (agreeUpTo_refl N C_m) N le_rfl
  rw [hLHS, hRHS]
  have hprod_map : f (eulerProd m N) = ∏ d ∈ Finset.Icc 1 N, f (eulerFactor m d) := by
    unfold eulerProd
    exact map_prod f _ _
  set G_N : PowerSeries ℚ :=
    ∑ d ∈ Finset.Icc 1 N,
      if hd : 1 ≤ d then
        (((d : ℚ) * (b_exp m d : ℚ)) •
          ((X : PowerSeries ℚ) ^ d *
            (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)))
      else 0
  have hode_N : X * derivative ℚ (f (eulerProd m N)) = f (eulerProd m N) * G_N := by
    rw [hprod_map]
    apply x_mul_derivative_prod
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [dif_pos hd1]
    exact x_mul_derivative_castQ_eulerFactor m d hd1
  rw [hode_N]
  have hG_agree : agreeUpTo N G_N C_m := by
    intro n hn
    simp only [G_N, C_m, map_sum, PowerSeries.coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0
      rw [if_pos rfl]
      apply Finset.sum_eq_zero
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [dif_pos hd1, map_smul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]
    · rw [if_neg hn0]
      have hterm : ∀ d ∈ Finset.Icc 1 N,
          PowerSeries.coeff n (if hd : 1 ≤ d then
            (((d : ℚ) * (b_exp m d : ℚ)) •
              ((X : PowerSeries ℚ) ^ d *
                (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)))
          else 0) = if d ∣ n then (d : ℚ) * (b_exp m d : ℚ) else 0 := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [dif_pos hd1, map_smul, coeff_X_pow_mul_inv d n hd1 (by omega)]
        by_cases hdn : d ∣ n
        · simp [hdn]
        · simp [hdn]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, hdn⟩
          exact ⟨hdn, hn0⟩
        · rintro ⟨hdn, _⟩
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
          exact ⟨⟨hd_pos, hd_le.trans hn⟩, hdn⟩
      rw [hfilt]
      have hsum := sum_divisors_mul_b_exp m n (by omega)
      have hsumQ : ∑ d ∈ n.divisors, (d : ℚ) * (b_exp m d : ℚ) = (ci m n : ℚ) := by
        exact_mod_cast hsum
      rw [hsumQ, c_eq_ci m n (by omega)]
  exact agreeUpTo_mul (agreeUpTo_refl N _) hG_agree N le_rfl

private lemma ode_unique (C_m F G : PowerSeries ℚ)
    (hC0 : PowerSeries.coeff 0 C_m = 0)
    (hF0 : PowerSeries.constantCoeff F = 1) (hG0 : PowerSeries.constantCoeff G = 1)
    (hF : X * derivative ℚ F = F * C_m) (hG : X * derivative ℚ G = G * C_m) :
    F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hF0, hG0]
    | succ k =>
      have h1 := congrArg (PowerSeries.coeff (k + 1)) hF
      have h2 := congrArg (PowerSeries.coeff (k + 1)) hG
      rw [coeff_X_mul_derivative, PowerSeries.coeff_mul] at h1 h2
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
          PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 C_m =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
          PowerSeries.coeff p.1 G * PowerSeries.coeff p.2 C_m := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp_add : p.1 + p.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases hp2 : p.2 = 0
        · rw [hp2, hC0, mul_zero, mul_zero]
        · have hp1 : p.1 < k + 1 := by omega
          rw [ih p.1 hp1]
      have heq : ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) F =
          ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) G := by
        rw [h1, h2, hsum]
      exact mul_left_cancel₀ (by positivity : ((k + 1 : ℕ) : ℚ) ≠ 0) heq

end OMA.P_oeis_a229451

theorem OMA.solution : type_of% @OMA.S_oeis_a229451.main := by
  intro m _ E hE0 hEode n
  have hE_eq : E = PowerSeries.map (Int.castRingHom ℚ) (OMA.P_oeis_a229451.E_int m) := by
    apply OMA.P_oeis_a229451.ode_unique
      (PowerSeries.mk fun k => if k = 0 then (0 : ℚ) else OMA.S_oeis_a229451.c m k)
    · simp
    · exact hE0
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, OMA.P_oeis_a229451.constantCoeff_E_int, map_one]
    · exact hEode
    · exact OMA.P_oeis_a229451.E_int_satisfies_ode m
  rw [hE_eq, PowerSeries.coeff_map]
  exact ⟨PowerSeries.coeff n (OMA.P_oeis_a229451.E_int m), rfl⟩
