import OMAReductions.R_oeis_a079390_R1_H2_R2

/-!
# Necessary conditions for an exceptional odd record

Two composite endpoints give a smaller product than a previous prime does.
To rule out a multiple of three at the left endpoint, the estimate needed
is a prime in (x, 3x/2] for x = ⌊3(n+2)/5⌋. We obtain this estimate from
Chebyshev's factorial combination.
-/

open OMA.S_oeis_a079390 OMA.R_oeis_a079390_R1_H2_R2

namespace OMA.A079390Structure

/-- At an odd index above `3`, an earlier prime contributes a score at least `3(n+1)`. -/
theorem existsEarlierLargeScore {n : ℕ} (hn : 3 < n) (hodd : n % 2 = 1) :
    ∃ p, 2 < p ∧ p < n ∧ p.Prime ∧ 3 * (n + 1) ≤ a p := by
  obtain ⟨p, hprime, hp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul
    ((n - 1) / 2) (by omega)
  have hp2 : 2 < p := by omega
  have hpodd := hprime.eq_two_or_odd
  have hmid : (p + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).2 (by omega)
  have hright : 3 ≤ (p + 2).minFac := by
    have htwo := (Nat.minFac_prime (show p + 2 ≠ 1 by omega)).two_le
    have hne : (p + 2).minFac ≠ 2 := by
      intro heq
      have hd := (Nat.minFac_eq_two_iff _).1 heq
      omega
    omega
  refine ⟨p, hp2, by omega, hprime, ?_⟩
  rw [a, hprime.minFac_eq, hmid]
  have hscale := Nat.mul_le_mul_left (p * 2) hright
  omega

/-- Two composite endpoints give a score at most `2(n+1)`. -/
theorem bothCompositeBound {n : ℕ} (hn : 2 < n) (hodd : n % 2 = 1)
    (hleft : ¬n.Prime) (hright : ¬(n + 2).Prime) : a n ≤ 2 * (n + 1) := by
  have hmid : (n + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).2 (by omega)
  have hl := Nat.minFac_sq_le_self (by omega : 0 < n) hleft
  have hr := Nat.minFac_sq_le_self (by omega : 0 < n + 2) hright
  have hs : (n.minFac * (n + 2).minFac) ^ 2 ≤ (n + 1) ^ 2 := calc
    _ = n.minFac ^ 2 * (n + 2).minFac ^ 2 := by ring
    _ ≤ n * (n + 2) := Nat.mul_le_mul hl hr
    _ ≤ (n + 1) ^ 2 := by nlinarith
  have hb : n.minFac * (n + 2).minFac ≤ n + 1 := by
    by_contra! h
    exact (not_lt_of_ge hs) (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
  rw [a, hmid]
  calc
    _ = 2 * (n.minFac * (n + 2).minFac) := by ring
    _ ≤ 2 * (n + 1) := Nat.mul_le_mul_left _ hb

/-- Every odd record above `2` has at least one prime endpoint. -/
theorem primeEndpointOfOddRecord {n : ℕ} (hn : 2 < n) (hodd : n % 2 = 1)
    (hrecord : ∀ m, 1 ≤ m → m < n → a m < a n) : n.Prime ∨ (n + 2).Prime := by
  by_cases hsmall : n = 3
  · subst n
    exact Or.inl (by decide)
  by_contra! h
  obtain ⟨p, hp, hpn, _, hscore⟩ := existsEarlierLargeScore (by omega) hodd
  have hlt := hrecord p (by omega) hpn
  have hb := bothCompositeBound hn hodd h.1 h.2
  omega

private theorem minFacAtLeastFive {x : ℕ} (hx : 1 < x) (hodd : x % 2 = 1)
    (hthree : x % 3 ≠ 0) : 5 ≤ x.minFac := by
  have hprime := Nat.minFac_prime (show x ≠ 1 by omega)
  have htwo := hprime.two_le
  have hdvd := Nat.minFac_dvd x
  by_contra! hlt
  have hcases : x.minFac = 2 ∨ x.minFac = 3 ∨ x.minFac = 4 := by omega
  rcases hcases with heq | heq | heq
  · rw [heq] at hdvd
    omega
  · rw [heq] at hdvd
    omega
  · rw [heq] at hprime
    norm_num at hprime

private theorem primeModThree {p : ℕ} (hp : 3 < p) (hprime : p.Prime) : p % 3 ≠ 0 := by
  intro hmod
  have hdvd : 3 ∣ p := by omega
  rcases hprime.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega

private theorem scoreBeforePrime {p : ℕ} (hp : 3 < p) (hprime : p.Prime)
    (hresidue : p % 3 = 1) : 10 * p ≤ a (p - 2) := by
  have hodd := hprime.eq_two_or_odd
  have hmid : (p - 2 + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).2 (by omega)
  have hfac := minFacAtLeastFive (x := p - 2) (by omega) (by omega) (by omega)
  rw [a, hmid, show p - 2 + 2 = p by omega, hprime.minFac_eq]
  have hscale := Nat.mul_le_mul_right (2 * p) hfac
  linarith only [show 5 * (2 * p) ≤ (p - 2).minFac * 2 * p by
    simpa [Nat.mul_assoc] using hscale]

/-- A prime `p > 3` gives a score of at least `10p` at one of the two
positions where it is an endpoint. -/
theorem primeGivesNearbyLargeScore {p : ℕ} (hp : 3 < p) (hprime : p.Prime) :
    ∃ m, 1 ≤ m ∧ m ≤ p ∧ 10 * p ≤ a m := by
  by_cases hresidue : p % 3 = 1
  · exact ⟨p - 2, by omega, by omega, scoreBeforePrime hp hprime hresidue⟩
  · have hn3 := primeModThree hp hprime
    have hodd := hprime.eq_two_or_odd
    have hmid : (p + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).2 (by omega)
    have hfac := minFacAtLeastFive (x := p + 2) (by omega) (by omega) (by omega)
    refine ⟨p, by omega, le_rfl, ?_⟩
    rw [a, hprime.minFac_eq, hmid]
    calc
      10 * p = p * 2 * 5 := by ring
      _ ≤ p * 2 * (p + 2).minFac := Nat.mul_le_mul_left _ hfac

/-- A prime left endpoint congruent to `1` modulo `3` already produces
an earlier, larger score at `n - 2`. -/
theorem notRecordOfPrimeLeftModThreeOne {n : ℕ} (hn : 3 < n) (hprime : n.Prime)
    (hresidue : n % 3 = 1) : a n < a (n - 2) := by
  have hodd := hprime.eq_two_or_odd
  have hmid : (n + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).2 (by omega)
  have hfac := Nat.minFac_le_of_dvd (n := n + 2) (m := 3) (by decide) (by omega)
  have hscore : a n ≤ 6 * n := by
    rw [a, hprime.minFac_eq, hmid]
    calc
      _ ≤ n * 2 * 3 := Nat.mul_le_mul_left _ hfac
      _ = _ := by ring
  exact hscore.trans_lt (lt_of_lt_of_le (by omega) (scoreBeforePrime hn hprime hresidue))

/-- A prime sufficiently close on the left excludes a record whose left endpoint
is divisible by `3` and whose right endpoint is prime. -/
theorem notRecordOfThreeDvdLeft {n p : ℕ} (hodd : n % 2 = 1) (hthree : 3 ∣ n)
    (hright : (n + 2).Prime) (hp : 3 < p) (hpn : p < n) (hprime : p.Prime)
    (hnear : 3 * (n + 2) ≤ 5 * p) : ∃ m, 1 ≤ m ∧ m < n ∧ a n ≤ a m := by
  have hmid : (n + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).2 (by omega)
  have hfac := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hthree
  obtain ⟨m, hm, hmp, hscore⟩ := primeGivesNearbyLargeScore hp hprime
  refine ⟨m, hm, hmp.trans_lt hpn, ?_⟩
  calc
    a n = n.minFac * 2 * (n + 2) := by rw [a, hmid, hright.minFac_eq]
    _ ≤ 3 * 2 * (n + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfac)
    _ ≤ 10 * p := by omega
    _ ≤ a m := hscore

private theorem modSixOfOddRecordWithEarlierPrime {n p : ℕ} (hn : 3 < n)
    (hodd : n % 2 = 1) (hrec : ∀ m, 1 ≤ m → m < n → a m < a n)
    (hp : 3 < p) (hpn : p < n) (hprime : p.Prime) (hnear : 3 * (n + 2) ≤ 5 * p) :
    n % 6 = 5 := by
  have hend := primeEndpointOfOddRecord (by omega) hodd hrec
  rcases hend with hl | hr
  · have hn3 := primeModThree (by omega) hl
    by_cases hres : n % 3 = 1
    · exact False.elim ((not_lt_of_ge (notRecordOfPrimeLeftModThreeOne (by omega) hl hres).le)
        (hrec (n - 2) (by omega) (by omega)))
    · omega
  · have hn3 := primeModThree (show 3 < n + 2 by omega) hr
    by_cases hdiv : 3 ∣ n
    · obtain ⟨m, hm, hmn, hle⟩ := notRecordOfThreeDvdLeft hodd hdiv hr hp hpn hprime hnear
      exact False.elim ((not_lt_of_ge hle) (hrec m hm hmn))
    · have hn0 : n % 3 ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
      have hn1 : n % 3 ≠ 1 := by
        intro h
        apply hn3
        calc
          (n + 2) % 3 = (n % 3 + 2) % 3 := by rw [Nat.add_mod n 2 3]
          _ = 0 := by rw [h]
      omega

section

open Finset

private theorem sumLogIoc (n : ℕ) :
    ∑ i ∈ Ioc 0 n, Real.log (i : ℝ) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n),
      Finset.sum_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]

private theorem factorialMangoldt (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ d ∈ Ioc 0 n, ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  rw [← sumLogIoc]
  classical
  calc
    _ = ∑ i ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ i then ArithmeticFunction.vonMangoldt d else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
      have hi0 := (Finset.mem_Ioc.mp hi).1
      have hin := (Finset.mem_Ioc.mp hi).2
      exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hi0, (Nat.le_of_dvd hi0 hd).trans hin⟩, hd⟩,
        fun ⟨_, hd⟩ => ⟨hd, by omega⟩⟩
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

private theorem factorialMangoldtScaled (n k : ℕ) (hk : 0 < k) :
    Real.log ((n / k).factorial : ℝ) =
      ∑ d ∈ Ioc 0 n, ((n / d / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  rw [factorialMangoldt]
  trans ∑ d ∈ Ioc 0 (n / k), ((n / d / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm k d]
  · refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.div_le_self ..)) fun d _ h => ?_
    have hd0 : 0 < d := (Finset.mem_Ioc.mp ‹d ∈ Ioc 0 n›).1
    have hlt : n / k < d := lt_of_not_ge fun hle => h (Finset.mem_Ioc.mpr ⟨hd0, hle⟩)
    have hmul : n < k * d := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul hk).1 hlt
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm d k, Nat.div_eq_of_lt hmul]
    simp

private def chebyshevWeight (m : ℕ) : ℤ :=
  (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ)

private theorem chebyshevWeight_bounds (m : ℕ) :
    0 ≤ chebyshevWeight m ∧ chebyshevWeight m ≤ 1 := by
  have h (k : ℕ) (hk : k ∣ 30) : m / k =
      (30 / k) * (m / 30) + (m % 30) / k := by
    obtain ⟨t, ht⟩ := hk
    by_cases hk0 : k = 0
    · simp [hk0] at ht
    have hkpos : 0 < k := by omega
    have he : 30 / k = t := by rw [ht, Nat.mul_div_cancel_left _ hkpos]
    calc
      m / k = (m % 30 + 30 * (m / 30)) / k := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [he]
        conv_lhs => rw [show 30 * (m / 30) = k * (t * (m / 30)) by rw [← mul_assoc, ← ht]]
        rw [Nat.add_mul_div_left _ _ hkpos, Nat.add_comm]
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h5 := h 5 (by decide)
  norm_num at h2 h3 h5
  unfold chebyshevWeight
  rw [h2,h3,h5]
  push_cast
  have e := Nat.mod_add_div m 30
  have hb := Nat.mod_lt m (by decide : 0 < 30)
  interval_cases hm : m % 30 <;> norm_num [hm] at * <;> omega

/-- The factorial combination in Chebyshev's argument. -/
noncomputable def chebyshevFactorial (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - Real.log ((n / 2).factorial : ℝ) -
  Real.log ((n / 3).factorial : ℝ) - Real.log ((n / 5).factorial : ℝ) +
  Real.log ((n / 30).factorial : ℝ)

private theorem chebyshevFactorial_eq_sum (n : ℕ) : chebyshevFactorial n =
    ∑ d ∈ Ioc 0 n, (chebyshevWeight (n / d) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  unfold chebyshevFactorial
  rw [factorialMangoldt n, factorialMangoldtScaled n 2 (by decide),
    factorialMangoldtScaled n 3 (by decide), factorialMangoldtScaled n 5 (by decide),
    factorialMangoldtScaled n 30 (by decide)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [chebyshevWeight, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

/-- The factorial combination bounds Chebyshev's `ψ` with a remainder
supported on integers at most `n/6`. -/
theorem chebyshevFactorial_psi_bounds (n : ℕ) :
    chebyshevFactorial n ≤ Chebyshev.psi n ∧
      Chebyshev.psi n ≤ chebyshevFactorial n + Chebyshev.psi (n / 6 : ℕ) := by
  have key (m : ℕ) (hpos : 0 < m) (hsmall : m < 6) : chebyshevWeight m = 1 := by
    interval_cases m <;> decide
  have expand (m : ℕ) : Chebyshev.psi m =
      ∑ d ∈ Ioc 0 m, ArithmeticFunction.vonMangoldt d := by simp [Chebyshev.psi]
  rw [chebyshevFactorial_eq_sum, expand, expand]
  constructor
  · apply Finset.sum_le_sum
    intro d _
    have h := (chebyshevWeight_bounds (n / d)).2
    simpa using mul_le_mul_of_nonneg_right (show (chebyshevWeight (n / d) : ℝ) ≤ 1 by exact_mod_cast h)
      (ArithmeticFunction.vonMangoldt_nonneg (n := d))
  · rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
    calc
      _ = ∑ d ∈ Ioc 0 (n / 6),
          (ArithmeticFunction.vonMangoldt d - (chebyshevWeight (n / d) : ℝ) * ArithmeticFunction.vonMangoldt d) := by
        symm
        refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.div_le_self ..)) fun d hd hd' => ?_
        have hdpos := (Finset.mem_Ioc.mp hd).1
        have hdle := (Finset.mem_Ioc.mp hd).2
        have hlt : n / 6 < d := lt_of_not_ge fun h => hd' (Finset.mem_Ioc.2 ⟨hdpos, h⟩)
        have hmul : n < d * 6 := (Nat.div_lt_iff_lt_mul (by decide)).1 hlt
        have hsmall : n / d < 6 := (Nat.div_lt_iff_lt_mul hdpos).2 (by rwa [Nat.mul_comm])
        have hpos : 0 < n / d := Nat.div_pos hdle hdpos
        rw [key _ hpos hsmall]
        simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro d _
        have hw := (chebyshevWeight_bounds (n / d)).1
        exact sub_le_self _ (mul_nonneg (by exact_mod_cast hw) ArithmeticFunction.vonMangoldt_nonneg)

private noncomputable def logFactMain (x : ℝ) := x * Real.log x - x

private theorem logFactMain_slope {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (y - x) * Real.log x ≤ logFactMain y - logFactMain x ∧
    logFactMain y - logFactMain x ≤ (y - x) * Real.log y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hd := Real.log_div hy0.ne' hx0.ne'
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hy0 hx0)) hy0.le
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy0 hx0)) hx0.le
  rw [hd, inv_div] at hl
  rw [hd] at hu
  have h₁ : y * (1 - x / y) = y - x := by field_simp
  have h₂ : x * (y / x - 1) = y - x := by field_simp
  rw [h₁] at hl
  rw [h₂] at hu
  constructor <;> unfold logFactMain <;> nlinarith only [hl, hu]

private theorem logFactApprox {n : ℕ} (hn : 1 ≤ n) :
    logFactMain n ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ logFactMain n + 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · norm_num [logFactMain]
    obtain ⟨hl, hu⟩ := ih hpos
    obtain ⟨hs1, hs2⟩ := logFactMain_slope (x := (n : ℝ)) (y := (n : ℝ) + 1) (by exact_mod_cast hpos) (by linarith)
    rw [Nat.factorial_succ, Nat.cast_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hdiff : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
    rw [hdiff, one_mul] at hs1 hs2
    push_cast
    constructor <;> linarith only [hl, hu, hs1, hs2]

private theorem logFactScaledApprox {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    |Real.log ((n / k).factorial : ℝ) - logFactMain ((n : ℝ) / k)| ≤ 1 + Real.log n := by
  have hn0 : 0 < n := by omega
  have hk0 : 0 < k := by omega
  have hm : 1 ≤ n / k := Nat.div_pos hkn hk0
  let m : ℝ := (n / k : ℕ)
  let y : ℝ := (n : ℝ) / k
  have hkm : (k : ℝ) * m ≤ n := by
    dsimp [m]
    exact_mod_cast (Nat.mul_comm k (n / k) ▸ Nat.div_mul_le_self n k)
  have hkm' : (n : ℝ) < (m + 1) * k := by
    dsimp [m]
    exact_mod_cast (Nat.lt_mul_of_div_lt (show n / k < n / k + 1 by omega) hk0)
  have hmy : m ≤ y := (le_div_iff₀ (by positivity)).2 (by rwa [mul_comm])
  have hym : y < m + 1 := (div_lt_iff₀ (by positivity)).2 hkm'
  have hmn : m ≤ (n : ℝ) := by dsimp [m]; exact_mod_cast Nat.div_le_self n k
  have hyn : y ≤ (n : ℝ) := by dsimp [y]; exact div_le_self (by positivity) (by exact_mod_cast hk)
  have h1m : 1 ≤ m := by dsimp [m]; exact_mod_cast hm
  obtain ⟨hs1, hs2⟩ := logFactMain_slope h1m hmy
  have hlogm := Real.log_le_log (by linarith : 0 < m) hmn
  have hlogy := Real.log_le_log (by linarith : 0 < y) hyn
  have hpos := Real.log_nonneg (h1m.trans hmy)
  have hdiff : 0 ≤ logFactMain y - logFactMain m :=
    (mul_nonneg (by linarith : 0 ≤ y - m) (Real.log_nonneg h1m)).trans hs1
  have hdiff' : logFactMain y - logFactMain m ≤ Real.log n :=
    hs2.trans ((mul_le_of_le_one_left hpos (by linarith)).trans hlogy)
  obtain ⟨hf1, hf2⟩ := logFactApprox hm
  change |Real.log ((n / k).factorial : ℝ) - logFactMain y| ≤ 1 + Real.log n
  rw [abs_le]
  constructor <;> linarith only [hf1, hf2, hdiff, hdiff', hlogm]

/-- The linear coefficient of Chebyshev's factorial combination. -/
noncomputable def chebyshevLinearCoefficient : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

/-- The five factorial terms have a combined error at most `5(1 + log n)`. -/
theorem chebyshevFactorial_linear_error {n : ℕ} (hn : 30 ≤ n) :
    |chebyshevFactorial n - chebyshevLinearCoefficient * n| ≤ 5 * (1 + Real.log n) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e1 := logFactScaledApprox (n := n) (k := 1) (by decide) (by omega)
  have e2 := logFactScaledApprox (n := n) (k := 2) (by decide) (by omega)
  have e3 := logFactScaledApprox (n := n) (k := 3) (by decide) (by omega)
  have e5 := logFactScaledApprox (n := n) (k := 5) (by decide) (by omega)
  have e30 := logFactScaledApprox (n := n) (k := 30) (by decide) hn
  norm_num at e1 e2 e3 e5 e30
  obtain ⟨h1l, h1u⟩ := abs_le.mp e1
  obtain ⟨h2l, h2u⟩ := abs_le.mp e2
  obtain ⟨h3l, h3u⟩ := abs_le.mp e3
  obtain ⟨h5l, h5u⟩ := abs_le.mp e5
  obtain ⟨h30l, h30u⟩ := abs_le.mp e30
  have hmain : logFactMain n - logFactMain ((n : ℝ) / 2) - logFactMain ((n : ℝ) / 3) -
      logFactMain ((n : ℝ) / 5) + logFactMain ((n : ℝ) / 30) =
      chebyshevLinearCoefficient * n := by
    unfold logFactMain chebyshevLinearCoefficient
    rw [Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div hn0 (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div hn0 (by norm_num : (5 : ℝ) ≠ 0),
      Real.log_div hn0 (by norm_num : (30 : ℝ) ≠ 0)]
    ring
  rw [abs_le, ← hmain]
  unfold chebyshevFactorial
  constructor <;> linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h5l, h5u, h30l, h30u]

private theorem chebyshevLinearCoefficient_gt : (17 : ℝ) / 20 < chebyshevLinearCoefficient := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h3 : 3 * Real.log 2 ≤ 2 * Real.log 3 := by
    have h : Real.log ((2 : ℝ) ^ (3 : ℕ)) ≤ Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have h5 : 2 * Real.log 2 ≤ Real.log 5 := by
    calc
      _ = Real.log (2 ^ (2 : ℕ)) := (Real.log_pow 2 2).symm
      _ ≤ _ := Real.log_le_log (by norm_num) (by norm_num)
  unfold chebyshevLinearCoefficient
  rw [h30]
  linarith [Real.log_two_gt_d9]

private theorem chebyshevErrorsOfLarge {x : ℝ} (hx : 10 ^ 16 ≤ x) :
    5 * (1 + Real.log x) + 2 * x.sqrt * x.log ≤ x / 100 := by
  let s := x.sqrt.sqrt
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x.sqrt ^ 2 = x := Real.sq_sqrt hx0
  have hs2 : s ^ 2 = x.sqrt := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hs4 : s ^ 4 = x := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, hx2]
  have hs : 10000 ≤ s := by
    calc
      (10000 : ℝ) = Real.sqrt (Real.sqrt (10 ^ 16)) := by
        rw [show (10 : ℝ) ^ (16 : ℕ) = (10000 ^ (2 : ℕ)) ^ (2 : ℕ) by norm_num,
          Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)]
      _ ≤ s := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hx)
  have hs0 : 0 < s := by linarith
  have hlog : x.log ≤ 4 * s := by
    rw [← hs4, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hs0]
  have hs13 : s ≤ s ^ 3 := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ s from by linarith) hs0.le
    nlinarith only [h, mul_le_mul_of_nonneg_left (show 1 ≤ s from by linarith)
      (sq_nonneg s)]
  have hs03 : 1 ≤ s ^ 3 := by linarith
  calc
    _ ≤ 5 * (1 + 4 * s) + 2 * x.sqrt * (4 * s) := by gcongr
    _ = 5 + 20 * s + 8 * s ^ 3 := by rw [← hs2]; ring
    _ ≤ 33 * s ^ 3 := by linarith
    _ ≤ x / 100 := by
      rw [← hs4]
      nlinarith only [mul_le_mul_of_nonneg_right (show 3300 ≤ s from by linarith)
        (show 0 ≤ s ^ 3 from by positivity)]

private theorem chebyshev_psi_upper {n : ℕ} (hn : 10 ^ 16 ≤ n) :
    Chebyshev.psi n ≤ chebyshevLinearCoefficient * n + (n : ℝ) / 4 := by
  have hnR : (10 : ℝ) ^ 16 ≤ n := by exact_mod_cast hn
  have hy : (1 : ℝ) ≤ (n : ℝ) / 6 := by linarith
  have hy_le : (n : ℝ) / 6 ≤ n := by linarith
  have hcast : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
    apply (le_div_iff₀ (by norm_num)).2
    exact_mod_cast (show n / 6 * 6 ≤ n from Nat.div_mul_le_self n 6)
  have hlog4 : Real.log 4 ≤ (7 : ℝ) / 5 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hsmallPsi : Chebyshev.psi ((n / 6 : ℕ) : ℝ) ≤
      (7 : ℝ) / 5 * ((n : ℝ) / 6) + 2 * Real.sqrt n * Real.log n := by
    calc
      _ ≤ Chebyshev.psi ((n : ℝ) / 6) := Chebyshev.psi_mono hcast
      _ ≤ _ := (Chebyshev.psi_le hy).trans (by
        have hlog0 := Real.log_nonneg hy
        gcongr)
  have hF := (abs_le.mp (chebyshevFactorial_linear_error (n := n) (by omega))).2
  have hpsi := (chebyshevFactorial_psi_bounds n).2
  have herr := chebyshevErrorsOfLarge hnR
  linarith

/-- Explicit Chebyshev bounds sufficient to locate a prime in a short interval. -/
theorem chebyshev_theta_bounds {n : ℕ} (hn : 10 ^ 16 ≤ n) :
    chebyshevLinearCoefficient * n - (n : ℝ) / 100 ≤ Chebyshev.theta n ∧
      Chebyshev.theta n ≤ chebyshevLinearCoefficient * n + (n : ℝ) / 4 := by
  have hnR : (10 : ℝ) ^ 16 ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hF := (abs_le.mp (chebyshevFactorial_linear_error (n := n) (by omega))).1
  have hpsi := (chebyshevFactorial_psi_bounds n).1
  have herr := chebyshevErrorsOfLarge hnR
  exact ⟨by linarith [Chebyshev.psi_sub_theta_le hn1],
    (Chebyshev.theta_le_psi n).trans (chebyshev_psi_upper hn)⟩

private theorem existsPrimeOfThetaLt {x y : ℕ} (hxy : x ≤ y)
    (htheta : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ y := by
  by_contra! hnone
  have heq : Nat.primesLE y = Nat.primesLE x := by
    ext p
    simp only [Nat.mem_primesLE]
    exact ⟨fun ⟨hpy, hp⟩ => ⟨le_of_not_gt fun hpx => (hnone p hp hpx).not_ge hpy, hp⟩,
      fun ⟨hpx, hp⟩ => ⟨hpx.trans hxy, hp⟩⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, heq] at htheta
  exact lt_irrefl _ htheta

/-- At large integer `x`, there is a prime in `(x, x + x / 2]`. -/
theorem existsPrimeInThreeHalves {x : ℕ} (hx : 10 ^ 16 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x / 2 := by
  let y := x + x / 2
  have hxy : x ≤ y := Nat.le_add_right x _
  have hxR : (10 : ℝ) ^ 16 ≤ x := by exact_mod_cast hx
  have hgain : (49 : ℝ) / 100 * x ≤ (y : ℝ) - x := by
    have hNat : x ≤ 2 * (x / 2) + 1 := by omega
    have hReal : (x : ℝ) ≤ 2 * ((x / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hNat
    have he : (y : ℝ) = x + ((x / 2 : ℕ) : ℝ) := Nat.cast_add ..
    linarith
  have hg : (0 : ℝ) ≤ (y : ℝ) - x := by exact sub_nonneg.mpr (by exact_mod_cast hxy)
  have hprod := mul_le_mul_of_nonneg_right chebyshevLinearCoefficient_gt.le hg
  have htheta : Chebyshev.theta x < Chebyshev.theta y := by
    have hl := (chebyshev_theta_bounds (hx.trans hxy)).1
    have hu := (chebyshev_theta_bounds hx).2
    nlinarith only [hprod, hl, hu, hgain, hxR]
  exact existsPrimeOfThetaLt hxy htheta

end

/-- Every odd record above `10^21` is congruent to `5` modulo `6`. -/
theorem modSixOfLargeOddRecordUnconditional {n : ℕ} (hn : 10 ^ 21 < n)
    (hodd : n % 2 = 1) (hrec : ∀ m, 1 ≤ m → m < n → a m < a n) : n % 6 = 5 := by
  let x := 3 * (n + 2) / 5
  have hx : 10 ^ 16 ≤ x := by dsimp [x]; omega
  obtain ⟨p, hp, hxp, hpy⟩ := existsPrimeInThreeHalves hx
  dsimp [x] at hx hxp hpy
  exact modSixOfOddRecordWithEarlierPrime (by omega) hodd hrec (by omega) (by omega) hp (by omega)

end OMA.A079390Structure

open OMA.A079390Structure in
theorem OMA.solution : OMA.R_oeis_a079390_R1_H2_R2.H2 := by
  intro n hn ho hrec hnt
  have hn2 : 2 < n := lt_trans (by decide : 2 < 10 ^ 21) hn
  refine ⟨modSixOfLargeOddRecordUnconditional hn ho hrec, ?_, ?_⟩
  · rcases primeEndpointOfOddRecord hn2 ho hrec with hl | hr
    · exact Or.inl ⟨hl, fun hr => hnt ⟨hl, hr⟩⟩
    · exact Or.inr ⟨fun hl => hnt ⟨hl, hr⟩, hr⟩
  · intro p hp hpn hl hr
    exact earlierTwinBoundOfRecord hn2 ho hnt hp hpn hl hr hrec
