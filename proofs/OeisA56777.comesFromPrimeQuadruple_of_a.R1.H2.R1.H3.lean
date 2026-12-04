import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# Hypothesis-elimination lemma `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H3`
(odd `n`, prime-power case `n + 12 = p ^ e`; *not* progress on A056777 itself)

Step `H3` of the merged reduction `reductions/OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.lean`
(credit: @galkatz373): odd `n` with `A n` (so `φ (n+12) = φ n + 12`, `σ 1 (n+12) = σ 1 n + 12`),
`n + 12 = p ^ e` with `p % 8 = 5`, `e % 8 = 3`, and at least three prime factors of `n` to odd
exponent, is impossible.

Proof outline (the sibling step `…R1.H2.R1.H1` is handled by the same mechanism one shift away).
Write `n + 12 = p ^ e`, `S = 1 + p + … + p^(e-1)`, `P = p^(e-1)`. The jump conditions give the exact
identities
* `σ 1 n = n + S`  (from `σ 1 (p^e) = S + p^e`),
* `φ n = n - P`    (from `φ (p^e) = p^e - p^(e-1)`).
1. For every prime `q ∣ n`: `n ≤ q * (n - φ n) = q * P`, hence `q ≥ n / P = p - 12/P > p - 1`, and as
   `p ∤ n` (`p ≥ 5`, `p ∣ 12` would be needed) and `q` is odd: `q ≥ p + 2`.
2. `σ 1 n * φ n ≤ n^2` plus multiplicativity give, for every prime `q ∣ n`, with `a = n.factorization q`:
   `q^(a+1) * N ≥ n^2` where `N = n^2 - σ 1 n * φ n`.
3. Three primes of odd exponent: `q1 q2 q3 ∣ n` and `q1 q2 q3 ≤ n`, so multiplying the three
   inequalities gives `N^3 ≥ n^4`.
4. From `N + S * φ n = n * P` and `(p-1) S = P p - 1` we get the exact relation
   `(p-1) N = P (p + 11) - 12`, hence `N ≤ 4 P`.
5. `e % 8 = 3` forces `e = 3` or `e ≥ 11`. For `e = 3`: three primes `≥ p + 2` give
   `n ≥ (p+2)^3 > p^3 - 12 = n`. For `e ≥ 11`: `(4 P)^3 < (p^e - 12)^4` by a wide margin,
   contradicting `n^4 ≤ N^3 ≤ (4P)^3`.
-/

namespace W1H3


open OeisA56777 ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ### 0. `σ n * φ n ≤ n * n` (reused with credit from `A56777SigPhi`, `scratch_a56777_sigphi.lean`) -/

theorem geom_sum_mul_pred (p : ℕ) (hp : 2 ≤ p) :
    ∀ m : ℕ, (p - 1) * ∑ k ∈ Finset.range m, p ^ k + 1 = p ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, pow_succ]
    have hp1 : 1 ≤ p := by omega
    have hx : p - 1 + 1 = p := Nat.sub_add_cancel hp1
    have hP : 1 ≤ p ^ j := Nat.one_le_pow j p hp1
    nlinarith [ih, hx, hP]

theorem prime_pow_lt (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    σ 1 (p ^ n) * (p ^ n).totient < p ^ n * p ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hgeom : (p - 1) * σ 1 (p ^ (m + 1)) + 1 = p ^ (m + 2) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    exact geom_sum_mul_pred p hp2 (m + 2)
  have hphi : (p ^ (m + 1)).totient = p ^ m * (p - 1) := Nat.totient_prime_pow_succ hp m
  have hpowb : p ^ (m + 1) * p ^ (m + 1) = p ^ (m + 2) * p ^ m := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hP : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  rw [hphi]
  nlinarith [hgeom, hpowb, hP]

theorem sigma_mul_totient_le_sq (n : ℕ) : σ 1 n * n.totient ≤ n * n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p a hp ha => exact le_of_lt (prime_pow_lt p a hp ha)
  | coprime a b _ _ hab iha ihb =>
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, Nat.totient_mul hab]
    have h1 : σ 1 a * σ 1 b * (a.totient * b.totient) =
        (σ 1 a * a.totient) * (σ 1 b * b.totient) := by ring
    have h2 : (σ 1 a * a.totient) * (σ 1 b * b.totient) ≤ (a * a) * (b * b) :=
      Nat.mul_le_mul iha ihb
    have h3 : (a * a) * (b * b) = a * b * (a * b) := by ring
    rw [h1]
    exact le_trans h2 (le_of_eq h3)

/-! ### 1. `u ≤ q * (u - φ u)` for a prime `q ∣ u` -/

theorem totient_per_prime (u q : ℕ) (hu0 : u ≠ 0) (hq : q.Prime) (hdvd : q ∣ u) :
    u ≤ q * (u - u.totient) := by
  have hqmem : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hu0⟩
  have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
  have hinv : (q : ℚ) * (q : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hq0)
  have hqge2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.two_le
  have hq1 : (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := by nlinarith [hinv, hq0, hqge2]
  have key : ∀ x ∈ u.primeFactors, (0 : ℚ) ≤ 1 - (x : ℚ)⁻¹ ∧ (1 : ℚ) - (x : ℚ)⁻¹ ≤ 1 := by
    intro x _hx
    have hx0 : (0 : ℚ) < (x : ℚ) := by
      have := Nat.pos_of_mem_primeFactors ‹x ∈ u.primeFactors›
      exact_mod_cast this
    have hx1 : (1 : ℚ) ≤ (x : ℚ) := by
      have := Nat.pos_of_mem_primeFactors ‹x ∈ u.primeFactors›
      exact_mod_cast this
    have hxi : (x : ℚ) * (x : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hx0)
    constructor
    · nlinarith [hxi, hx0, hx1]
    · have : (0 : ℚ) ≤ (x : ℚ)⁻¹ := by positivity
      linarith
  have hprod : ∏ p ∈ u.primeFactors, (1 - (p : ℚ)⁻¹) ≤ 1 - (q : ℚ)⁻¹ := by
    rw [← Finset.mul_prod_erase u.primeFactors (fun p => (1 - (p : ℚ)⁻¹)) hqmem]
    have hle : ∏ x ∈ u.primeFactors.erase q, (1 - (x : ℚ)⁻¹) ≤ 1 := by
      refine Finset.prod_le_one ?_ ?_
      · intro x hx
        exact (key x (Finset.mem_of_mem_erase hx)).1
      · intro x hx
        exact (key x (Finset.mem_of_mem_erase hx)).2
    calc (1 - (q : ℚ)⁻¹) * ∏ x ∈ u.primeFactors.erase q, (1 - (x : ℚ)⁻¹)
        ≤ (1 - (q : ℚ)⁻¹) * 1 := mul_le_mul_of_nonneg_left hle hq1
      _ = 1 - (q : ℚ)⁻¹ := by ring
  have hstep : (u.totient : ℚ) ≤ (u : ℚ) * (1 - (q : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors u]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  have hmul : (u : ℚ) * (1 - (q : ℚ)⁻¹) * (q : ℚ) = (u : ℚ) * ((q : ℚ) - 1) := by
    field_simp
  have hcast1 : ((u * (q - 1) : ℕ) : ℚ) = (u : ℚ) * ((q : ℚ) - 1) := by
    push_cast
    rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  have hstep2 : ((u.totient * q : ℕ) : ℚ) ≤ ((u * (q - 1) : ℕ) : ℚ) := by
    rw [hcast1]
    push_cast
    calc (u.totient : ℚ) * (q : ℚ) ≤ ((u : ℚ) * (1 - (q : ℚ)⁻¹)) * (q : ℚ) :=
          mul_le_mul_of_nonneg_right hstep (le_of_lt hq0)
      _ = (u : ℚ) * ((q : ℚ) - 1) := hmul
  have hnat : u.totient * q ≤ u * (q - 1) := by exact_mod_cast hstep2
  have hnat2 : q * u.totient ≤ (q - 1) * u := by
    rw [Nat.mul_comm q u.totient, Nat.mul_comm (q - 1) u]
    exact hnat
  have hA : (q - 1) * u = q * u - u := by
    rw [Nat.sub_mul, one_mul]
  have hB : q * (u - u.totient) = q * u - q * u.totient :=
    Nat.mul_sub_left_distrib q u u.totient
  have hC : q * u.totient ≤ q * u - u := by
    rw [← hA]
    exact hnat2
  rw [hB]
  have hqu : u ≤ q * u := by
    have hq1' : 1 ≤ q := hq.one_lt.le
    nlinarith
  calc u = q * u - (q * u - u) := (Nat.sub_sub_self hqu).symm
    _ ≤ q * u - q * u.totient := Nat.sub_le_sub_left hC (q * u)


/-! ### 2. Every prime divisor of `n` is at least `p + 2` -/

theorem q_ge_p_plus_two {n p e q : ℕ} (hn_odd : Odd n) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp8 : p % 8 = 5) (he3 : 3 ≤ e) (he : n + 12 = p ^ e) (hI2 : n - n.totient = p ^ (e - 1))
    (hq : q.Prime) (hdvd : q ∣ n) : p + 2 ≤ q := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn_odd
  have hkey : n ≤ q * p ^ (e - 1) := by
    have h := totient_per_prime n q hn0 hq hdvd
    rwa [hI2] at h
  set P := p ^ (e - 1) with hP
  have hPe : p ^ e = p * P := by
    rw [hP, ← pow_succ']
    congr 1
    omega
  have hPsq : p * p ≤ P := by
    rw [hP]
    have h2 : 2 ≤ e - 1 := by omega
    simpa [pow_two] using Nat.pow_le_pow_right (by omega : 0 < p) h2
  have hZ : (n : ℤ) ≤ (q : ℤ) * (P : ℤ) := by exact_mod_cast hkey
  have huZ : (n : ℤ) + 12 = (p : ℤ) * (P : ℤ) := by
    have h := he
    rw [hPe] at h
    exact_mod_cast h
  have hpZ : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hPsqZ : (p : ℤ) * (p : ℤ) ≤ (P : ℤ) := by exact_mod_cast hPsq
  have hqge : (p : ℤ) - 1 ≤ (q : ℤ) := by
    by_contra hc
    push_neg at hc
    have h1 : (q : ℤ) * (P : ℤ) ≤ ((p : ℤ) - 2) * (P : ℤ) := by
      have h2 : (q : ℤ) ≤ (p : ℤ) - 2 := by linarith
      have hP0 : (0 : ℤ) ≤ (P : ℤ) := by exact_mod_cast Nat.zero_le P
      nlinarith
    nlinarith [hZ, huZ, h1, hPsqZ, hpZ]
  have hq1 : p - 1 ≤ q := by
    have h2 : ((p - 1 : ℕ) : ℤ) ≤ (q : ℤ) := by
      push_cast [show 1 ≤ p by omega]
      exact hqge
    exact_mod_cast h2
  have hpdu : ¬ p ∣ n := by
    intro h
    have hnu : p ∣ n + 12 := by rw [he]; exact dvd_pow_self p (by omega : e ≠ 0)
    have h12 : p ∣ 12 := by
      have h' : p ∣ (n + 12) - n := Nat.dvd_sub hnu h
      simpa using h'
    have hple : p ≤ 12 := Nat.le_of_dvd (by norm_num) h12
    have hpEq : p = 5 := by omega
    rw [hpEq] at h12
    norm_num at h12
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd with h | h
    · exfalso
      rw [h] at hdvd
      exact hn_odd.not_two_dvd_nat hdvd
    · exact Nat.odd_iff.mpr h
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  have hqne : q ≠ p := by
    rintro rfl
    exact hpdu hdvd
  obtain ⟨j, hj⟩ := hqodd
  obtain ⟨k, hk⟩ := hpodd
  omega
/-! ### 3. The per-prime bound `q^(a+1) * (u^2 - σ u * φ u) ≥ u^2` -/

theorem per_prime_bound (u q : ℕ) (hu0 : u ≠ 0) (hq : q.Prime) (hdvd : q ∣ u) :
    u ^ 2 ≤ q ^ (u.factorization q + 1) * (u ^ 2 - σ 1 u * u.totient) := by
  -- `a = u.factorization q ≥ 1`, write `a = a' + 1`.
  have ha1 : 1 ≤ u.factorization q := (hq.dvd_iff_one_le_factorization hu0).mp hdvd
  obtain ⟨a, ha⟩ : ∃ a, u.factorization q = a + 1 := ⟨u.factorization q - 1, by omega⟩
  rw [ha]
  -- Split `u = q ^ (a+1) * m`.
  set m : ℕ := u / q ^ (a + 1) with hmdef
  have hqa : q ^ (a + 1) ∣ u := (hq.pow_dvd_iff_le_factorization hu0).mpr (by omega)
  have hm : q ^ (a + 1) * m = u := by
    rw [hmdef]
    exact Nat.mul_div_cancel' hqa
  -- `q ∤ m`
  have hqm : ¬ q ∣ m := by
    intro hdiv
    have hdvd2 : q ^ (a + 1 + 1) ∣ u := by
      rw [pow_succ, ← hm]
      exact mul_dvd_mul_left _ hdiv
    have hle2 := (hq.pow_dvd_iff_le_factorization hu0).mp hdvd2
    omega
  have hcop : (q ^ (a + 1)).Coprime m :=
    Nat.Coprime.pow_left (a + 1) ((hq.coprime_iff_not_dvd).mpr hqm)
  -- Multiplicativity of `σ` and `φ`.
  have hsig : σ 1 u = σ 1 (q ^ (a + 1)) * σ 1 m := by
    rw [← hm]
    exact ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_sigma hcop
  have hphi : u.totient = (q ^ (a + 1)).totient * m.totient := by
    rw [← hm]
    exact Nat.totient_mul hcop
  -- The reused global bound, applied to `u` and to `m`.
  have hle : σ 1 u * u.totient ≤ u ^ 2 := by
    simpa [pow_two] using sigma_mul_totient_le_sq u
  have hP : σ 1 m * m.totient ≤ m * m := sigma_mul_totient_le_sq m
  -- Closed forms for the prime-power pieces.
  have hgeom : (q - 1) * σ 1 (q ^ (a + 1)) + 1 = q ^ (a + 2) := by
    have e : a + 1 + 1 = a + 2 := by omega
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq, e]
    exact geom_sum_mul_pred q hq.two_le (a + 2)
  have hqm1 : (q - 1) * σ 1 (q ^ (a + 1)) = q ^ (a + 2) - 1 := Nat.eq_sub_of_add_eq hgeom
  have hphiq : (q ^ (a + 1)).totient = q ^ a * (q - 1) := Nat.totient_prime_pow_succ hq a
  -- `σ(q^(a+1)) * φ(q^(a+1)) + q^a = q^(a+2) * q^a`
  have hS : σ 1 (q ^ (a + 1)) * (q ^ (a + 1)).totient + q ^ a = q ^ (a + 2) * q ^ a := by
    have h1 : σ 1 (q ^ (a + 1)) * (q ^ a * (q - 1))
        = q ^ a * ((q - 1) * σ 1 (q ^ (a + 1))) := by ring
    have h2 : q ^ a * (q ^ (a + 2) - 1) = q ^ a * q ^ (a + 2) - q ^ a := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hphiq, h1, hqm1, h2,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (pow_pos hq.pos (a + 2)))]
    exact Nat.mul_comm _ _
  -- Additive form of the `σ u * φ u` identity (no truncated subtraction).
  have hSP : σ 1 u * u.totient + q ^ a * (σ 1 m * m.totient)
      = q ^ (a + 2) * q ^ a * (σ 1 m * m.totient) := by
    have h1 : σ 1 u * u.totient
        = (σ 1 (q ^ (a + 1)) * (q ^ (a + 1)).totient) * (σ 1 m * m.totient) := by
      rw [hsig, hphi]
      ring
    rw [h1, ← Nat.add_mul, hS]
  -- `u ^ 2` in the same shape.
  have hU : u ^ 2 = q ^ (a + 2) * (q ^ a * (m * m)) := by
    rw [← hm, mul_pow]
    have e1 : (q ^ (a + 1)) ^ 2 = q ^ (a + 2) * q ^ a := by
      rw [pow_two, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [e1]
    ring
  -- Cast everything to `ℤ` and finish with nonlinear arithmetic.
  have hSPi : ((σ 1 u * u.totient : ℕ) : ℤ) + ((q ^ a : ℕ) : ℤ) * ((σ 1 m * m.totient : ℕ) : ℤ)
      = ((q ^ (a + 2) : ℕ) : ℤ) * ((q ^ a : ℕ) : ℤ) * ((σ 1 m * m.totient : ℕ) : ℤ) := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) hSP
    push_cast at h
    exact h
  have hPi : ((σ 1 m * m.totient : ℕ) : ℤ) ≤ ((m * m : ℕ) : ℤ) := by
    exact_mod_cast hP
  have hUi : ((u ^ 2 : ℕ) : ℤ) = ((q ^ (a + 2) : ℕ) : ℤ) * (((q ^ a : ℕ) : ℤ) * ((m * m : ℕ) : ℤ)) := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) hU
    push_cast at h
    exact h
  have hSi : ((σ 1 u * u.totient : ℕ) : ℤ) ≤ ((u ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast hle
  have hAi : (0 : ℤ) ≤ ((q ^ a : ℕ) : ℤ) := by positivity
  have hBi : (1 : ℤ) ≤ ((q ^ (a + 2) : ℕ) : ℤ) := by
    have h1 : (1 : ℕ) ≤ q ^ (a + 2) := Nat.one_le_pow (a + 2) q hq.pos
    exact_mod_cast h1
  have hkey : ((u ^ 2 : ℕ) : ℤ)
      ≤ ((q ^ (a + 2) : ℕ) : ℤ) * (((u ^ 2 : ℕ) : ℤ) - ((σ 1 u * u.totient : ℕ) : ℤ)) := by
    nlinarith [mul_nonneg (mul_nonneg hAi (by linarith : (0 : ℤ) ≤ ((q ^ (a + 2) : ℕ) : ℤ) - 1))
      (by linarith : (0 : ℤ) ≤ ((m * m : ℕ) : ℤ) - ((σ 1 m * m.totient : ℕ) : ℤ))]
  have hcast : ((u ^ 2 - σ 1 u * u.totient : ℕ) : ℤ)
      = ((u ^ 2 : ℕ) : ℤ) - ((σ 1 u * u.totient : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]
  have hgoal : ((u ^ 2 : ℕ) : ℤ)
      ≤ ((q ^ (a + 2) * (u ^ 2 - σ 1 u * u.totient) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hcast]
    exact hkey
  exact_mod_cast hgoal


/-! ### 4. Three distinct prime divisors, product bounds (helper lemmas, kernel-checked) -/

-- (1) three distinct elements of a finset of cardinality at least three
theorem exists_three {α : Type*} [DecidableEq α] (S : Finset α) (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  Finset.two_lt_card.mp (by omega)

theorem three_primes_prod_le (u q1 q2 q3 : ℕ) (hu0 : u ≠ 0)
    (h1 : q1.Prime) (h2 : q2.Prime) (h3 : q3.Prime)
    (hd1 : q1 ∣ u) (hd2 : q2 ∣ u) (hd3 : q3 ∣ u)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) :
    q1 * q2 * q3 ≤ u := by
  have hc12 : q1.Coprime q2 := (Nat.coprime_primes h1 h2).mpr h12
  have hc13 : q1.Coprime q3 := (Nat.coprime_primes h1 h3).mpr h13
  have hc23 : q2.Coprime q3 := (Nat.coprime_primes h2 h3).mpr h23
  have hdvd : q1 * q2 * q3 ∣ u := by
    have h12' : q1 * q2 ∣ u := hc12.mul_dvd_of_dvd_of_dvd hd1 hd2
    exact (hc13.mul_left hc23).mul_dvd_of_dvd_of_dvd h12' hd3
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hdvd

theorem pow_factorization_dvd (u q : ℕ) : q ^ u.factorization q ∣ u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · by_cases hq : q.Prime
    · exact (hq.pow_dvd_iff_le_factorization hu0).mpr le_rfl
    · rw [Nat.factorization_eq_zero_of_not_prime u hq, pow_zero]
      exact one_dvd u

theorem three_pow_prod_le (u q1 q2 q3 : ℕ) (hu0 : u ≠ 0)
    (h1 : q1.Prime) (h2 : q2.Prime) (h3 : q3.Prime)
    (hd1 : q1 ∣ u) (hd2 : q2 ∣ u) (hd3 : q3 ∣ u)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) :
    q1 ^ u.factorization q1 * q2 ^ u.factorization q2 * q3 ^ u.factorization q3 ≤ u := by
  have hc12 : q1.Coprime q2 := (Nat.coprime_primes h1 h2).mpr h12
  have hc13 : q1.Coprime q3 := (Nat.coprime_primes h1 h3).mpr h13
  have hc23 : q2.Coprime q3 := (Nat.coprime_primes h2 h3).mpr h23
  have hp1 : q1 ^ u.factorization q1 ∣ u := pow_factorization_dvd u q1
  have hp2 : q2 ^ u.factorization q2 ∣ u := pow_factorization_dvd u q2
  have hp3 : q3 ^ u.factorization q3 ∣ u := pow_factorization_dvd u q3
  have hdvd :
      q1 ^ u.factorization q1 * q2 ^ u.factorization q2 * q3 ^ u.factorization q3 ∣ u := by
    have h12' : q1 ^ u.factorization q1 * q2 ^ u.factorization q2 ∣ u :=
      (hc12.pow _ _).mul_dvd_of_dvd_of_dvd hp1 hp2
    exact ((hc13.pow _ _).mul_left (hc23.pow _ _)).mul_dvd_of_dvd_of_dvd h12' hp3
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hdvd

/-! ### 5. Arithmetic margin for `e ≥ 11` (helper, kernel-checked) -/

theorem huge_e12 (p e : ℕ) (hp : 5 ≤ p) (he : 11 ≤ e) :
    (4 * p ^ (e - 1)) ^ 3 < (p ^ e - 12) ^ 4 := by
  have he1 : 1 ≤ e := by omega
  have hp1 : 1 ≤ p := by omega
  have hpe24 : 24 ≤ p ^ e := by
    have h1 : (5 : ℕ) ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp 11
    have h2 : p ^ 11 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    have h3 : (5 : ℕ) ^ 11 = 48828125 := by norm_num
    omega
  have hbig : 1024 < p ^ (e + 3) := by
    have h1 : (5 : ℕ) ^ 14 ≤ p ^ 14 := Nat.pow_le_pow_left hp 14
    have h2 : p ^ 14 ≤ p ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (5 : ℕ) ^ 14 = 6103515625 := by norm_num
    omega
  have hpow : p ^ (e + 3) * (p ^ (e - 1)) ^ 3 = (p ^ e) ^ 4 := by
    rw [← pow_mul, ← pow_add, ← pow_mul]
    congr 1
    omega
  have hkey2 : 1024 * (p ^ (e - 1)) ^ 3 < (p ^ e) ^ 4 := hpow ▸
    (Nat.mul_lt_mul_of_pos_right hbig (by positivity : (0 : ℕ) < (p ^ (e - 1)) ^ 3))
  have hsq : p ^ e ≤ 2 * (p ^ e - 12) := by omega
  have h4 : (p ^ e) ^ 4 ≤ 16 * (p ^ e - 12) ^ 4 := by
    have h := Nat.pow_le_pow_left hsq 4
    have h16 : (2 * (p ^ e - 12)) ^ 4 = 16 * (p ^ e - 12) ^ 4 := by
      rw [mul_pow]; norm_num
    linarith
  have h16 : 16 * ((4 * p ^ (e - 1)) ^ 3) = 1024 * (p ^ (e - 1)) ^ 3 := by ring
  have key : 16 * ((4 * p ^ (e - 1)) ^ 3) < 16 * (p ^ e - 12) ^ 4 := by
    rw [h16]
    calc 1024 * (p ^ (e - 1)) ^ 3 < (p ^ e) ^ 4 := hkey2
      _ ≤ 16 * (p ^ e - 12) ^ 4 := h4
  exact Nat.lt_of_mul_lt_mul_left key

/-! ### 6. The elimination -/

theorem main : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H3 := by
  intro n p e hn_odd hA hp hp8 he8 heq hcard
  obtain ⟨hnp, hn1, hφ, hσ⟩ := hA
  have hp5 : 5 ≤ p := by
    have ht := hp.two_le
    have h2 : (2 : ℕ) % 8 = 2 := by norm_num
    have h3 : (3 : ℕ) % 8 = 3 := by norm_num
    omega
  have he3 : 3 ≤ e := by omega
  have hn0 : n ≠ 0 := by omega
  set S : ℕ := ∑ k ∈ Finset.range e, p ^ k with hS
  set P : ℕ := p ^ (e - 1) with hP
  set T : ℕ := p ^ e with hT
  have hSp : (p - 1) * S + 1 = T := by
    rw [hS, hT]
    exact geom_sum_mul_pred p (by omega) e
  have hTP : T = P * p := by
    rw [hT, hP, ← pow_succ]
    congr 1
    omega
  have hnT : n + 12 = T := by rw [hT]; exact heq
  -- (I1) `σ 1 n = n + S`
  have hI1 : σ 1 n = n + S := by
    have h := hσ
    rw [heq, ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ] at h
    omega
  -- (I2) `φ n = n - P`
  have hI2 : n.totient + P = n := by
    have h := hφ
    rw [heq, Nat.totient_prime_pow hp (by omega : 0 < e)] at h
    have hPe : P * (p - 1) = P * p - P := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hPT : P ≤ T := by rw [hTP]; exact Nat.le_mul_of_pos_right P (by omega)
    rw [hPe, ← hTP, ← hnT] at h
    omega
  have hI2' : n - n.totient = P := by omega
  -- three distinct prime divisors with odd exponent
  obtain ⟨q1, hq1S, q2, hq2S, q3, hq3S, h12, h13, h23⟩ :=
    exists_three (n.primeFactors.filter fun q => Odd (n.factorization q)) hcard
  have hq1p : q1.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq1S).1).1
  have hq1d : q1 ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq1S).1).2.1
  have hq2p : q2.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq2S).1).1
  have hq2d : q2 ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq2S).1).2.1
  have hq3p : q3.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq3S).1).1
  have hq3d : q3 ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq3S).1).2.1
  -- per-prime bound
  have hb1 : n ^ 2 ≤ q1 ^ (n.factorization q1 + 1) * (n ^ 2 - σ 1 n * n.totient) :=
    per_prime_bound n q1 hn0 hq1p hq1d
  have hb2 : n ^ 2 ≤ q2 ^ (n.factorization q2 + 1) * (n ^ 2 - σ 1 n * n.totient) :=
    per_prime_bound n q2 hn0 hq2p hq2d
  have hb3 : n ^ 2 ≤ q3 ^ (n.factorization q3 + 1) * (n ^ 2 - σ 1 n * n.totient) :=
    per_prime_bound n q3 hn0 hq3p hq3d
  set N : ℕ := n ^ 2 - σ 1 n * n.totient with hN
  have hsig : σ 1 n * n.totient ≤ n ^ 2 := by
    have h := sigma_mul_totient_le_sq n
    linarith
  have hNd : N + σ 1 n * n.totient = n ^ 2 := by
    rw [hN]
    exact Nat.sub_add_cancel hsig
  -- product bound `Y1 Y2 Y3 ≤ n^2`
  have hYle : q1 ^ (n.factorization q1 + 1) * q2 ^ (n.factorization q2 + 1)
      * q3 ^ (n.factorization q3 + 1) ≤ n ^ 2 := by
    have ha := three_pow_prod_le n q1 q2 q3 hn0 hq1p hq2p hq3p hq1d hq2d hq3d h12 h13 h23
    have hb := three_primes_prod_le n q1 q2 q3 hn0 hq1p hq2p hq3p hq1d hq2d hq3d h12 h13 h23
    have he1 : q1 ^ (n.factorization q1 + 1) * q2 ^ (n.factorization q2 + 1)
        * q3 ^ (n.factorization q3 + 1)
        = (q1 ^ n.factorization q1 * q2 ^ n.factorization q2 * q3 ^ n.factorization q3)
          * (q1 * q2 * q3) := by
      rw [pow_succ q1, pow_succ q2, pow_succ q3]
      ring
    rw [he1]
    calc _ ≤ n * n := Nat.mul_le_mul ha hb
      _ = n ^ 2 := by ring
  -- `N^3 ≥ n^4`
  have hb1' : n ^ 2 ≤ q1 ^ (n.factorization q1 + 1) * N := by rw [hN]; exact hb1
  have hb2' : n ^ 2 ≤ q2 ^ (n.factorization q2 + 1) * N := by rw [hN]; exact hb2
  have hb3' : n ^ 2 ≤ q3 ^ (n.factorization q3 + 1) * N := by rw [hN]; exact hb3
  have hmul3 : (n ^ 2) ^ 3 ≤ (q1 ^ (n.factorization q1 + 1) * q2 ^ (n.factorization q2 + 1)
      * q3 ^ (n.factorization q3 + 1)) * N ^ 3 := by
    have h1 : n ^ 2 * n ^ 2 * n ^ 2 ≤ (q1 ^ (n.factorization q1 + 1) * N)
        * (q2 ^ (n.factorization q2 + 1) * N) * (q3 ^ (n.factorization q3 + 1) * N) :=
      Nat.mul_le_mul (Nat.mul_le_mul hb1' hb2') hb3'
    calc (n ^ 2) ^ 3 = n ^ 2 * n ^ 2 * n ^ 2 := by ring
      _ ≤ _ := h1
      _ = (q1 ^ (n.factorization q1 + 1) * q2 ^ (n.factorization q2 + 1)
            * q3 ^ (n.factorization q3 + 1)) * N ^ 3 := by ring
  have hN3 : n ^ 4 ≤ N ^ 3 := by
    have h1 : (n ^ 2) ^ 3 ≤ n ^ 2 * N ^ 3 := le_trans hmul3 (Nat.mul_le_mul_right _ hYle)
    have h2 : (n ^ 2) ^ 3 = n ^ 4 * n ^ 2 := by ring
    have h3 : n ^ 2 * N ^ 3 = N ^ 3 * n ^ 2 := by ring
    rw [h2, h3] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  -- `N ≤ 4 P`
  obtain ⟨a, ha⟩ : ∃ a, a + P = n := ⟨n - P, Nat.sub_add_cancel (by omega : P ≤ n)⟩
  have hNd' : N + (n + S) * a = n ^ 2 := by
    have h1 : n.totient = a := by omega
    rw [← h1, ← hI1]
    exact hNd
  have hdist : (n + S) * a = n * a + S * a := by ring
  have hn2 : n ^ 2 = n * a + n * P := by
    have h1 : n = a + P := by omega
    rw [h1]
    ring
  have hNa : N + S * a = n * P := by linarith [hNd', hdist, hn2]
  have hkey : (p - 1) * N + ((p - 1) * S) * a = (p - 1) * (n * P) := by
    have h1 : (p - 1) * (N + S * a) = (p - 1) * (n * P) := by rw [hNa]
    have h2 : (p - 1) * (N + S * a) = (p - 1) * N + ((p - 1) * S) * a := by ring
    rw [h2] at h1
    exact h1
  have hp1 : 1 ≤ p := by omega
  have hsub1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hSpZ : ((p : ℤ) - 1) * (S : ℤ) = (P : ℤ) * (p : ℤ) - 1 := by
    have hSpT : (p - 1) * S + 1 = P * p := by rw [hSp, hTP]
    have h := congrArg (fun t : ℕ => (t : ℤ)) hSpT
    push_cast at h
    rw [hsub1] at h
    linarith
  have hkeyZ : ((p : ℤ) - 1) * (N : ℤ) + (((p : ℤ) - 1) * (S : ℤ)) * (a : ℤ)
      = ((p : ℤ) - 1) * ((n : ℤ) * (P : ℤ)) := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) hkey
    push_cast at h
    rw [hsub1] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have haZ : (a : ℤ) + (P : ℤ) = (n : ℤ) := by exact_mod_cast ha
  have hnZ : (n : ℤ) + 12 = (P : ℤ) * (p : ℤ) := by
    have h : n + 12 = P * p := by rw [hnT, hTP]
    exact_mod_cast h
  have hid : (N : ℤ) * ((p : ℤ) - 1) = (P : ℤ) * ((p : ℤ) + 11) - 12 := by
    nlinarith only [hkeyZ, haZ, hnZ, hSpZ]
  have hpZ : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hPZ : (0 : ℤ) < (P : ℤ) := by
    have h1 : 0 < P := by rw [hP]; exact Nat.pow_pos (by omega : 0 < p)
    exact_mod_cast h1
  have hle : (P : ℤ) * ((p : ℤ) + 11) - 12 ≤ ((p : ℤ) - 1) * (4 * (P : ℤ)) := by
    nlinarith only [hpZ, hPZ]
  have hfinalZ : (N : ℤ) * ((p : ℤ) - 1) ≤ ((p : ℤ) - 1) * (4 * (P : ℤ)) := by
    linarith only [hid, hle]
  have hNbZ : (N : ℤ) ≤ 4 * (P : ℤ) := by nlinarith only [hfinalZ, hpZ]
  have hNb : N ≤ 4 * P := by
    have h : ((N : ℕ) : ℤ) ≤ ((↑(4 * P) : ℤ)) := by
      push_cast only [Nat.cast_mul, Nat.cast_ofNat]
      exact hNbZ
    exact Int.ofNat_le.mp h
  -- case split on `e`
  by_cases heq3 : e = 3
  · have hT3 : T = p ^ 3 := by rw [hT, heq3]
    have hn3 : n = p ^ 3 - 12 := by omega
    have h1 := q_ge_p_plus_two hn_odd hp hp5 hp8 he3 heq hI2' hq1p hq1d
    have h2 := q_ge_p_plus_two hn_odd hp hp5 hp8 he3 heq hI2' hq2p hq2d
    have h3 := q_ge_p_plus_two hn_odd hp hp5 hp8 he3 heq hI2' hq3p hq3d
    have hprod := three_primes_prod_le n q1 q2 q3 hn0 hq1p hq2p hq3p hq1d hq2d hq3d h12 h13 h23
    have h12' : (p + 2) * (p + 2) ≤ q1 * q2 := Nat.mul_le_mul h1 h2
    have h3ge : (p + 2) ^ 3 ≤ q1 * q2 * q3 := by
      calc (p + 2) ^ 3 = (p + 2) * (p + 2) * (p + 2) := by ring
        _ ≤ q1 * q2 * (p + 2) := Nat.mul_le_mul_right _ h12'
        _ ≤ q1 * q2 * q3 := Nat.mul_le_mul_left _ h3
    have hle' : (p + 2) ^ 3 ≤ n := le_trans h3ge hprod
    have hgt : p ^ 3 - 12 < (p + 2) ^ 3 := by
      have hp3 : p ^ 3 < (p + 2) ^ 3 :=
        Nat.pow_lt_pow_left (by omega : p < p + 2) (by omega : 3 ≠ 0)
      have h12'' : p ^ 3 - 12 ≤ p ^ 3 := Nat.sub_le _ _
      omega
    omega
  · have he11 : 11 ≤ e := by omega
    have hbig := huge_e12 p e hp5 he11
    have hmono : N ^ 3 ≤ (4 * P) ^ 3 := Nat.pow_le_pow_left hNb 3
    have hpe : p ^ e - 12 = n := by
      have h1 : p ^ e = n + 12 := by rw [← hT, ← hnT]
      rw [h1, Nat.add_sub_cancel]
    have hlt : n ^ 4 < n ^ 4 := by
      calc n ^ 4 ≤ N ^ 3 := hN3
        _ ≤ (4 * P) ^ 3 := hmono
        _ < (p ^ e - 12) ^ 4 := hbig
        _ = n ^ 4 := by rw [hpe]
    exact (lt_irrefl (n ^ 4)) hlt

end W1H3

/-- W1 director wiring: the submitted target. -/
theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H3 := W1H3.main
