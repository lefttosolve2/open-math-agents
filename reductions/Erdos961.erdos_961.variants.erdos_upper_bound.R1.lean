import FormalConjectures.ErdosProblems.«961»

-- Reduction Erdos961.erdos_961.variants.erdos_upper_bound.R1 of Erdős Problem 961 — Erdős's upper bound
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The binomial-coefficient lemmas follow the merged proof Erdos961.erdos_961.sylvester_schur
-- (proofs/Erdos961.erdos_961.sylvester_schur.lean, Apache-2.0).

/-!
# Erdős's bound `f(k) < 3k / log k` from short-interval primes and `θ(x) ≤ 1.01x`

Let `L = log k` and `n = ⌊2.99 k / L⌋`. Suppose `m ≥ k + 1` and every number in `[m, m + n)` is
`(k+1)`-smooth. Put `M = m + n - 1` and `C = M.choose n`. Every prime factor of `C` divides a number
of the block, so it is at most `k`; prime powers dividing `C` are at most `M`, and primes `p` with
`M < p²` divide `C` at most once. Also `m^n ≤ n^n C`.

* Case A, `m^{37/50} ≤ n - 1`: `H1` puts a prime in `(m, m + n - 1]`, which is not smooth.
* Case B, `n - 1 < m^{37/50}` and `log m ≤ 1.9 L`: `C ≤ M^{π(√M)} · k#`, so
  `n log m - n log n ≤ 2√M log M + θ(k) ≤ 1.02 k`, while `log m > (50/37) log (n - 1)` gives
  `n log m - n log n ≥ (13/37) n log n - 3 ≥ 1.036 k`.
* Case C, `log m > 1.9 L`: `C ≤ M^{π(k)}` with `π(k) ≤ 1.2 k / L` (from `H2`), so
  `(n - π(k)) log m ≤ n log n + π(k) log 2`, i.e. `3.38 k ≤ 3.11 k`.

Inputs:
* `H1`: a prime in `(x, x + x^{37/50}]` for all large real `x` (primes in short intervals);
* `H2`: `log (N#) = θ(N) ≤ 1.01 N` for all large `N` (a consequence of the prime number theorem).
-/

namespace OMA.R_Erdos961_erdos_961_variants_erdos_upper_bound_R1

open Filter Real Finset

/-- Zero-free region beating every multiple of `log log t / log t` (Chudakov 1936; implied by
Vinogradov–Korobov): for every `M`, nontrivial zeros `ρ = β + iγ` with `|γ|` large have
`β ≤ 1 - M log log |γ| / log |γ|`. -/
def H1 : Prop :=
  ∀ M : ℝ, ∃ T0 : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T0 ≤ |ρ.im| →
    ρ.re ≤ 1 - M * Real.log (Real.log |ρ.im|) / Real.log |ρ.im|

/-- Zero density with exponent `18/5`: for `1/2 ≤ σ ≤ 1` and `T ≥ 2`, the nontrivial zeros of `ζ` with
`|Im ρ| ≤ T` and `Re ρ ≥ σ`, counted with multiplicity, number at most `C T^(A(1-σ)) log^B T`
with `A ≤ 18/5` (Ingham's theorem gives `A = 3`). Stated for every finite set of such zeros. -/
def H2 : Prop :=
  ∃ (A : ℝ) (B : ℕ) (C : ℝ), A ≤ 18 / 5 ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
    ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ σ ≤ ρ.re) →
      ∑ ρ ∈ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) ≤ C * T ^ (A * (1 - σ)) * Real.log T ^ B

/-- The analytic assembly (Ingham's method): the zero-free region and the zero-density estimate give
primes in short intervals `(x, x + y]`, `x^(37/50) ≤ y ≤ x`, of the expected order `y / log x`. -/
def H3 : Prop :=
  (∀ M : ℝ, ∃ T0 : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T0 ≤ |ρ.im| →
      ρ.re ≤ 1 - M * Real.log (Real.log |ρ.im|) / Real.log |ρ.im|) →
  (∃ (A : ℝ) (B : ℕ) (C : ℝ), A ≤ 18 / 5 ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ σ ≤ ρ.re) →
        ∑ ρ ∈ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) ≤ C * T ^ (A * (1 - σ)) * Real.log T ^ B) →
  ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (37 / 50 : ℝ) ≤ y → y ≤ x →
    c * y / Real.log x ≤ (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ)

/-- Chebyshev's `θ(N) = log (N#)` is at most `1.01 N` for all large `N` (a consequence of the prime
number theorem `θ(x) ~ x`). -/
def H4 : Prop :=
  ∀ᶠ N : ℕ in atTop, Real.log (primorial N) ≤ 101 / 100 * N

lemma pc_le_succ (k : ℕ) : ((Finset.range (k + 1)).filter Nat.Prime).card ≤ k + 1 := by
  calc _ ≤ (Finset.range (k + 1)).card := Finset.card_filter_le _ _
    _ = k + 1 := Finset.card_range _

/-- A smooth block forces every prime factor of `(m + n - 1).choose n` to be at most `k`. -/
lemma prime_le_of_dvd_choose {k m n : ℕ} (hm : 1 ≤ m)
    (hs : ∀ i ∈ Set.Ico m (m + n), i ∈ Nat.smoothNumbers (k + 1))
    {p : ℕ} (hp : p.Prime) (hd : p ∣ (m + n - 1).choose n) : p ≤ k := by
  have hdesc : p ∣ (m + n - 1).descFactorial n := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Dvd.dvd.mul_left hd _
  rw [Nat.descFactorial_eq_prod_range] at hdesc
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdesc
  rw [Finset.mem_range] at hi
  have hmem := hs (m + n - 1 - i) ⟨by omega, by omega⟩
  rw [Nat.mem_smoothNumbers] at hmem
  have := hmem.2 p ((Nat.mem_primeFactorsList hmem.1).2 ⟨hp, hpi⟩)
  omega

lemma pow_le_choose_mul {m n : ℕ} (hm : 1 ≤ m) :
    m ^ n ≤ n ^ n * (m + n - 1).choose n := by
  have h1 := Nat.pow_sub_le_descFactorial (m + n - 1) n
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have : m + n - 1 + 1 - n = m := by omega
  rw [this] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow n))

/-- `C ≤ M ^ π(k)` when every prime factor of `C = M.choose n` is at most `k`. -/
lemma choose_le_pow_pc {M n k : ℕ} (hM : 0 < M) (hnM : n ≤ M)
    (H : ∀ p, p.Prime → p ∣ M.choose n → p ≤ k) :
    M.choose n ≤ M ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
  have hC : M.choose n ≠ 0 := (Nat.choose_pos hnM).ne'
  calc M.choose n = ∏ p ∈ (M.choose n).primeFactors, p ^ (M.choose n).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC).symm
    _ ≤ ∏ _p ∈ (M.choose n).primeFactors, M :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hM
    _ = M ^ (M.choose n).primeFactors.card := Finset.prod_const _
    _ ≤ M ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
        apply Nat.pow_le_pow_right hM
        apply Finset.card_le_card
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpk := H p hpp (Nat.dvd_of_mem_primeFactors hp)
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hpp⟩

/-- `C ≤ M ^ π(√M) · k#` when every prime factor of `C = M.choose n` is at most `k`. -/
lemma choose_le_split {M n k : ℕ} (hM : 0 < M) (hnM : n ≤ M)
    (H : ∀ p, p.Prime → p ∣ M.choose n → p ≤ k) :
    M.choose n ≤ M ^ ((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card * primorial k := by
  have hC : M.choose n ≠ 0 := (Nat.choose_pos hnM).ne'
  calc M.choose n = ∏ p ∈ (M.choose n).primeFactors, p ^ (M.choose n).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC).symm
    _ = (∏ p ∈ (M.choose n).primeFactors.filter (fun p => p ≤ Nat.sqrt M),
          p ^ (M.choose n).factorization p) *
        (∏ p ∈ (M.choose n).primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt M),
          p ^ (M.choose n).factorization p) :=
        (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ M ^ ((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card * primorial k := by
        apply Nat.mul_le_mul
        · calc _ ≤ ∏ _p ∈ (M.choose n).primeFactors.filter (fun p => p ≤ Nat.sqrt M), M :=
                Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hM
            _ = M ^ ((M.choose n).primeFactors.filter (fun p => p ≤ Nat.sqrt M)).card :=
                Finset.prod_const _
            _ ≤ M ^ ((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card := by
                apply Nat.pow_le_pow_right hM
                apply Finset.card_le_card
                intro p hp
                simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
                exact ⟨by omega, Nat.prime_of_mem_primeFactors hp.1⟩
        · calc _ ≤ ∏ p ∈ (M.choose n).primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt M), p := by
                apply Finset.prod_le_prod'
                intro p hp
                simp only [Finset.mem_filter] at hp
                have hpp := Nat.prime_of_mem_primeFactors hp.1
                have hlt : M < p ^ 2 := Nat.sqrt_lt'.mp (by omega)
                have h1 := Nat.factorization_choose_le_one (k := n) hlt
                calc p ^ (M.choose n).factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hpp.pos h1
                  _ = p := pow_one p
            _ ≤ primorial k := by
                unfold primorial
                apply Finset.prod_le_prod_of_subset_of_one_le'
                · intro p hp
                  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
                  have hpp := Nat.prime_of_mem_primeFactors hp.1
                  have := H p hpp (Nat.dvd_of_mem_primeFactors hp.1)
                  exact ⟨by omega, hpp⟩
                · intro p hp _
                  simp only [Finset.mem_filter] at hp
                  exact hp.2.one_lt.le

/-- `π(k) ≤ y + 1 + θ(k) / log y` for `y > 1`. -/
lemma pc_le (k : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) ≤ y + 1 + Real.log (primorial k) / Real.log y := by
  classical
  have hly : 0 < Real.log y := Real.log_pos hy
  set S := (Finset.range (k + 1)).filter Nat.Prime with hS
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun p : ℕ => (p : ℝ) ≤ y)
  have h1 : ((S.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ y + 1 := by
    have hsub : S.filter (fun p : ℕ => (p : ℝ) ≤ y) ⊆ Finset.range (⌊y⌋₊ + 1) := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor hp.2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    calc _ ≤ ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ y + 1 := by push_cast; linarith
  have hprim : Real.log (primorial k) = ∑ p ∈ S, Real.log p := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact_mod_cast hp.2.ne_zero
  have h2 : ((S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y ≤
      Real.log (primorial k) := by
    rw [hprim]
    calc _ = ∑ _p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), Real.log y := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_filter] at hp
          exact Real.log_le_log (by linarith) (by linarith [not_le.mp hp.2])
      _ ≤ ∑ p ∈ S, Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p hp _
          simp only [hS, Finset.mem_filter] at hp
          exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  have h3 : ((S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) ≤
      Real.log (primorial k) / Real.log y := by
    rw [le_div_iff₀ hly]; exact h2
  have hpc : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) = ((S.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) +
      ((S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [hpc]
  linarith

lemma sq_le_aux {s E : ℝ} (_hs : 0 ≤ s) (hE : 0 ≤ E) (h : s ^ 2 ≤ 4 * E ^ 2) : s ≤ 2 * E := by
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The core: for `k` satisfying explicit numerical conditions, `n = ⌊2.99 k / log k⌋` works. -/
lemma prop_of_large {X : ℝ}
    (hX : ∀ x : ℝ, X ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ (37 / 50 : ℝ))
    (k : ℕ) (hkX : X ≤ k) (hk1000 : 1000 ≤ (k : ℝ))
    (hθ : Real.log (primorial k) ≤ 101 / 100 * k)
    (ha : 100 * Real.log k ≤ k)
    (hb : 200 * (2 * Real.exp (95 / 100 * Real.log k) + 1) * Real.log k ≤ k)
    (hc : 100 * (Real.exp (9 / 10 * Real.log k) + 1) * Real.log k ≤ 7 * k)
    (hd : 100 * Real.log (Real.log k) ≤ Real.log k) (he : 7 ≤ Real.log k) :
    Erdos961.Erdos961Prop k ⌊299 / 100 * (k : ℝ) / Real.log k⌋₊ := by
  intro m hm
  by_contra hcon
  push Not at hcon
  set L := Real.log k with hL
  set n := ⌊299 / 100 * (k : ℝ) / L⌋₊ with hn
  have hL0 : 0 < L := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  set K := (k : ℝ) / L with hK
  have hKL : K * L = k := div_mul_cancel₀ _ hL0.ne'
  have hK100 : 100 ≤ K := by rw [hK, le_div_iff₀ hL0]; linarith
  have hKk : K ≤ k / 7 := by
    rw [hK]; exact div_le_div_of_nonneg_left hk0.le (by norm_num) he
  have hn1 : (n : ℝ) ≤ 299 / 100 * K := by
    have := Nat.floor_le (a := 299 / 100 * (k : ℝ) / L) (by positivity)
    rw [← hn] at this
    calc (n : ℝ) ≤ 299 / 100 * (k : ℝ) / L := this
      _ = 299 / 100 * K := by rw [hK]; ring
  have hn2 : 298 / 100 * K ≤ n := by
    have := Nat.sub_one_lt_floor (299 / 100 * (k : ℝ) / L)
    rw [← hn] at this
    have e : 299 / 100 * (k : ℝ) / L = 299 / 100 * K := by rw [hK]; ring
    rw [e] at this
    linarith
  have hnk : (n : ℝ) ≤ k := by linarith
  have hnk' : n ≤ k := by exact_mod_cast hnk
  have hn2' : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by omega
  have hmR : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
  have hn0 : (0 : ℝ) < n := by linarith
  have H := fun p (hp : Nat.Prime p) (hd : p ∣ (m + n - 1).choose n) =>
    prime_le_of_dvd_choose hm1 hcon hp hd
  set M := m + n - 1 with hM
  have hMpos : 0 < M := by omega
  have hnM : n ≤ M := by omega
  have hM2m : (M : ℝ) ≤ 2 * m := by
    have : M ≤ 2 * m := by omega
    exact_mod_cast this
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlogM : Real.log M ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) hm0.ne']
    exact Real.log_le_log (by linarith) hM2m
  set C := M.choose n with hC
  have hCpos : 0 < C := Nat.choose_pos hnM
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hCpos
  -- lower bound: n log m ≤ n log n + log C
  have hlow : (n : ℝ) * Real.log m ≤ n * Real.log n + Real.log C := by
    have h := pow_le_choose_mul (n := n) hm1
    have h' : ((m : ℝ)) ^ n ≤ (n : ℝ) ^ n * C := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rw [Real.log_mul (by positivity) hC0.ne', Real.log_pow, Real.log_pow] at this
    exact this
  by_cases hA : (m : ℝ) ^ (37 / 50 : ℝ) ≤ n - 1
  · -- Case A: a prime in the block
    obtain ⟨p, hp, hp1, hp2⟩ := hX m (by linarith)
    have hpm : m < p := by exact_mod_cast hp1
    have hpM : p < m + n := by
      have : (p : ℝ) < m + n := by linarith
      exact_mod_cast this
    have hs := hcon p ⟨hpm.le, hpM⟩
    rw [Nat.mem_smoothNumbers] at hs
    have := hs.2 p ((Nat.mem_primeFactorsList hs.1).2 ⟨hp, dvd_refl p⟩)
    omega
  push Not at hA
  -- log (n - 1) < (37/50) log m
  have hlogn1 : Real.log ((n : ℝ) - 1) < 37 / 50 * Real.log m := by
    have := Real.log_lt_log (by linarith) hA
    rwa [Real.log_rpow hm0] at this
  have hdiff : (n : ℝ) * Real.log n - 2 ≤ n * Real.log ((n : ℝ) - 1) := by
    have hpos : 0 < (n : ℝ) / (n - 1) := by apply div_pos <;> linarith
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div hn0.ne' (by linarith)] at h1
    have hne : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) / (n - 1) - 1 = 1 / (n - 1) := by
      rw [div_sub_one hne]; congr 1; ring
    rw [h2] at h1
    have h3 : (n : ℝ) * (1 / (n - 1)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    have h4 := mul_le_mul_of_nonneg_left h1 hn0.le
    linarith
  have hmlow : 50 / 37 * ((n : ℝ) * Real.log n - 2) ≤ n * Real.log m := by
    have : (n : ℝ) * Real.log ((n : ℝ) - 1) ≤ n * (37 / 50 * Real.log m) :=
      mul_le_mul_of_nonneg_left hlogn1.le hn0.le
    linarith
  by_cases hB : Real.log m ≤ 19 / 10 * L
  · -- Case B
    set E := Real.exp (95 / 100 * L) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hU := choose_le_split hMpos hnM H
    have hU' : (C : ℝ) ≤ (M : ℝ) ^ ((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card * primorial k := by exact_mod_cast hU
    have hprim0 : (0 : ℝ) < primorial k := by exact_mod_cast primorial_pos k
    have hlogC : Real.log C ≤ ((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card * Real.log M + Real.log (primorial k) := by
      have := Real.log_le_log hC0 hU'
      rw [Real.log_mul (by positivity) hprim0.ne', Real.log_pow] at this
      exact this
    have hs : (Nat.sqrt M : ℝ) ≤ 2 * E := by
      have h1 : ((Nat.sqrt M : ℕ) : ℝ) ^ 2 ≤ M := by exact_mod_cast Nat.sqrt_le' M
      have h2 : (m : ℝ) ≤ E ^ 2 := by
        rw [hE, ← Real.exp_nat_mul]
        calc (m : ℝ) = Real.exp (Real.log m) := (Real.exp_log hm0).symm
          _ ≤ Real.exp (((2 : ℕ) : ℝ) * (95 / 100 * L)) := by
            apply Real.exp_le_exp.mpr; push_cast; linarith
      have h3 : (0 : ℝ) ≤ (Nat.sqrt M : ℝ) := by positivity
      exact sq_le_aux h3 hE0.le (by have := sq_nonneg E; linarith)
    have hpcs : (((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card : ℝ) ≤ 2 * E + 1 := by
      have : (((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card : ℝ) ≤ (Nat.sqrt M : ℝ) + 1 := by exact_mod_cast pc_le_succ _
      linarith
    have hlogM2 : Real.log M ≤ 2 * L := by
      have := Real.log_two_lt_d9
      linarith
    have hterm : (((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card : ℝ) * Real.log M ≤ (2 * E + 1) * (2 * L) :=
      mul_le_mul hpcs hlogM2 hlogM0 (by positivity)
    have hlogC' : Real.log C ≤ 102 / 100 * k := by
      have : (2 * E + 1) * (2 * L) ≤ k / 100 := by linarith
      linarith
    -- n log n ≥ 2.9502 k
    have hlogn : L - Real.log L ≤ Real.log n := by
      have : Real.log K = L - Real.log L := by rw [hK, Real.log_div hk0.ne' hL0.ne']
      rw [← this]
      exact Real.log_le_log (by linarith) (by linarith)
    have hT : 29502 / 10000 * (k : ℝ) ≤ n * Real.log n := by
      have h1 : 99 / 100 * L ≤ Real.log n := by linarith
      have h2 : (298 / 100 * K) * (99 / 100 * L) ≤ n * Real.log n :=
        mul_le_mul hn2 h1 (by positivity) hn0.le
      linarith
    linarith
  · -- Case C
    push Not at hB
    have hU := choose_le_pow_pc hMpos hnM H
    have hU' : (C : ℝ) ≤ (M : ℝ) ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by exact_mod_cast hU
    have hlogC : Real.log C ≤ ((Finset.range (k + 1)).filter Nat.Prime).card * Real.log M := by
      have := Real.log_le_log hC0 hU'
      rwa [Real.log_pow] at this
    set E := Real.exp (9 / 10 * L) with hE
    have hE1 : 1 < E := by
      have h0 : (0 : ℝ) < 9 / 10 * L := by positivity
      have := Real.exp_lt_exp.mpr h0
      rwa [Real.exp_zero] at this
    have hpc := pc_le k hE1
    rw [hE, Real.log_exp] at hpc
    have hpcK : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) ≤ 12 / 10 * K := by
      have h1 : E + 1 ≤ 7 / 100 * K := by
        rw [hK, mul_div_assoc', le_div_iff₀ hL0]; linarith
      have h2 : Real.log (primorial k) / (9 / 10 * L) ≤ 101 / 90 * K := by
        rw [div_le_iff₀ (by positivity)]
        have : 101 / 90 * K * (9 / 10 * L) = 101 / 100 * (k : ℝ) := by rw [← hKL]; ring
        linarith
      linarith
    have hpc0 : (0 : ℝ) ≤ ((Finset.range (k + 1)).filter Nat.Prime).card := by positivity
    have hlogm0 : 0 < Real.log m := by linarith
    have h1 : (n : ℝ) * Real.log m ≤ n * Real.log n + ((Finset.range (k + 1)).filter Nat.Prime).card * (Real.log 2 + Real.log m) := by
      have : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) * Real.log M ≤ ((Finset.range (k + 1)).filter Nat.Prime).card * (Real.log 2 + Real.log m) :=
        mul_le_mul_of_nonneg_left hlogM hpc0
      linarith
    have hlognk : Real.log n ≤ L := Real.log_le_log hn0 hnk
    have h2 : (n : ℝ) * Real.log n ≤ 299 / 100 * k := by
      have : (n : ℝ) * Real.log n ≤ (299 / 100 * K) * L :=
        mul_le_mul hn1 hlognk (Real.log_nonneg (by linarith)) (by positivity)
      linarith
    have h3a : 178 / 100 * K ≤ (n : ℝ) - ((Finset.range (k + 1)).filter Nat.Prime).card := by linarith
    have h3b : (0 : ℝ) ≤ 19 / 10 * L := by positivity
    have h3c : (0 : ℝ) ≤ (n : ℝ) - ((Finset.range (k + 1)).filter Nat.Prime).card := by linarith
    have h3 := mul_le_mul h3a hB.le h3b h3c
    have h4 : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) * Real.log 2 ≤ 12 / 10 * K * 1 := by
      apply mul_le_mul hpcK (by have := Real.log_two_lt_d9; linarith)
        (Real.log_nonneg (by norm_num)) (by positivity)
    linarith

lemma ev_exp (a c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, a * L ≤ Real.exp (c * L) := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)
  filter_upwards [h.eventually_ge_atTop (|a| / c + 1), eventually_gt_atTop 0] with L hL hL0
  simp only [Function.comp, pow_one, id] at hL
  have hcL : 0 < c * L := mul_pos hc hL0
  rw [le_div_iff₀ hcL] at hL
  have e : (|a| / c + 1) * (c * L) = |a| * L + c * L := by field_simp
  have : a * L ≤ |a| * L := mul_le_mul_of_nonneg_right (le_abs_self a) hL0.le
  linarith

/-- The numerical conditions of `prop_of_large`, stated in `L = log k` with `k = exp L`. -/
lemma ev_conds : ∀ᶠ L : ℝ in atTop,
    100 * L ≤ Real.exp L ∧
    200 * (2 * Real.exp (95 / 100 * L) + 1) * L ≤ Real.exp L ∧
    100 * (Real.exp (9 / 10 * L) + 1) * L ≤ 7 * Real.exp L ∧
    100 * Real.log L ≤ L ∧ 7 ≤ L := by
  filter_upwards [ev_exp 100 1 one_pos, ev_exp 800 (1 / 20) (by norm_num),
    ev_exp 3000 (1 / 10) (by norm_num), ev_exp 1 (1 / 100) (by norm_num),
    eventually_ge_atTop 7] with L ha hb hc hd he
  have hexp : ∀ u v : ℝ, Real.exp u * Real.exp v = Real.exp (u + v) := fun u v =>
    (Real.exp_add u v).symm
  refine ⟨by simpa using ha, ?_, ?_, ?_, he⟩
  · have e1 : Real.exp (95 / 100 * L) * Real.exp (1 / 20 * L) = Real.exp L := by
      rw [hexp]; ring_nf
    have e2 : Real.exp (1 / 20 * L) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    have e3 : 1 ≤ Real.exp (95 / 100 * L) := Real.one_le_exp (by linarith)
    have h1 : Real.exp (95 / 100 * L) * (800 * L) ≤
        Real.exp (95 / 100 * L) * Real.exp (1 / 20 * L) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    linarith
  · have e1 : Real.exp (9 / 10 * L) * Real.exp (1 / 10 * L) = Real.exp L := by
      rw [hexp]; ring_nf
    have e2 : Real.exp (1 / 10 * L) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp (9 / 10 * L) * (3000 * L) ≤
        Real.exp (9 / 10 * L) * Real.exp (1 / 10 * L) :=
      mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    linarith
  · have hL0 : 0 < L := by linarith
    have := Real.log_le_log hL0 (by simpa using hd)
    rw [Real.log_exp] at this
    linarith

/-- A prime in `(x, x + x^{37/50}]` for all large `x`, from the short-interval count. -/
lemma prime_in_short_interval (hS : ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ y : ℝ,
      x ^ (37 / 50 : ℝ) ≤ y → y ≤ x →
      c * y / Real.log x ≤ (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ)) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ (37 / 50 : ℝ) := by
  obtain ⟨c, hc, X, hX⟩ := hS
  refine ⟨max X 2, fun x hx => ?_⟩
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hy1 : x ^ (37 / 50 : ℝ) ≤ x := by
    calc x ^ (37 / 50 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = x := Real.rpow_one x
  have h := hX x hxX (x ^ (37 / 50 : ℝ)) le_rfl hy1
  have hpos : 0 < c * x ^ (37 / 50 : ℝ) / Real.log x := by
    have := Real.log_pos (by linarith : (1 : ℝ) < x)
    positivity
  have hcard : 0 < ((Ioc ⌊x⌋₊ ⌊x + x ^ (37 / 50 : ℝ)⌋₊).filter Nat.Prime).card := by
    have : (0 : ℝ) < (((Ioc ⌊x⌋₊ ⌊x + x ^ (37 / 50 : ℝ)⌋₊).filter Nat.Prime).card : ℝ) :=
      lt_of_lt_of_le hpos h
    exact_mod_cast this
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hp1, hp2⟩, hpp⟩ := hp
  refine ⟨p, hpp, ?_, ?_⟩
  · have : ⌊x⌋₊ + 1 ≤ p := hp1
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast this
    push_cast at h2
    linarith
  · have h1 : (p : ℝ) ≤ (⌊x + x ^ (37 / 50 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hp2
    have h2 : (⌊x + x ^ (37 / 50 : ℝ)⌋₊ : ℝ) ≤ x + x ^ (37 / 50 : ℝ) :=
      Nat.floor_le (by positivity)
    linarith

lemma main_of_primes (hP : ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ (37 / 50 : ℝ)) (hθ : H4) :
    type_of% @Erdos961.erdos_961.variants.erdos_upper_bound := by
  obtain ⟨X, hX⟩ := hP
  have hL := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually ev_conds
  have hk := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max X 1000))
  filter_upwards [hL, hk, hθ] with k hc hkX hθk
  simp only [Function.comp] at hc
  obtain ⟨ha, hb, hc, hd, he⟩ := hc
  have hkX' : X ≤ k := le_trans (le_max_left _ _) hkX
  have hk1000 : (1000 : ℝ) ≤ k := le_trans (le_max_right _ _) hkX
  have hk0 : (0 : ℝ) < k := by linarith
  rw [Real.exp_log hk0] at ha hb hc
  have hprop := prop_of_large hX k hkX' hk1000 hθk ha hb hc hd he
  have hkpos : 0 < k := by exact_mod_cast hk0
  have hf : Erdos961.f k ≤ ⌊299 / 100 * (k : ℝ) / Real.log k⌋₊ := by
    unfold Erdos961.f
    rw [dif_pos hkpos]
    classical
    exact Nat.find_min' _ hprop
  have hL0 : 0 < Real.log k := by linarith
  calc (Erdos961.f k : ℝ) ≤ (⌊299 / 100 * (k : ℝ) / Real.log k⌋₊ : ℝ) := by exact_mod_cast hf
    _ ≤ 299 / 100 * (k : ℝ) / Real.log k := Nat.floor_le (by positivity)
    _ < 3 * k / Real.log k := by
        apply div_lt_div_of_pos_right _ hL0
        linarith

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos961.erdos_961.variants.erdos_upper_bound :=
  fun h1 h2 h3 h4 => main_of_primes (prime_in_short_interval (h3 h1 h2)) h4

end OMA.R_Erdos961_erdos_961_variants_erdos_upper_bound_R1
