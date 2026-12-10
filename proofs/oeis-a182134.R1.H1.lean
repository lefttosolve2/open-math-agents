import OMAReductions.R_oeis_a182134_R1

/-!
# oeis-a182134.R1.H1: the endpoints p_n^(1+1/n) increase from n = 16 on

With m = n(n+2) we have (n+1)^2 = m+1, so the claim is p^(m+1) <= q^m for p = p_n and
q = p_(n+1). As q >= p+1, it suffices that p^(m+1) <= (p+1)^m.

* Core lemma: if p < 2^k and k*p <= m, then p^(m+1) <= (p+1)^m, because Bernoulli's
  inequality gives (p+1)^p >= 2*p^p, hence (p+1)^m >= 2^k * p^m.
* Chebyshev bound in integers: 2^N <= (N+1) * lcm(1..N) <= (N+1) * N^pi(N) (Mathlib's
  two_pow_le_mul_lcmUpto and lcmUpto_eq_prod_pow_log), so N < 2^k gives N <= k*(1+pi(N)).
  With k = isqrt n and N = k*(n+1) < 2^k (valid for n >= 121) this yields p_n <= N, and the
  core lemma applies since k*N <= n*(n+1).
* For 16 <= n <= 120 an explicit table of the first 121 primes bounds p_n from above, and the
  inequality B^(m+1) <= (B+1)^m is checked for each table entry B by kernel computation;
  it transfers to every p <= B by monotonicity.
-/

namespace OMA.P_oeis_a182134_R1_H1

open OMA.S_oeis_a182134

theorem bern (p m : ℕ) : p ^ m * (p + m) ≤ p * (p + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : p ^ (m + 1) * (p + (m + 1)) ≤ p ^ m * (p + m) * (p + 1) := by
      rw [pow_succ]
      nlinarith [Nat.zero_le (p ^ m), Nat.zero_le (m * p ^ m)]
    calc p ^ (m + 1) * (p + (m + 1)) ≤ p ^ m * (p + m) * (p + 1) := h1
      _ ≤ p * (p + 1) ^ m * (p + 1) := Nat.mul_le_mul_right _ ih
      _ = p * (p + 1) ^ (m + 1) := by rw [pow_succ]; ring

theorem two_mul_pow_le (p : ℕ) (hp : 1 ≤ p) : 2 * p ^ p ≤ (p + 1) ^ p := by
  have h := bern p p
  have h2 : p * (2 * p ^ p) ≤ p * (p + 1) ^ p := by
    calc p * (2 * p ^ p) = p ^ p * (p + p) := by ring
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_left h2 hp

theorem core (p k m : ℕ) (hp : 1 ≤ p) (hk : p < 2 ^ k) (hm : k * p ≤ m) :
    p ^ (m + 1) ≤ (p + 1) ^ m := by
  have h1 : 2 ^ k * p ^ (k * p) ≤ (p + 1) ^ (k * p) := by
    calc 2 ^ k * p ^ (k * p) = (2 * p ^ p) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm p k]
      _ ≤ ((p + 1) ^ p) ^ k := Nat.pow_le_pow_left (two_mul_pow_le p hp) k
      _ = (p + 1) ^ (k * p) := by rw [← pow_mul, mul_comm p k]
  have h2 : p ^ (m - k * p) ≤ (p + 1) ^ (m - k * p) := Nat.pow_le_pow_left (by omega) _
  calc p ^ (m + 1) = p * (p ^ (k * p) * p ^ (m - k * p)) := by
        rw [← pow_add, Nat.add_sub_cancel' hm, pow_succ, mul_comm]
    _ ≤ 2 ^ k * (p ^ (k * p) * p ^ (m - k * p)) := Nat.mul_le_mul_right _ hk.le
    _ = (2 ^ k * p ^ (k * p)) * p ^ (m - k * p) := by ring
    _ ≤ (p + 1) ^ (k * p) * (p + 1) ^ (m - k * p) := Nat.mul_le_mul h1 h2
    _ = (p + 1) ^ m := by rw [← pow_add, Nat.add_sub_cancel' hm]

theorem mono (p B m : ℕ) (hpB : p ≤ B) (h : B ^ (m + 1) ≤ (B + 1) ^ m) :
    p ^ (m + 1) ≤ (p + 1) ^ m := by
  have h1 : ((B + 1) * p) ^ m ≤ ((p + 1) * B) ^ m := Nat.pow_le_pow_left (by nlinarith) m
  have h2 : (B + 1) ^ m * p ^ (m + 1) ≤ (p + 1) ^ m * B ^ (m + 1) := by
    calc (B + 1) ^ m * p ^ (m + 1) = ((B + 1) * p) ^ m * p := by rw [mul_pow, pow_succ]; ring
      _ ≤ ((p + 1) * B) ^ m * B := Nat.mul_le_mul h1 hpB
      _ = (p + 1) ^ m * B ^ (m + 1) := by rw [mul_pow, pow_succ]; ring
  have h3 : (B + 1) ^ m * p ^ (m + 1) ≤ (B + 1) ^ m * (p + 1) ^ m := by
    calc _ ≤ (p + 1) ^ m * B ^ (m + 1) := h2
      _ ≤ (p + 1) ^ m * (B + 1) ^ m := Nat.mul_le_mul_left _ h
      _ = _ := mul_comm _ _
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

theorem lcmUpto_le (N : ℕ) (hN : N ≠ 0) : Nat.lcmUpto N ≤ N ^ Nat.primeCounting N := by
  rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting]
  apply Finset.prod_le_pow_card
  intro p hp
  exact Nat.pow_log_le_self p hN

theorem pi_lower (N k : ℕ) (hN : N ≠ 0) (hk : N < 2 ^ k) :
    N ≤ k * (1 + Nat.primeCounting N) := by
  have h1 := Chebyshev.two_pow_le_mul_lcmUpto N
  have h2 : 2 ^ N ≤ 2 ^ (k * (1 + Nat.primeCounting N)) := by
    calc 2 ^ N ≤ (N + 1) * Nat.lcmUpto N := h1
      _ ≤ 2 ^ k * (2 ^ k) ^ Nat.primeCounting N :=
          Nat.mul_le_mul (by omega)
            ((lcmUpto_le N hN).trans (Nat.pow_le_pow_left hk.le _))
      _ = 2 ^ (k * (1 + Nat.primeCounting N)) := by
          rw [← pow_mul, ← pow_add]; ring_nf
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

theorem nthPrime_le_of_pi (n N : ℕ) (hn : 1 ≤ n) (h : n ≤ Nat.primeCounting N) :
    nthPrime n ≤ N := by
  unfold nthPrime
  have h1 : n - 1 < Nat.count Nat.Prime (N + 1) := by
    have : Nat.primeCounting N = Nat.count Nat.Prime (N + 1) := rfl
    omega
  have := Nat.nth_lt_of_lt_count h1
  omega

theorem cube_lt (k : ℕ) (hk : 11 ≤ k) : k * (k + 1) ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) * (k + 1 + 1) ^ 2 ≤ 2 * (k * (k + 1) ^ 2) := by
      have : (k + 2) ^ 2 ≤ 2 * k * (k + 1) := by nlinarith
      calc (k + 1) * (k + 1 + 1) ^ 2 = (k + 1) * (k + 2) ^ 2 := by ring
        _ ≤ (k + 1) * (2 * k * (k + 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * (k * (k + 1) ^ 2) := by ring
    rw [pow_succ 2 k]
    omega

theorem large (n : ℕ) (hn : 121 ≤ n) :
    nthPrime n ^ ((n + 1) * (n + 1)) ≤ nthPrime (n + 1) ^ ((n + 2) * n) := by
  obtain ⟨k, hkdef⟩ : ∃ k, k = Nat.sqrt n := ⟨_, rfl⟩
  have hk11 : 11 ≤ k := by
    rw [hkdef, Nat.le_sqrt]; omega
  have hkn : k * k ≤ n := hkdef ▸ Nat.sqrt_le n
  have hnk : n < (k + 1) * (k + 1) := hkdef ▸ Nat.lt_succ_sqrt n
  have hNlt : k * (n + 1) < 2 ^ k := by
    have h1 : k * (n + 1) ≤ k * (k + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    exact lt_of_le_of_lt h1 (cube_lt k hk11)
  have hN0 : k * (n + 1) ≠ 0 := by positivity
  have hpi : n ≤ Nat.primeCounting (k * (n + 1)) := by
    have h1 := pi_lower (k * (n + 1)) k hN0 hNlt
    have h2 := Nat.le_of_mul_le_mul_left h1 (by omega)
    omega
  have hp : nthPrime n ≤ k * (n + 1) := nthPrime_le_of_pi n _ (by omega) hpi
  have hp1 : 1 ≤ nthPrime n := by
    have := (Nat.prime_nth_prime (n - 1)).one_lt
    unfold nthPrime; omega
  have hcore : nthPrime n ^ ((n + 2) * n + 1) ≤ (nthPrime n + 1) ^ ((n + 2) * n) := by
    apply core _ k _ hp1 (lt_of_le_of_lt hp hNlt)
    calc k * nthPrime n ≤ k * (k * (n + 1)) := Nat.mul_le_mul_left _ hp
      _ = (k * k) * (n + 1) := by ring
      _ ≤ n * (n + 1) := Nat.mul_le_mul_right _ hkn
      _ ≤ (n + 2) * n := by nlinarith
  have hgap : nthPrime n + 1 ≤ nthPrime (n + 1) :=
    OMA.R_oeis_a182134_R1.nthPrime_gap (by omega)
  calc nthPrime n ^ ((n + 1) * (n + 1)) = nthPrime n ^ ((n + 2) * n + 1) := by ring_nf
    _ ≤ (nthPrime n + 1) ^ ((n + 2) * n) := hcore
    _ ≤ nthPrime (n + 1) ^ ((n + 2) * n) := Nat.pow_le_pow_left hgap _

/-- The primes `p_1, ..., p_121` (index `0` is a placeholder). -/
def T : List ℕ := [0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,
  107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,
  241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,
  397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,
  563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661]

theorem table_facts : ∀ i : Fin 121, 0 < i.val →
    (T.getD (i.val + 1) 0).Prime ∧ T.getD i.val 0 < T.getD (i.val + 1) 0 := by
  unfold T
  decide +kernel

theorem table_check : ∀ i : Fin 121, 16 ≤ i.val →
    T.getD i.val 0 ^ ((i.val + 2) * i.val + 1) ≤ (T.getD i.val 0 + 1) ^ ((i.val + 2) * i.val) := by
  unfold T
  decide +kernel

theorem nthPrime_le_table (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 121) : nthPrime n ≤ T.getD n 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold nthPrime
    simp [Nat.nth_prime_zero_eq_two, T]
  | succ n hn ih =>
    obtain ⟨hpr, hlt⟩ := table_facts ⟨n, by omega⟩ (by simp; omega)
    exact OMA.R_oeis_a182134_R1.nthPrime_succ_le hn hpr (lt_of_le_of_lt (ih (by omega)) hlt)

theorem small (n : ℕ) (hn : 16 ≤ n) (hn' : n ≤ 120) :
    nthPrime n ^ ((n + 1) * (n + 1)) ≤ nthPrime (n + 1) ^ ((n + 2) * n) := by
  have hB := nthPrime_le_table n (by omega) (by omega)
  have hc := table_check ⟨n, by omega⟩ hn
  have hm := mono (nthPrime n) _ ((n + 2) * n) hB hc
  have hgap : nthPrime n + 1 ≤ nthPrime (n + 1) :=
    OMA.R_oeis_a182134_R1.nthPrime_gap (by omega)
  calc nthPrime n ^ ((n + 1) * (n + 1)) = nthPrime n ^ ((n + 2) * n + 1) := by ring_nf
    _ ≤ (nthPrime n + 1) ^ ((n + 2) * n) := hm
    _ ≤ nthPrime (n + 1) ^ ((n + 2) * n) := Nat.pow_le_pow_left hgap _

end OMA.P_oeis_a182134_R1_H1

open OMA.P_oeis_a182134_R1_H1

theorem OMA.solution : OMA.R_oeis_a182134_R1.H1 := by
  intro n hn
  rcases Nat.lt_or_ge n 121 with h | h
  · exact small n hn (by omega)
  · exact large n h
