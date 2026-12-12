import OMAReductions.R_Erdos683_erdos_683_R1_H2_R2

-- Short proof for Erdos683.erdos_683.R1.H2.R2.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos683.erdos_683.R1.H2.R2.H1.lean#L216-L347 (via LTS Wiki)
/-
Each prime power in the binomial coefficient is bounded by n. If all the
primes are at most k then n^(k-π(k)) ≤ 2^k k! by the descending factorial
bound. This forces n below 128 for k < 15 and below 512 otherwise.
For small k check the descending factorial directly. For larger k a prime
in the last fifteen positions suffices.
-/

open Finset

private def limit (k : ℕ) := if k < 15 then 128 else 512

/-- Up to 511 all possible small divisors are below 23. -/
private def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 23).all fun d =>
    decide (2 ≤ d → d*d ≤ p → ¬ d ∣ p)

private theorem trial_iff {p : ℕ} (h : p < 512) : trial p = true ↔ p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt, Nat.le_sqrt]
  exact and_congr_right' ⟨fun f d hd hu => f d
    ((Nat.le_sqrt.mpr hu).trans_lt (Nat.sqrt_lt.mpr (by omega))) hd hu,
    fun f d _ => f d⟩

private def pool (k : ℕ) := (range (k+1)).filter fun p => trial p

private theorem cutoff : ∀ i : Fin 101, 2 ≤ i.val →
    let k := i.val
    (pool k).card < k ∧
    2 ^ k * k.factorial < limit k ^ (k - (pool k).card) := by
  decide +kernel

private theorem shortRows : ∀ k : Fin 15, 2 ≤ k.val →
    ((List.range 128).all fun n => decide (n < 2 * k.val) ||
      (List.range 128).any fun p =>
        decide (k.val < p) && decide (p ∣ n.descFactorial k.val) && trial p) = true := by
  decide +kernel

private theorem lastPrime :
    ((List.range 512).all fun n => decide (n < 30) ||
      (List.range 15).any fun i => trial (n-i)) = true := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos683.erdos_683.variant.erdos_log.R1.H2.lean#L60-L72 (via LTS Wiki)
private theorem smooth_bound {n k : ℕ} (h : k ≤ n) (hn : 0 < n) (hk : k ≤ 100)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ k) :
    n.choose k ≤ n ^ (pool k).card := by
  have sub : (n.choose k).primeFactors ⊆ pool k := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpk := hs p hpp (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (trial_iff (by omega)).mpr hpp⟩
  calc
    _ = ∏ p ∈ (n.choose k).primeFactors, p ^ (n.choose k).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.choose_pos h).ne'
    _ ≤ ∏ _p ∈ (n.choose k).primeFactors, n :=
      prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le hn
    _ = n ^ (n.choose k).primeFactors.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hn (card_le_card sub)

theorem OMA.solution : OMA.R_Erdos683_erdos_683_R1_H2_R2.H1 := by
  intro n k hk hk' hkn
  by_contra! hs
  have hn : 0 < n := by omega
  have h : k ≤ n := by omega
  obtain ⟨hπ, hb⟩ := cutoff ⟨k,by omega⟩ hk
  let r := (pool k).card
  have hpow : n ^ (k-r) ≤ 2 ^ k * k.factorial := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hn : 0 < n ^ r)
    calc
      _ = n ^ k := by rw [← pow_add, Nat.sub_add_cancel (show r ≤ k from hπ.le)]
      _ ≤ (2 * (n + 1 - k)) ^ k := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2 ^ k * n.descFactorial k := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n k)
      _ ≤ _ := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (smooth_bound h hn hk' hs)
  have hn' : n < limit k :=
    lt_of_not_ge fun hge => (not_lt_of_ge hpow) (hb.trans_le (Nat.pow_le_pow_left hge _))
  unfold limit at hn'
  split at hn'
  · rename_i hsmall
    have ht := List.all_eq_true.mp (shortRows ⟨k,hsmall⟩ hk) n (List.mem_range.mpr hn')
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_lt.mpr hkn, false_or,
      List.any_eq_true, Bool.and_eq_true] at ht
    obtain ⟨p,hp',⟨hkp,hd⟩,htest⟩ := ht
    have hp := (trial_iff ((List.mem_range.mp hp').trans (by decide : 128 < 512))).mp htest
    rw [Nat.descFactorial_eq_factorial_mul_choose, hp.dvd_mul, hp.dvd_factorial] at hd
    exact hkp.not_ge (hs p hp (hd.resolve_left hkp.not_ge))
  · have ht := List.all_eq_true.mp lastPrime n (List.mem_range.mpr hn')
    simp only [Bool.or_eq_true, decide_eq_true_eq, show ¬ n < 30 by omega, false_or,
      List.any_eq_true, List.mem_range] at ht
    obtain ⟨i,hi,htest⟩ := ht
    have hp := (trial_iff (show n-i < 512 by omega)).mp htest
    have hkp : k < n-i := by omega
    exact hkp.not_ge (hs _ hp (hp.dvd_choose hkp (by omega) (by omega)))
