import OMAReductions.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1

/-!
# Proof of `OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1.H1`

Shows that when `p < q` are primes with no prime strictly between them,
`Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q`, and applies this twice to
each consecutive-prime 3-AP `(p, p + 2 * d, p + 4 * d)` with arbitrarily large
`p` to produce arbitrarily large indices `n = Nat.count Nat.Prime p` satisfying
`primeGap n = primeGap (n + 1)`.
-/

private lemma nth_prime_succ_of_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hno : ∀ m : ℕ, p < m → m < q → ¬ m.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  have hinf := Nat.infinite_setOfPred_prime
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  set n := Nat.count Nat.Prime p
  have hnp : Nat.nth Nat.Prime n = p := Nat.nth_count hp
  have hnq_p : (Nat.nth Nat.Prime (n + 1)).Prime := Nat.nth_mem_of_infinite hinf (n + 1)
  have hgt : p < Nat.nth Nat.Prime (n + 1) := hnp ▸ hmono (Nat.lt_succ_self n)
  have hle : Nat.nth Nat.Prime (n + 1) ≤ q := by
    have hlt_cnt : n < Nat.count Nat.Prime q := by
      by_contra hge
      have hle' : Nat.count Nat.Prime q ≤ n := Nat.le_of_not_lt hge
      have := hmono.monotone hle'
      rw [Nat.nth_count hq, hnp] at this
      omega
    have := hmono.monotone (show n + 1 ≤ Nat.count Nat.Prime q by omega)
    rwa [Nat.nth_count hq] at this
  by_contra hne
  exact hno _ hgt (lt_of_le_of_ne hle hne) hnq_p

private lemma count_prime_succ_of_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hno : ∀ m : ℕ, p < m → m < q → ¬ m.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  apply hmono.injective
  rw [Nat.nth_count hq, nth_prime_succ_of_gap hp hq hpq hno]

theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1.H1 := by
  intro hH2
  apply Set.infinite_of_forall_exists_gt
  intro a
  set N := Nat.nth Nat.Prime (a + 1)
  obtain ⟨p, d, hNp, hd, hp, hq, hr, hno1, hno2⟩ := hH2 N
  set n := Nat.count Nat.Prime p
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hnp : Nat.nth Nat.Prime n = p := Nat.nth_count hp
  have hn1 : Nat.nth Nat.Prime (n + 1) = p + 2 * d :=
    nth_prime_succ_of_gap hp hq (by omega) hno1
  have hcnt_q : Nat.count Nat.Prime (p + 2 * d) = n + 1 :=
    count_prime_succ_of_gap hp hq (by omega) hno1
  have hn2 : Nat.nth Nat.Prime (n + 2) = p + 4 * d := by
    have := nth_prime_succ_of_gap hq hr (by omega) hno2
    rwa [hcnt_q] at this
  have hna : a < n := by
    by_contra hle
    have hlt : n < a + 1 := by omega
    have := hmono hlt
    rw [hnp] at this
    omega
  refine ⟨n, ?_, hna⟩
  show primeGap n = primeGap (n + 1)
  unfold primeGap
  rw [hnp, hn1, hn2]
  omega
