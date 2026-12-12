import OMAStatements.S_mo_295656

open Finset

-- A prime power contributes at least as much as its radical times its divisor count.
private lemma bound (p e : ℕ) (hp : 3 ≤ p) (he : 2 ≤ e) :
    (e + 1) * p ≤ p ^ e ∧ ((e + 1) * p = p ^ e → p = 3 ∧ e = 2) := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [sq]
    exact ⟨Nat.mul_le_mul_right p hp, fun h => ⟨(Nat.eq_of_mul_eq_mul_right (by omega) h).symm, rfl⟩⟩
  | succ e he ih =>
    have h : (e + 1 + 1) * p < p ^ (e + 1) := by
      rw [pow_succ]
      exact Nat.mul_lt_mul_of_pos_right (by nlinarith [ih.1]) (by omega)
    exact ⟨h.le, fun h' => absurd h' h.ne⟩

theorem OMA.solution : type_of% @OMA.S_mo_295656.main := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, he⟩
    have hd : 0 < n.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
    let R := ∏ p ∈ n.primeFactors, p
    have hR : 0 < R := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have eq : n * R + n.divisors.card * R = n * (2 * ∏ p ∈ n.primeFactors, (p - 1)) := by
      unfold R
      rw [← add_mul, he, mul_assoc, Nat.totient_mul_prod_primeFactors]
      ring
    -- The totient must exceed n/2, so 2 cannot divide n.
    have odd : ¬ 2 ∣ n := by
      intro h
      have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn.ne'⟩
      have cut : 2 * (∏ p ∈ n.primeFactors, (p - 1)) ≤ R := by
        unfold R
        rw [← mul_prod_erase _ _ h2, ← mul_prod_erase _ (fun p => p) h2]
        simp only [Nat.reduceSub, one_mul]
        exact Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _))
      have hcut := Nat.mul_le_mul_left n cut
      have hpos := Nat.mul_pos hd hR
      omega
    -- On the other hand, the equation forces n to divide τ(n) times its radical.
    have lower : n ≤ n.divisors.card * R := by
      apply Nat.le_of_dvd (Nat.mul_pos hd hR)
      apply (Nat.dvd_add_right (dvd_mul_right n R)).mp
      rw [eq]
      exact dvd_mul_right _ _
    rw [Nat.card_divisors hn.ne'] at he lower
    -- The divisor count is odd, ruling out exponent one at every prime.
    have localBound (p : ℕ) (h : p ∈ n.primeFactors) :
        (n.factorization p + 1) * p ≤ p ^ n.factorization p ∧
        ((n.factorization p + 1) * p = p ^ n.factorization p → p = 3 ∧ n.factorization p = 2) := by
      have hp := Nat.prime_of_mem_primeFactors h
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact odd (Nat.dvd_of_mem_primeFactors h)
      have he2 : 2 ≤ n.factorization p := by
        have hpos := hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors h)
        have hdiv := dvd_prod_of_mem (fun q => n.factorization q + 1) h
        by_contra! hsmall
        rw [show n.factorization p = 1 by omega] at hdiv
        omega
      exact bound p (n.factorization p) (by have := hp.two_le; omega) he2
    -- Any strict local inequality would contradict the lower bound on the product.
    have only (p : ℕ) (hp : p ∈ n.primeFactors) : p = 3 ∧ n.factorization p = 2 := by
      apply (localBound p hp).2
      by_contra hne
      unfold R at lower
      rw [← prod_mul_distrib] at lower
      apply lower.not_gt
      apply lt_of_lt_of_eq _ (Nat.prod_primeFactors_pow_factorization hn.ne').symm
      exact prod_lt_prod (fun q hq => Nat.mul_pos (Nat.succ_pos _) (Nat.prime_of_mem_primeFactors hq).pos)
        (fun q hq => (localBound q hq).1) ⟨p, hp, lt_of_le_of_ne (localBound p hp).1 hne⟩
    have hf := Nat.prod_primeFactors_pow_factorization hn.ne'
    rcases n.primeFactors.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · left
      simpa [h] using hf
    · right
      have hs : n.primeFactors = {3} := by
        have h3 := (only p hp).1
        exact eq_singleton_iff_unique_mem.mpr ⟨h3 ▸ hp, fun q hq => (only q hq).1⟩
      rw [hs, prod_singleton, (only 3 (by simp [hs])).2] at hf
      exact hf
  · rintro (rfl | rfl) <;> decide
