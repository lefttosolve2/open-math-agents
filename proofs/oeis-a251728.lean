import OMAStatements.S_oeis_a251728

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a251728

private lemma prime_isPrime (n : ℕ) : (prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

private lemma prime_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : prime i ≤ prime j :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

private lemma primeCounting'_prime (n : ℕ) :
    Nat.primeCounting' (prime n) = n - 1 := by
  simp only [Nat.primeCounting', prime]
  exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)

private lemma prime_primeCounting'_add_one {p : ℕ} (hp : p.Prime) :
    prime (Nat.primeCounting' p + 1) = p := by
  simp only [prime, Nat.primeCounting', Nat.add_sub_cancel]
  exact Nat.nth_count hp

private lemma lt_count_prime_iff {k m : ℕ} :
    k < Nat.count Nat.Prime m ↔ Nat.nth Nat.Prime k < m := by
  constructor
  · intro hk
    by_contra hle
    rw [not_lt] at hle
    have h1 : Nat.count Nat.Prime m ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime k) :=
      Nat.count_monotone Nat.Prime hle
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k] at h1
    omega
  · intro hlt
    have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) ≤ Nat.count Nat.Prime m :=
      Nat.count_monotone Nat.Prime hlt
    rw [Nat.count_succ, if_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k),
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k] at h1
    omega

private lemma prime_lt_sq_iff {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    prime j < prime i ^ 2 ↔ j - i < a054272 i := by
  have hpi : (prime i).Prime := prime_isPrime i
  have hpj : (prime j).Prime := prime_isPrime j
  have hne : prime j ≠ prime i ^ 2 := by
    intro heq
    have hnot : ¬ (prime i ^ 2).Prime := by
      rw [sq]
      exact Nat.not_prime_mul hpi.one_lt.ne' hpi.one_lt.ne'
    exact hnot (heq ▸ hpj)
  have hlt_iff : prime j < prime i ^ 2 ↔ prime j < prime i ^ 2 + 1 := by
    omega
  have hle_cnt : Nat.primeCounting' (prime i) ≤ Nat.primeCounting (prime i ^ 2) := by
    simp only [Nat.primeCounting, Nat.primeCounting']
    exact Nat.count_monotone Nat.Prime (by nlinarith [hpi.two_le])
  rw [hlt_iff, prime, ← lt_count_prime_iff]
  change j - 1 < Nat.primeCounting (prime i ^ 2) ↔ j - i < a054272 i
  rw [a054272, primeCounting'_prime i]
  rw [primeCounting'_prime i] at hle_cnt
  omega

private lemma isTerm_prime_mul_prime_step
    (hmono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → a054272 i ≤ a054272 j)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (h : IsTerm (prime i * prime j)) :
    IsTerm (prime (i + 1) * prime (j + 1)) := by
  rcases h with ⟨p, q, hp, hq, hpq, hqlt, heq⟩
  have hpi : (prime i).Prime := prime_isPrime i
  have hpj : (prime j).Prime := prime_isPrime j
  have hlt : prime j < prime i ^ 2 := by
    have hdvd : p ∣ prime i * prime j := ⟨q, heq⟩
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hp_eq : p = prime i := (Nat.prime_dvd_prime_iff_eq hp hpi).mp h1
      subst hp_eq
      have hq_eq : q = prime j := (Nat.mul_left_cancel hpi.pos heq).symm
      rwa [← hq_eq]
    · have hp_eq : p = prime j := (Nat.prime_dvd_prime_iff_eq hp hpj).mp h2
      subst hp_eq
      have hq_eq : q = prime i := by
        rw [mul_comm] at heq
        exact (Nat.mul_left_cancel hpj.pos heq).symm
      subst hq_eq
      have hle : prime i ≤ prime j := prime_mono hi hij
      have heqp : prime i = prime j := le_antisymm hle hpq
      rwa [← heqp] at hqlt ⊢
  have hlt1 : prime (j + 1) < prime (i + 1) ^ 2 := by
    rw [prime_lt_sq_iff (by omega) (by omega)]
    rw [prime_lt_sq_iff hi hij] at hlt
    have hstep := hmono i (i + 1) hi (by omega)
    omega
  exact ⟨prime (i + 1), prime (j + 1), prime_isPrime (i + 1), prime_isPrime (j + 1),
    prime_mono (by omega) (by omega), hlt1, rfl⟩

private lemma infinite_isTerm : Set.Infinite IsTerm := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (N + 1)
  refine ⟨p * p, ⟨p, p, hp, hp, le_rfl, ?_, rfl⟩, ?_⟩
  · nlinarith [hp.two_le]
  · nlinarith [hp.two_le]

private lemma a003961_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    a003961 (p * q) = prime (Nat.primeCounting' p + 2) * prime (Nat.primeCounting' q + 2) := by
  unfold a003961
  have hperm : (p * q).primeFactorsList.Perm [p, q] :=
    (Nat.primeFactorsList_unique (l := [p, q]) (by simp) (by simp [hp, hq])).symm
  have hmap := hperm.map (fun r => prime (Nat.primeCounting' r + 2))
  rw [hmap.prod_eq]
  simp

end OMA.S_oeis_a251728

theorem OMA.solution : type_of% @OMA.S_oeis_a251728.main := by
  intro hmono
  have hsecond : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      OMA.S_oeis_a251728.IsTerm (OMA.S_oeis_a251728.prime i * OMA.S_oeis_a251728.prime j) →
      OMA.S_oeis_a251728.IsTerm (OMA.S_oeis_a251728.prime (i + 1) * OMA.S_oeis_a251728.prime (j + 1)) := by
    intro i j hi hj h
    rcases le_total i j with hij | hji
    · exact OMA.S_oeis_a251728.isTerm_prime_mul_prime_step hmono hi hij h
    · rw [mul_comm] at h ⊢
      exact OMA.S_oeis_a251728.isTerm_prime_mul_prime_step hmono hj hji h
  refine ⟨?_, hsecond⟩
  intro n _hn
  have ha : OMA.S_oeis_a251728.IsTerm (OMA.S_oeis_a251728.a n) :=
    Nat.nth_mem_of_infinite OMA.S_oeis_a251728.infinite_isTerm (n - 1)
  rcases ha with ⟨p, q, hp, hq, hpq, hqlt, heq⟩
  rw [heq, OMA.S_oeis_a251728.a003961_mul_primes hp hq]
  set i := Nat.primeCounting' p + 1
  set j := Nat.primeCounting' q + 1
  have hpi : OMA.S_oeis_a251728.prime i = p :=
    OMA.S_oeis_a251728.prime_primeCounting'_add_one hp
  have hpj : OMA.S_oeis_a251728.prime j = q :=
    OMA.S_oeis_a251728.prime_primeCounting'_add_one hq
  have hterm : OMA.S_oeis_a251728.IsTerm (OMA.S_oeis_a251728.prime i * OMA.S_oeis_a251728.prime j) :=
    ⟨p, q, hp, hq, hpq, hqlt, by rw [hpi, hpj]⟩
  exact hsecond i j (by omega) (by omega) hterm
