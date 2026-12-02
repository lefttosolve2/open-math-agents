import OMAStatements.S_oeis_a363059

lemma a363059_dcard_pp {p : ℕ} (hp : p.Prime) (i : ℕ) : (p ^ i).divisors.card = i + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

lemma a363059_good (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (h1 : (2 * r + 1).Prime)
    (h2 : (128 * r + 1).Prime) :
    OMA.S_oeis_a363059.Good (2 * (2 * r + 1) * (128 * r + 1)) := by
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  have c2p : Nat.Coprime 2 (2 * r + 1) := (Nat.coprime_primes Nat.prime_two h1).mpr (by omega)
  have c2q : Nat.Coprime 2 (128 * r + 1) := (Nat.coprime_primes Nat.prime_two h2).mpr (by omega)
  have cpq : Nat.Coprime (2 * r + 1) (128 * r + 1) := (Nat.coprime_primes h1 h2).mpr (by omega)
  have c2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (fun h => hr2 h.symm)
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * (2 * r + 1) * (128 * r + 1)) ^ 2
      = (2 ^ 2 * (2 * r + 1) ^ 2) * (128 * r + 1) ^ 2 := by ring
  have htot : Nat.totient (2 * (2 * r + 1) * (128 * r + 1)) = 2 ^ 8 * r ^ 2 := by
    rw [Nat.totient_mul (Nat.Coprime.mul_left c2q cpq), Nat.totient_mul c2p,
      Nat.totient_prime h1, Nat.totient_prime h2, Nat.totient_two]
    have e1 : 2 * r + 1 - 1 = 2 * r := by omega
    have e2 : 128 * r + 1 - 1 = 128 * r := by omega
    rw [e1, e2]
    ring
  rw [hsq, htot, Nat.Coprime.card_divisors_mul (Nat.Coprime.mul_left (c2q.pow 2 2) (cpq.pow 2 2)),
    Nat.Coprime.card_divisors_mul (c2p.pow 2 2), Nat.Coprime.card_divisors_mul (c2r.pow 8 2),
    a363059_dcard_pp Nat.prime_two, a363059_dcard_pp h1, a363059_dcard_pp h2,
    a363059_dcard_pp Nat.prime_two, a363059_dcard_pp hr]

theorem OMA.solution : type_of% @OMA.S_oeis_a363059.main := by
  intro hD
  unfold OMA.S_oeis_a363059.dickson at hD
  have hS := @hD 3 ![1, 2, 128] ![0, 1, 1] ?_ ?_
  · have hS' := hS.sdiff (Set.finite_singleton 2)
    have hinj : Set.InjOn (fun r : ℕ => 2 * (2 * r + 1) * (128 * r + 1))
        ({n : ℕ | ∀ i, (![1, 2, 128] i * n + ![0, 1, 1] i).Prime} \ {2}) := by
      intro a _ b _ hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : 2 * (2 * a + 1) * (128 * a + 1) < 2 * (2 * b + 1) * (128 * b + 1) := by
          nlinarith
        simp only at hab
        omega
      · have : 2 * (2 * b + 1) * (128 * b + 1) < 2 * (2 * a + 1) * (128 * a + 1) := by
          nlinarith
        simp only at hab
        omega
    have himg := hS'.image hinj
    apply himg.mono
    rintro _ ⟨r, ⟨hr, hr2⟩, rfl⟩
    have h0 := hr 0
    have h1 := hr 1
    have h2 := hr 2
    simp at h0 h1 h2 hr2
    exact a363059_good r h0 hr2 h1 h2
  · intro i
    fin_cases i <;> simp
  · intro p hp
    by_cases h3 : p = 3 ∨ p = 43
    · refine ⟨2, ?_⟩
      intro i
      rcases h3 with rfl | rfl <;> fin_cases i <;> simp
    · refine ⟨1, ?_⟩
      have hp3 : ¬ p ∣ 3 := fun h => h3 (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
      have hp43 : ¬ p ∣ 43 := fun h =>
        h3 (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
      have hp129 : ¬ p ∣ 129 := by
        intro h
        have : p ∣ 3 * 43 := by norm_num; exact h
        rcases hp.dvd_mul.mp this with h' | h'
        · exact hp3 h'
        · exact hp43 h'
      intro i
      fin_cases i
      · simpa using hp.not_dvd_one
      · simpa using hp3
      · simpa using hp129
