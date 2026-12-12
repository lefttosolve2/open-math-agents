import OMAReductions.R_oeis_a235390_R1

private lemma divisor_cases {a : ℕ} (ha : 1 < a) :
    (a.divisors.card = 2 ∧ a.Prime) ∨ 3 ≤ a.divisors.card := by
  have hpair : ({1, a} : Finset ℕ).card = 2 := Finset.card_pair ha.ne
  by_cases hp : a.Prime
  · exact Or.inl ⟨by rw [hp.divisors, hpair], hp⟩
  obtain ⟨d, hd, hd1, hda⟩ := (Nat.not_prime_iff_exists_dvd_ne ha).mp hp
  have hn : a ≠ 0 := by omega
  have hsub : ({1, a} : Finset ℕ) ⊂ a.divisors := by
    constructor
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact Nat.one_mem_divisors.mpr hn
      · exact Nat.mem_divisors_self _ hn
    · intro h
      have := h (Nat.mem_divisors.mpr ⟨hd, hn⟩)
      simp [hd1, hda] at this
  have := Finset.card_lt_card hsub
  right
  omega

theorem OMA.solution : OMA.R_oeis_a235390_R1.H3 := by
  intro f n
  induction n with
  | zero => simp
  | succ n ih =>
    intro big cop
    have step := ih (fun i hi => big i (by omega)) (fun i hi => cop i (by omega))
    rw [Finset.prod_range_succ, (cop n (by omega)).card_divisors_mul, pow_succ]
    have hnext := divisor_cases (big n (by omega))
    rcases step with ⟨hcard, primes⟩ | hgap
    · rw [hcard]
      rcases hnext with ⟨hc, hp⟩ | hc
      · left
        refine ⟨by rw [hc], ?_⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact primes i h
        · exact hp
      · right
        nlinarith [Nat.mul_le_mul_left (2 ^ n) hc]
    · right
      have hb : 2 ≤ (f n).divisors.card := by rcases hnext with h | h <;> omega
      nlinarith [Nat.mul_le_mul_left (∏ i ∈ Finset.range n, f i).divisors.card hb]
