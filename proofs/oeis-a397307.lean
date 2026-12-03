import OMAStatements.S_oeis_a397307

open OMA.S_oeis_a397307

theorem OMA.solution : type_of% @OMA.S_oeis_a397307.main := by
  intro n _
  classical
  unfold a
  apply Finset.card_bij (fun k _ => n - 2 ^ k)
  · intro k hk
    simp only [exponents, Finset.mem_filter, Finset.mem_range] at hk
    have hpow : 2 ^ k ≤ n := by
      have := hk.2.2.pos
      omega
    simp only [primeRepresentations, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.sub_le _ _), hk.2.2, k, hk.1, hk.2.1, Nat.sub_add_cancel hpow⟩
  · intro i hi j hj he
    simp only [exponents, Finset.mem_filter, Finset.mem_range] at hi hj
    have h₁ := hi.2.2.pos
    have h₂ := hj.2.2.pos
    apply Nat.pow_right_injective (a := 2) (by decide)
    change (2 : ℕ) ^ i = 2 ^ j
    omega
  · intro p hp
    simp only [primeRepresentations, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hp, k, hk, hk₁, he⟩ := hp
    have h : n - 2 ^ k = p := by omega
    exact ⟨k, by simp [exponents, hk, hk₁, h, hp], h⟩
