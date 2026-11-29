import OMAStatements.S_oeis_a118534

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a118534

private lemma mod_sub_one {p : ℕ} (hp : 5 ≤ p) : p % (p - 1) = 1 := by
  rw [Nat.mod_eq_sub_mod (by omega), show p - (p - 1) = 1 by omega,
    Nat.mod_eq_of_lt (by omega)]

private lemma mod_sub_two {p : ℕ} (hp : 5 ≤ p) : p % (p - 2) = 2 := by
  rw [Nat.mod_eq_sub_mod (by omega), show p - (p - 2) = 2 by omega,
    Nat.mod_eq_of_lt (by omega)]

private lemma prime_next_of_twin {p : ℕ} (hp5 : 5 ≤ p) (hp : p.Prime) (hp2 : (p + 2).Prime) :
    prime (Nat.count Nat.Prime p + 1) = p ∧
    prime (Nat.count Nat.Prime p + 2) = p + 2 := by
  have h1 : prime (Nat.count Nat.Prime p + 1) = p := by
    simp [prime, Nat.nth_count hp]
  have hnp1 : ¬ (p + 1).Prime := by
    intro h
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · rcases h.eq_two_or_odd with h2 | hodd1 <;> omega
  have hcount : Nat.count Nat.Prime (p + 2) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ, Nat.count_succ, if_pos hp, if_neg hnp1]
  have h2 : prime (Nat.count Nat.Prime p + 2) = p + 2 := by
    simp only [prime]
    rw [show Nat.count Nat.Prime p + 2 - 1 = Nat.count Nat.Prime (p + 2) by omega]
    exact Nat.nth_count hp2
  exact ⟨h1, h2⟩

private lemma a_eq_sub_two_of_twin {p : ℕ} (hp5 : 5 ≤ p) (hp : p.Prime) (hp2 : (p + 2).Prime) :
    a (Nat.count Nat.Prime p + 1) = p - 2 := by
  obtain ⟨h1, h2⟩ := prime_next_of_twin hp5 hp hp2
  rw [a, show Nat.count Nat.Prime p + 1 + 1 = Nat.count Nat.Prime p + 2 by omega, h1, h2]
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hmod : p % k = 2 := by omega
    have hne1 : k ≠ p := by
      rintro rfl
      rw [Nat.mod_self] at hmod
      omega
    have hne2 : k ≠ p - 1 := by
      rintro rfl
      rw [mod_sub_one hp5] at hmod
      omega
    show k ≤ p - 2
    omega
  · have hmem : p - 2 ∈ (Finset.Icc 1 p).filter (fun k => p + 2 = p + p % k) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [mod_sub_two hp5]
    exact Finset.le_sup (f := id) hmem

theorem OMA.solution : type_of% @OMA.S_oeis_a118534.main := by
  intro htp
  let S : Set ℕ := {p : ℕ | p.Prime ∧ (p + 2).Prime} \ Set.Iio 5
  have hS : S.Infinite := htp.sdiff (Set.finite_lt_nat 5)
  let f : ℕ → ℕ := fun p => Nat.count Nat.Prime p + 1
  have hinj : Set.InjOn f S := by
    intro p hp q hq hf
    have hp1 := (prime_next_of_twin (not_lt.mp hp.2) hp.1.1 hp.1.2).1
    have hq1 := (prime_next_of_twin (not_lt.mp hq.2) hq.1.1 hq.1.2).1
    calc p = prime (f p) := hp1.symm
      _ = prime (f q) := by rw [hf]
      _ = q := hq1
  have hImg : (f '' S).Infinite := hS.image hinj
  constructor
  · refine hImg.mono ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := prime_next_of_twin (not_lt.mp hp.2) hp.1.1 hp.1.2
    refine ⟨Nat.succ_pos _, ?_⟩
    show prime (Nat.count Nat.Prime p + 2) - prime (Nat.count Nat.Prime p + 1) = 2
    rw [h1, h2]
    omega
  · refine hImg.mono ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 := (prime_next_of_twin (not_lt.mp hp.2) hp.1.1 hp.1.2).1
    have ha := a_eq_sub_two_of_twin (not_lt.mp hp.2) hp.1.1 hp.1.2
    exact ⟨Nat.succ_pos _, by rw [h1, ha]⟩
