import OMAStatements.S_oeis_a248370

open OMA.S_oeis_a248370 in
theorem OMA.solution : type_of% @OMA.S_oeis_a248370.main := by
  intro a ⟨h0, h1, h⟩ n
  have key : ∀ m : ℕ, 1 ≤ m → (a m).Prime ∧ 3 ≤ a m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [h1]; exact ⟨Nat.prime_three, le_refl _⟩
    | succ k hk ih =>
      have := (h k hk).1
      exact ⟨this.1, by have := this.2.1; omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => by rw [h0, Nat.zero_add, h1], fun hc => ?_⟩
    rw [h0] at hc
    exact absurd Nat.prime_three hc
  obtain ⟨hp, hp3⟩ := key n hn
  obtain ⟨hq, hq3⟩ := key (n + 1) (by omega)
  have hmem := (h n hn).1
  have hlb := (h n hn).2
  obtain ⟨-, hlt, hmod⟩ := hmem
  have hpo : a n % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  have hqo : a (n + 1) % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | h2 <;> omega
  refine ⟨fun hp2 => ?_, fun hp2 => ?_⟩
  · have hin : a n + 2 ∈ {p : ℕ | p.Prime ∧ a n < p ∧ (p % a n).Prime} := by
      refine ⟨hp2, by omega, ?_⟩
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact Nat.prime_two
    have := hlb hin
    omega
  · by_contra hc
    have hlt2 : a (n + 1) < 2 * a n := by omega
    have hm : a (n + 1) % a n = a (n + 1) - a n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm] at hmod
    rcases hmod.eq_two_or_odd with h2 | h2
    · apply hp2
      have : a n + 2 = a (n + 1) := by omega
      rw [this]; exact hq
    · omega
