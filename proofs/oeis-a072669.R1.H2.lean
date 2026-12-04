import OMAReductions.R_oeis_a072669_R1

theorem OMA.solution : OMA.R_oeis_a072669_R1.H2 := by
  intro n hn hn₂
  have hn_ne_two : n ≠ 2 := by
    rintro rfl
    norm_num at hn₂
  have hn_odd := hn.eq_two_or_odd.resolve_left hn_ne_two
  have hn_succ_not_prime : ¬ Nat.Prime (n + 1) := by
    intro h
    have hn_ge_two := hn.two_le
    rcases h.eq_two_or_odd with htwo | hodd <;> omega
  let k := Nat.count Nat.Prime n
  have hk : Nat.nth Nat.Prime k = n := Nat.nth_count hn
  have hn₂_index := Nat.nth_count hn₂
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hindex : k < Nat.count Nat.Prime (n + 2) := by
    apply hmono.lt_iff_lt.mp
    rw [hk, hn₂_index]
    omega
  have hgt : n < Nat.nth Nat.Prime (k + 1) := by
    rw [← hk]
    exact hmono (Nat.lt_succ_self k)
  have hle : Nat.nth Nat.Prime (k + 1) ≤ n + 2 := by
    rw [← hn₂_index]
    exact hmono.monotone (Nat.succ_le_of_lt hindex)
  have hne : Nat.nth Nat.Prime (k + 1) ≠ n + 1 := by
    intro heq
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)
    rw [heq] at hp
    exact hn_succ_not_prime hp
  exact ⟨k, hk, by omega⟩
