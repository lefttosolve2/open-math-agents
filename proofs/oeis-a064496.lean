import OMAStatements.S_oeis_a064496

open OMA.S_oeis_a064496

theorem OMA.solution : type_of% @OMA.S_oeis_a064496.main := by
  refine ⟨⟨?_, ?_⟩, by decide, ?_⟩
  · change 0 < (7 : ℕ) ∧ (7 * 17 + 1) % 12 = 0
    decide
  · intro k hk
    change 0 < k ∧ (k * 17 + 1) % 12 = 0 at hk
    exact show 7 ≤ k by omega
  · intro p hp _ hleast
    have hmod : (7 * p + 1) % 12 = 0 := hleast.1.2
    let t := (p + 1) / 3
    have ht : 0 < t := by unfold t; have := hp.two_le; omega
    have hpt : p + 1 = 3 * t := by unfold t; omega
    refine ⟨t, p, p * t, ht, hp.pos, Nat.mul_pos hp.pos ht, ?_⟩
    have hq : (p : ℚ) + 1 = 3 * (t : ℚ) := by exact_mod_cast hpt
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    linarith
