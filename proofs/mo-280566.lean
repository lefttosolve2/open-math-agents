import OMAStatements.S_mo_280566

-- Problem: mo-280566
-- Upstream: formal-conjectures statements/mo-280566.lean (declaration OMA.S_mo_280566.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 2^(n+1) divides a^(2^n) - 1 for odd a, by induction via a difference of squares.
-/

theorem Arod19Aux_mo_280566.key (a : ℤ) (ha : Odd a) : ∀ n : ℕ, (2 : ℤ) ^ (n + 1) ∣ a ^ (2 ^ n) - 1 := by
  intro n
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero]
    exact even_iff_two_dvd.mp (ha.sub_odd odd_one)
  | succ n ih =>
    have h1 : a ^ 2 ^ (n + 1) - 1 = (a ^ (2 ^ n) - 1) * (a ^ (2 ^ n) + 1) := by
      rw [pow_succ, pow_mul]; ring
    rw [h1, pow_succ]
    exact mul_dvd_mul ih (even_iff_two_dvd.mp (ha.pow.add_one))

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := by
  intro a ν hν h
  obtain ⟨n, rfl⟩ : ∃ n, ν = n + 1 := ⟨ν - 1, by omega⟩
  have h2 : Nat.Coprime a 2 := Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega)) h
  have hodd : Odd a := Nat.odd_iff.mpr (by
    rcases Nat.even_or_odd a with he | ho
    · exfalso
      have := Nat.Coprime.coprime_dvd_left (even_iff_two_dvd.mp he) h2
      norm_num at this
    · exact Nat.odd_iff.mp ho)
  have key := Arod19Aux_mo_280566.key (a : ℤ) (by exact_mod_cast hodd) n
  rw [Nat.modEq_iff_dvd, Nat.add_sub_cancel]
  push_cast
  rw [dvd_sub_comm]
  exact key
