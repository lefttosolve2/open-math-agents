import OMAStatements.S_oeis_a338545

open OMA.S_oeis_a338545

/-- The 7-cycle of the reverse-and-add map through 38999070. -/
def cyc : Finset ℕ :=
  {38999070, 46099053, 81198117, 152387235, 380396016, 230297067, 530494965}

theorem orbit_mem_cyc (i : ℕ) : orbit 38999070 i ∈ cyc := by
  induction i with
  | zero => simp [orbit, cyc]
  | succ k ih =>
    show step (orbit 38999070 k) ∈ cyc
    simp only [cyc, Finset.mem_insert, Finset.mem_singleton] at ih ⊢
    rcases ih with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;>
      norm_num [step, rev, Nat.ofDigits]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338545.main) := by
  intro h
  rcases h 38999070 (by norm_num) with ⟨i, hi⟩ | hB
  · have h0 := orbit_mem_cyc i
    rw [hi] at h0
    simp [cyc] at h0
  · obtain ⟨i, hi⟩ := hB 530494965
    have h0 := orbit_mem_cyc i
    simp only [cyc, Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
