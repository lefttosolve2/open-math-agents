import OMAStatements.S_oeis_a392059

open OMA.S_oeis_a392059 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392059.main) := by
  intro h
  have hp := (h 1 Nat.one_pos).1.2 0
  have hd : (1 + imaginaryUnit) ∣ imaginaryUnit := by
    simpa [a, Nat.primesLE, falling] using hp
  obtain ⟨z, hz⟩ := hd
  have e := congrArg Zsqrtd.norm hz
  rw [Zsqrtd.norm_mul] at e
  change (1 : ℤ) = 2 * z.norm at e
  omega
