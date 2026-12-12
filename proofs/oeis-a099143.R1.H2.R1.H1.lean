import OMAReductions.R_oeis_a099143_R1_H2_R1

-- Step oeis-a099143.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a099143.R1.H2.R1
-- Credit: @PetrouilFan
-- H1 := ∀ k : ℕ, 1 ≤ k → Odd k → ¬ k.Prime → ¬ (k + 6).Prime → ¬ Squarefree k → Squarefree (k + 6) → kempner k ≠ kempner (k + 6)
-- uses note #1403486

open OMA.S_oeis_a099143 OMA.R_oeis_a099143_R1 OMA.R_oeis_a099143_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a099143_R1_H2_R1.H1 := by
  intro k hk _ _ _ _ hs heq
  let p := kempner (k + 6)
  have hmem : p ∈ (k + 6).primeFactors := by
    dsimp [p]
    rw [kempner_of_squarefree (by omega) hs]
    exact Finset.max'_mem _ _
  obtain ⟨hp, hright, _⟩ := Nat.mem_primeFactors.mp hmem
  have hleft : p ∣ k := by
    by_contra hn
    exact dvd_of_kempner_eq hk hp heq ((hp.coprime_iff_not_dvd.mpr hn).symm)
  have h6 : p ∣ 6 := (Nat.dvd_add_right hleft).mp hright
  have hsmall : p ≤ 3 := by
    rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from h6) with h | h
    · exact (Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide) h
  have bound : k + 6 ≤ p.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (kempner_spec (by omega : 1 ≤ k + 6)).2
  have : p.factorial ≤ 6 := Nat.factorial_le hsmall
  omega
