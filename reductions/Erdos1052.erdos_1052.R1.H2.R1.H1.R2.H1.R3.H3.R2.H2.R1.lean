import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2_H2_R1

-- Each odd prime-power component contributes an even factor to
-- the unitary divisor sum, which equals twice the number.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∣ n) →
    T.card ≤ padicValNat 2 n + 1

-- The remaining estimate concerns the exponent at two for each
-- fixed small odd prime occurring with multiplicity at least two.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p < 128 →
    ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ^ 2 ∣ n → padicValNat 2 n ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2.H2 := by
  classical
  intro hcount hval
  let P := (Finset.range 128).filter fun p => p.Prime ∧ p ≠ 2
  have hb (p : ℕ) (hp : p ∈ P) := by
    obtain ⟨hlt, hprime, hodd⟩ := Finset.mem_filter.mp hp
    exact hval p hprime hodd (Finset.mem_range.mp hlt)
  let B (p : ℕ) := if hp : p ∈ P then (hb p hp).choose else 0
  refine ⟨P.sup B + 1, ?_⟩
  intro n hn _ S hS hsmall
  obtain ⟨p, hp, hlt⟩ := hsmall
  obtain ⟨hprime, hodd, hdvd⟩ := (hS p).mp hp
  have hmem : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hprime, hodd⟩
  have hv : padicValNat 2 n ≤ B p := by
    simpa [B, hmem] using (hb p hmem).choose_spec n hn hdvd
  apply (hcount n hn S ?_).trans
  · exact Nat.add_le_add_right (hv.trans (Finset.le_sup hmem)) 1
  · intro q hq
    obtain ⟨hqprime, hqodd, hqdvd⟩ := (hS q).mp hq
    exact ⟨hqprime, hqodd, dvd_trans (by simp [pow_two]) hqdvd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2_H2_R1
