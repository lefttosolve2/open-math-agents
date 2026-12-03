import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2
import Mathlib.Tactic.IntervalCases

/-!
Step H1 of the reduction Erdos723.erdos_723.variants.leq_11.R2: with the possible
plane orders bounded by 11, every order is a prime power except 6 and 10.
The enumeration below mirrors the merged lemma prime_power_or_exception in
reductions/Erdos723.erdos_723.variants.leq_11.R1.lean.
-/

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n _h1 _h11
  interval_cases n
  · exact Or.inl Nat.prime_two.isPrimePow
  · exact Or.inl Nat.prime_three.isPrimePow
  · exact Or.inl ((isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, by decide⟩)
  · exact Or.inl Nat.prime_five.isPrimePow
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl Nat.prime_seven.isPrimePow
  · exact Or.inl ((isPrimePow_nat_iff 8).mpr ⟨2, 3, Nat.prime_two, by decide, by decide⟩)
  · exact Or.inl ((isPrimePow_nat_iff 9).mpr ⟨3, 2, Nat.prime_three, by decide, by decide⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl Nat.prime_eleven.isPrimePow
