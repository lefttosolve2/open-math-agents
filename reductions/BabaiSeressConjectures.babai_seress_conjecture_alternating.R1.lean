import FormalConjectures.Wikipedia.DiameterSimpleFiniteGroups

/-!
# Reduction of Babai–Seress Conjecture 1.5 for alternating groups

Babai–Seress Conjecture 1.5 states that there exists an absolute constant `C : ℕ` such that
`groupDiam (alternatingGroup (Fin n)) ≤ n ^ C` for all `n : ℕ`.

This reduction separates the small-degree base regime `n ≤ 5` with explicit exponent `3`
(`H1`, proved via the general Cayley-graph diameter bound `groupDiam G ≤ |G| - 1` for
finite groups and the exact group orders `|A_n| = n! / 2` for `n ≥ 2`) from the open
asymptotic regime `6 ≤ n` with `3 ≤ C` (`H2`).

Credit: @IvanWest33
-/

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1

/-- The Babai–Seress diameter bound for `n ≤ 5` with explicit exponent `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 5 →
    (BabaiSeressConjectures.groupDiam (alternatingGroup (Fin n)) : ℝ) ≤ (n : ℝ) ^ (3 : ℕ)

/-- The remaining `n ≥ 6` regime of Babai–Seress Conjecture 1.5 with `C ≥ 3`. -/
def H2 : Prop :=
  ∃ C : ℕ, 3 ≤ C ∧ ∀ n : ℕ, 6 ≤ n →
    (BabaiSeressConjectures.groupDiam (alternatingGroup (Fin n)) : ℝ) ≤ (n : ℝ) ^ C

theorem main :
    H1 → H2 → type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating := by
  intro h1 h2
  obtain ⟨C, hC3, hC⟩ := h2
  refine ⟨C, fun n => ?_⟩
  by_cases hn : n ≤ 5
  · have hle := h1 n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hC0 : C ≠ 0 := by omega
      simpa [zero_pow hC0] using hle
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      exact le_trans hle (pow_le_pow_right₀ hn1 hC3)
  · exact hC n (by omega)

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1
