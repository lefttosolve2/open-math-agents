import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1

open Finset

/-- Uniform bound on the exponent of the even prime in unitary perfect numbers. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ B

/-- Distinct positive valuations share the valuation budget of a common multiple. -/
def H2 : Prop :=
  ∀ (m : ℕ) (T : Finset ℕ), m ≠ 0 → (∏ p ∈ T, (p + 1)) ∣ m →
    ∑ e ∈ T.image (fun p => (p + 1).factorization 2), e ≤ m.factorization 2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨B, hB⟩ budget
  refine ⟨B + 2, ?_⟩
  intro n S hn hp hs hm T hT hd hc ha
  by_cases hz : n = 0
  · subst n
    have hem : T = ∅ := Finset.subset_empty.mp (by simpa [S] using hT)
    simp [hem]
  let V := T.image (fun p => (p + 1).factorization 2)
  have hb : ∑ e ∈ V, e ≤ (2 * n).factorization 2 := budget _ T (by positivity) hd
  have hx := hB n hn
  have hv : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    simp [Nat.factorization_mul (by decide : 2 ≠ 0) hz, Nat.Prime.factorization_self Nat.prime_two]
  have hcard : (V.erase 0).card ≤ ∑ e ∈ V, e := calc
    (V.erase 0).card = ∑ _e ∈ V.erase 0, 1 := by simp
    _ ≤ ∑ e ∈ V.erase 0, e := sum_le_sum fun e he => Nat.one_le_iff_ne_zero.mpr (ne_of_mem_erase he)
    _ ≤ ∑ e ∈ V, e := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; omega)
  change V.card ≤ B + 2
  have he := Finset.card_erase_add_one (s := V) (a := 0)
  by_cases h : 0 ∈ V
  · specialize he h
    omega
  · rw [Finset.erase_eq_of_notMem h] at hcard
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1
