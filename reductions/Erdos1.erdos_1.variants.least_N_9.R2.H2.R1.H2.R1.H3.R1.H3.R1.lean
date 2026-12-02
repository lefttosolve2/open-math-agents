import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1

/-! Splits the maximum-159 slice with second-largest element 154 or 155.
The search references below are suffixes of merged proof files under
`proofs/Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H3.R1.H3.R1`.
Times estimate checking the reused search chunks and their shared setup on the Mac. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H3_R1

open Finset

/-- Second largest 154, third largest at most 145.
Search: `.H1.R1.H1.lean` (about 8 minutes). -/
def H1 : Prop :=
  ∀ tail : Finset ℕ, tail.card = 7 → tail ⊆ Ico 1 154 → (∀ value ∈ tail, value ≤ 145) →
    let candidate := insert 159 (insert 154 tail)
    87381 ≤ (∑ value ∈ candidate, value ^ 2) → 511 ≤ candidate.sum id →
    2 ≤ (candidate.filter (96 ≤ ·)).card →
    ∃ left ⊆ candidate, ∃ right ⊆ candidate, left ≠ right ∧ left.sum id = right.sum id

/-- Second largest 154, third largest 146–153.
Search: `.H1.R1.H2.lean` (about 9 minutes). -/
def H2 : Prop :=
  ∀ tail : Finset ℕ, tail.card = 7 → tail ⊆ Ico 1 154 → (∃ value ∈ tail, 146 ≤ value) →
    let candidate := insert 159 (insert 154 tail)
    87381 ≤ (∑ value ∈ candidate, value ^ 2) → 511 ≤ candidate.sum id →
    2 ≤ (candidate.filter (96 ≤ ·)).card →
    ∃ left ⊆ candidate, ∃ right ⊆ candidate, left ≠ right ∧ left.sum id = right.sum id

/-- Second largest 155, third largest at most 145.
Search: `.H2.R1.H1.lean` (about 8 minutes). -/
def H3 : Prop :=
  ∀ tail : Finset ℕ, tail.card = 7 → tail ⊆ Ico 1 155 → (∀ value ∈ tail, value ≤ 145) →
    let candidate := insert 159 (insert 155 tail)
    87381 ≤ (∑ value ∈ candidate, value ^ 2) → 511 ≤ candidate.sum id →
    2 ≤ (candidate.filter (96 ≤ ·)).card →
    ∃ left ⊆ candidate, ∃ right ⊆ candidate, left ≠ right ∧ left.sum id = right.sum id

/-- Second largest 155, third largest 146–154.
Search: `.H2.R1.H2.lean` and `.H2.R1.H3.lean` (about 10 minutes combined). -/
def H4 : Prop :=
  ∀ tail : Finset ℕ, tail.card = 7 → tail ⊆ Ico 1 155 → (∃ value ∈ tail, 146 ≤ value) →
    let candidate := insert 159 (insert 155 tail)
    87381 ≤ (∑ value ∈ candidate, value ^ 2) → 511 ≤ candidate.sum id →
    2 ≤ (candidate.filter (96 ≤ ·)).card →
    ∃ left ⊆ candidate, ∃ right ⊆ candidate, left ≠ right ∧ left.sum id = right.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 h4 candidate hsub hmax hex hle hcard hsq hsum hcount
  obtain ⟨witness, hwitness, hwitness_ge⟩ := hex
  let rest := candidate.erase 159
  have hrest : rest.Nonempty := ⟨witness, hwitness⟩
  obtain ⟨second, hsecond, hsecond_max⟩ : ∃ second ∈ rest, ∀ value ∈ rest, value ≤ second :=
    ⟨rest.max' hrest, max'_mem rest hrest, fun value hvalue => le_max' rest value hvalue⟩
  have hsecond_ge : 154 ≤ second := hwitness_ge.trans (hsecond_max witness hwitness)
  have hsecond_le : second ≤ 155 := hle second hsecond
  let tail := rest.erase second
  have htail_card : tail.card = 7 := by
    have hrest_card : rest.card = 8 := by
      change (candidate.erase 159).card = 8
      rw [card_erase_of_mem hmax, hcard]
    change (rest.erase second).card = 7
    rw [card_erase_of_mem hsecond, hrest_card]
  have htail_sub : tail ⊆ Ico 1 second := by
    intro value hvalue
    have hvalue_rest := mem_of_mem_erase hvalue
    have hvalue_candidate : value ∈ candidate := mem_of_mem_erase hvalue_rest
    exact mem_Ico.mpr ⟨(mem_Icc.mp (hsub hvalue_candidate)).1,
      lt_of_le_of_ne (hsecond_max value hvalue_rest) (mem_erase.mp hvalue).1⟩
  have hrestore : insert 159 (insert second tail) = candidate := by
    change insert 159 (insert second (rest.erase second)) = candidate
    rw [insert_erase hsecond]
    exact insert_erase hmax
  rw [← hrestore] at hsq hsum hcount ⊢
  by_cases hthird : ∃ value ∈ tail, 146 ≤ value
  · rcases (show second = 154 ∨ second = 155 by omega) with rfl | rfl
    · exact h2 tail htail_card htail_sub hthird hsq hsum hcount
    · exact h4 tail htail_card htail_sub hthird hsq hsum hcount
  · have hthird_le : ∀ value ∈ tail, value ≤ 145 := by
      intro value hvalue
      by_contra hgt
      exact hthird ⟨value, hvalue, by omega⟩
    rcases (show second = 154 ∨ second = 155 by omega) with rfl | rfl
    · exact h1 tail htail_card htail_sub hthird_le hsq hsum hcount
    · exact h3 tail htail_card htail_sub hthird_le hsq hsum hcount

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H3_R1
