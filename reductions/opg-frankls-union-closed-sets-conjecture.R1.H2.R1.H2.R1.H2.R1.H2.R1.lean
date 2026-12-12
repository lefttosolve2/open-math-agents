import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of `opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H2.R1.H2` (full-support
union-closed families on `Fin n` with `4 ≤ n`, all nonempty members of size `≥ 4`, and non-closed
intersections) by unconditionally discharging `n = 4` (where every nonempty member equals `univ`,
forcing intersection closure and contradicting `∃ S, T ∈ B, S ∩ T ∉ B`), then splitting `n = 5`
(`H1`) from `6 ≤ n` (`H2`).
-/

namespace OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma five_le_of_min_card_four_not_inter_closed {n : ℕ}
    {B : Finset (Finset (Fin n))} (hn4 : 4 ≤ n)
    (hB4 : ∀ S ∈ B, S.Nonempty → 4 ≤ S.card)
    (hBNI : ∃ S ∈ B, ∃ T ∈ B, S ∩ T ∉ B) :
    5 ≤ n := by
  by_contra hlt
  have hn_eq : n = 4 := by omega
  subst hn_eq
  obtain ⟨S, hS, T, hT, hST⟩ := hBNI
  have heq_or : ∀ X ∈ B, X = ∅ ∨ X = Finset.univ := by
    intro X hX
    by_cases hne : X.Nonempty
    · right
      have hge4 : 4 ≤ X.card := hB4 X hX hne
      have hle4 : X.card ≤ 4 := by simpa using Finset.card_le_univ X
      exact Finset.eq_univ_of_card X (by simpa using (show X.card = 4 by omega))
    · left
      exact Finset.not_nonempty_iff_eq_empty.mp hne
  rcases heq_or S hS with rfl | rfl
  · simp [hS] at hST
  · rcases heq_or T hT with rfl | rfl
    · simp [hT] at hST
    · simp [hS] at hST

/-- Smallest open ground-set size `n = 5` for full-support union-closed families with minimum
nonempty set size `≥ 4` and non-closed intersections. -/
def H1 : Prop :=
  ∀ (B : Finset (Finset (Fin 5))),
    Finset.univ ∈ B →
    (∀ S ∈ B, ∀ T ∈ B, S ∪ T ∈ B) →
    (∀ S ∈ B, S.Nonempty → 4 ≤ S.card) →
    (∃ S ∈ B, ∃ T ∈ B, S ∩ T ∉ B) →
    ∃ i : Fin 5, B.card ≤ 2 * (B.filter (fun S => i ∈ S)).card

/-- Higher ground-set sizes `6 ≤ n` for full-support union-closed families with minimum
nonempty set size `≥ 4` and non-closed intersections. -/
def H2 : Prop :=
  ∀ (n : ℕ) (B : Finset (Finset (Fin n))),
    6 ≤ n → Finset.univ ∈ B →
    (∀ S ∈ B, ∀ T ∈ B, S ∪ T ∈ B) →
    (∀ S ∈ B, S.Nonempty → 4 ≤ S.card) →
    (∃ S ∈ B, ∃ T ∈ B, S ∩ T ∉ B) →
    ∃ i : Fin n, B.card ≤ 2 * (B.filter (fun S => i ∈ S)).card

theorem main : H1 → H2 →
    OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n B hn4 huniv hBU hB4 hBNI
  have hn5 := five_le_of_min_card_four_not_inter_closed hn4 hB4 hBNI
  by_cases h5 : n = 5
  · subst h5
    exact h1 B huniv hBU hB4 hBNI
  · exact h2 n B (by omega) huniv hBU hB4 hBNI

end OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
