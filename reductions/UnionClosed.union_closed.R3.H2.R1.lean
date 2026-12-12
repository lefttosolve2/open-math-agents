import OMAReductions.R_UnionClosed_union_closed_R3
import Mathlib

/-!
Reduction of `UnionClosed.union_closed.R3.H2` (union-closed families on `Fin m` with no two-point
transversal and no injective active-coordinate deletion) by unconditionally proving `3 ≤ m` (any
family on `m ≤ 2` coordinates has a two-point transversal, contradicting the residual hypothesis),
then splitting `m = 3` (`H1`) from `4 ≤ m` (`H2`).
-/

namespace OMA.R_UnionClosed_union_closed_R3_H2_R1

open Finset

private lemma three_le_of_no_two_point_transversal {m : ℕ}
    {A : Finset (Finset (Fin m))}
    (hex : ∃ X ∈ A, X ≠ ∅)
    (hno2 : ∀ i j : Fin m, ∃ X ∈ A, X ≠ ∅ ∧ i ∉ X ∧ j ∉ X) :
    3 ≤ m := by
  by_contra hlt
  have hm2 : m ≤ 2 := by omega
  interval_cases m
  · obtain ⟨X, _, hXne⟩ := hex
    obtain ⟨x, _⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
    exact Fin.elim0 x
  · obtain ⟨X, _, hXne, h0, _⟩ := hno2 0 0
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
    fin_cases x
    exact h0 hx
  · obtain ⟨X, _, hXne, h0, h1⟩ := hno2 0 1
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
    fin_cases x
    · exact h0 hx
    · exact h1 hx

/-- Smallest remaining ground-set size `m = 3` for the `R3.H2` union-closed residual. -/
def H1 : Prop :=
  ∀ (A : Finset (Finset (Fin 3))), UnionClosed.IsUnionClosed A →
    ∅ ∈ A → (∃ X ∈ A, X ≠ ∅) →
    (∀ i j : Fin 3, ∃ X ∈ A, X ≠ ∅ ∧ i ∉ X ∧ j ∉ X) →
    (∀ i ∈ A.sup id, ¬ (A : Set (Finset (Fin 3))).InjOn (fun X => X.erase i)) →
    ∃ i : Fin 3, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

/-- Higher ground-set sizes `4 ≤ m` for the `R3.H2` union-closed residual. -/
def H2 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ (A : Finset (Finset (Fin m))), UnionClosed.IsUnionClosed A →
    ∅ ∈ A → (∃ X ∈ A, X ≠ ∅) →
    (∀ i j : Fin m, ∃ X ∈ A, X ≠ ∅ ∧ i ∉ X ∧ j ∉ X) →
    (∀ i ∈ A.sup id, ¬ (A : Set (Finset (Fin m))).InjOn (fun X => X.erase i)) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R3.H2 := by
  intro h1 h2 m A huc hempty hex hno2 hnoinj
  have hm3 := three_le_of_no_two_point_transversal hex hno2
  by_cases h3 : m = 3
  · subst h3
    exact h1 A huc hempty hex hno2 hnoinj
  · exact h2 m (by omega) A huc hempty hex hno2 hnoinj

end OMA.R_UnionClosed_union_closed_R3_H2_R1
