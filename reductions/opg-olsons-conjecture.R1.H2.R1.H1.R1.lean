import OMAReductions.R_opg_olsons_conjecture_R1_H2_R1
import Mathlib

/-!
Reduction of `opg-olsons-conjecture.R1.H2.R1.H1` (non-abelian solvable finite groups of non-prime,
non-prime-square order `m ≥ 6`) by ruling out the prime and prime-square orders `7, 9, 11` and
splitting the minimal non-abelian order `m = 6` (`H1`) from `8 ≤ m` with `m ≠ 9, 11` (`H2`).
-/

namespace OMA.R_opg_olsons_conjecture_R1_H2_R1_H1_R1

private lemma six_or_ge_eight_not_9_11 {m : ℕ} (hm6 : 6 ≤ m) (hnp : ¬ m.Prime)
    (hnps : ¬ ∃ p : ℕ, p.Prime ∧ m = p ^ 2) :
    m = 6 ∨ (8 ≤ m ∧ m ≠ 9 ∧ m ≠ 11) := by
  by_cases hm6' : m = 6
  · exact Or.inl hm6'
  · right
    have hm7 : m ≠ 7 := fun hEq => hnp (hEq ▸ (by decide : Nat.Prime 7))
    have hm9 : m ≠ 9 := fun hEq => hnps ⟨3, by decide, by omega⟩
    have hm11 : m ≠ 11 := fun hEq => hnp (hEq ▸ (by decide : Nat.Prime 11))
    exact ⟨by omega, hm9, hm11⟩

/-- Smallest non-abelian order `m = 6` (`|G| = 6`) for Olson's conjecture. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = 6 →
    (¬ ∀ x y : G, x * y = y * x) → Group.IsSolvable G →
    ∀ a : Fin 11 → G,
      (∀ x : G, ∀ [DecidableEq G], (Finset.univ.filter fun i => a i = x).card < 6) →
      ∃ j : Fin 6 → Fin 11, StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1

/-- Higher composite non-prime-square solvable orders `8 ≤ m` (`m ≠ 9, 11`). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (m : ℕ), Fintype.card G = m →
    8 ≤ m → m ≠ 9 → m ≠ 11 → ¬ m.Prime → (¬ ∃ p : ℕ, p.Prime ∧ m = p ^ 2) →
    (¬ ∀ x y : G, x * y = y * x) → Group.IsSolvable G →
    ∀ a : Fin (2 * m - 1) → G,
      (∀ x : G, ∀ [DecidableEq G], (Finset.univ.filter fun i => a i = x).card < m) →
      ∃ j : Fin m → Fin (2 * m - 1), StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1

theorem main : H1 → H2 → OMA.R_opg_olsons_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 G _ _ m hm hm6 hnp hnps hnc hsolv a hmult
  rcases six_or_ge_eight_not_9_11 hm6 hnp hnps with rfl | ⟨hm8, hm9, hm11⟩
  · exact h1 G hm hnc hsolv a hmult
  · exact h2 G m hm hm8 hm9 hm11 hnp hnps hnc hsolv a hmult

end OMA.R_opg_olsons_conjecture_R1_H2_R1_H1_R1
