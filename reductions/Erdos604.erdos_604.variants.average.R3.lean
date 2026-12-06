import FormalConjectures.ErdosProblems.«604»

-- Reduction Erdos604.erdos_604.variants.average.R3 of Erdős Problem 604 (average pinned distances)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Squared-Distance Coordinate Reduction of Erdős Problem 604 (Average Pinned Distances)

Eliminates `EuclideanSpace ℝ (Fin 2)`, `dist`, `Real.sqrt`, and `Finset.erase` from
`Erdos604.erdos_604.variants.average`:
1. `H1`: **Squared-Distance Coordinate & `≥ n` Lower Bound Bridge** — for any `A : Finset ℝ²`
   and any `p : Fin n ↪ ℝ × ℝ` enumerating `A`'s coordinates,
   `∑ x ∈ A, distinctDistancesFrom A x = ∑ i : Fin n, ((Finset.univ.erase i).image (fun j => ((p i).1 - (p j).1)^2 + ((p i).2 - (p j).2)^2)).card`,
   and for `2 ≤ #A`, `#A ≤ ∑ x ∈ A, distinctDistancesFrom A x`.
2. `H2`: **Pure `ℝ × ℝ` Squared-Distance Average Core** — existence of `C > 0` and `N₀` such that
   for all `n ≥ N₀` and every `p : Fin n ↪ ℝ × ℝ`,
   `C * n² / √(log n) ≤ ∑ i, #((univ.erase i).image (fun j => ((p i).1 - (p j).1)^2 + ((p i).2 - (p j).2)^2))`.
-/

namespace OMA.R_Erdos604_erdos_604_variants_average_R3

open Filter Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

/-- Squared-distance coordinate bridge for `∑ x ∈ A, distinctDistancesFrom A x`, plus the
elementary `2 ≤ #A → #A ≤ ∑ x ∈ A, distinctDistancesFrom A x` bound. -/
def H1 : Prop :=
  (∀ (n : ℕ) (A : Finset ℝ²) (p : Fin n ↪ ℝ × ℝ),
    A = Finset.univ.image (fun i : Fin n => !₂[(p i).1, (p i).2]) →
    ∑ x ∈ A, distinctDistancesFrom A x =
      ∑ i : Fin n,
        ((Finset.univ.erase i).image
          (fun j : Fin n => ((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2)).card) ∧
  (∀ A : Finset ℝ², 2 ≤ #A → #A ≤ ∑ x ∈ A, distinctDistancesFrom A x)

/-- Pure `ℝ × ℝ` squared-distance average pinned-distances core. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : Fin n ↪ ℝ × ℝ,
    C * (n : ℝ) ^ 2 / Real.sqrt (Real.log (n : ℝ)) ≤
      ((∑ i : Fin n,
        ((Finset.univ.erase i).image
          (fun j : Fin n => ((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2)).card : ℕ) : ℝ)

theorem main : H1 → H2 → type_of% @Erdos604.erdos_604.variants.average := by
  rintro ⟨hcoord, _⟩ ⟨C, hC, N₀, hN₀⟩
  refine ⟨C, hC, eventually_atTop.mpr ⟨N₀, fun n hn A hA => ?_⟩⟩
  have heq_card : Fintype.card (Fin n) = Fintype.card A := by
    simp [Fintype.card_coe, hA]
  let e : Fin n ≃ A := Fintype.equivOfCardEq heq_card
  let p : Fin n ↪ ℝ × ℝ :=
    ⟨fun i => ((e i).1 0, (e i).1 1), by
      intro i j hij
      apply e.injective
      apply Subtype.ext
      ext k
      fin_cases k
      · exact congrArg Prod.fst hij
      · exact congrArg Prod.snd hij⟩
  have hA_eq : A = Finset.univ.image (fun i : Fin n => !₂[(p i).1, (p i).2]) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      ext k
      fin_cases k
      · change (e (e.symm ⟨x, hx⟩)).1 0 = x 0; simp
      · change (e (e.symm ⟨x, hx⟩)).1 1 = x 1; simp
    · rintro ⟨i, rfl⟩
      have hvec : (!₂[(p i).1, (p i).2] : ℝ²) = (e i).1 := by
        ext k
        fin_cases k <;> rfl
      rw [hvec]
      exact (e i).2
  rw [hcoord n A p hA_eq]
  exact hN₀ n hn p

end OMA.R_Erdos604_erdos_604_variants_average_R3
