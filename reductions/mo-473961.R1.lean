import OMAStatements.S_mo_473961

-- Reduction mo-473961.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_473961_R1

open OMA.S_mo_473961

def H1 : Prop := (∀ (S : Type) [Fintype S] (E : S → ℝ) (q : S → S → ℝ),
      (∀ x y, 0 < q x y) → (∀ x, ∑ y, q x y = 1) →
      ∀ y, step (fun x => Real.exp (-E x)) q
        (fun x z => min 1 (Real.exp (E x - E z) * q z x / q x z)) y =
          Real.exp (-E y))

def H2 : Prop := (∀ (D : Type) [Fintype D] (batch : Finset D), batch ⊂ Finset.univ →
      ∃ r s : D → ℝ, (∀ i, 0 < r i ∧ 0 < s i) ∧ (∀ i ∈ batch, r i = s i) ∧
        min 1 (∏ i, r i) ≠ min 1 (∏ i, s i))

def H3 : Prop := (∀ (S D : Type) [Fintype S] [Fintype D]
      (l : D → S → ℝ), (∀ i x, 0 < l i x) →
      ∀ (q : S → S → ℝ), (∀ x y, 0 ≤ q x y) → (∀ x, ∑ y, q x y = 1) →
      let w := fun x => ∏ i, l i x
      ∀ y, step w q (fun x z => accept (w x * q x z) (w z * q z x)) y = w y)

def H4 : Prop := (∃ (l : Fin 3 → Bool → ℝ), (∀ i x, 0 < l i x) ∧
      (∏ i, l i false) = (∏ i, l i true) ∧
      let q : Bool → Bool → ℝ := fun x y => if x = y then 0 else 1
      let a : Bool → Bool → ℝ := fun x y =>
        (∑ i, min 1 ((l i y / l i x) ^ 3)) / 3
      step (fun x => ∏ i, l i x) q a false ≠ ∏ i, l i false) ∧ (∀ (S D : Type) [Fintype S] [Fintype D]
      (l : D → S → ℝ), (∀ i x, 0 < l i x) →
      ∀ (q : S → S → ℝ), (∀ x y, 0 ≤ q x y) → (∀ x, ∑ y, q x y = 1) →
      (∀ x y, q x y = q y x) →
      let w := fun x => ∏ i, l i x
      ∀ y, step w q (fun x z => ∏ i, min 1 (l i z / l i x)) y = w y)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_473961.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_473961_R1
