import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod

/-! A genuinely unextendible product basis of size 24 in three ququarts. -/

namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis

open scoped BigOperators

abbrev Local := Fin 4 → ℂ
abbrev PairState := (Fin 4 × Fin 4) → ℂ
abbrev Factors := Fin 24 → Local

noncomputable def overlap {ι : Type} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ j, star (u j) * v j

def pairState (y z : Local) : PairState := fun ij => y ij.1 * z ij.2

/-- The vector on the two-party side ranges over the full joint space. -/
def blocksCut (x y z : Factors) : Prop :=
  ∀ (u : Local) (w : PairState), u ≠ 0 → w ≠ 0 →
    ∃ i, overlap u (x i) * overlap w (pairState (y i) (z i)) ≠ 0

theorem main : ∃ a b c : Factors,
    (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0) ∧
    (∀ i j, i ≠ j →
      overlap (a i) (a j) * overlap (b i) (b j) * overlap (c i) (c j) = 0) ∧
    blocksCut a b c ∧ blocksCut b c a ∧ blocksCut c a b := by
  sorry

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
