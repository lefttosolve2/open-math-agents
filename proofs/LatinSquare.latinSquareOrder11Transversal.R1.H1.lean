import OMAReductions.R_LatinSquare_latinSquareOrder11Transversal_R1
import Mathlib.GroupTheory.OrderOfElement
-- Credit: @LordMike
-- The proof is the proof of LatinSquare.oddOrderLatinSquareTransversal.R1.H1 by @ahmeterdempmk (PR 21774), specialized to order 11.

/-! If L i j = γ (α i * β j) for a group G of order 11, take σ = β⁻¹ ∘ α. Then σ is injective
and L i (σ i) = γ (α i * α i). Squaring is injective in a group of order 11, since
x = x ^ 12 = (x * x) ^ 6. -/

namespace OMA.LatinEleven

theorem sq_inj {G : Type} [Group G] (hc : Nat.card G = 11) {x y : G}
    (h : x * x = y * y) : x = y := by
  have hx : ∀ z : G, z = (z * z) ^ 6 := by
    intro z
    rw [← sq, ← pow_mul, show 2 * 6 = Nat.card G + 1 by omega, pow_succ,
      pow_card_eq_one', one_mul]
  rw [hx x, hx y, h]

end OMA.LatinEleven

theorem OMA.solution : OMA.R_LatinSquare_latinSquareOrder11Transversal_R1.H1 := by
  rintro L ⟨G, inst, α, β, γ, hL⟩
  have hcard : Nat.card G = 11 := by
    rw [← Nat.card_congr α, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨fun i => β.symm (α i), ?_, ?_⟩
  · intro i j hij
    exact α.injective (β.symm.injective hij)
  · intro i j hij
    simp only [hL, Equiv.apply_symm_apply] at hij
    exact α.injective (OMA.LatinEleven.sq_inj hcard (γ.injective hij))
