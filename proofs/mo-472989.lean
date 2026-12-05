import OMAStatements.S_mo_472989
open Matrix
open OMA.S_mo_472989
namespace OMAAux_S_mo_472989

theorem main_aux : ∀ (n : ℕ) (a : Matrix Unit Unit ℝ) (c : Matrix (Fin n) Unit ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ), B.IsHermitian →
    let A := fromBlocks a (0 : Matrix Unit (Fin n) ℝ) c B
    ∃ eigenvalue : Fin n → ℝ, ∃ v : Fin n → (Unit ⊕ Fin n → ℝ),
      (∀ i, A *ᵥ v i = eigenvalue i • v i) ∧
      (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)  := by
  intro n a c B hB A
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 ⇑(hB.eigenvectorBasis i), fun i => ?_, fun i j => ?_⟩
  · show fromBlocks a 0 c B *ᵥ Sum.elim 0 ⇑(hB.eigenvectorBasis i) = _
    rw [fromBlocks_mulVec]
    funext k
    rcases k with k | k
    · simp
    · simp [hB.mulVec_eigenvectorBasis]
  · have h := hB.eigenvectorBasis.inner_eq_ite i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    rw [sumElim_dotProduct_sumElim, zero_dotProduct, zero_add]
    exact h
end OMAAux_S_mo_472989

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by exact @OMAAux_S_mo_472989.main_aux
