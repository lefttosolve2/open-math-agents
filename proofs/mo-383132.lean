import OMAStatements.S_mo_383132
import Mathlib

open OMA.S_mo_383132 Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_383132.main := by
  intro n A hA s hs
  let h := hA.isHermitian
  let U := h.eigenvectorUnitary
  let d := pooled s h.eigenvalues
  let B := conjStarAlgAut ℝ _ U (diagonal d)
  have hd_pos : ∀ i : Fin n, 0 < d i := by
    intro i
    dsimp [d, pooled]
    split_ifs with hi
    · exact div_pos (Finset.sum_pos (fun j _ => hA.eigenvalues_pos j) hs)
        (Nat.cast_pos.mpr hs.card_pos)
    · exact hA.eigenvalues_pos i
  have hB_eq : B = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal d * star (U : Matrix (Fin n) (Fin n) ℝ) :=
    conjStarAlgAut_apply U (diagonal d)
  have hU_mul : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hU_mul' : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hB_posDef : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · change Bᴴ = B
      rw [← Matrix.star_eq_conjTranspose, hB_eq]
      simp [star_mul, Matrix.star_eq_conjTranspose, mul_assoc]
    · intro x hx
      let y : Fin n → ℝ := (star (U : Matrix (Fin n) (Fin n) ℝ)).mulVec x
      have hy_ne : y ≠ 0 := by
        intro hy0
        apply hx
        calc x = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec x := (Matrix.one_mulVec x).symm
          _ = ((U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ)).mulVec x := by
                rw [hU_mul]
          _ = (U : Matrix (Fin n) (Fin n) ℝ).mulVec y := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hy0, Matrix.mulVec_zero]
      have hquad : star x ⬝ᵥ B.mulVec x = ∑ i : Fin n, d i * y i ^ 2 := by
        have hst : star (U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        calc star x ⬝ᵥ B.mulVec x
            = x ⬝ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal d *
                star (U : Matrix (Fin n) (Fin n) ℝ)).mulVec x := by
                  rw [hB_eq, star_trivial]
          _ = x ⬝ᵥ (U : Matrix (Fin n) (Fin n) ℝ).mulVec ((diagonal d).mulVec y) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec x) ⬝ᵥ (diagonal d).mulVec y := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = y ⬝ᵥ (diagonal d).mulVec y := by rw [← hst]
          _ = ∑ i : Fin n, d i * y i ^ 2 := by
                simp only [dotProduct, Matrix.mulVec_diagonal]
                refine Finset.sum_congr rfl fun i _ => by ring
      rw [hquad]
      have hex : ∃ i : Fin n, y i ≠ 0 := Function.ne_iff.mp hy_ne
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hd_pos i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hd_pos i₀) (sq_pos_of_ne_zero hi₀)⟩
  refine ⟨hB_posDef, ?_, ?_⟩
  · intro i hi j hj
    simp [pooled, hi, hj]
  · have hA_eq : A = conjStarAlgAut ℝ _ U (diagonal h.eigenvalues) := by
      have hspec := h.spectral_theorem
      simpa [U, h, conjStarAlgAut_apply, Function.comp_def] using hspec
    have hBA : B - A = conjStarAlgAut ℝ _ U (diagonal (fun i => d i - h.eigenvalues i)) := by
      conv_lhs => rw [hA_eq]
      change conjStarAlgAut ℝ _ U (diagonal d) - conjStarAlgAut ℝ _ U (diagonal h.eigenvalues) = _
      rw [← map_sub, ← Matrix.diagonal_sub]
    have hsq : (B - A) * (B - A) =
        conjStarAlgAut ℝ _ U (diagonal (fun i => (d i - h.eigenvalues i) ^ 2)) := by
      rw [hBA, ← map_mul, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i j
      simp [sq]
    rw [hsq, conjStarAlgAut_apply, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul,
      Matrix.trace_diagonal]
