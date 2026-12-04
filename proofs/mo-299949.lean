import OMAStatements.S_mo_299949

open Matrix
open scoped ComplexConjugate
theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  have diag (M : Matrix (Fin n) (Fin r) ℂ) (i : Fin n) :
      (M * diagonal (fun j => (lam j : ℂ)) * Mᴴ) i i =
        ((∑ j, lam j * Complex.normSq (M i j) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
    change M i j * (lam j : ℂ) * conj (M i j) = _
    ring
  constructor
  · rintro ⟨W,hW,hproj,hd⟩
    let U := Bᴴ * W
    have hw : B * U = W := by
      dsimp [U]
      rw [← Matrix.mul_assoc,←hproj,Matrix.mul_assoc,hW,Matrix.mul_one]
    have hu : W * Uᴴ = B := by
      dsimp [U]
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,hproj,
        Matrix.mul_assoc,hB,Matrix.mul_one]
    refine ⟨U,?_,?_,fun i => ?_⟩
    · change (Bᴴ*W)ᴴ*U=1
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,hw,hW]
    · change (Bᴴ*W)*Uᴴ=1
      rw [Matrix.mul_assoc,hu,hB]
    · rw [hw]
      exact Complex.ofReal_injective ((hd i).symm.trans (diag W i))
  · rintro ⟨U,h₁,h₂,hd⟩
    refine ⟨B*U,?_,?_,fun i => ?_⟩
    · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc (Uᴴ*Bᴴ),Matrix.mul_assoc Uᴴ,hB,Matrix.mul_one,h₁]
    · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc (B*U),Matrix.mul_assoc B,h₂,Matrix.mul_one]
    · rw [diag,hd]
