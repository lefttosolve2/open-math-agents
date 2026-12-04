import OMAStatements.S_mo_385098

open Matrix Unitary
open scoped ComplexOrder Matrix

theorem OMA.solution : type_of% @OMA.S_mo_385098.main := by
  constructor
  · intro m n k A B C X d D
    apply and_congr_right'
    let h := isHermitian_mul_conjTranspose_self D
    letI : Invertible (1 : Matrix (Fin n) (Fin n) ℂ) := invertibleOne
    have hSchur :
        (fromBlocks ((d : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
          D Dᴴ (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef ↔
          (((d : ℂ) • 1) - D * Dᴴ).PosSemidef := by
      simpa using PosDef.fromBlocks₂₂ ((d : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
        D (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef)
    rw [hSchur]
    let U := h.eigenvectorUnitary
    let φ := conjStarAlgAut ℂ _ U
    let eigs := h.eigenvalues
    have hs : D * Dᴴ = φ (diagonal (fun i => (eigs i : ℂ))) := h.spectral_theorem
    have hd : φ ((d : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) = (d : ℂ) • 1 := by simp [φ]
    have he : (d : ℂ) • 1 - diagonal (fun i => (eigs i : ℂ)) =
        diagonal (fun i => ((d - eigs i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij]
    conv_rhs => rw [hs, ← hd, ← map_sub, he]
    change (∀ i, eigs i ≤ d) ↔ (conjStarAlgAut ℂ _ U
      (diagonal (fun i => ((d - eigs i : ℝ) : ℂ)))).PosSemidef
    rw [conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff,
      Matrix.posSemidef_diagonal_iff]
    simp [sub_nonneg]
  · rintro ⟨x, hx, hmin⟩
    let y : ℂ := (x - 1) / 2
    have hy : ‖y‖ < 1 := by
      change ‖(x - 1) / 2‖ < 1
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hb := norm_sub_le x (1 : ℂ)
      simp only [norm_one] at hb
      linarith
    have hy' : 1 + y = (1 + x) / 2 := by dsimp [y]; ring
    have h := hmin y hy
    rw [hy', norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
    have hn : 0 < ‖(1 : ℂ) + x‖ := by
      apply norm_pos_iff.mpr
      intro he
      have : x = -1 := by linear_combination he
      simp [this] at hx
    nlinarith
