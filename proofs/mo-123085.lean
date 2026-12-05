import OMAStatements.S_mo_123085

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hd _ hR a u
  have hdiag : diagonal d * R * diagonal d = S := by
    ext i j
    rw [mul_diagonal, diagonal_mul, hR]
    field_simp [(hd i).ne', (hd j).ne']
  have hentry (i : Fin n) :
      d i * (R *ᵥ (diagonal d *ᵥ u)) i = (S *ᵥ u) i := by
    simpa only [mulVec_mulVec, hdiag, mulVec_diagonal] using
      (show (diagonal d *ᵥ (R *ᵥ (diagonal d *ᵥ u))) i = (S *ᵥ u) i by
        rw [mulVec_mulVec, mulVec_mulVec, hdiag])
  have hrhs (i : Fin n) :
      d i * (a • (diagonal d *ᵥ u)) i =
        (a • (diagonal (fun j => d j ^ 2) *ᵥ u)) i := by
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
    ring
  constructor
  · intro h
    funext i
    rw [← hentry, ← hrhs, h]
  · intro h
    funext i
    exact mul_left_cancel₀ (hd i).ne' ((hentry i).trans (congrFun h i) |>.trans (hrhs i).symm)
