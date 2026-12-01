import OMAStatements.S_mo_77434

/-!
The two residuals vanish by hypothesis. The cross block is the squared Frobenius norm of the
`2 × 2` block `(x, y; z, w)` after two plane rotations, so it equals
`(c² + s²) (u² + v²) (x² + y² + z² + w²) = x² + y² + z² + w²`.
-/

open OMA.S_mo_77434

theorem OMA.solution : type_of% @OMA.S_mo_77434.main := by
  intro a d b e f g x y z w c s u v hleft hright h₁ h₂
  simp only [crossBlock]
  linear_combination (2 * residual a d b c s) * h₁ + (2 * residual e f g u v) * h₂
    + (2 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) * (u ^ 2 + v ^ 2)) * hleft
    + (2 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)) * hright
