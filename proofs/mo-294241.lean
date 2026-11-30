import OMAStatements.S_mo_294241

theorem OMA.solution : type_of% @OMA.S_mo_294241.main := by
  intro a b c u v x y t ht hlinear hquadratic
  constructor
  · calc
      0 ≤ t * (u * x + v * y) := mul_nonneg ht hlinear
      _ = u * (t * x) + v * (t * y) := by ring
  · calc
      0 ≤ t ^ 2 * (a * x ^ 2 + b * x * y + c * y ^ 2) :=
        mul_nonneg (sq_nonneg t) hquadratic
      _ = a * (t * x) ^ 2 + b * (t * x) * (t * y) + c * (t * y) ^ 2 := by ring
