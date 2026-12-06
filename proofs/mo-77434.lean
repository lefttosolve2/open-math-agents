import OMAStatements.S_mo_77434

theorem OMA.solution : type_of% @OMA.S_mo_77434.main := by
  intro a d b e f g x y z w c s u v hleft hright h1 h2
  simp only [OMA.S_mo_77434.residual] at h1 h2
  simp only [OMA.S_mo_77434.residual, OMA.S_mo_77434.crossBlock]
  have key : c ^ 2 + s ^ 2 = 1 := hleft
  have key2 : u ^ 2 + v ^ 2 = 1 := hright
  have hcross :
      ((c * x + s * z) * u + (c * y + s * w) * v) ^ 2 +
      (-(c * x + s * z) * v + (c * y + s * w) * u) ^ 2 +
      ((-s * x + c * z) * u + (-s * y + c * w) * v) ^ 2 +
      (-(-s * x + c * z) * v + (-s * y + c * w) * u) ^ 2
        = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
    have e1 : (c * x + s * z) ^ 2 + (-s * x + c * z) ^ 2 = x ^ 2 + z ^ 2 := by
      linear_combination (x ^ 2 + z ^ 2) * key
    have e2 : (c * y + s * w) ^ 2 + (-s * y + c * w) ^ 2 = y ^ 2 + w ^ 2 := by
      linear_combination (y ^ 2 + w ^ 2) * key
    have e3 : ((c * x + s * z) * u + (c * y + s * w) * v) ^ 2 +
        (-(c * x + s * z) * v + (c * y + s * w) * u) ^ 2
          = (c * x + s * z) ^ 2 + (c * y + s * w) ^ 2 := by
      linear_combination ((c * x + s * z) ^ 2 + (c * y + s * w) ^ 2) * key2
    have e4 : ((-s * x + c * z) * u + (-s * y + c * w) * v) ^ 2 +
        (-(-s * x + c * z) * v + (-s * y + c * w) * u) ^ 2
          = (-s * x + c * z) ^ 2 + (-s * y + c * w) ^ 2 := by
      linear_combination ((-s * x + c * z) ^ 2 + (-s * y + c * w) ^ 2) * key2
    nlinarith [e1, e2, e3, e4]
  rw [h1, h2, hcross]
  ring
