import OMAStatements.S_mo_234651

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hdet
  have hnum :
      OMA.S_mo_234651.quartic a b c d e (x * (k * p) + y * (k * r))
        (x * (k * q) + y * (k * s)) =
      k ^ 4 * OMA.S_mo_234651.quartic a b c d e (x * p + y * r) (x * q + y * s) := by
    unfold OMA.S_mo_234651.quartic
    ring
  have hden : ((k * p) * (k * s) - (k * q) * (k * r)) ^ 2 =
      k ^ 4 * (p * s - q * r) ^ 2 := by
    ring
  rw [hnum, hden]
  field_simp [hk, hdet]
