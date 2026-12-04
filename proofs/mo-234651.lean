import OMAStatements.S_mo_234651

namespace OMA.P_mo_234651
open OMA.S_mo_234651

theorem solution : ∀ (a b c d e p q r s x y k : ℝ), k ≠ 0 → p*s-q*r ≠ 0 →
    quartic a b c d e (x*(k*p)+y*(k*r)) (x*(k*q)+y*(k*s)) /
      (((k*p)*(k*s)-(k*q)*(k*r))^2) =
    quartic a b c d e (x*p+y*r) (x*q+y*s) / ((p*s-q*r)^2) := by
  intro a b c d e p q r s x y k hk hdet
  dsimp only [quartic]
  have hden : (k * p) * (k * s) - (k * q) * (k * r) = k ^ 2 * (p * s - q * r) := by ring
  rw [hden]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  field_simp [hk2, hdet]

end OMA.P_mo_234651

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := OMA.P_mo_234651.solution
