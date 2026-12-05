import OMAStatements.S_mo_346706

namespace OMA.P_mo_346706

open OMA.S_mo_346706

theorem solution : ∀ v e f c d p q r : ℝ, 0 < v →
    v - e + f - c = 0 → d*v = 2*e → p*f = q*e → r*c = 2*f →
    2*p*r = d*(p*r-q*r+2*q) := by
  intro v e f c d p q r hv h1 h2 h3 h4
  have hmul : (2 * p * r - d * (p * r - q * r + 2 * q)) * v = 0 := by
    linear_combination
      2 * p * r * h1 + (p * r - q * r + 2 * q) * (-h2) + (2 * r - 4) * (-h3) + 2 * p * h4
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hv.ne')

end OMA.P_mo_346706

theorem OMA.solution : type_of% @OMA.S_mo_346706.main := OMA.P_mo_346706.solution
