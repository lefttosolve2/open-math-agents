import OMAStatements.S_mo_324086
import Mathlib

namespace OMA.P_mo_324086

theorem solution : ∀ {R : Type*} [CommRing R] (a b c d e f g h : R),
    let p₁ := (a+d)*(e+h)
    let p₂ := (c+d)*e
    let p₃ := a*(f-h)
    let p₄ := d*(g-e)
    let p₅ := (a+b)*h
    let p₆ := (c-a)*(e+f)
    let p₇ := (b-d)*(g+h)
    p₁+p₄-p₅+p₇ = a*e+b*g ∧
    p₃+p₅ = a*f+b*h ∧
    p₂+p₄ = c*e+d*g ∧
    p₁-p₂+p₃+p₆ = c*f+d*h :=
  fun _ _ _ _ _ _ _ _ => ⟨by ring, by ring, by ring, by ring⟩

end OMA.P_mo_324086

theorem OMA.solution : type_of% @OMA.S_mo_324086.main :=
  OMA.P_mo_324086.solution
