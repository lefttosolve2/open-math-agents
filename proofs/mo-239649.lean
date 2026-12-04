import OMAStatements.S_mo_239649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hG : 0 < Complex.normSq g := Complex.normSq_pos.mpr hg
  have hF : 0 ≤ Complex.normSq f := Complex.normSq_nonneg f
  have hZ : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  have e1 : f / g - z = (f - z * g) / g := by
    field_simp
  have e2 : Complex.normSq (f / g - z) = Complex.normSq (f - z * g) / Complex.normSq g := by
    rw [e1, Complex.normSq_div]
  have e3 : Complex.normSq (f / g) = Complex.normSq f / Complex.normSq g :=
    Complex.normSq_div f g
  rw [e2, e3]
  generalize Complex.normSq (f - z * g) = N
  generalize Complex.normSq f = Fn at *
  generalize Complex.normSq g = G at *
  generalize Complex.normSq z = Zn at *
  have h1 : G ≠ 0 := hG.ne'
  have h2 : Fn + G ≠ 0 := by positivity
  have h3 : 1 + Zn ≠ 0 := by positivity
  have h4 : 1 + Fn / G ≠ 0 := by positivity
  have h5 : 1 + Fn / G = (Fn + G) / G := by
    field_simp
    ring
  rw [h5]
  field_simp
