import Mathlib
/-! # Differentials in spectral sequences and Massey products
https://mathoverflow.net/questions/380168
-/
namespace OMA.S_mo_380168
/-- Decreasing multiplicative filtration of a differential algebra in characteristic two
(the internal grading is suppressed). -/
structure Data (A : Type*) [Ring A] where
  F : ℤ → AddSubgroup A
  dec : Antitone F
  mulF : ∀ {p q : ℤ} {x y : A}, x ∈ F p → y ∈ F q → x*y ∈ F (p+q)
  d : A →+ A
  dF : ∀ {p x}, x ∈ F p → d x ∈ F p
  sq : ∀ x, d (d x) = 0
  leib : ∀ x y, d (x*y) = d x*y + x*d y
  two : ∀ x : A, x+x=0
variable {A : Type*} [Ring A]
/-- Representatives of page-s cycles in filtration p. -/
def Z (D : Data A) (s p : ℤ) (x : A) : Prop := x ∈ D.F p ∧ D.d x ∈ D.F (p+s)
/-- A differential on page s hits the class represented by m. Equality of
representatives in the target allows higher filtration and earlier boundaries. -/
def Hit (D : Data A) (s p : ℤ) (m : A) : Prop := ∃ w, Z D s p w ∧ ∃ h b, Z D (s-1) (p+s+1) h ∧ Z D (s-1) (p+1) b ∧ D.d w = m+h+D.d b
/-- If three page-r differential values admit a strictly lifted defining system
for their E₁ triple Massey product, its representative is hit on page 2r. -/
theorem main : ∀ (D : Data A) (r : ℤ), 0 < r → ∀ x y z : A,
    Z D r 0 x → Z D r 0 y → Z D r 0 z → ∀ u v : A,
    u ∈ D.F (2*r) → v ∈ D.F (2*r) → D.d u = D.d x * D.d y →
    D.d v = D.d y * D.d z → Hit D (2*r) r (D.d x*v + u*D.d z) := by sorry
end OMA.S_mo_380168
