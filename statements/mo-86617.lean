import Mathlib

/-!
# Interchange for the two convolutions of a finite double groupoid

Ronnie Brown asks about convolution in a double groupoid, and Rachel points
out the failure of interchange for the horizontal and vertical products.
https://mathoverflow.net/questions/86617#116617

Use the double pair groupoid of a two-by-two grid. A square has horizontal
endpoints a and b and vertical endpoints c and d. Horizontal convolution
sums over a shared column, and vertical convolution over a shared row.
-/

namespace OMA.S_mo_86617

abbrev SquareFunction := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℤ

def horizontal (f g : SquareFunction) : SquareFunction := fun a b c d =>
  ∑ k : Fin 2, f a k c d * g k b c d

def vertical (f g : SquareFunction) : SquareFunction := fun a b c d =>
  ∑ k : Fin 2, f a b c k * g a b k d

theorem main :
    ∃ f g h k : SquareFunction,
      vertical (horizontal f g) (horizontal h k) ≠
        horizontal (vertical f h) (vertical g k) := by
  sorry

end OMA.S_mo_86617
