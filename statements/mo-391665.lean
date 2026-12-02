import Mathlib

namespace OMA.S_mo_391665

abbrev Point (F : Type*) := Fin 3 → F

/-- All three points lie on one affine line, represented by an origin and a direction. -/
def collinear {F : Type*} [Field F] (p : Fin 3 → Point F) : Prop :=
  ∃ a v : Point F, ∀ i, ∃ t : F, ∀ d, p i d = a d + t * v d

/-- Interchange the first coordinates of the second and third points. -/
def twist {F : Type*} (p : Fin 3 → Point F) : Fin 3 → Point F :=
  fun i d => if d = 0 then p (Equiv.swap (1 : Fin 3) 2 i) d else p i d

def cap {F : Type*} [Field F] (A : Finset (Point F)) : Prop :=
  ∀ p : Fin 3 ↪ Point F, (∀ i, p i ∈ A) → ¬ collinear p

def twistedCap {F : Type*} [Field F] (A : Finset (Point F)) : Prop :=
  ∀ p : Fin 3 ↪ Point F, (∀ i, p i ∈ A) → ¬ collinear (twist p)

/--
https://mathoverflow.net/questions/391665

The asker mainly wants an upper bound on the size of a twisted cap (and later
asks about the degree of polynomials vanishing on one); that request is not
formalized here. This statement formalizes only the precise side question the
asker raises: is there a cardinality-preserving bijection between the ordinary
caps and the twisted caps in three-dimensional affine space over a finite field
of odd order? We encode it in its weakest form, any size-preserving bijection
between the two families of sets, so its failure also rules out any more
structured correspondence. An ordinary cap contains no three distinct collinear points.
A twisted cap has no ordered triple of distinct members that becomes
collinear after exchanging the first coordinates of the last two members.
Quantifying over all ordered triples includes every choice of the pair that
is twisted. Collinearity means containment in a common affine line.

This question had no answer on MathOverflow when formalized.
Credit: @mjkang-estrella
-/
theorem main : ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) →
    ∃ e : {A : Finset (Point F) // cap A} ≃ {A : Finset (Point F) // twistedCap A},
      ∀ A, (e A).val.card = A.val.card := by
  sorry

end OMA.S_mo_391665
