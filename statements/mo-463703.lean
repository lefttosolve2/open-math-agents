import Mathlib

/-!
# What are the finite quotients of the braid group?

Source: https://mathoverflow.net/questions/463703
Credit: @bufoproover

For a positive even number of strands `n`, must every finite quotient of `B_n`
arise by reducing the Burau or Lawrence–Krammer representation modulo a prime
`p` and evaluating its parameters in `𝔽_p`? The word *known* is read as a
request for an example, not as a restriction to a specified list of groups.
The negative answer asserts that there is a finite quotient for some such `n`
which is not isomorphic to the full image of either specialization. A further
quotient of a specialization image does not count as that image.

A finite quotient is a finite group admitting a surjective homomorphism from
`B_n`. We use the Artin presentation with zero-based generator indices
`0 ≤ i < n - 1`. Burau means the reduced Burau representation, in the basis
of adjacent differences for the unreduced matrices with local block
`((1 - t, 1), (t, 0))`. For Lawrence–Krammer we use the column action on the
basis indexed by pairs `0 ≤ j < k < n`, with eigenvalue `t * q^2` on the
basis vector indexed by `(i, i + 1)` for the generator at index `i`.
Specialization is into `ZMod p` for prime `p`: the Burau parameter `t` and the
two independently chosen Lawrence–Krammer parameters `q` and `t` must be
nonzero because the coefficient rings invert them.
-/

namespace OMA.S_mo_463703

def braidRelations (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  let s : Fin (n - 1) → FreeGroup (Fin (n - 1)) := FreeGroup.of
  {w |
    (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧
      w = s i * s j * s i * (s j * s i * s j)⁻¹) ∨
    (∃ i j : Fin (n - 1), (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) ∧
      w = s i * s j * (s j * s i)⁻¹)}

abbrev BraidGroup (n : ℕ) := PresentedGroup (braidRelations n)

def braidGenerator {n : ℕ} (i : Fin (n - 1)) : BraidGroup n :=
  PresentedGroup.of (rels := braidRelations n) i

def burauMatrix {n p : ℕ} (t : ZMod p) (i : Fin (n - 1)) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod p) :=
  Matrix.of fun r c =>
    if r = i then
      if c = i then -t
      else if c.val + 1 = i.val then t
      else if i.val + 1 = c.val then 1
      else 0
    else if r = c then 1 else 0

abbrev PairIndex (n : ℕ) := {a : Fin n × Fin n // a.1 < a.2}

def lawrenceKrammerMatrix {n p : ℕ} (q t : ZMod p) (i : Fin (n - 1)) :
    Matrix (PairIndex n) (PairIndex n) (ZMod p) :=
  Matrix.of fun r c =>
    let a := i.val
    let j := c.val.1.val
    let k := c.val.2.val
    let e (x y : ℕ) : ZMod p :=
      if r.val.1.val = x ∧ r.val.2.val = y then 1 else 0
    let d := q ^ (2 : ℕ) - q
    if a = j ∧ a + 1 = k then t * q ^ (2 : ℕ) * e j k
    else if a + 1 = j then q * e a k + d * e a j + (1 - q) * e j k
    else if a = j then e (j + 1) k
    else if a + 1 = k then q * e j a + (1 - q) * e j k + d * t * e a k
    else if a = k then e j (k + 1)
    else e j k

def IsBurauImage (n : ℕ) (Q : Type*) [Group Q] : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧
    ∃ (t : (ZMod p)ˣ)
      (ρ : BraidGroup n →* Matrix.GeneralLinearGroup (Fin (n - 1)) (ZMod p)),
      (∀ i : Fin (n - 1),
        (ρ (braidGenerator (n := n) i)).val = burauMatrix (n := n) t.val i) ∧
      Nonempty (Q ≃* ρ.range)

def IsLawrenceKrammerImage (n : ℕ) (Q : Type*) [Group Q] : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧
    ∃ (q t : (ZMod p)ˣ)
      (ρ : BraidGroup n →* Matrix.GeneralLinearGroup (PairIndex n) (ZMod p)),
      (∀ i : Fin (n - 1),
        (ρ (braidGenerator (n := n) i)).val =
          lawrenceKrammerMatrix (n := n) q.val t.val i) ∧
      Nonempty (Q ≃* ρ.range)

theorem main :
    ¬ (∀ (n : ℕ), 0 < n → Even n →
      ∀ (Q : Type*) [Group Q] [Finite Q],
        (∃ f : BraidGroup n →* Q, Function.Surjective f) →
          IsBurauImage n Q ∨ IsLawrenceKrammerImage n Q) := by
  sorry

end OMA.S_mo_463703
