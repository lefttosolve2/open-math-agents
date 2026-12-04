import Mathlib

/-!
# Does the Grassmannian scheme have meet and join?

Source: https://mathoverflow.net/questions/506874
Credit: @bufoproover

Let R be an arbitrary commutative ring and V = Rⁿ, with its ordered standard
basis. Lean's `Fin n` indexes the source's [n] by sending a to a.val + 1.
Write w_S for the coordinate on the increasing wedge indexed by S.

In degree k, condition 2 is the Grassmann–Plücker relation of order 1.
Condition 3 requires the relations of every positive order r. At order r,
take subsets I and J of [n] of cardinalities k − r and k + r, respectively.
There is no such I if r > k. Sum over the r-element subsets M of J ∖ I.
The summand is w_{I ∪ M} w_{J ∖ M} with sign (−1)^(ℓ + m), where ℓ counts
pairs (a,b) in I × M with a > b, and m counts pairs (a,b) in M × (J ∖ M)
with a > b. The relation requires this sum to vanish.

For each condition separately, does the join of two solutions of degrees i
and j satisfy the same condition in degree i + j, and does their meet
satisfy it in degree i + j − n? The join is exterior multiplication.
For the meet, complement each basis index with the sign for which the
original wedge followed by its signed complement gives the ordered volume
element. Multiply the two duals and apply the inverse signed complement.
The meet is zero if i + j < n. Degrees n, i, and j are natural numbers,
including zero. These are affine cone points over R: zero is included,
and neither decomposability nor a unit coordinate is assumed.
-/

namespace OMA.S_mo_506874

abbrev Ext (R : Type*) [CommRing R] (n : ℕ) :=
  ExteriorAlgebra R (Fin n → R)

noncomputable def wedgeBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (Finset (Fin n)) R (Ext R n) :=
  Module.Basis.ExteriorAlgebra (Pi.basisFun R (Fin n))

def inversions {n : ℕ} (A B : Finset (Fin n)) : ℕ :=
  A.sum fun a => (B.filter fun b => b < a).card

def transferRelations {R : Type*} [CommRing R] {n : ℕ}
    (k r : ℕ) (w : Ext R n) : Prop :=
  ∀ I J : Finset (Fin n), I.card + r = k → J.card = k + r →
    let c := (wedgeBasis R n).repr w
    (Finset.powersetCard r (J \ I)).sum
      (fun M => (-1 : R) ^ (inversions I M + inversions M (J \ M)) *
        c (I ∪ M) * c (J \ M)) = 0

def Blade {R : Type*} [CommRing R] {n : ℕ}
    (allOrders : Bool) (k : ℕ) (w : Ext R n) : Prop :=
  w ∈ ExteriorAlgebra.exteriorPower R k (Fin n → R) ∧
    (if allOrders then ∀ r : ℕ, 0 < r → transferRelations k r w
     else transferRelations k 1 w)

noncomputable def signedComplement {R : Type*} [CommRing R] {n : ℕ}
    (inverse : Bool) (w : Ext R n) : Ext R n := by
  classical
  exact (Finset.univ : Finset (Finset (Fin n))).sum fun J =>
    let K := (Finset.univ : Finset (Fin n)) \ J
    let exponent := if inverse then inversions K J else inversions J K
    ((-1 : R) ^ exponent * (wedgeBasis R n).repr w J) • wedgeBasis R n K

noncomputable def meet {R : Type*} [CommRing R] {n : ℕ}
    (u v : Ext R n) : Ext R n :=
  signedComplement true (signedComplement false u * signedComplement false v)

theorem main : ∀ (R : Type*) [CommRing R] (n i j : ℕ)
    (allOrders : Bool) (u v : Ext R n),
    Blade allOrders i u → Blade allOrders j v →
    Blade allOrders (i + j) (u * v) ∧
      (if n ≤ i + j then Blade allOrders (i + j - n) (meet u v)
       else meet u v = 0) := by
  sorry

end OMA.S_mo_506874
