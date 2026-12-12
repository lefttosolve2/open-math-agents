import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Wirtinger derivatives in an arbitrary real Clifford algebra

Source: https://mathoverflow.net/questions/229719
Question by Mirco A. Mannucci, proof by @siddsg7.

One generalization, for maps on the whole algebra with values in it.
Fix an orthogonal frame and put the coefficients on the left. This
choice is important: no canonical choice among different such calculi
is intended. Sebastian gives a spinor interpretation on MathOverflow.
Here the aim is a formula for the entire real differential.

Use the usual ordered blade coordinates of Cl(p,q), n = p + q.
A bit vector J selects the generators in increasing order. A true
signature bit denotes a negative square. To multiply two blades,
commute the second word into the first, counting minus signs for
inversions and repeated negative generators. The output index is
symmetric difference. Thus rightBlade a J is a times blade J, and
divideBlade undoes that signed permutation of coordinates.

At a differentiability point let d J be the partial along blade J.
There are 2^n independent derivatives indexed by subsets S of the
generators. Flip the generators in S to get the involution flipSign S.
The coefficients of these involutions in the differential are unique,
are given by the explicit formula below and can be chosen freely.
Only the empty-set component survives exactly when the differential
acts by left multiplication. In Cl(0,1) the two derivative formulas
become precisely the classical pair.
-/

namespace OMA.S_mo_229719

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Cl (n : ℕ) := Bits n → ℝ
variable {n : ℕ}

def delta (I J : Bits n) : Bits n := fun i => I i ^^ J i

noncomputable def chi (I J : Bits n) : ℝ :=
  ∏ i, if I i = true ∧ J i = true then (-1 : ℝ) else 1

noncomputable def twist (q I J : Bits n) : ℝ :=
  ∏ i, ∏ j, if I i = true ∧ J j = true ∧
    (j < i ∨ j = i ∧ q i = true) then (-1 : ℝ) else 1

noncomputable def blade (I : Bits n) : Cl n := fun J => if J = I then 1 else 0

noncomputable def rightBlade (q : Bits n) (a : Cl n) (J : Bits n) : Cl n :=
  fun K => twist q (delta K J) J * a (delta K J)

noncomputable def divideBlade (q : Bits n) (a : Cl n) (J : Bits n) : Cl n :=
  fun K => twist q K J * a (delta K J)

noncomputable def product (q : Bits n) (a b : Cl n) : Cl n :=
  ∑ J, b J • rightBlade q a J

noncomputable def flipSign (S : Bits n) (a : Cl n) : Cl n := fun I => chi S I * a I

noncomputable def diff (d : Bits n → Cl n) (h : Cl n) : Cl n := ∑ J, h J • d J

noncomputable def wirtinger (q : Bits n) (d : Bits n → Cl n) (S : Bits n) : Cl n :=
  ((2 : ℝ)^n)⁻¹ • ∑ J, chi S J • divideBlade q (d J) J

def Expansion (q : Bits n) (d a : Bits n → Cl n) : Prop :=
  ∀ h : Cl n, diff d h = ∑ S, product q (a S) (flipSign S h)

noncomputable def complexValue (a : Cl 1) : ℂ :=
  (a (fun _ => false) : ℂ) + (a (fun _ => true) : ℂ) * Complex.I

def Classical : Prop :=
  ∀ d : Bits 1 → Cl 1,
    let x := complexValue (d (fun _ => false))
    let y := complexValue (d (fun _ => true))
    let w := wirtinger (fun _ => true) d
    complexValue (w (fun _ => false)) = (x - Complex.I * y) / 2 ∧
    complexValue (w (fun _ => true)) = (x + Complex.I * y) / 2


def bit (i : Fin n) : Bits n := fun j => decide (j = i)

def Relations (q : Bits n) : Prop :=
  (∀ i : Fin n, product q (blade (bit i)) (blade (bit i)) =
    (if q i = true then (-1 : ℝ) else 1) • blade (fun _ => false)) ∧
  (∀ i j : Fin n, i ≠ j → product q (blade (bit i)) (blade (bit j)) =
    -product q (blade (bit j)) (blade (bit i))) ∧
  (∀ (S : Bits n) (i : Fin n), flipSign S (blade (bit i)) =
    (if S i = true then (-1 : ℝ) else 1) • blade (bit i))

def HasExpansionAt (q : Bits n) (f : Cl n → Cl n) (x : Cl n) (a : Bits n → Cl n) : Prop :=
  ∃ D : Cl n →L[ℝ] Cl n, HasFDerivAt f D x ∧
    ∀ h, D h = ∑ S, product q (a S) (flipSign S h)

def Calculus (q : Bits n) : Prop :=
  (∀ (f : Cl n → Cl n) (x : Cl n) (a : Bits n → Cl n),
    HasExpansionAt q f x a ↔ DifferentiableAt ℝ f x ∧
      a = wirtinger q (fun J => fderiv ℝ f x (blade J))) ∧
  (∀ a : Bits n → Cl n, ∃ f : Cl n → Cl n, ∀ x, HasExpansionAt q f x a) ∧
  (∀ d : Bits n → Cl n, (∃ b : Cl n, ∀ h, diff d h = product q b h) ↔
    ∀ S : Bits n, S ≠ (fun _ => false) → wirtinger q d S = 0)

def General (n : ℕ) (q : Bits n) : Prop :=
  Relations q ∧ Calculus q ∧
  Fintype.card (Bits n) = 2^n ∧
  (∀ S : Bits n, ∀ a b : Cl n, flipSign S (flipSign S a) = a ∧
    flipSign S (product q a b) = product q (flipSign S a) (flipSign S b)) ∧
  (∀ L : Cl n →ₗ[ℝ] Cl n, ∀ h, L h = diff (fun J => L (blade J)) h) ∧
  Function.Bijective (wirtinger q) ∧
  (∀ d a : Bits n → Cl n, Expansion q d a ↔ a = wirtinger q d)

def Claim : Prop := (∀ (n : ℕ) (q : Bits n), General n q) ∧ Classical

theorem main : Claim := by
  sorry

end OMA.S_mo_229719
