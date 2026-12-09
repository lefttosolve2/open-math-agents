import Mathlib

/-!
# Bezout Theorem in complex projective three-space

Source: https://mathoverflow.net/questions/140983
Credit: @MattGaiser

Formalization notes: This gives the negative answer to the displayed proposed
inequality, for all positive multiplicity lists and all list lengths. The
last term is the square appearing in the question, and the minimum is squared.
The question's generic points are expressed by a nonempty Zariski-open set of
affine representatives: a nonzero polynomial has a nonvanishing locus. The
property is invariant under rescaling representatives and under projective
coordinate changes. Fin (n + 1) covers every nonempty list.

A surface is represented by an irreducible homogeneous complex polynomial;
this follows the asker's clarification that the analogous curves are
irreducible. Prescribed multiplicity means vanishing to at least that order,
expressed by vanishing of all iterated partial derivatives of smaller order.
Existential invertible coordinate changes do not alter the surface or the
minimal degree. The claimed answer negates the full generic inequality.
-/

open MvPolynomial

noncomputable section
namespace OMA.S_mo_140983

abbrev Poly := MvPolynomial (Fin 4) ℂ
abbrev Tuple (n : ℕ) := Fin (n + 1) → Fin 4 → ℂ

def repeatedDerivative (s : List (Fin 4)) (f : Poly) : Poly :=
  s.foldl (fun h j => pderiv j h) f

def multiplicityAtLeast (f : Poly) (x : Fin 4 → ℂ) (m : ℕ) : Prop :=
  ∀ s : List (Fin 4), s.length < m → eval x (repeatedDerivative s f) = 0

def admitsSurface {n : ℕ} (p : Tuple n) (m : Fin (n + 1) → ℕ) (d : ℕ) : Prop :=
  ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (f : Poly), IsUnit A.det ∧ f.IsHomogeneous d ∧
    Irreducible f ∧ ∀ i, multiplicityAtLeast f (A.mulVec (p i)) (m i)

def proposedBound {n : ℕ} (m : Fin (n + 1) → ℕ) (d : ℕ) : Prop :=
  (∑ i ∈ Finset.univ.erase (Fin.last n), m i ^ 3) + m (Fin.last n) ^ 2 ≤
    d ^ 3 + (Finset.univ.inf' (Finset.univ_nonempty) m) ^ 2

def goodTuple {n : ℕ} (p : Tuple n) (m : Fin (n + 1) → ℕ) : Prop :=
  ∀ d, admitsSurface p m d → (∀ e, admitsSurface p m e → d ≤ e) → proposedBound m d

def genericBound {n : ℕ} (m : Fin (n + 1) → ℕ) : Prop :=
  ∃ F : MvPolynomial (Fin (n + 1) × Fin 4) ℂ, F ≠ 0 ∧
    ∀ p : Tuple n, eval (fun j => p j.1 j.2) F ≠ 0 → goodTuple p m

theorem main : ¬ (∀ (n : ℕ) (m : Fin (n + 1) → ℕ),
    (∀ i, 0 < m i) → genericBound m) := by
  sorry

end OMA.S_mo_140983
