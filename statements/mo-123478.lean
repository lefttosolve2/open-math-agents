import Mathlib

/-!
# A numerical characterization of the f-vectors of regular triangulations

Source: https://mathoverflow.net/questions/123478 (Daniel J. Park)
Credit: @asternberg

The question asks for a complete characterization, without prescribing the
form of the criterion. We give a uniform primitive recursive enumeration
for every dimension and vertex count. In particular, membership is a finite
test on the entries of the f-vector alone. No auxiliary real data, bound on
coordinates or oracle for realizability is supplied to this enumeration.

Use the standard coherent lifting definition. Here d is the dimension of
the triangulation (one less than the dimension parameter in the question).
The n labelled points span real d-space, each appears on the lower hull,
and all lower cells are simplices. In each row of p, columns 0 through d−1
give the point and column d gives the lifting height. Unused entries have
no significance. A lower face is where an affine minorant attains exactly
the indicated heights. This includes the empty face. Affine independence
is expressed by the ability to interpolate each coordinate vector on the
cell by an affine function. This convention includes the trivial coherent
triangulation of a simplex.

Increasing lists represent subsets of the vertex labels. Taking sublists
twice gives a canonical listing of every possible family of faces, with
no repetitions inside a family. Entry j counts faces with j vertices, so
the output lists are [f_{−1}, f_0, ..., f_d].
-/

namespace OMA.S_mo_123478

abbrev ArrayR := ℕ → ℕ → ℝ
abbrev Family := List (List ℕ)

noncomputable def aff (d : ℕ) (p : ArrayR) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  a d + ((List.range d).map fun j => p i j * a j).sum

def spans (d n : ℕ) (p : ArrayR) : Prop :=
  ∀ a, (∀ i ∈ List.range n, aff d p a i = 0) → ∀ j ∈ List.range (d+1), a j = 0

def lower (d n : ℕ) (p : ArrayR) (A : List ℕ) : Prop :=
  ∃ a, ∀ i ∈ List.range n,
    if i ∈ A then p i d = aff d p a i else aff d p a i < p i d

def simplex (d : ℕ) (p : ArrayR) (A : List ℕ) : Prop :=
  ∀ k ∈ A, ∃ a, ∀ i ∈ A, aff d p a i = if i = k then 1 else 0

def regular (d n : ℕ) (F : Family) : Prop :=
  ∃ p : ArrayR, spans d n p ∧
    (∀ i ∈ List.range n, lower d n p [i]) ∧
    (∀ A ∈ (List.range n).sublists, A ∈ F ↔ lower d n p A) ∧
    ∀ A ∈ F, simplex d p A

def facesBySize (d : ℕ) (F : Family) : List ℕ :=
  (List.range (d+2)).map fun j => (F.filter fun A => A.length == j).length

def attainable (d n : ℕ) (f : List ℕ) : Prop :=
  ∃ F ∈ (List.range n).sublists.sublists, regular d n F ∧ facesBySize d F = f

theorem main :
    ∃ catalogue : ℕ × ℕ → List (List ℕ), Primrec catalogue ∧
      (∀ d n f, f ∈ catalogue (d,n) ↔ attainable d n f) ∧
      ∃ test : List ℕ → Bool, Primrec test ∧
        ∀ f, test f = true ↔ attainable (f.length - 2) (f.getD 1 0) f := by
  sorry

end OMA.S_mo_123478
