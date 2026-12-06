import Mathlib

/-!
# Zeros of a multiaffine polynomial in a complex polydisk

Mostafa asks for an efficient test of whether a polynomial that is affine in
each variable has a zero with every coordinate in a given disk.

Take the usual sparse input encoding by monomials and binary rational
coefficients. The first assertion gives an explicit reduction from graph
three-colourability. For a graph with n vertices and m edges, l and r are its
arrays of edge endpoints. The output has 4n+4m variables and 1+4n+12m
listed monomials, each of degree at most three and squarefree. Its zero
test on either the open or closed unit polydisk is equivalent to proper
three-colourability. The rows are obtained directly from the endpoints.
Since graph three-colourability is NP-complete, this implies NP-hardness
in the sparse encoding. A polynomial-time algorithm would imply P = NP.

The second assertion gives an exact real feasibility test for polynomials
with rational real and imaginary coefficients. The recursive construction
gives two real polynomials. For rational disk data the resulting existential
formula can be decided by real quantifier elimination.

Question by Mostafa, MathOverflow 401492 (2021)
https://mathoverflow.net/questions/401492/
-/

noncomputable section
namespace OMA.S_mo_401492

section
open Complex
open scoped ComplexConjugate

abbrev Coord (n m : ℕ) := (Fin n × Fin 4) ⊕ (Fin m × Fin 4)

def cutoff (n m : ℕ) : ℚ := 4*n+9*m-1/1000000000000

end

section
open MvPolynomial

abbrev Row (n m : ℕ) := Unit ⊕ ((Fin n × Fin 4) ⊕ (Fin m × (Fin 3 × Fin 4)))

def block {ν : Type*} [DecidableEq ν] (a b u v : ν) : Fin 4 → ℚ × Finset ν :=
  ![(1,{a,u}),(-1,{a,v}),(-1,{b,u}),(1,{b,v})]

def vertexRows {n m : ℕ} (i : Fin n) : Fin 4 → ℚ × Finset (Coord n m) :=
  let v : Fin 4 → Coord n m := fun j => .inl (i,j)
  ![(1,{v 0,v 3}),(1,{v 1,v 3}),(1,{v 2,v 3}),(1,{v 0,v 1,v 2})]

def edgeRows {n m : ℕ} (l r : Fin m → Fin n) (i : Fin m) (k : Fin 3) :
    Fin 4 → ℚ × Finset (Coord n m) :=
  let a : Coord n m := .inl (l i,0)
  let b : Coord n m := .inl (r i,0)
  let e : Fin 4 → Coord n m := fun j => .inr (i,j)
  ![block a b (e 1) (e 2),block b (e 0) (e 2) (e 3),block (e 0) a (e 3) (e 1)] k

def entries {n m : ℕ} (l r : Fin m → Fin n) : Row n m → ℚ × Finset (Coord n m)
  | .inl _ => (-(cutoff n m),∅)
  | .inr (.inl (i,j)) => vertexRows i j
  | .inr (.inr (i,k,j)) => edgeRows l r i k j

def polynomial {n m : ℕ} (l r : Fin m → Fin n) : MvPolynomial (Coord n m) ℂ :=
  ∑ i : Row n m, C ((entries l r i).1 : ℂ) * ∏ v ∈ (entries l r i).2, X v

end

section
open MvPolynomial Complex

abbrev RealPoly (ν : Type*) := MvPolynomial (ν ⊕ ν) ℚ

def parts {ν : Type*} : List ν → RealPoly ν × RealPoly ν
  | [] => (1,0)
  | i :: l =>
    let (a,b) := parts l
    (X (.inl i)*a-X (.inr i)*b, X (.inr i)*a+X (.inl i)*b)

def rePoly {ν κ : Type*} [Fintype κ] (a b : κ → ℚ) (l : κ → List ν) : RealPoly ν :=
  ∑ j, (C (a j)*(parts (l j)).1-C (b j)*(parts (l j)).2)

def imPoly {ν κ : Type*} [Fintype κ] (a b : κ → ℚ) (l : κ → List ν) : RealPoly ν :=
  ∑ j, (C (b j)*(parts (l j)).1+C (a j)*(parts (l j)).2)

def inputPoly {ν κ : Type*} [Fintype κ] (a b : κ → ℚ) (l : κ → List ν) : MvPolynomial ν ℂ :=
  ∑ j, C (⟨a j,b j⟩ : ℂ) * ((l j).map X).prod

def atReal {ν : Type*} (x : (ν ⊕ ν) → ℝ) : RealPoly ν →+* ℝ :=
  eval₂Hom (algebraMap ℚ ℝ) x

def within (closed : Bool) (a b : ℝ) : Prop := if closed then a ≤ b else a < b

end

open MvPolynomial Complex

theorem main :
    (∀ (n m : ℕ) (l r : Fin m → Fin n), 0 < n →
      Fintype.card (Coord n m) = 4*n+4*m ∧ Fintype.card (Row n m) = 1+4*n+12*m ∧
      (∀ i : Row n m, ((entries l r i).2).card ≤ 3 ∧
        ((entries l r i).1 = -cutoff n m ∨ (entries l r i).1 = 1 ∨ (entries l r i).1 = -1)) ∧
      (polynomial l r).totalDegree ≤ 3 ∧ (∀ j, (polynomial l r).degreeOf j ≤ 1) ∧
      (∀ closed : Bool,
        (∃ z : Coord n m → ℂ, (∀ j, within closed ‖z j‖ 1) ∧ eval z (polynomial l r) = 0) ↔
        ∃ color : Fin n → Fin 3, ∀ e, color (l e) ≠ color (r e))) ∧
    (∀ (n t : ℕ) (a b : Fin t → ℚ) (l : Fin t → List (Fin n))
      (c : ℂ) (s : ℝ), 0 ≤ s → ∀ closed : Bool,
      (∃ z : Fin n → ℂ, (∀ i, within closed ‖z i-c‖ s) ∧ eval z (inputPoly a b l) = 0) ↔
      ∃ x : (Fin n ⊕ Fin n) → ℝ, (∀ i, within closed
        ((x (.inl i)-c.re)^2+(x (.inr i)-c.im)^2) (s^2)) ∧
        atReal x (rePoly a b l) = 0 ∧ atReal x (imPoly a b l) = 0) := by
  sorry

end OMA.S_mo_401492
