import Mathlib

/-!
# Expressing modular functions of levels 9 and 32 as rational functions

Source https://mathoverflow.net/questions/307791 by Shimrod
Credit @cole-dexter and GPT-6 via Codex

Level 9 is expressed in the standard coordinate t = (η(τ)/η(9τ))³
on X₀(9), with h = H(t), k = L(t). In this model the three j values
at τ, 3τ, 9τ are respectively J(h), K(h) = J(k), K(k).
For the level-three parametrizations see the comment by Noam Elkies
on the original question. The identification of this chart with
the analytic eta quotients is background, outside this formalization.
The branch of the cube root is normalized to have leading term t
at infinity. The rational formula is required off a finite exceptional
set, since a particular expression may have removable singularities.

Level 32 uses the analytic functions directly, with the unpowered
Weber quotient as printed. The requested expression does not exist.
Even allowing zeros of the denominator, any expression for a power
requires the exponent to be a multiple of six. Each pair of j values
admits at least six different Weber values, expressed by a degree bound.
-/
open UpperHalfPlane ModularForm ModularGroup
namespace OMA.S_mo_307791

noncomputable def j (z : ℍ) : ℂ := E₄ z ^ 3 / ModularForm.discriminant z

noncomputable def mul32 (z : ℍ) : ℍ := ⟨32 * (z : ℂ), by
  simpa using z.im_pos⟩

noncomputable def weber (z : ℍ) : ℂ := eta (4 * (z : ℂ)) / eta (8 * (z : ℂ))

namespace LevelNine

/-- Coefficients in increasing order, with a monic term of degree four understood. -/
structure Quartic (F : Type*) where
  a : F
  b : F
  c : F
  d : F

structure Cubic (F : Type*) where
  a : F
  b : F
  c : F
  d : F

structure Quad (F : Type*) where
  a : F
  b : F
  c : F

variable {F : Type*} [Field F]

def Quartic.eval (A : Quartic F) (z : F) : F :=
  A.a + A.b*z + A.c*z^2 + A.d*z^3 + z^4

def Cubic.eval (u : Cubic F) (z : F) : F :=
  u.a + u.b*z + u.c*z^2 + u.d*z^3

def Quad.eval (q : Quad F) (z : F) : F :=
  q.a + q.b*z + q.c*z^2

def diff (A B : Quartic F) : Cubic F :=
  ⟨A.a-B.a, A.b-B.b, A.c-B.c, A.d-B.d⟩

/-- First pseudo-remainder, eliminating the terms of degrees four and three. -/
def quad (A : Quartic F) (u : Cubic F) : Quad F :=
  ⟨u.d^2*A.a - (u.d*A.d-u.c)*u.a,
   u.d^2*A.b - u.d*u.a - (u.d*A.d-u.c)*u.b,
   u.d^2*A.c - u.d*u.b - (u.d*A.d-u.c)*u.c⟩

/-- Second pseudo-remainder, eliminating the terms of degrees three and two. -/
def lin (u : Cubic F) (q : Quad F) : F × F :=
  ⟨q.c^2*u.a - (q.c*u.c-u.d*q.b)*q.a,
   q.c^2*u.b - u.d*q.c*q.a - (q.c*u.c-u.d*q.b)*q.b⟩

def coeff (A B : Quartic F) : F × F :=
  lin (diff A B) (quad A (diff A B))

def recover (A B : Quartic F) : F :=
  -(coeff A B).1 / (coeff A B).2

/-- The classical level-three modular polynomial in its second variable. -/
def phi (x : F) : Quartic F :=
  ⟨x^4 + 36864000*x^3 + 452984832000000*x^2 + 1855425871872000000000*x,
   -1069956*x^3 + 8900222976000*x^2 - 770845966336000000*x + 1855425871872000000000,
   2232*x^3 + 2587918086*x^2 + 8900222976000*x + 452984832000000,
   -x^3 + 2232*x^2 - 1069956*x + 36864000⟩

def first (x : F) : Quartic F := ⟨387420489, 19131876, 196830, 756-x⟩
def second (x : F) : Quartic F := ⟨729, 756-x, 270, 36⟩
def fourth (h k : F) : Quartic F := ⟨-(h*k), 0, 0, 0⟩
def other (h k : F) : Quartic F := ⟨-(h*k)-k, 27, 9, 1⟩

/-- A rational expression with only two inputs, j(τ) and j(9τ). -/
def answer (x y : F) : F :=
  let m := recover (phi x) (phi y)
  let h := recover (first x) (second m)
  let k := recover (first m) (second y)
  let t := recover (fourth h k) (other h k)
  (t+9)*(h+3)/t

def J (z : F) : F := (z+27)*(z+243)^3/z^3
def K (z : F) : F := (z+27)*(z+3)^3/z
def D (t : F) : F := t^2+9*t+27
def H (t : F) : F := t^3 / D t
def L (t : F) : F := t * D t

def Regular (t : F) : Prop :=
  t ≠ 0 ∧ D t ≠ 0 ∧
  (coeff (phi (J (H t))) (phi (K (L t)))).2 ≠ 0 ∧
  (coeff (first (J (H t))) (second (K (H t)))).2 ≠ 0 ∧
  (coeff (first (K (H t))) (second (K (L t)))).2 ≠ 0 ∧
  (coeff (fourth (H t) (L t)) (other (H t) (L t))).2 ≠ 0

end LevelNine

open LevelNine

noncomputable def gamma9 (t : ℂ) : ℂ := (t+9)*(H t+3)/t

noncomputable def atPair (P : MvPolynomial (Fin 2) ℂ) (z : ℍ) : ℂ :=
  MvPolynomial.eval ![j z, j (mul32 z)] P

def hasExpression (f : ℍ → ℂ) : Prop :=
  ∃ P Q : MvPolynomial (Fin 2) ℂ,
    (∃ z : ℍ, atPair Q z ≠ 0) ∧
    ∀ z : ℍ, atPair Q z ≠ 0 → f z = atPair P z / atPair Q z

open Filter Topology

theorem main :
    (∀ᶠ t : ℂ in cofinite, Regular t) ∧
    (∀ t : ℂ, Regular t →
      answer (J (H t)) (K (L t)) = gamma9 t ∧
      answer (J (H t)) (K (L t)) ^ 3 = K (H t) ∧ K (H t) = J (L t)) ∧
    Tendsto (fun w : ℂ => w * gamma9 (1/w)) (𝓝[≠] 0) (𝓝 1) ∧
    ¬ hasExpression weber ∧
    (∀ k : ℕ, hasExpression (fun z => weber z ^ k) → 6 ∣ k) ∧
    ∀ (z : ℍ) (p : Polynomial ℂ), p ≠ 0 →
      (∀ τ : ℍ, j τ = j z → j (mul32 τ) = j (mul32 z) → p.eval (weber τ) = 0) →
      6 ≤ p.natDegree := by
  sorry

end OMA.S_mo_307791
