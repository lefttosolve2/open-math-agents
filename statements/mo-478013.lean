import Mathlib

/-!
# Coordinates for the four configuration integrands in Polyak–Viro 5.D

Source: https://mathoverflow.net/questions/478013 (guest)
Reference: https://arxiv.org/abs/math/9903158, Corollary 5.D
Credit: @asternberg

The question asks for the coordinate version of the displayed integral.
Use the volume form as printed (sphere area 4π) and product coordinates
(t₁,t₂,t₃,t₄) or (t₁,t₂,t₃,t). On any oriented component an orientation
change acts on the resulting density with the same sign as on the form.
A and B stand for the two differences before adding tA. The vectors
u,v,w,z are the four knot velocities. No unit speed convention is needed.
The normalized sphere maps are differentiated inside the theorem.
The pointwise identity includes the totalized convention on singular
inputs. It therefore applies to the integrals wherever they are defined,
without an assertion of absolute convergence. We also integrate out t, including both exterior rays as an improper
integral. These identities concern the displayed forms, independently
of the normalization of a knot invariant.
-/

namespace OMA.S_mo_478013

noncomputable section
open Real Filter
open scoped Topology
abbrev V := Fin 3 → ℝ
abbrev D := Fin 4 → V

def det (a b c : V) :=
  a 0*(b 1*c 2-b 2*c 1) - a 1*(b 0*c 2-b 2*c 0) + a 2*(b 0*c 1-b 1*c 0)
def dot (a b : V) := a 0*b 0 + a 1*b 1 + a 2*b 2
def len (a : V) := √(dot a a)
def area (x : V) (d : D) (i j : Fin 4) := det x (d i) (d j) / len x ^ 3

/-- Coefficient of the pulled-back exterior product in the indicated coordinates. -/
def wedge (x : V) (d : D) (y : V) (e : D) :=
  area x d 0 1 * area y e 2 3 - area x d 0 2 * area y e 1 3 +
  area x d 0 3 * area y e 1 2 + area x d 1 2 * area y e 0 3 -
  area x d 1 3 * area y e 0 2 + area x d 2 3 * area y e 0 1

def weight (A B : V) (t : ℝ) := 1 / len (B + t • A)^3
def gram (A B : V) := dot A A * dot B B - dot A B ^ 2
def prim (A B : V) (t : ℝ) :=
  (t*dot A A + dot A B)/(gram A B * len (B+t • A))

abbrev Params := Fin 4 → ℝ
abbrev PathMap := Params → V

/-- Normalization to the sphere on the nonsingular locus. -/
def unitDir (x : V) : V := (len x)⁻¹ • x
def change (s : Params) (i : Fin 4) (t : ℝ) : Params :=
  fun j => if j=i then s j + t else s j

/-- The sphere area form at a unit vector N is (v,w) ↦ det(N,v,w).
Pull it back along the actual normalized map, differentiating in two
coordinate directions. -/
def sphere (F : PathMap) (s : Params) (i j : Fin 4) : ℝ :=
  det (unitDir (F s)) (deriv (fun r => unitDir (F (change s i r))) 0)
    (deriv (fun r => unitDir (F (change s j r))) 0)

def pull (F G : PathMap) (s : Params) :=
  sphere F s 0 1 * sphere G s 2 3 - sphere F s 0 2 * sphere G s 1 3 +
  sphere F s 0 3 * sphere G s 1 2 + sphere F s 1 2 * sphere G s 0 3 -
  sphere F s 1 3 * sphere G s 0 2 + sphere F s 2 3 * sphere G s 0 1

def seg (γ : ℝ → V) (i j : Fin 4) (s : Params) := γ (s i) - γ (s j)
def line (A B : PathMap) (s : Params) := B s + s 3 • A s

def forms (γ : ℝ → V) : Fin 4 → PathMap × PathMap :=
  ![(seg γ 0 2,seg γ 3 1),
    (seg γ 0 1,line (seg γ 0 1) (seg γ 1 2)),
    (seg γ 1 2,line (seg γ 1 2) (seg γ 0 1)),
    (seg γ 2 0,line (seg γ 2 0) (seg γ 0 1))]

def printed (γ : ℝ → V) (i : Fin 4) (s : Params) :=
  pull (forms γ i).1 (forms γ i).2 s

/-- Literal coefficients in the order ds₁ ds₂ ds₃ ds₄ (or ds₁ ds₂ ds₃ dt).
The order of the factors and signs is as in the displayed wedge products. -/
def scalar (γ : ℝ → V) (i : Fin 4) (s : Params) :=
  let u := deriv γ (s 0)
  let v := deriv γ (s 1)
  let w := deriv γ (s 2)
  let z := deriv γ (s 3)
  let A := seg γ 0 2 s
  let B := seg γ 3 1 s
  let C := seg γ 0 1 s
  let D₁ := seg γ 1 2 s
  let E := seg γ 2 0 s
  ![-(det A u w * det B v z)/(len A^3 * len B^3),
    det C u v * det D₁ w C / len C^3 * weight C D₁ (s 3),
    -(det D₁ v w * det C u D₁) / len D₁^3 * weight D₁ C (s 3),
    -(det E u w * det C v E) / len E^3 * weight E C (s 3)] i

def domain (i : Fin 4) : Set Params :=
  {s | 0 < s 0 ∧ s 0 < s 1 ∧ s 1 < s 2 ∧ s 2 < 1 ∧
    (if i = 0 then s 2 < s 3 ∧ s 3 < 1
     else if i = 3 then s 3 < 0 ∨ 1 < s 3
     else 0 < s 3 ∧ s 3 < 1)}

def displayed (F : Fin 4 → Params → ℝ) :=
  ∑ i : Fin 4, (if i=0 then 1 else (1:ℝ)/2) * ∫ s in domain i, F i s

theorem main :
    (∀ γ : ℝ → V, Differentiable ℝ γ →
      (∀ i s, printed γ i s = scalar γ i s) ∧ displayed (printed γ) = displayed (scalar γ)) ∧
    ∀ A B : V, 0 < gram A B →
      (∫ t in (0:ℝ)..1, weight A B t) = prim A B 1 - prim A B 0 ∧
      Tendsto (fun R : ℝ => (∫ t in (-R)..0, weight A B t) +
        (∫ t in (1:ℝ)..R, weight A B t)) atTop
          (𝓝 (2*len A/gram A B - (prim A B 1 - prim A B 0))) := by
  sorry
end
end OMA.S_mo_478013
