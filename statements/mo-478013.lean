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
We also integrate out t, including both exterior rays as an improper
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

theorem main : ∀ A B u v w z : V,
    (wedge A ![u,0,-w,0] B ![0,-v,0,z] =
      -(det A u w * det B v z) / (len A^3 * len B^3)) ∧
    (∀ t : ℝ,
      wedge A ![u,-v,0,0] (B+t • A) ![t • u,(1-t) • v,-w,A] =
        det A u v * det B w A / len A^3 * weight A B t ∧
      wedge A ![0,v,-w,0] (B+t • A) ![u,(t-1) • v,-t • w,A] =
        -(det A v w * det B u A) / len A^3 * weight A B t ∧
      wedge A ![-u,0,w,0] (B+t • A) ![(1-t) • u,-v,t • w,A] =
        -(det A u w * det B v A) / len A^3 * weight A B t) ∧
    (0 < gram A B →
      (∫ t in (0:ℝ)..1, weight A B t) = prim A B 1 - prim A B 0 ∧
      Tendsto (fun R : ℝ => (∫ t in (-R)..0, weight A B t) +
        (∫ t in (1:ℝ)..R, weight A B t)) atTop
          (𝓝 (2*len A/gram A B - (prim A B 1 - prim A B 0)))) := by
  sorry

end
end OMA.S_mo_478013
