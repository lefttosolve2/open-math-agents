import Mathlib

/-!
# Mean curvature of a normal graph in anti-de Sitter three-space

Lozio
Source https://mathoverflow.net/questions/103898 by Selim G.
The geometric computation is due to @alecdibble, Left to Solve note
1635560. Here it is expressed using coordinate derivatives of the metric
density, the weighted gradient, and the squared gradient length.

This is local at an arbitrary point. We use Gaussian normal coordinates
(t,x,y) with future normal ∂t and shape operator B = ∇ν. In curvature −1
the metric is −dt² + h, where h = Pᵀ g P and P = cos(t) Id + sin(t) B.
This is the standard normal flow formula (7.1) of Bonsante and Seppi,
https://pagine.dm.unipi.it/~a019210/Suvery_AdS.pdf#page=62.
The base metric g is symmetric and B is written with trace zero because
the initial surface is maximal. The chart formula takes the normal flow
metric as input. Integrability conditions on its initial data are not
needed for the calculation.

The time coordinate on the new surface is f(x,y). The formula applies
where h is positive definite and |grad_h f|² < 1, the usual meaning of
a sufficiently small spacelike graph. The derivative hypotheses spell
out only those derivatives used, automatic in a smooth chart. All spatial
derivatives are taken at fixed t before restricting to the graph.

Mean curvature is the trace of ∇N (divide by two for the average).
For a unit timelike extension of a normal N this equals its ambient
divergence, since the normal contribution vanishes. We use the coordinate
definition div N = ∂ᵢ(J Nⁱ) / J, J = √det h, and verify both normality
and the expanded formula, with no derivatives of N on the right.
-/

namespace OMA.S_mo_103898

noncomputable section
open Real

abbrev Point := ℝ × ℝ × ℝ
abbrev FieldFn := Point → ℝ
abbrev BaseFn := ℝ × ℝ → ℝ

structure Chart where
  g11 : BaseFn
  g12 : BaseFn
  g22 : BaseFn
  b11 : BaseFn
  b12 : BaseFn
  b21 : BaseFn
  f : BaseFn

namespace Chart
variable (c : Chart)

def metric (z : Point) (a b p q : ℝ) : ℝ :=
  let X := fun u v => cos z.1 * u + sin z.1 * (c.b11 z.2 * u + c.b12 z.2 * v)
  let Y := fun u v => cos z.1 * v + sin z.1 * (c.b21 z.2 * u - c.b11 z.2 * v)
  c.g11 z.2 * X a b * X p q + c.g12 z.2 * (X a b * Y p q + Y a b * X p q)
    + c.g22 z.2 * Y a b * Y p q

def A (z : Point) := c.metric z 1 0 1 0
def B (z : Point) := c.metric z 1 0 0 1
def C (z : Point) := c.metric z 0 1 0 1
def det (z : Point) := c.A z * c.C z - c.B z ^ 2
def J (z : Point) := √(c.det z)

def fx (z : Point) := deriv (fun u => c.f (u, z.2.2)) z.2.1
def fy (z : Point) := deriv (fun v => c.f (z.2.1, v)) z.2.2
def X (z : Point) := (c.C z * c.fx z - c.B z * c.fy z) / c.det z
def Y (z : Point) := (c.A z * c.fy z - c.B z * c.fx z) / c.det z
def Q (z : Point) := c.fx z * c.X z + c.fy z * c.Y z
def W (z : Point) := √(1 - c.Q z)
def N (z : Point) : Point := (1 / c.W z, c.X z / c.W z, c.Y z / c.W z)

def inner (z u v : Point) : ℝ :=
  -u.1 * v.1 + (c.A z * u.2.1 + c.B z * u.2.2) * v.2.1 +
    (c.B z * u.2.1 + c.C z * u.2.2) * v.2.2

def axis (i : Fin 3) (z : Point) (r : ℝ) : Point :=
  if i = 0 then (z.1+r,z.2) else if i = 1 then (z.1,z.2.1+r,z.2.2)
  else (z.1,z.2.1,z.2.2+r)

def partialD (i : Fin 3) (z : Point) (g : FieldFn) := deriv (g ∘ axis i z) 0
def regular (z : Point) (g : FieldFn) : Prop :=
  ∀ i, DifferentiableAt ℝ (g ∘ axis i z) 0

def divergence (z : Point) (v : Point → Point) : ℝ :=
  (partialD 0 z (fun p => c.J p * (v p).1) +
   partialD 1 z (fun p => c.J p * (v p).2.1) +
   partialD 2 z (fun p => c.J p * (v p).2.2)) / c.J z

end Chart

open Chart

theorem main : ∀ (c : Chart) (x y : ℝ),
    let z : Point := (c.f (x,y),x,y)
    DifferentiableAt ℝ c.f (x,y) →
    0 < c.A z → 0 < c.det z → c.Q z < 1 →
    regular z c.J → regular z (c.J * c.X) → regular z (c.J * c.Y) → regular z c.Q →
    0 < (c.N z).1 ∧ c.inner z (c.N z) (c.N z) = -1 ∧
    c.inner z (c.N z) (c.fx z,1,0) = 0 ∧ c.inner z (c.N z) (c.fy z,0,1) = 0 ∧
    c.divergence z c.N =
      (partialD 0 z c.J + partialD 1 z (c.J * c.X) + partialD 2 z (c.J * c.Y)) /
          (c.J z * c.W z) +
      (partialD 0 z c.Q + c.X z * partialD 1 z c.Q + c.Y z * partialD 2 z c.Q) /
          (2 * c.W z ^ 3) := by
  sorry

end
end OMA.S_mo_103898

