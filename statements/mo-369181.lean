import Mathlib

/-!
# Geodesics and potential function

Lozio
Source https://mathoverflow.net/questions/369181 by Bruno Peixoto.
The author's comment of 23 August 2020 asks about initial data versus
two prescribed points and the effects of potential and Rayleigh terms.

We give a variational answer for the three displayed equations, followed
by exact endpoint maps showing that even existence and uniqueness can
change. We use the usual Lagrange–d'Alembert principle and the kinetic
energy with factor 1/2, as in the displayed equations of motion.

In a local chart, lower the free index with g. The Christoffel term
of the first kind contracted with v twice is
∑ⱼ Dgᵢⱼ[v] vⱼ − ∂ᵢ (g(v,v)/2), with v held fixed in the latter derivative.
We write the equation with the Christoffel symbols of the first kind.
These are local formulas on any
chart, independent of global topology. Only values along the curve and
nearby derivatives enter. For smooth data the C¹ regularity requirements
are automatic. The calculation uses no global positivity hypothesis and
applies in particular to every smooth Riemannian metric.

Initial position and velocity select a solution of the same differential
equation. With endpoints prescribed, the condition is vanishing of the
fixed-end first variation of kinetic minus potential action, minus the
virtual work of ∂ᵥR. We test one coordinate at a time by linearity.

For the comparison take the Euclidean line, V(x) = k x²/2 and R(v) = r v²/2.
At time π the free and critically damped endpoint maps are affine with
nonzero slope. The undamped oscillator sends every initial speed to −A.
Thus adding the potential can make an endpoint unreachable or allow all
initial speeds, and adding Rayleigh dissipation can restore unique shooting.
-/

namespace OMA.S_mo_369181
open Set Real
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def momentum (g : Fin n → Fin n → Vec n → ℝ) (x v : ℝ → Vec n)
    (i : Fin n) (t : ℝ) : ℝ :=
  ∑ j, g i j (x t) * v t j

def gamma (g : Fin n → Fin n → Vec n → ℝ) (i j k : Fin n) (p : Vec n) : ℝ :=
  (fderiv ℝ (g i k) p (Pi.single j 1) + fderiv ℝ (g i j) p (Pi.single k 1) -
   fderiv ℝ (g j k) p (Pi.single i 1)) / 2

def equation (g : Fin n → Fin n → Vec n → ℝ) (V : Vec n → ℝ) (R : Vec n → Vec n → ℝ)
    (x v a : ℝ → Vec n) (i : Fin n) (t : ℝ) : Prop :=
  (∑ j, g i j (x t) * a t j) +
    (∑ j, ∑ k, gamma g i j k (x t) * v t j * v t k) +
    fderiv ℝ V (x t) (Pi.single i 1) + fderiv ℝ (R (x t)) (v t) (Pi.single i 1) = 0

def rate (g : Fin n → Fin n → Vec n → ℝ) (x v a : ℝ → Vec n)
    (i : Fin n) (t : ℝ) : ℝ :=
  ∑ j, (fderiv ℝ (g i j) (x t) (v t) * v t j + g i j (x t) * a t j)

def load (g : Fin n → Fin n → Vec n → ℝ) (V : Vec n → ℝ) (R : Vec n → Vec n → ℝ)
    (x v : ℝ → Vec n) (i : Fin n) (t : ℝ) : ℝ :=
  let e : Vec n := Pi.single i 1
  (∑ j, ∑ k, fderiv ℝ (g j k) (x t) e * v t j * v t k) / 2 -
    fderiv ℝ V (x t) e - fderiv ℝ (R (x t)) (v t) e

def fixedEnds (p q : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ h : ℝ → ℝ, (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 h t) → h 0 = 0 → h T = 0 →
    (∫ t in (0:ℝ)..T, q t * h t + p t * deriv h t) = 0

def reaches (T k r A u B : ℝ) : Prop :=
  ∃ x v : ℝ → ℝ, x 0 = A ∧ v 0 = u ∧ x T = B ∧
    ∀ t ∈ Icc 0 T, HasDerivAt x (v t) t ∧ HasDerivAt v (-k * x t - r * v t) t

theorem main :
    (∀ (m : ℕ) (g : Fin m → Fin m → Vec m → ℝ) (V : Vec m → ℝ)
        (R : Vec m → Vec m → ℝ) (x v a : ℝ → Vec m) (T : ℝ), 0 < T →
      (∀ t ∈ Icc 0 T, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧
        DifferentiableAt ℝ V (x t) ∧ DifferentiableAt ℝ (R (x t)) (v t) ∧
        ∀ i j, DifferentiableAt ℝ (g i j) (x t)) →
      (∀ i, ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (rate g x v a i) t ∧
          ContDiffAt ℝ 1 (load g V R x v i) t) →
      ((∀ i, ∀ t ∈ Icc 0 T, equation g V R x v a i t) ↔
        ∀ i, fixedEnds (momentum g x v i) (load g V R x v i) T)) ∧
    (∀ T A u B : ℝ, 0 < T →
      (reaches T 0 0 A u B ↔ B = A + T * u) ∧
      (reaches T 1 0 A u B ↔ B = A * cos T + u * sin T) ∧
      (reaches T 1 2 A u B ↔ B = (A + T * (A + u)) * exp (-T))) := by
  sorry

end
end OMA.S_mo_369181

