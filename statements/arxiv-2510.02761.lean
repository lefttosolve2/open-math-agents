import Mathlib

/-!
# Rotational Burgers local energy identity

Adam Larios, *Burgers equation with a twist: A study on rotational-form
equations*, equation (2.8).
https://arxiv.org/abs/2510.02761

Take the scalar product of equation (2.5a) with the velocity. The curl
cross velocity term cancels, and expanding the Laplacian of the squared
speed yields the pointwise viscous dissipation term. All spatial
derivatives are in local Cartesian coordinates on the periodic domain.
-/

namespace OMA.S_arxiv_2510_02761

abbrev Vec := Fin 3 → ℝ

noncomputable def coordinateDeriv (i : Fin 3) (g : Vec → ℝ) (x : Vec) : ℝ :=
  deriv (fun r => g (Function.update x i r)) (x i)

noncomputable def laplacian (g : Vec → ℝ) (x : Vec) : ℝ :=
  ∑ i, deriv (deriv (fun r => g (Function.update x i r))) (x i)

def cross (a b : Vec) : Vec :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

noncomputable def curl (v : Vec → Vec) (x : Vec) : Vec :=
  ![coordinateDeriv 1 (fun y => v y 2) x - coordinateDeriv 2 (fun y => v y 1) x,
    coordinateDeriv 2 (fun y => v y 0) x - coordinateDeriv 0 (fun y => v y 2) x,
    coordinateDeriv 0 (fun y => v y 1) x - coordinateDeriv 1 (fun y => v y 0) x]

def speedSq (v : Vec) : ℝ := ∑ j, v j ^ 2

theorem main : ∀ (u f : ℝ → Vec → Vec) (ν t : ℝ) (x : Vec),
    (∀ j, DifferentiableAt ℝ (fun s => u s x j) t) →
    (∀ i j r, DifferentiableAt ℝ (fun s => u t (Function.update x i s) j) r) →
    (∀ i j, DifferentiableAt ℝ (deriv (fun r => u t (Function.update x i r) j)) (x i)) →
    (∀ j, deriv (fun s => u s x j) t + cross (curl (u t) x) (u t x) j =
      ν * laplacian (fun y => u t y j) x + f t x j) →
    1 / 2 * deriv (fun s => speedSq (u s x)) t =
      ν / 2 * laplacian (fun y => speedSq (u t y)) x -
        ν * (∑ i, ∑ j, coordinateDeriv i (fun y => u t y j) x ^ 2) +
        ∑ j, f t x j * u t x j := by
  sorry

end OMA.S_arxiv_2510_02761
