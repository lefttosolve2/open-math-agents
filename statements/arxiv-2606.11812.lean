import Mathlib

/-!
# Transport equation for the modified micropolar vorticity

Francesco Fanelli, Pedro Gabriel Fernández-Dalgo, and María Eugenia Martínez Martini,
*Local and global strong solutions to a reduced model for inviscid micropolar
fluids*, Section 3.1.1, equations (13)–(15).
https://arxiv.org/abs/2606.11812

Combining the vorticity and microrotation equations cancels the Laplacian in
the transport equation for the modified vorticity. The material derivative
is the directional derivative in the space-time direction (1, u).
-/

namespace OMA.S_arxiv_2606_11812

abbrev SpaceTime := ℝ × (Fin 2 → ℝ)

noncomputable def material (u : SpaceTime → Fin 2 → ℝ) (f : SpaceTime → ℝ)
    (x : SpaceTime) : ℝ := fderiv ℝ f x (1, u x)

noncomputable def spatialLaplacian (f : SpaceTime → ℝ) (x : SpaceTime) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ f y (0, Pi.single i 1)) x (0, Pi.single i 1)

noncomputable def modified (α κ : ℝ) (ω m : SpaceTime → ℝ) (x : SpaceTime) : ℝ :=
  α⁻¹ * ω x + κ⁻¹ * m x

theorem main : ∀ (α κ : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (u : SpaceTime → Fin 2 → ℝ) (ω m : SpaceTime → ℝ) (x : SpaceTime)
    (hω : DifferentiableAt ℝ ω x) (hm : DifferentiableAt ℝ m x)
    (hVort : material u ω x = -α * spatialLaplacian m x)
    (hMicro : material u m x - κ * spatialLaplacian m x = α * ω x),
    material u (modified α κ ω m) x = α / κ * ω x ∧
      α / κ * ω x = α ^ 2 / κ * modified α κ ω m x - α ^ 2 / κ ^ 2 * m x := by
  sorry

end OMA.S_arxiv_2606_11812
