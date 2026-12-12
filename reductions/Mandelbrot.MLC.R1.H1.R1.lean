import OMAReductions.R_Mandelbrot_MLC_R1

-- Reduction Mandelbrot.MLC.R1.H1.R1 of step Mandelbrot.MLC.R1.H1

/-!
# Boundary-landing reduction for the Douady–Hubbard exterior conformal map

Reduces `Mandelbrot.MLC.R1.H1` (existence of the normalized Douady–Hubbard exterior conformal map
`F` with continuous rational-angle landing map `p` satisfying `closure (range p) = frontier mandelbrotSet`)
to only the density inclusion `frontier mandelbrotSet ⊆ closure (range p)`:

* `H1` (**Boundary-Landing Theorem via Holomorphic Open Mapping**): for any set `M : Set ℂ` and
  holomorphic bijection `F` from `{z : ℂ | 1 < ‖z‖}` onto `Mᶜ`, any limit `y` of `F (w k)` along a
  sequence `w k` approaching the unit circle from outside (`1 < ‖w k‖`, `‖w k‖ → 1`) necessarily
  lies in `frontier M`.
* `H2`: Existence of `(F, p)` with `frontier mandelbrotSet ⊆ closure (range p)`.
-/

namespace OMA.R_Mandelbrot_MLC_R1_H1_R1

open Mandelbrot Set Metric Topology Filter

/-- Boundary-landing theorem for exterior conformal maps: if `F : ℂ → ℂ` is holomorphic and
bijective from `{z : ℂ | 1 < ‖z‖}` onto `Mᶜ`, then every limit `y` of `F (w k)` along a sequence
`w : ℕ → ℂ` approaching the unit circle from outside (`1 < ‖w k‖`, `‖w k‖ → 1`) lies in
`frontier M`. -/
def H1 : Prop :=
  ∀ (M : Set ℂ) (F : ℂ → ℂ) (w : ℕ → ℂ) (y : ℂ),
    DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} →
    BijOn F {z : ℂ | 1 < ‖z‖} Mᶜ →
    (∀ k : ℕ, 1 < ‖w k‖) →
    Tendsto (fun k : ℕ => ‖w k‖) atTop (𝓝 1) →
    Tendsto (fun k : ℕ => F (w k)) atTop (𝓝 y) →
    y ∈ frontier M

/-- Douady–Hubbard exterior conformal map `F` and continuous rational-angle landing map `p` whose
landing points are dense in `frontier mandelbrotSet`. -/
def H2 : Prop :=
  ∃ (F : ℂ → ℂ) (p : Icc (0 : ℚ) 1 → ℂ),
    DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
    BijOn F {z : ℂ | 1 < ‖z‖} mandelbrotSetᶜ ∧
    Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (𝓝 1) ∧
    (∀ q : Icc (0 : ℚ) 1,
      Tendsto (fun k : ℕ => F ((1 + 1 / ((k : ℂ) + 1)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q : ℚ) : ℂ))))
        atTop (𝓝 (p q))) ∧
    Continuous p ∧ frontier mandelbrotSet ⊆ closure (range p)

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_R1.H1 := by
  intro hland ⟨F, p, hdiff, hbij, hnorm, hray, hcont, hdense⟩
  refine ⟨F, p, hdiff, hbij, hnorm, hray, hcont, Set.Subset.antisymm ?_ hdense⟩
  refine closure_minimal ?_ isClosed_frontier
  rintro _ ⟨q, rfl⟩
  let w : ℕ → ℂ := fun k =>
    (1 + 1 / ((k : ℂ) + 1)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q : ℚ) : ℂ))
  have hwnorm : ∀ k : ℕ, ‖w k‖ = 1 + 1 / ((k : ℝ) + 1) := by
    intro k
    dsimp [w]
    rw [norm_mul]
    have hexp : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q : ℚ) : ℂ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((q : ℚ) : ℂ) =
          ((2 * Real.pi * ((q : ℚ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hrad : ‖(1 : ℂ) + 1 / ((k : ℂ) + 1)‖ = 1 + 1 / ((k : ℝ) + 1) := by
      have hcast : (1 : ℂ) + 1 / ((k : ℂ) + 1) = ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hexp, hrad, mul_one]
  have hwgt : ∀ k : ℕ, 1 < ‖w k‖ := fun k => by
    rw [hwnorm k]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hwtend : Tendsto (fun k : ℕ => ‖w k‖) atTop (𝓝 1) := by
    simp_rw [hwnorm]
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  exact hland mandelbrotSet F w (p q) hdiff hbij hwgt hwtend (hray q)

end OMA.R_Mandelbrot_MLC_R1_H1_R1
