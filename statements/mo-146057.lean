import Mathlib

open Filter MeasureTheory Set Topology

namespace OMA.S_mo_146057

noncomputable section

/-- The negative Laplacian `(-Δ) u` on `ℝ^N`, defined as minus the sum of unmixed
second directional derivatives along the standard orthonormal basis vectors. -/
def negLaplacian {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  - ∑ i : Fin N,
    deriv (fun t : ℝ => deriv (fun τ : ℝ => u (x + τ • EuclideanSpace.single i 1)) t) 0

/-- The canonical normalization constant `C_{N,α}` for the fractional Laplacian `(-Δ)^α`
on `ℝ^N` (`0 < α < 1`), equal to `4^α * α * Γ(N/2 + α) / (π^(N/2) * Γ(1 - α))`. -/
def fracConst (N : ℕ) (α : ℝ) : ℝ :=
  (4 : ℝ) ^ α * α * Real.Gamma ((N : ℝ) / 2 + α) /
    (Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (1 - α))

/-- The singular-integral fractional operator `(-Δ)^{r/2}` for `r ∈ [0, 2)`, expressed in
symmetrized second-difference form so the integral is absolutely convergent on `C^2_b(ℝ^N)`. -/
def fracLapHalfStep {N : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if r = 0 then u x
  else -(fracConst N (r / 2) / 2) *
    ∫ z : EuclideanSpace ℝ (Fin N),
      (u (x + z) + u (x - z) - 2 * u x) / ‖z‖ ^ ((N : ℝ) + r)

/-- The half-order fractional Laplacian `(-Δ)^{s/2}` on `ℝ^N` for any `s > 0`, writing
`s = 2 * ⌊s / 2⌋₊ + r` with `r ∈ [0, 2)` and setting `(-Δ)^{s/2} = (-Δ)^{r/2} ∘ (-Δ)^{⌊s/2⌋₊}`. -/
def fracLapHalf {N : ℕ} (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fracLapHalfStep (s - 2 * (⌊s / 2⌋₊ : ℝ)) (negLaplacian^[⌊s / 2⌋₊] u) x

/-- The critical fractional Sobolev exponent `2*_s = 2N / (N - 2s)`. -/
def critExp (N : ℕ) (s : ℝ) : ℝ :=
  2 * (N : ℝ) / ((N : ℝ) - 2 * s)

/-- The `L^{2*_s}(ℝ^N)` norm `‖f‖_{L^{2N/(N-2s)}}`. -/
def critNorm {N : ℕ} (s : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin N), |f x| ^ critExp N s) ^ (1 / critExp N s)

/-- The standard fractional Talenti / Aubin bubble `U(y) = (1 + ‖y‖^2)^{-(N - 2s)/2}`. -/
def bubbleU {N : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(((N : ℝ) - 2 * s) / 2))

/-- The concentrating family `u_t^σ(x) = ((1 - t) / ((1 - t)^2 + ‖x - tσ‖^2))^{(N - 2s)/2}`
from Struwe's *Variational Methods* (Theorem 3.4) and MathOverflow 146057. -/
def struweU {N : ℕ} (s : ℝ) (σ : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((1 - t) / ((1 - t) ^ 2 + ‖x - t • σ‖ ^ 2)) ^ (((N : ℝ) - 2 * s) / 2)

/-- The `L^{2*_s}`-normalized cutoff family `v_t^σ = (φ u_t^σ) / ‖φ u_t^σ‖_{L^{2*_s}}`. -/
def struweV {N : ℕ} (s : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (σ : EuclideanSpace ℝ (Fin N)) (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (φ x * struweU s σ t x) / critNorm s (fun y => φ y * struweU s σ t y)

/-- The fractional Dirichlet energy `∫_Ω |(-Δ)^{s/2} u(x)|^2 dx`. -/
def fracEnergy {N : ℕ} (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ x in Ω, (fracLapHalf s u x) ^ 2

/-- The fractional barycenter functional `F(u) = ∫_Ω x |(-Δ)^{s/2} u(x)|^2 dx`
from MathOverflow 146057. -/
def fracBarycenter {N : ℕ} (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : EuclideanSpace ℝ (Fin N) :=
  ∫ x in Ω, (fracLapHalf s u x) ^ 2 • x

/-- The fractional Sobolev ratio `S_{N,s} = ∫_{ℝ^N} |(-Δ)^{s/2} U|^2 / ‖U‖_{L^{2*_s}}^2`
of the standard bubble `U`. -/
def fracSobolevConst (N : ℕ) (s : ℝ) : ℝ :=
  (∫ y : EuclideanSpace ℝ (Fin N), (fracLapHalf s (bubbleU (N := N) s) y) ^ 2) /
    (critNorm s (bubbleU (N := N) s)) ^ 2

/-- Resolution of MathOverflow 146057 ("A question about fractional integrals"):

1. For every dimension `N ≥ 1`, every fractional order `0 < s < N / 2`, every bounded open
   domain `Ω ⊂ ℝ^N`, every unit vector `σ ∈ S^{N-1} ∩ Ω`, and every smooth compactly supported
   cutoff `φ ∈ C_c^∞(Ω)` with `0 ≤ φ ≤ 1` and `φ ≡ 1` on a ball around `σ`, the fractional
   Dirichlet energy of `v_t^σ` converges to `S_{N,s} > 0`, the unnormalized barycenter
   `F(v_t^σ) = ∫_Ω x |(-Δ)^{s/2} v_t^σ(x)|^2 dx` converges to `S_{N,s} • σ`, and the
   energy-normalized barycenter `F(v_t^σ) / ∫_Ω |(-Δ)^{s/2} v_t^σ|^2` converges to `σ` as
   `t → 1⁻`.
2. Consequently, the literal unnormalized equality `lim_{t → 1⁻} F(v_t^σ) = σ` asked in
   MathOverflow 146057 is false in general because the missing Sobolev constant `S_{N,s}`
   need not equal `1` (explicitly, `S_{6,2} > 1`). -/
theorem main :
    (∀ (N : ℕ) (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
      (σ : EuclideanSpace ℝ (Fin N)) (φ : EuclideanSpace ℝ (Fin N) → ℝ) (δ : ℝ),
      1 ≤ N → 0 < s → s < (N : ℝ) / 2 →
      IsOpen Ω → Bornology.IsBounded Ω → ‖σ‖ = 1 →
      0 < δ → Metric.ball σ δ ⊆ Ω →
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → Function.support φ ⊆ Ω →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → (∀ x ∈ Metric.ball σ δ, φ x = 1) →
      0 < fracSobolevConst N s ∧
      Tendsto (fun t => fracEnergy s Ω (struweV s φ σ t))
        (nhdsWithin 1 (Iio 1)) (nhds (fracSobolevConst N s)) ∧
      Tendsto (fun t => fracBarycenter s Ω (struweV s φ σ t))
        (nhdsWithin 1 (Iio 1)) (nhds (fracSobolevConst N s • σ)) ∧
      Tendsto (fun t => (fracEnergy s Ω (struweV s φ σ t))⁻¹ •
          fracBarycenter s Ω (struweV s φ σ t))
        (nhdsWithin 1 (Iio 1)) (nhds σ)) ∧
    (∃ (N : ℕ) (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
      (σ : EuclideanSpace ℝ (Fin N)) (φ : EuclideanSpace ℝ (Fin N) → ℝ) (δ : ℝ),
      1 ≤ N ∧ 0 < s ∧ s < (N : ℝ) / 2 ∧
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ‖σ‖ = 1 ∧
      0 < δ ∧ Metric.ball σ δ ⊆ Ω ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Ω ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x ∈ Metric.ball σ δ, φ x = 1) ∧
      ¬ Tendsto (fun t => fracBarycenter s Ω (struweV s φ σ t))
        (nhdsWithin 1 (Iio 1)) (nhds σ)) := by
  sorry

end

end OMA.S_mo_146057
