import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Approximating L^p functions by eigenfunctions of Laplacian

Source: https://mathoverflow.net/questions/455034

Let `O` be a bounded domain in `ℝ^N` with `C^m` boundary and let `p ≥ 2`. Consider an
eigensystem of the Dirichlet Laplacian `Δ` on `O`, consisting of eigenvalues
`0 > λ_1 > λ_2 ≥ λ_3 ≥ ⋯` and eigenfunctions `{ω_k}_{k ≥ 1}` forming an orthogonal basis of
`H_0^1(O)` and an orthonormal basis of `L^2(O)`, where each `ω_k` is an eigenfunction of `Δ`
with eigenvalue `λ_k`. Define the finite-dimensional orthogonal projection `P_n` on `L^2(O)` by
`P_n v = ∑_{k=1}^n (v, ω_k)_{L^2} ω_k`.

Assuming `m ≥ 2` is an integer with `m ≥ N (p - 2) / (2 p)`, does every
`v ∈ L^p(O) ∩ H_0^1(O)` satisfy `P_n v → v` in `L^p(O)` as `n → ∞`?
-/

namespace OMA.S_mo_455034

/-- Euclidean `N`-space `ℝ^N`. -/
abbrev Eucl (N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N)

/-- The `i`-th partial derivative of a function `u : ℝ^N → ℝ` at `x`. -/
noncomputable def partialDeriv {N : ℕ} (i : Fin N) (u : Eucl N → ℝ) (x : Eucl N) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- A bounded domain `O ⊆ ℝ^N` (`N ≥ 1`, open, nonempty, connected, and bounded) with `C^m`
boundary, given locally around each boundary point as the sublevel set `{φ < 0}` of a `C^m`
defining function with nonvanishing derivative and boundary `{φ = 0}`. -/
def IsBoundedCmDomain (N m : ℕ) (O : Set (Eucl N)) : Prop :=
  1 ≤ N ∧
  IsOpen O ∧
  O.Nonempty ∧
  IsConnected O ∧
  Bornology.IsBounded O ∧
  ∀ x ∈ frontier O,
    ∃ (U : Set (Eucl N)) (φ : Eucl N → ℝ),
      IsOpen U ∧
      x ∈ U ∧
      ContDiffOn ℝ m φ U ∧
      fderiv ℝ φ x ≠ 0 ∧
      O ∩ U = {y ∈ U | φ y < 0} ∧
      frontier O ∩ U = {y ∈ U | φ y = 0}

/-- A smooth (`C^∞`) test function on `ℝ^N` with compact support contained in `O`. -/
def IsTestFunction {N : ℕ} (O : Set (Eucl N)) (φ : Eucl N → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O

/-- Membership `v ∈ H_0^1(O)` with weak gradient `g`, defined as the `H^1(O)`-closure of
`C_c^∞(O)` with square-integrable weak partial derivatives `g i`. -/
def IsH01WithGrad {N : ℕ} (O : Set (Eucl N)) (v : Eucl N → ℝ)
    (g : Fin N → Eucl N → ℝ) : Prop :=
  MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict O) ∧
  (∀ i : Fin N, MeasureTheory.MemLp (g i) 2 (MeasureTheory.volume.restrict O)) ∧
  (∀ (i : Fin N) (φ : Eucl N → ℝ), IsTestFunction O φ →
    ∫ x in O, v x * partialDeriv i φ x = - ∫ x in O, g i x * φ x) ∧
  ∃ u : ℕ → Eucl N → ℝ,
    (∀ j : ℕ, IsTestFunction O (u j)) ∧
    Filter.Tendsto
      (fun j : ℕ =>
        MeasureTheory.eLpNorm (fun x => u j x - v x) 2 (MeasureTheory.volume.restrict O))
      Filter.atTop (nhds 0) ∧
    ∀ i : Fin N,
      Filter.Tendsto
        (fun j : ℕ =>
          MeasureTheory.eLpNorm (fun x => partialDeriv i (u j) x - g i x) 2
            (MeasureTheory.volume.restrict O))
        Filter.atTop (nhds 0)

/-- The Sobolev space `H_0^1(O)`. -/
def MemH01 {N : ℕ} (O : Set (Eucl N)) (v : Eucl N → ℝ) : Prop :=
  ∃ g : Fin N → Eucl N → ℝ, IsH01WithGrad O v g

/-- The finite-dimensional `L^2(O)` spectral projection `P_n v = ∑_{k < n} (v, ω_k)_{L^2(O)} ω_k`
onto the span of the first `n` Dirichlet eigenfunctions. -/
noncomputable def spectralProj {N : ℕ} (O : Set (Eucl N)) (w : ℕ → Eucl N → ℝ)
    (n : ℕ) (v : Eucl N → ℝ) (x : Eucl N) : ℝ :=
  ∑ k ∈ Finset.range n, (∫ y in O, v y * w k y) * w k x

/-- An eigensystem `(λ, ω)` (0-indexed) of the Dirichlet Laplacian `Δ` on `O`: eigenvalues
`0 > λ_0 > λ_1 ≥ λ_2 ≥ ⋯` and weak Dirichlet eigenfunctions `ω_k ∈ H_0^1(O)` of `Δ` with
eigenvalue `λ_k`, forming an orthonormal basis of `L^2(O)` and an orthogonal basis of
`H_0^1(O)`. -/
def IsDirichletLaplacianEigensystem {N : ℕ} (O : Set (Eucl N))
    (lam : ℕ → ℝ) (w : ℕ → Eucl N → ℝ) : Prop :=
  lam 0 < 0 ∧
  lam 1 < lam 0 ∧
  Antitone lam ∧
  ∃ dw : ℕ → Fin N → Eucl N → ℝ,
    (∀ k : ℕ, IsH01WithGrad O (w k) (dw k)) ∧
    (∀ (k : ℕ) (φ : Eucl N → ℝ) (g : Fin N → Eucl N → ℝ), IsH01WithGrad O φ g →
      (∑ i : Fin N, ∫ x in O, dw k i x * g i x) = (-lam k) * ∫ x in O, w k x * φ x) ∧
    (∀ j k : ℕ, ∫ x in O, w j x * w k x = if j = k then 1 else 0) ∧
    (∀ u : Eucl N → ℝ, MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict O) →
      Filter.Tendsto
        (fun n : ℕ =>
          MeasureTheory.eLpNorm (fun x => spectralProj O w n u x - u x) 2
            (MeasureTheory.volume.restrict O))
        Filter.atTop (nhds 0)) ∧
    (∀ j k : ℕ, j ≠ k → (∑ i : Fin N, ∫ x in O, dw j i x * dw k i x) = 0) ∧
    (∀ (u : Eucl N → ℝ) (g : Fin N → Eucl N → ℝ), IsH01WithGrad O u g →
      ∀ i : Fin N,
        Filter.Tendsto
          (fun n : ℕ =>
            MeasureTheory.eLpNorm
              (fun x => (∑ k ∈ Finset.range n, (∫ y in O, u y * w k y) * dw k i x) - g i x)
              2 (MeasureTheory.volume.restrict O))
          Filter.atTop (nhds 0))

theorem main :
    ∀ (N m : ℕ) (O : Set (Eucl N)) (p : ℝ)
      (lam : ℕ → ℝ) (w : ℕ → Eucl N → ℝ),
      IsBoundedCmDomain N m O →
      2 ≤ m →
      2 ≤ p →
      (N : ℝ) * (p - 2) / (2 * p) ≤ (m : ℝ) →
      IsDirichletLaplacianEigensystem O lam w →
      ∀ v : Eucl N → ℝ,
        MeasureTheory.MemLp v (ENNReal.ofReal p) (MeasureTheory.volume.restrict O) →
        MemH01 O v →
        Filter.Tendsto
          (fun n : ℕ =>
            MeasureTheory.eLpNorm (fun x => spectralProj O w n v x - v x)
              (ENNReal.ofReal p) (MeasureTheory.volume.restrict O))
          Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_455034
