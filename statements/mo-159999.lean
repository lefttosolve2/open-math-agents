import Mathlib

/-!
Must the coordinates of a polynomial iteration have about the same size?
Source: https://mathoverflow.net/questions/159999

A polynomial map `F : ℂ² → ℂ²` is reducible if it has either form
`(x,y) ↦ (f x, B x y)` or `(x,y) ↦ (A x y, g y)`, for univariate polynomials `f` and `g`.
Claim: (a) for every non-reducible polynomial map `F` over `ℂ`, writing
`F^[N] = (A_N, B_N)` coordinate-wise, `log (deg A_N) / log (deg B_N) → 1`;
(b) for every non-reducible `F` over `AlgebraicClosure ℚ` and every point `P` with
Zariski-dense orbit under `F`, `log (h (A_N P)) / log (h (B_N P)) → 1`, where `h` is the
absolute logarithmic Weil height.
-/
-- Credit: @max-otc
namespace OMA.S_mo_159999

open MvPolynomial

/-- A polynomial self-map of the affine plane over `K`, given by its two coordinates. -/
abbrev PolyMap (K : Type) [Field K] := MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K

/-- Reducible: `(f x, B x y)` or `(A x y, g y)` with `f`, `g` univariate polynomials. -/
def Reducible {K : Type} [Field K] (F : PolyMap K) : Prop :=
  (∃ (f : Polynomial K) (B : MvPolynomial (Fin 2) K),
      F = (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) f, B)) ∨
  (∃ (g : Polynomial K) (A : MvPolynomial (Fin 2) K),
      F = (A, Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) g))

/-- The `N`-th iterate `F^{∘N} = (A_N, B_N)` as a pair of polynomials. -/
noncomputable def iter {K : Type} [Field K] (F : PolyMap K) : ℕ → PolyMap K
  | 0 => (X 0, X 1)
  | n + 1 =>
    (bind₁ ![(iter F n).1, (iter F n).2] F.1, bind₁ ![(iter F n).1, (iter F n).2] F.2)

/-- Absolute logarithmic Weil height on `Q̄`, via the Mahler measure of the minimal polynomial:
`h α = (1/d) log (a₀ ∏ max 1 |αᵢ|)`, with `a₀` the lcm of the denominators of the monic
minimal polynomial over `ℚ`. -/
noncomputable def height (α : AlgebraicClosure ℚ) : ℝ :=
  let p := minpoly ℚ α
  let a0 : ℕ := p.support.lcm (fun i => (p.coeff i).den)
  Real.log ((a0 : ℝ) *
    (((p.map (algebraMap ℚ ℂ)).roots.map (fun z : ℂ => max 1 ‖z‖)).prod)) / (p.natDegree : ℝ)

/-- The orbit of `P` under `F` is Zariski dense in `𝔸²`. -/
def ZariskiDenseOrbit {K : Type} [Field K] (F : PolyMap K) (P : Fin 2 → K) : Prop :=
  ∀ G : MvPolynomial (Fin 2) K,
    (∀ n : ℕ, eval ![eval P (iter F n).1, eval P (iter F n).2] G = 0) → G = 0

theorem main :
    (∀ F : PolyMap ℂ, ¬ Reducible F →
      Filter.Tendsto
        (fun N : ℕ => Real.log ((iter F N).1.totalDegree : ℝ) /
          Real.log ((iter F N).2.totalDegree : ℝ))
        Filter.atTop (nhds 1)) ∧
    (∀ F : PolyMap (AlgebraicClosure ℚ), ¬ Reducible F →
      ∀ P : Fin 2 → AlgebraicClosure ℚ, ZariskiDenseOrbit F P →
        Filter.Tendsto
          (fun N : ℕ => Real.log (height (eval P (iter F N).1)) /
            Real.log (height (eval P (iter F N).2)))
          Filter.atTop (nhds 1)) := by
  sorry

end OMA.S_mo_159999
