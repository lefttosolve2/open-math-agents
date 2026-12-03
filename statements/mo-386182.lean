import Mathlib

/-!
# MathOverflow 386182: positivity of Schur elements of Iwahori-Hecke algebras

Source: https://mathoverflow.net/questions/386182
Credit: @mjkang-estrella

The question. For a finite Coxeter group `W` with generic Iwahori-Hecke algebra `H` over
`ℤ[q^{±1/2}]` and an irreducible representation `Λ` of `H`, there is the Schur element `S_Λ`.
The asker computed Schur elements in type `A` and observed that all their coefficients (as Laurent
polynomials in `q`) are positive, and asks for a reference and whether this positivity holds in the
other types. The first part is a reference request; `main` states the precise part: in every finite
Coxeter type, every Schur element has nonnegative coefficients.

Already answered on MathOverflow: yes, the answer on the page (worked out with M. Chlouveraki) says
positivity holds in types `A`, `B`, `D` but fails for the dihedral types `I₂(m)` with `m > 4` (Geck-Pfeiffer, Theorem
8.3.4) and for `H₄`, `F₄`, `E₈`. The disproof here uses `G₂ = I₂(6)`, where a two-dimensional
representation has Schur element `6 (q - 1 + q⁻¹)`.

Encoding choices.
* A finite Coxeter group is `M.Group` for a Coxeter matrix `M` (Mathlib's `CoxeterMatrix`, where an
  entry `0` means `∞`) with `M.Group` finite; length `ℓ` and reduced words are Mathlib's, for the
  Coxeter system `M.toCoxeterSystem`.
* `q = v ^ 2`, where `v` (playing `q^{1/2}`) is an element of a field `K` containing `ℝ`, transcendental
  over `ℝ`; so `K` contains the generic ring `ℝ[v, v⁻¹]` and every splitting field one needs.
* The algebra `H` has basis `T_w` with `(T_s - q)(T_s + 1) = 0` and the braid relations; this is the
  normalisation of the question (for `sl₂` it gives the Schur elements `1 + q` and `1 + q⁻¹`).
  A `d`-dimensional representation over `K` is therefore given by matrices `ρ s` satisfying the
  quadratic relations and the braid relations (`IsHeckeRep`); `T_w` acts by the product of the `ρ s`
  along a reduced word of `w` (independent of the word by Matsumoto's theorem; one reduced word is
  chosen in `heckeT`).
* Irreducible means absolutely irreducible: `d > 0` and the matrices `ρ s` generate the full matrix
  algebra (Burnside). Over a splitting field such as an algebraic closure of `ℝ(v)` this is the usual
  irreducibility.
* The Schur element of `ρ` (Geck-Pfeiffer, Section 7.2; the trace form is `τ(T_w) = δ_{w,1}`, whose
  dual basis is `q^{-ℓ(w)} T_{w⁻¹}`) is
  `S_ρ = (1/d) ∑_w χ(T_w) χ(T_{w⁻¹}) q^{-ℓ(w)}`, `χ` the character of `ρ` (`schurElement`).
* Nonnegative coefficients: `S_ρ = p(v) / v ^ N` for some `N` and some real polynomial `p` with
  nonnegative coefficients, i.e. `S_ρ` is a Laurent polynomial in `v = q^{1/2}` with nonnegative
  (real) coefficients. Real coefficients are allowed since Schur elements of dihedral types have
  coefficients in `ℤ[2 cos(2π/m)]`.
-/

namespace OMA.S_mo_386182

open CoxeterSystem

/-- `ρ` satisfies the defining relations of the Iwahori-Hecke algebra of `M` with parameter `q`:
`(ρ s - q)(ρ s + 1) = 0` for every simple reflection, and the braid relations
`ρ s ρ t ρ s ⋯ = ρ t ρ s ρ t ⋯` (`M s t` factors on each side) whenever `M s t ≠ 0`. -/
def IsHeckeRep {B : Type} (M : CoxeterMatrix B) {K : Type} [Field K] (q : K) {d : ℕ}
    (ρ : B → Matrix (Fin d) (Fin d) K) : Prop :=
  (∀ i, (ρ i - q • (1 : Matrix (Fin d) (Fin d) K)) * (ρ i + 1) = 0) ∧
  (∀ i i', i ≠ i' → M i i' ≠ 0 →
    ((alternatingWord i i' (M i i')).map ρ).prod = ((alternatingWord i' i (M i i')).map ρ).prod)

/-- A chosen reduced word of `w`. -/
noncomputable def redWord {B : Type} (M : CoxeterMatrix B) (w : M.Group) : List B :=
  Classical.choose (M.toCoxeterSystem.exists_isReduced w)

/-- The matrix of `T_w`: the product of the `ρ s` along the chosen reduced word of `w`. -/
noncomputable def heckeT {B : Type} (M : CoxeterMatrix B) {K : Type} [Field K] {d : ℕ}
    (ρ : B → Matrix (Fin d) (Fin d) K) (w : M.Group) : Matrix (Fin d) (Fin d) K :=
  ((redWord M w).map ρ).prod

/-- The Schur element `(1/d) ∑_w χ(T_w) χ(T_{w⁻¹}) q^{-ℓ(w)}` of the representation `ρ`. -/
noncomputable def schurElement {B : Type} (M : CoxeterMatrix B) {K : Type} [Field K] (q : K)
    {d : ℕ} (ρ : B → Matrix (Fin d) (Fin d) K) : K :=
  (d : K)⁻¹ * ∑ᶠ w : M.Group, (heckeT M ρ w).trace * (heckeT M ρ w⁻¹).trace *
    (q ^ M.toCoxeterSystem.length w)⁻¹

/-- Positivity in every finite type: every Schur element of every absolutely irreducible
representation of the generic Iwahori-Hecke algebra of a finite Coxeter group is a Laurent polynomial
in `v = q^{1/2}` with nonnegative coefficients. -/
theorem main : ∀ (B : Type) (M : CoxeterMatrix B), Finite M.Group →
    ∀ (K : Type) [Field K] [Algebra ℝ K] (v : K), Transcendental ℝ v →
    ∀ (d : ℕ) (ρ : B → Matrix (Fin d) (Fin d) K), 0 < d → IsHeckeRep M (v ^ 2) ρ →
      Algebra.adjoin K (Set.range ρ) = ⊤ →
      ∃ (N : ℕ) (p : Polynomial ℝ), (∀ n, 0 ≤ p.coeff n) ∧
        schurElement M (v ^ 2) ρ = Polynomial.aeval v p / v ^ N := by
  sorry

end OMA.S_mo_386182
