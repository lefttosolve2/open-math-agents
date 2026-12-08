import Mathlib

/-!
# Szegő curve for partial sum of Taylor series of Riemann Ξ(z) function

Source: https://mathoverflow.net/questions/171524
Credit: @bufoproover

For integers `m ≥ 1`, put `a_m = π m²`. Let `Φ(u)` be the sum over
these `m` of
`(4 a_m² exp(9u/2) - 6 a_m exp(5u/2)) exp(-a_m exp(2u))`.
For integers `k ≥ 0`, let `b_k` be twice the Lebesgue integral of
`u^k Φ(u)` over `0 < u < ∞`, and let `E(w) = ∑_{k≥0} (b_k/k!) w^k`.

The Taylor sections are taken at zero. The section `E_n` keeps degrees
`0` through `n`. For odd `n`, `Ψ_n` keeps degrees `2k+1` for
`0 ≤ k ≤ (n-1)/2`, with coefficients `(-1)^k b_(2k+1)/(2k+1)!`.
For even `n`, `Ξ_n` keeps degrees `2k` for `0 ≤ k ≤ n/2`, with
coefficients `(-1)^k b_(2k)/(2k)!`.

Question (1): Do the zeros of `E_n(nz)` cluster on
`|z E(1-z)| = 1`, `|z| ≤ 1`?

Question (2): Do the zeros of `Ψ_n(nz)` and of `Ξ_n(nz)` each cluster
on the union of the following two arcs and the real segment with
endpoints `-1/E(1)` and `1/E(1)`?
* `|-iz E(1+iz)| = 1`, `|z| ≤ 1`, `Im(z) ≥ 0`;
* `|iz E(1-iz)| = 1`, `|z| ≤ 1`, `Im(z) ≤ 0`.

The superscripts on `E` in the post are read as arguments of the
function `E`, and `E(1)` is real. In Question (2) the post writes the
segment as open; the proposed accumulation locus is read as the closure
of the displayed union, so the segment endpoints are included.

The scaling is literally `nz`, with `n` tending to infinity through
all natural degrees for `E`, odd degrees for `Ψ`, and even degrees
for `Ξ`. A zero is any complex point where the indicated rescaled
section vanishes, regardless of multiplicity. A point belongs to the
cluster set if every neighborhood contains such a zero from an
eligible degree at or above every prescribed cutoff. Clustering on a
locus means equality with the full cluster set. The two affirmative
claims are selected separately: `false` selects Question (1) and
`true` selects Question (2).
-/

namespace OMA.S_mo_171524

open MeasureTheory
open scoped BigOperators

noncomputable def kernel (u : ℝ) : ℝ :=
  ∑' j : ℕ,
    let a : ℝ := Real.pi * ((j + 1 : ℕ) : ℝ) ^ 2
    (4 * a ^ 2 * Real.exp (9 * u / 2) - 6 * a * Real.exp (5 * u / 2)) *
      Real.exp (-a * Real.exp (2 * u))

noncomputable def moment (k : ℕ) : ℝ :=
  2 * (∫ u in Set.Ioi (0 : ℝ), u ^ k * kernel u)

noncomputable def coeffE (k : ℕ) : ℂ :=
  (moment k : ℂ) / (Nat.factorial k : ℂ)

noncomputable def eFunction (z : ℂ) : ℂ :=
  ∑' k : ℕ, coeffE k * z ^ k

noncomputable def eSection (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (coeffE k)

noncomputable def psiSection (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
    Polynomial.monomial (2 * k + 1) ((-1 : ℂ) ^ k * coeffE (2 * k + 1))

noncomputable def xiSection (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    Polynomial.monomial (2 * k) ((-1 : ℂ) ^ k * coeffE (2 * k))

def zeroCluster (p : ℕ → Polynomial ℂ) (eligible : ℕ → Prop) : Set ℂ :=
  ⋂ N : ℕ, closure {z : ℂ | ∃ n : ℕ, N ≤ n ∧ eligible n ∧
    (p n).IsRoot ((n : ℂ) * z)}

noncomputable def eLocus : Set ℂ :=
  {z : ℂ | ‖z * eFunction (1 - z)‖ = 1 ∧ ‖z‖ ≤ 1}

noncomputable def psiXiLocus : Set ℂ :=
  closure (
    {z : ℂ | ‖(-Complex.I * z) * eFunction (1 + Complex.I * z)‖ = 1 ∧
      ‖z‖ ≤ 1 ∧ 0 ≤ z.im} ∪
    {z : ℂ | ‖(Complex.I * z) * eFunction (1 - Complex.I * z)‖ = 1 ∧
      ‖z‖ ≤ 1 ∧ z.im ≤ 0} ∪
    (Complex.ofReal '' Set.Ioo (-(1 / (eFunction 1).re)) (1 / (eFunction 1).re)))

def questionOne : Prop :=
  zeroCluster eSection (fun _ => True) = eLocus

def questionTwo : Prop :=
  zeroCluster psiSection (fun n => Odd n) = psiXiLocus ∧
  zeroCluster xiSection (fun n => Even n) = psiXiLocus

theorem main : ∀ second : Bool, if second = true then questionTwo else questionOne := by
  sorry

end OMA.S_mo_171524
