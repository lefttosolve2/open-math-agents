import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Planar exterior Green function and the normalization at infinity
Source: https://mathoverflow.net/questions/431513
Use the inversion suggested in the comments.

For a smooth exterior domain invert about a point in the obstacle.
Fill in the image of infinity and pull back the bounded domain's
Green function. The planar Laplacian is conformally covariant and
the pole retains its logarithmic coefficient. Require boundedness
of G at infinity (removability at the filled point), not decay to
zero. Thus the harmonic correction must cancel the logarithmic
growth there. Without a normalization uniqueness fails, e.g. one
can add a multiple of log |x| outside the unit disk.

For that example the kernel below is 2πG. We check the harmonic
correction even at the pole, harmonicity off the pole, zero boundary,
positivity, symmetry and the exact nonzero limit at infinity. The
last inequality gives two-sided comparison with a constant on the
tail in the integration variable. So compact support is unnecessary:
for each fixed interior point L¹ on the tail suffices and is necessary
for absolute convergence there. Local L^p, p>1, handles the pole by
Hölder since a logarithm belongs locally to every finite L^q.
-/

open Filter Bornology InnerProductSpace
open scoped ComplexConjugate Topology
namespace OMA.S_mo_431513

noncomputable def corr (x y : ℂ) := Real.log ‖x*conj y - 1‖
noncomputable def G (x y : ℂ) := corr x y - Real.log ‖x-y‖

theorem main : ∀ y : ℂ, 1 < ‖y‖ →
    (∀ x : ℂ, 1 < ‖x‖ → HarmonicAt (fun z => corr z y) x) ∧
    (∀ x : ℂ, ‖x‖ = 1 → G x y = 0) ∧
    (∀ x : ℂ, 1 < ‖x‖ → x ≠ y →
      HarmonicAt (fun z => G z y) x ∧ 0 < G x y) ∧
    (∀ x : ℂ, G x y = G y x) ∧
    Tendsto (fun x => G x y) (cobounded ℂ) (𝓝 (Real.log ‖y‖)) ∧
    (∀ᶠ x in cobounded ℂ, Real.log ‖y‖/2 < G y x ∧ G y x < 2*Real.log ‖y‖) := by
  sorry

end OMA.S_mo_431513
