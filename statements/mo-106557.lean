import Mathlib

/-!
# A distributional Dirichlet problem without Sobolev spaces

Source https://mathoverflow.net/questions/106557 (Fashion).
Lozio

We use transposition on a bounded open set in any positive dimension.
Data in the continuous dual of C(K), K the closure, include arbitrary
finite measures. To prescribe boundary data admitting a smooth lift G,
apply the zero-trace construction to f minus the measure with density
ΔG, and add G back. The conclusion includes this inhomogeneous formula
for a lifting represented by a pair of finite measures G,D, where D is
the distributional Laplacian of G. For example, take G and D with
respective densities g̃ and Δg̃ for any C² extension g̃ of the prescribed
boundary values. In that case the correction U-G has zero boundary
values by transposition. The zero-trace condition tests
against all tests vanishing on the boundary, including compactly
supported interior tests. On interior tests it gives the usual equation.

We use the limit of the sum of centered second differences as Laplacian,
which includes the usual Laplacian of every C² test. Values of functions
off K are never needed in the limit at an interior point.
-/

namespace OMA.S_mo_106557

open Set Filter Topology

abbrev Space (n : ℕ) := Fin (n+1) → ℝ
abbrev Tests {n : ℕ} (Ω : Set (Space n)) := C(↥(closure Ω),ℝ)

variable {n : ℕ} {Ω : Set (Space n)}

open Classical in
noncomputable def val (f : Tests Ω) (x : Space n) : ℝ :=
  if h : x ∈ closure Ω then f ⟨x,h⟩ else 0

noncomputable def diff (f : Tests Ω) (x : Space n) (h : ℝ) : ℝ :=
  ∑ i : Fin (n+1), (val f (x + Pi.single i h) + val f (x - Pi.single i h) -
    2 * val f x) / h^2

def Lap (f w : Tests Ω) : Prop :=
  ∀ x : ↥(closure Ω), x.val ∈ Ω → Tendsto (diff f x.val) (𝓝[>] 0) (𝓝 (w x))

def ZeroTrace (f : Tests Ω) : Prop :=
  ∀ x : ↥(closure Ω), x.val ∉ Ω → f x = 0

/-- A distribution and its Laplacian agree on interior tests by duality. -/
def Lift [CompactSpace ↥(closure Ω)] (G D : Tests Ω →L[ℝ] ℝ) : Prop :=
  ∀ f w : Tests Ω, Lap f w → ContDiffOn ℝ 2 (val f) Ω →
    (∀ x : ↥(closure Ω), x.val ∉ Ω → ∀ᶠ y in 𝓝 x, f y = 0) → G w = D f

theorem main : ∀ (n : ℕ) (Ω : Set (Space n)) [CompactSpace ↥(closure Ω)],
    IsOpen Ω → ∀ R : ℝ, 0 < R → (∀ x ∈ closure Ω, |x 0| ≤ R) →
    ∀ F G D : Tests Ω →L[ℝ] ℝ, Lift G D →
    ∃ U : Tests Ω →L[ℝ] ℝ,
      ‖U - G‖ ≤ R^2 / 2 * ‖F - D‖ ∧
      (∀ f w : Tests Ω, Lap f w → ZeroTrace f → U w - G w = F f - D f) ∧
      Lift U F := by
  sorry

end OMA.S_mo_106557
