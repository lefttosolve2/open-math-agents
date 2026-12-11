import Mathlib

/-!
# MathOverflow 397661: Kähler surface with certain topology

Source: https://mathoverflow.net/questions/397661

Let `P² ×̃ ℝ²` be the `ℤ₂`-quotient of `S² × ℝ²` by the involution acting antipodally on `S²` and
by a reflection on `ℝ²`, and similarly let `K² ×̃ ℝ²` be the `ℤ₂`-quotient of `T² × ℝ²` by the
Klein-bottle involution on `T²` and a reflection on `ℝ²`.

Question: Can we find a Kähler surface `M` homeomorphic to `P² ×̃ ℝ²` or `K² ×̃ ℝ²`?

We state the stronger conjunction asserting that both `P² ×̃ ℝ²` and `K² ×̃ ℝ²` admit the
structure of a Kähler surface.
-/

namespace OMA.S_mo_397661

/-- The standard unit 2-sphere `S² ⊂ ℝ³`. -/
abbrev Sphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The antipodal involution on `S²`. -/
def antipodalSphere2 (x : Sphere2) : Sphere2 :=
  ⟨-x.1, mem_sphere_zero_iff_norm.mpr ((norm_neg x.1).trans (mem_sphere_zero_iff_norm.mp x.2))⟩

/-- Reflection of `ℝ²` across the first coordinate axis. -/
def reflR2 (v : ℝ × ℝ) : ℝ × ℝ := (v.1, -v.2)

/-- The `ℤ₂` involution on `S² × ℝ²`: antipodal on `S²` and reflection on `ℝ²`. -/
def p2Involution (p : Sphere2 × (ℝ × ℝ)) : Sphere2 × (ℝ × ℝ) :=
  (antipodalSphere2 p.1, reflR2 p.2)

/-- The twisted bundle `P² ×̃ ℝ² = (S² × ℝ²) / ℤ₂`. -/
abbrev P2TwistedR2 : Type :=
  Quot (fun a b : Sphere2 × (ℝ × ℝ) => b = p2Involution a)

/-- The standard 2-torus `T² = (ℝ/ℤ) × (ℝ/ℤ)`. -/
abbrev Torus2 : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The free orientation-reversing Klein-bottle involution on `T²`. -/
noncomputable def kleinInvolution (t : Torus2) : Torus2 :=
  (t.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -t.2)

/-- The `ℤ₂` involution on `T² × ℝ²`: Klein-bottle involution on `T²` and reflection on `ℝ²`. -/
noncomputable def k2Involution (p : Torus2 × (ℝ × ℝ)) : Torus2 × (ℝ × ℝ) :=
  (kleinInvolution p.1, reflR2 p.2)

/-- The twisted bundle `K² ×̃ ℝ² = (T² × ℝ²) / ℤ₂`. -/
abbrev K2TwistedR2 : Type :=
  Quot (fun a b : Torus2 × (ℝ × ℝ) => b = k2Involution a)

/-- A Kähler surface: a connected, Hausdorff, second-countable complex 2-manifold modeled on
`ℂ × ℂ` (with complex-analytic transition maps) equipped with a smooth Hermitian metric whose
fundamental Kähler 2-form `ω(u, v) = -Im(h(u, v))` is closed (`dω = 0`). -/
structure KahlerSurface where
  carrier : Type
  top : TopologicalSpace carrier
  t2 : @T2Space carrier top
  sc : @SecondCountableTopology carrier top
  conn : @ConnectedSpace carrier top
  charted : @ChartedSpace (ℂ × ℂ) _ carrier top
  holomorphic : @IsManifold ℂ _ (ℂ × ℂ) _ _ (ℂ × ℂ) _
    (modelWithCornersSelf ℂ (ℂ × ℂ)) (⊤ : WithTop ℕ∞) carrier top charted
  /-- Local Hermitian metric in each holomorphic chart of the atlas. -/
  hermitian : OpenPartialHomeomorph carrier (ℂ × ℂ) → (ℂ × ℂ) → (ℂ × ℂ) → (ℂ × ℂ) → ℂ
  /-- Smoothness (`C^∞`) of the Hermitian metric in each chart. -/
  hermitian_smooth : ∀ e ∈ @atlas (ℂ × ℂ) _ carrier top charted, ∀ u v : ℂ × ℂ,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => hermitian e z u v) e.target
  /-- Additivity in the first tangent argument. -/
  hermitian_add_left : ∀ e ∈ @atlas (ℂ × ℂ) _ carrier top charted, ∀ z ∈ e.target,
    ∀ u₁ u₂ v : ℂ × ℂ, hermitian e z (u₁ + u₂) v = hermitian e z u₁ v + hermitian e z u₂ v
  /-- `ℂ`-homogeneity in the first tangent argument. -/
  hermitian_smul_left : ∀ e ∈ @atlas (ℂ × ℂ) _ carrier top charted, ∀ z ∈ e.target,
    ∀ (c : ℂ) (u v : ℂ × ℂ), hermitian e z (c • u) v = c * hermitian e z u v
  /-- Conjugate symmetry (Hermitian property). -/
  hermitian_conj_symm : ∀ e ∈ @atlas (ℂ × ℂ) _ carrier top charted, ∀ z ∈ e.target,
    ∀ u v : ℂ × ℂ, hermitian e z v u = star (hermitian e z u v)
  /-- Positive-definiteness of the Hermitian form. -/
  hermitian_pos_def : ∀ e ∈ @atlas (ℂ × ℂ) _ carrier top charted, ∀ z ∈ e.target,
    ∀ u : ℂ × ℂ, u ≠ 0 → 0 < (hermitian e z u u).re
  /-- Tensor transformation law under holomorphic chart transitions. -/
  hermitian_compat : ∀ e₁ ∈ @atlas (ℂ × ℂ) _ carrier top charted,
    ∀ e₂ ∈ @atlas (ℂ × ℂ) _ carrier top charted,
    ∀ p ∈ e₁.source ∩ e₂.source, ∀ u v : ℂ × ℂ,
    hermitian e₂ (e₂ p)
      (fderiv ℂ (e₂ ∘ e₁.symm) (e₁ p) u) (fderiv ℂ (e₂ ∘ e₁.symm) (e₁ p) v) =
    hermitian e₁ (e₁ p) u v
  /-- Kähler condition: the fundamental 2-form `ω(u, v) = -(h(u, v)).im` is closed (`dω = 0`). -/
  kahler_closed : ∀ e ∈ @atlas (ℂ × ℂ) _ carrier top charted, ∀ z ∈ e.target,
    ∀ u v w : ℂ × ℂ,
    fderiv ℝ (fun z' => -(hermitian e z' v w).im) z u -
    fderiv ℝ (fun z' => -(hermitian e z' u w).im) z v +
    fderiv ℝ (fun z' => -(hermitian e z' u v).im) z w = 0

/-- Both twisted bundles `P² ×̃ ℝ²` and `K² ×̃ ℝ²` admit the structure of a Kähler surface. -/
theorem main :
    (∃ M : KahlerSurface, Nonempty (@Homeomorph M.carrier P2TwistedR2 M.top _)) ∧
    (∃ M : KahlerSurface, Nonempty (@Homeomorph M.carrier K2TwistedR2 M.top _)) := by
  sorry

end OMA.S_mo_397661
