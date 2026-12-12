import Mathlib

/-!
# MathOverflow 183064: Can Bruhat cells in semisimple Lie groups be induced from `SL(n)`?

Source: https://mathoverflow.net/questions/183064

Given a semisimple Lie group `G`, can one always embed `G` as a subgroup of a special linear group
`SL(n, ℝ)` or `SL(n, ℂ)` of suitable rank so that the Bruhat cells of `G` are precisely the
nonempty intersections of `G` with the Bruhat cells of `SL(n)`?

We formalize connected noncompact real semisimple matrix Lie groups `G ≤ GL(m, ℝ)` stable under
the Cartan involution `g ↦ (gᵀ)⁻¹`, equipped with a Cartan–Iwasawa datum `(a, H₀)` (a nontrivial
maximal abelian subspace `a` of the symmetric part of `Lie(G)` together with a restricted-root
regular element `H₀ ∈ a`), the associated Langlands minimal parabolic subgroup `P = M A N`, the
restricted Weyl normalizer `M' = N_K(a)`, and the Bruhat cells `P w P` (`w ∈ M'`, Knapp,
*Lie Groups Beyond an Introduction*, Theorem 7.40), and ask whether there always exists a
continuous injective homomorphism from `G` into `SL(n, ℝ)` or `SL(n, ℂ)` whose preimages of the
Bruhat cells of `SL(n)` (with respect to some Borel / minimal parabolic conjugate of the standard
upper-triangular subgroup) yield the Bruhat cells of `G`.
-/

namespace OMA.S_mo_183064

open scoped Matrix.Norms.Frobenius

/-- The matrix Lie algebra `{X | ∀ t : ℝ, exp(t • X) ∈ G}` of a subgroup `G ≤ GL(m, ℝ)`. -/
def matLieAlgebra {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ)) :
    Set (Matrix (Fin m) (Fin m) ℝ) :=
  {X | ∀ t : ℝ, ∃ g ∈ G, (g : Matrix (Fin m) (Fin m) ℝ) = NormedSpace.exp (t • X)}

/-- A subset `L ⊆ Mat_m(ℝ)` is a real matrix Lie subalgebra under `[X, Y] = X * Y - Y * X`. -/
def IsLieSubalgebra {m : ℕ} (L : Set (Matrix (Fin m) (Fin m) ℝ)) : Prop :=
  0 ∈ L ∧
  (∀ X ∈ L, ∀ Y ∈ L, X + Y ∈ L) ∧
  (∀ c : ℝ, ∀ X ∈ L, c • X ∈ L) ∧
  (∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)

/-- A subset `I ⊆ L` is a Lie ideal of a real matrix Lie subalgebra `L`. -/
def IsLieIdeal {m : ℕ} (L I : Set (Matrix (Fin m) (Fin m) ℝ)) : Prop :=
  I ⊆ L ∧
  0 ∈ I ∧
  (∀ X ∈ I, ∀ Y ∈ I, X + Y ∈ I) ∧
  (∀ c : ℝ, ∀ X ∈ I, c • X ∈ I) ∧
  (∀ X ∈ L, ∀ Y ∈ I, X * Y - Y * X ∈ I)

/-- A finite-dimensional real matrix Lie subalgebra `L` is semisimple: it is nontrivial and has
no nonzero abelian (equivalently, no nonzero solvable) Lie ideal. -/
def IsSemisimpleMatrixLieAlgebra {m : ℕ} (L : Set (Matrix (Fin m) (Fin m) ℝ)) : Prop :=
  IsLieSubalgebra L ∧
  (∃ X ∈ L, X ≠ 0) ∧
  ∀ I : Set (Matrix (Fin m) (Fin m) ℝ), IsLieIdeal L I →
    (∀ X ∈ I, ∀ Y ∈ I, X * Y - Y * X = 0) → ∀ X ∈ I, X = 0

/-- A closed connected transpose-stable real semisimple matrix Lie group `G ≤ GL(m, ℝ)`. -/
def IsRealSemisimpleMatrixLieGroup {m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ)) : Prop :=
  IsClosed (G : Set (Matrix.GeneralLinearGroup (Fin m) ℝ)) ∧
  IsConnected (G : Set (Matrix.GeneralLinearGroup (Fin m) ℝ)) ∧
  IsSemisimpleMatrixLieAlgebra (matLieAlgebra G) ∧
  ∀ g ∈ G, ∃ h ∈ G, (h : Matrix (Fin m) (Fin m) ℝ) = (g : Matrix (Fin m) (Fin m) ℝ).transpose

/-- A positive-real-rank Cartan–Iwasawa datum `(a, H₀)` for `G`: `a` is a nontrivial maximal
abelian subspace of `{Y ∈ Lie(G) | Yᵀ = Y}` and `H₀ ∈ a` does not vanish on any restricted root
of `a` in `Lie(G)`. -/
def IsCartanIwasawaDatum {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ))
    (a : Set (Matrix (Fin m) (Fin m) ℝ)) (H₀ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsLieSubalgebra a ∧
  (∀ H ∈ a, H ∈ matLieAlgebra G ∧ H.transpose = H) ∧
  (∀ H₁ ∈ a, ∀ H₂ ∈ a, H₁ * H₂ - H₂ * H₁ = 0) ∧
  (∀ Y ∈ matLieAlgebra G, Y.transpose = Y → (∀ H ∈ a, H * Y - Y * H = 0) → Y ∈ a) ∧
  (∃ H ∈ a, H ≠ 0) ∧
  H₀ ∈ a ∧
  ∀ α : Matrix (Fin m) (Fin m) ℝ → ℝ, (∃ H ∈ a, α H ≠ 0) →
    (∃ X ∈ matLieAlgebra G, X ≠ 0 ∧ ∀ H ∈ a, H * X - X * H = α H • X) → α H₀ ≠ 0

/-- Elements of the maximal compact subgroup `K = G ∩ O(m)`. -/
def IsOrthogonalElem {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) ℝ) : Prop :=
  (g : Matrix (Fin m) (Fin m) ℝ).transpose * (g : Matrix (Fin m) (Fin m) ℝ) = 1

/-- The centralizer `M = Z_K(a)` in `K = G ∩ O(m)`. -/
def langlandsM {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ))
    (a : Set (Matrix (Fin m) (Fin m) ℝ)) : Set G :=
  {k | IsOrthogonalElem k.1 ∧
    ∀ H ∈ a, (k.1 : Matrix (Fin m) (Fin m) ℝ) * H = H * (k.1 : Matrix (Fin m) (Fin m) ℝ)}

/-- The normalizer `M' = N_K(a)` in `K = G ∩ O(m)` representing the restricted Weyl group `M'/M`. -/
def weylNormalizer {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ))
    (a : Set (Matrix (Fin m) (Fin m) ℝ)) : Set G :=
  {k | IsOrthogonalElem k.1 ∧ ∀ H ∈ a,
    (k.1 : Matrix (Fin m) (Fin m) ℝ) * H * (↑k.1⁻¹ : Matrix (Fin m) (Fin m) ℝ) ∈ a}

/-- The abelian subgroup `A = exp(a)` in `G`. -/
def langlandsA {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ))
    (a : Set (Matrix (Fin m) (Fin m) ℝ)) : Set G :=
  {g | ∃ H ∈ a, (g.1 : Matrix (Fin m) (Fin m) ℝ) = NormedSpace.exp H}

/-- Positive restricted root vectors of `(Lie(G), a)` selected by `H₀`. -/
def posRootVectors {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ))
    (a : Set (Matrix (Fin m) (Fin m) ℝ)) (H₀ : Matrix (Fin m) (Fin m) ℝ) :
    Set (Matrix (Fin m) (Fin m) ℝ) :=
  {X | X ∈ matLieAlgebra G ∧ ∃ α : Matrix (Fin m) (Fin m) ℝ → ℝ,
    0 < α H₀ ∧ ∀ H ∈ a, H * X - X * H = α H • X}

/-- Exponentials of the positive restricted-root nilpotent subalgebra `n = span_ℝ(g_α : α(H₀) > 0)`. -/
def langlandsNExp {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ))
    (a : Set (Matrix (Fin m) (Fin m) ℝ)) (H₀ : Matrix (Fin m) (Fin m) ℝ) : Set G :=
  {g | ∃ X ∈ Submodule.span ℝ (posRootVectors G a H₀),
    (g.1 : Matrix (Fin m) (Fin m) ℝ) = NormedSpace.exp X}

/-- The Langlands minimal parabolic subgroup `P = M A N ≤ G`. -/
noncomputable def minimalParabolic {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ))
    (a : Set (Matrix (Fin m) (Fin m) ℝ)) (H₀ : Matrix (Fin m) (Fin m) ℝ) : Subgroup G :=
  Subgroup.closure (langlandsM G a ∪ langlandsA G a ∪ langlandsNExp G a H₀)

/-- The Bruhat cells `{P w P | w ∈ M'}` of `G` associated to `(a, H₀)`. -/
def bruhatCells {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ))
    (a : Set (Matrix (Fin m) (Fin m) ℝ)) (H₀ : Matrix (Fin m) (Fin m) ℝ) : Set (Set G) :=
  {C | ∃ w ∈ weylNormalizer G a, C =
    {g | ∃ p₁ ∈ minimalParabolic G a H₀, ∃ p₂ ∈ minimalParabolic G a H₀, g = p₁ * w * p₂}}

/-- The standard upper-triangular subgroup of `SL(n, 𝕜)`. -/
def stdUpperBorel (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    Set (Matrix.SpecialLinearGroup (Fin n) 𝕜) :=
  {b | ∀ i j : Fin n, j < i → (b : Matrix (Fin n) (Fin n) 𝕜) i j = 0}

/-- The Bruhat cells of `SL(n, 𝕜)` with respect to the `h`-conjugate (`h ∈ GL(n, 𝕜)`) of the
standard upper-triangular Borel / minimal parabolic subgroup. -/
def slnBruhatCells (n : ℕ) (𝕜 : Type*) [Field 𝕜]
    (h : Matrix.GeneralLinearGroup (Fin n) 𝕜) :
    Set (Set (Matrix.SpecialLinearGroup (Fin n) 𝕜)) :=
  {C | ∃ (σ : Equiv.Perm (Fin n)) (w : Matrix.SpecialLinearGroup (Fin n) 𝕜),
    (∀ i j : Fin n, j ≠ σ i → (w : Matrix (Fin n) (Fin n) 𝕜) i j = 0) ∧
    C = {x : Matrix.SpecialLinearGroup (Fin n) 𝕜 |
      ∃ b₁ ∈ stdUpperBorel n 𝕜, ∃ b₂ ∈ stdUpperBorel n 𝕜,
      (x : Matrix (Fin n) (Fin n) 𝕜) =
        (h : Matrix (Fin n) (Fin n) 𝕜) * (b₁ : Matrix (Fin n) (Fin n) 𝕜) *
        (w : Matrix (Fin n) (Fin n) 𝕜) * (b₂ : Matrix (Fin n) (Fin n) 𝕜) *
        (↑h⁻¹ : Matrix (Fin n) (Fin n) 𝕜)}}

/-- An embedding `φ : G →* SL(n, 𝕜)` induces the Bruhat cells of `G` (with respect to the
`h`-conjugate Borel of `SL(n, 𝕜)`) if the Bruhat cells of `G` are precisely the nonempty
intersections (preimages under `φ`) of `G` with the Bruhat cells of `SL(n, 𝕜)`. -/
def InducesBruhatCells {m n : ℕ} {𝕜 : Type*} [Field 𝕜]
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ)}
    (a : Set (Matrix (Fin m) (Fin m) ℝ)) (H₀ : Matrix (Fin m) (Fin m) ℝ)
    (φ : G →* Matrix.SpecialLinearGroup (Fin n) 𝕜)
    (h : Matrix.GeneralLinearGroup (Fin n) 𝕜) : Prop :=
  bruhatCells G a H₀ =
    {S : Set G | S.Nonempty ∧ ∃ C ∈ slnBruhatCells n 𝕜 h, S = φ ⁻¹' C}

/-- Can every connected noncompact real semisimple matrix Lie group `G` be embedded as a subgroup
of `SL(n, ℝ)` or `SL(n, ℂ)` so that the Bruhat cells of `G` equal the nonempty intersections of
`G` with the Bruhat cells of `SL(n)`? -/
theorem main :
    ∀ (m : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℝ))
      (a : Set (Matrix (Fin m) (Fin m) ℝ)) (H₀ : Matrix (Fin m) (Fin m) ℝ),
      IsRealSemisimpleMatrixLieGroup G →
      IsCartanIwasawaDatum G a H₀ →
      (∃ (n : ℕ) (φ : G →* Matrix.SpecialLinearGroup (Fin n) ℝ)
         (h : Matrix.GeneralLinearGroup (Fin n) ℝ),
         Continuous φ ∧ Function.Injective φ ∧ InducesBruhatCells a H₀ φ h) ∨
      (∃ (n : ℕ) (φ : G →* Matrix.SpecialLinearGroup (Fin n) ℂ)
         (h : Matrix.GeneralLinearGroup (Fin n) ℂ),
         Continuous φ ∧ Function.Injective φ ∧ InducesBruhatCells a H₀ φ h) := by
  sorry

end OMA.S_mo_183064
