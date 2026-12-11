import Mathlib

/-!
# Energy convergence and the maximizing subspace in Rayleigh–Ritz

Source: https://mathoverflow.net/questions/455279 (amilton moreira)
Klahn and Bingel, https://doi.org/10.1007/BF00548026
Grant, Theorem 5.9, https://doi.org/10.1007/978-0-387-35069-1

The question asks how (1) is used, why a converging sequence of normalized
trial energies suffices, and why (2) realizes the maximum over all subspaces.

Use the energy Hilbert space V of the positive form of B. Its inclusion J
in H satisfies β ‖Jx‖² ≤ ‖x‖², with β > 0. Thus ‖x‖² is the form energy
and the normalization is ‖Jx‖ = 1. This formulation allows unbounded B.
E is the energy of a normalized state u. For the convergence assertion u
attains the global minimum, the variational description of the ground state.

In (2), F is the finite trial space with the physical inner product, A the
compressed operator, b an orthonormal Ritz eigenbasis, and e its eigenvalues
in increasing order with multiplicity. In nonorthogonal trial coordinates
one must use the overlap matrix. The constraints use the physical inner product.
Indices start at zero throughout.
-/

namespace OMA.S_mo_455279

open Filter Set Module
open scoped Topology InnerProductSpace

/-- The first m+1 trial functions, indexed from zero. -/
def trialSpace {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (φ : ℕ → V) (m : ℕ) : Submodule 𝕜 V :=
  Submodule.span 𝕜 (φ '' Iic m)

/-- Energy values on vectors normalized in the physical Hilbert space. -/
def energies {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (J : V →L[𝕜] H) (D : Submodule 𝕜 V) : Set ℝ :=
  {r | ∃ x ∈ D, ‖J x‖ = 1 ∧ ‖x‖ ^ 2 = r}

/-- Unit-vector expectation values in the orthogonal complement of W. -/
def constrained {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (A : F →ₗ[𝕜] F) (W : Submodule 𝕜 F) : Set ℝ :=
  {r | ∃ x ∈ Wᗮ, ‖x‖ = 1 ∧ RCLike.re ⟪x, A x⟫_𝕜 = r}

/-- Span of the i earlier Ritz vectors, including none when i = 0. -/
def earlier {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 F) (i : Fin n) : Submodule 𝕜 F :=
  Submodule.span 𝕜 (b '' Iio i)

theorem main :
    (∀ {𝕜 V H : Type*} [RCLike 𝕜]
      [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      (J : V →L[𝕜] H), Function.Injective J →
      ∀ β : ℝ, 0 < β → (∀ x, β * ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2) →
      ∀ (u : V) (E : ℝ), ‖J u‖ = 1 → ‖u‖ ^ 2 = E →
        (∀ v : V, ‖v‖ ^ 2 - E ≤
          2 * (E / Real.sqrt β) * ‖v - u‖ + ‖v - u‖ ^ 2) ∧
        ((∀ x, ‖J x‖ = 1 → E ≤ ‖x‖ ^ 2) →
          ∀ φ : ℕ → V, φ 0 ≠ 0 → Dense (⋃ m, (trialSpace (𝕜 := 𝕜) φ m : Set V)) →
          let D := trialSpace (𝕜 := 𝕜) φ
          let r := fun m => sInf (energies J (D m))
          (∀ m, IsLeast (energies J (D m)) (r m)) ∧ Antitone r ∧
          (∃ v : ℕ → V, (∀ m, v m ∈ D m ∧ ‖J (v m)‖ = 1) ∧
            Tendsto v atTop (𝓝 u) ∧ Tendsto (fun m => ‖v m‖ ^ 2) atTop (𝓝 E)) ∧
          (∀ w : ℕ → V, (∀ m, w m ∈ D m ∧ ‖J (w m)‖ = 1) →
            Tendsto (fun m => ‖w m‖ ^ 2) atTop (𝓝 E) → Tendsto r atTop (𝓝 E)) ∧
          Tendsto r atTop (𝓝 E))) ∧
    (∀ {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
      [FiniteDimensional 𝕜 F] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 F)
      (A : F →ₗ[𝕜] F) (e : Fin n → ℝ), Monotone e →
      (∀ j, A (b j) = (e j : 𝕜) • b j) → ∀ i : Fin n,
        finrank 𝕜 (earlier b i) = i.val ∧
        IsLeast (constrained A (earlier b i)) (e i) ∧
        (∀ W : Submodule 𝕜 F, finrank 𝕜 W = i.val →
          IsLeast (constrained A W) (sInf (constrained A W))) ∧
        IsGreatest {r | ∃ W : Submodule 𝕜 F, finrank 𝕜 W = i.val ∧
          sInf (constrained A W) = r} (e i)) := by
  sorry

end OMA.S_mo_455279
