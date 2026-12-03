import Mathlib

/-!
# Scaling the parameter of symplectic reduction

Source: https://mathoverflow.net/questions/295949
Credit: @pankajarm

What is stated:
We refute the claim that for a free Hamiltonian action of a compact Lie group `G` on a symplectic
manifold `(M, ω)` with moment map `μ : M → 𝔤^*`, scaling a coadjoint-fixed parameter `ξ` by a
positive real number `c > 0` leaves the diffeomorphism type of the Marsden-Weinstein reduction
`M_ξ = μ⁻¹(ξ) / G` unchanged. Even for `G = U(1) = Circle` acting smoothly, freely, and
symplectically on a connected open subset `M ⊆ ℂ^n` (with the standard symplectic form
`ω_std(u, v) = ∑ j, Im(conj(u j) * v j)`), there exist `ξ : ℝ` and `c > 0` with both `M_ξ` and
`M_{cξ}` nonempty such that `M_ξ` and `M_{cξ}` are not even homeomorphic (hence not diffeomorphic).

Reading choices:
- We state the refutation for connected open symplectic submanifolds `M ⊆ ℂ^n` equipped with the
  standard symplectic form `stdSympForm n u v = ∑ j, (starRingEnd ℂ (u j) * v j).im` and the
  compact abelian Lie group `G = Circle` (`U(1)`), where `𝔤^* ≅ ℝ` has trivial coadjoint action
  so every `ξ ∈ ℝ` is a coadjoint fixed point and equivariance of `μ` is `Circle`-invariance.
- Smoothness of the action and moment map is expressed using `ContDiffOn ℝ (⊤ : ℕ∞)` and
  `ContDiff ℝ (⊤ : ℕ∞)` along `t ↦ act (Circle.exp t) x`.
- Hamilton's moment-map equation is stated as
  `stdSympForm n (deriv (fun t : ℝ => act (Circle.exp t) x) 0) v = fderiv ℝ mu x v`.
- Both `Reduction H ξ` and `Reduction H (c * ξ)` are assumed `Nonempty`, and `M` is assumed
  `IsConnected`, ruling out empty-level-set or disconnected-manifold degeneracies.
- Since every diffeomorphism is a homeomorphism, refuting `Nonempty (Reduction H ξ ≃ₜ Reduction H (c * ξ))`
  directly refutes invariance of the diffeomorphism type.

Asks left out:
- The secondary open-ended question asking for a known sufficient condition or class of Hamiltonian
  manifolds satisfying scaling invariance (such as proper moment maps via equivariant Ehresmann) is
  left out; we settle the primary yes/no question in the negative.

How the source settles it:
The posted answer notes that scaling invariance requires properness of the moment map (via an
equivariant Ehresmann lemma) and fails in general without properness. We give an explicit connected
4-dimensional counterexample `M = (ℂ^2 \ {0}) \ {(w₀, 0) | ‖w₀‖^2 = 4}` with `G = Circle` acting
by `g • (w₀, w₁) = (g⁻¹ w₀, g⁻¹ w₁)` and moment map `μ(w) = (1/2)(‖w₀‖^2 + ‖w₁‖^2)`: for `ξ = 1`,
`M₁ ≅ ℂℙ¹` is compact, whereas for `2ξ = 2`, `M₂ ≅ ℂℙ¹ \ {[1:0]} ≅ ℂ` is non-compact, so `M₁`
and `M₂` are not homeomorphic.
-/

namespace OMA.S_mo_295949

/-- The standard symplectic form `ω_std = ∑ dx_j ∧ dy_j` on `ℂ^n`. -/
def stdSympForm (n : ℕ) (u v : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ((starRingEnd ℂ (u j)) * v j).im

/-- A smooth, free, Hamiltonian `U(1)`-action on a connected open subset `M ⊆ ℂ^n` equipped with
the standard symplectic form `stdSympForm n`. -/
structure FreeHamiltonianCircleAction (n : ℕ) where
  M : Set (Fin n → ℂ)
  isOpen_M : IsOpen M
  isConnected_M : IsConnected M
  act : Circle → (Fin n → ℂ) → (Fin n → ℂ)
  act_mem : ∀ (g : Circle) {x : Fin n → ℂ}, x ∈ M → act g x ∈ M
  act_one : ∀ {x : Fin n → ℂ}, x ∈ M → act 1 x = x
  act_mul : ∀ (g h : Circle) {x : Fin n → ℂ}, x ∈ M → act (g * h) x = act g (act h x)
  act_free : ∀ (g : Circle) {x : Fin n → ℂ}, x ∈ M → act g x = x → g = 1
  act_smooth_space : ∀ (g : Circle), ContDiffOn ℝ (⊤ : ℕ∞) (act g) M
  act_smooth_flow :
    ∀ {x : Fin n → ℂ}, x ∈ M → ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => act (Circle.exp t) x)
  act_symplectic :
    ∀ (g : Circle) {x : Fin n → ℂ}, x ∈ M → ∀ (u v : Fin n → ℂ),
      stdSympForm n (fderiv ℝ (act g) x u) (fderiv ℝ (act g) x v) = stdSympForm n u v
  mu : (Fin n → ℂ) → ℝ
  mu_smooth : ContDiffOn ℝ (⊤ : ℕ∞) mu M
  mu_invariant : ∀ (g : Circle) {x : Fin n → ℂ}, x ∈ M → mu (act g x) = mu x
  moment_eq :
    ∀ {x : Fin n → ℂ}, x ∈ M → ∀ (v : Fin n → ℂ),
      stdSympForm n (deriv (fun t : ℝ => act (Circle.exp t) x) 0) v = fderiv ℝ mu x v

/-- The level set `μ⁻¹(ξ) ⊆ M` equipped with the subspace topology. -/
abbrev LevelSet {n : ℕ} (H : FreeHamiltonianCircleAction n) (ξ : ℝ) : Type :=
  {x : Fin n → ℂ // x ∈ H.M ∧ H.mu x = ξ}

/-- Orbit equivalence relation on `μ⁻¹(ξ)` under the `Circle` action. -/
def levelSetoid {n : ℕ} (H : FreeHamiltonianCircleAction n) (ξ : ℝ) : Setoid (LevelSet H ξ) where
  r x y := ∃ g : Circle, y.1 = H.act g x.1
  iseqv :=
    { refl := fun x => ⟨1, (H.act_one x.2.1).symm⟩
      symm := fun {x y} ⟨g, h⟩ =>
        ⟨g⁻¹, by
          rw [h, ← H.act_mul g⁻¹ g x.2.1, inv_mul_cancel, H.act_one x.2.1]⟩
      trans := fun {x y z} ⟨g, h₁⟩ ⟨k, h₂⟩ =>
        ⟨k * g, by rw [h₂, h₁, H.act_mul k g x.2.1]⟩ }

/-- The Marsden-Weinstein symplectic reduction `M_ξ = μ⁻¹(ξ) / Circle` with the quotient
topology. -/
abbrev Reduction {n : ℕ} (H : FreeHamiltonianCircleAction n) (ξ : ℝ) : Type :=
  Quotient (levelSetoid H ξ)

theorem main :
    ¬ (∀ (n : ℕ) (H : FreeHamiltonianCircleAction n) (ξ c : ℝ),
        0 < c → Nonempty (Reduction H ξ) → Nonempty (Reduction H (c * ξ)) →
        Nonempty (Reduction H ξ ≃ₜ Reduction H (c * ξ))) := by
  sorry

end OMA.S_mo_295949
