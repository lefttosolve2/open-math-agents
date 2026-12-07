import Mathlib

open scoped BigOperators

namespace OMA.S_mo_438009

/-- The Weierstrass `℘`-function `℘(τ, z)` associated with the lattice `ℤ + ℤ τ` for `τ` in the
complex upper half-plane and `z ∈ ℂ`. -/
noncomputable def weierstrassP (τ z : ℂ) : ℂ :=
  (z ^ 2)⁻¹ +
    ∑' ω : {ω : ℤ × ℤ // ω ≠ (0, 0)},
      (((z - ((ω.1.1 : ℂ) * τ + (ω.1.2 : ℂ))) ^ 2)⁻¹ -
        ((((ω.1.1 : ℂ) * τ + (ω.1.2 : ℂ)) ^ 2)⁻¹))

/-- Specialization `f_{a/N, b/N}(τ) = ℘(τ, (a / N) τ + b / N)` of the Weierstrass `℘`-function to
an `N`-torsion point of `ℂ / (ℤ + ℤ τ)`, defining a weight-`2` modular form of level `Γ(N)`. -/
noncomputable def torsionWeierstrassP (N : ℕ) (a b : ℤ) (τ : ℂ) : ℂ :=
  weierstrassP τ (((a : ℂ) / (N : ℂ)) * τ + (b : ℂ) / (N : ℂ))

/-- The weight-`2` slash action `(f |_2 γ)(τ) = (c τ + d)⁻² f((a τ + b) / (c τ + d))` of a `2 × 2`
integer matrix `γ ∈ SL₂(ℤ)`. -/
noncomputable def weightTwoSlash (f : ℂ → ℂ) (γ : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℂ) : ℂ :=
  (((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 2)⁻¹ *
    f (((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)))

/-- Congruence condition `σ ∈ SL₂(ℤ)` and `σ ≡ diag(p⁻¹, p) (mod N)` characterizing the diamond
lift in the double-coset Hecke operator `T_p` on `M₂(Γ(N))` when `gcd(p, N) = 1`. -/
def IsPrincipalDiamond (p N : ℕ) (σ : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  σ.det = 1 ∧
    ((N : ℤ) ∣ (σ 0 0 * (p : ℤ) - 1)) ∧
    ((N : ℤ) ∣ σ 0 1) ∧
    ((N : ℤ) ∣ σ 1 0) ∧
    ((N : ℤ) ∣ (σ 1 1 - (p : ℤ)))

/-- The standard weight-`2` Hecke operator `T_p` on `M₂(Γ(N))` associated with the double coset of
determinant `p` congruent to `diag(1, p)` modulo `N` (reducing to `U_p` when `p ∣ N`). -/
noncomputable def heckeTp (p N : ℕ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  open Classical in
  if h : ∃ σ : Matrix (Fin 2) (Fin 2) ℤ, IsPrincipalDiamond p N σ then
    ((p : ℂ))⁻¹ * (∑ j ∈ Finset.range p, f ((τ + (j : ℂ) * (N : ℂ)) / (p : ℂ))) +
      (p : ℂ) * weightTwoSlash f h.choose ((p : ℂ) * τ)
  else
    ((p : ℂ))⁻¹ * (∑ j ∈ Finset.range p, f ((τ + (j : ℂ) * (N : ℂ)) / (p : ℂ)))

/-- For every prime `p`, does there exist a function `T_p ℘(τ, z)` on `ℍ × ℂ` whose evaluation at
every non-zero `N`-torsion point `z = (a / N) τ + b / N` (`N ≥ 2`) equals the image of
`f_{a/N, b/N} ∈ M₂(Γ(N))` under the `p`-th weight-`2` Hecke operator `T_p` on `M₂(Γ(N))`? -/
theorem main :
    ∀ p : ℕ, p.Prime →
      ∃ Twp : ℂ → ℂ → ℂ,
        ∀ (N : ℕ), 2 ≤ N →
        ∀ (a b : ℤ), ¬((N : ℤ) ∣ a ∧ (N : ℤ) ∣ b) →
        ∀ τ : ℂ, 0 < τ.im →
          Twp τ (((a : ℂ) / (N : ℂ)) * τ + (b : ℂ) / (N : ℂ)) =
            heckeTp p N (torsionWeierstrassP N a b) τ := by
  sorry

end OMA.S_mo_438009
