import Mathlib

/-!
# Rational cohomology of formal multiplicative group

Source: https://mathoverflow.net/questions/266636
Credit: @SirMacke

The asker believes that `H^*(Ĝ_m, k_std^{⊗ n}) = 0` for every integer `n ≠ 0`, where `Ĝ_m` is
the formal multiplicative group over a field `k` and `k_std` its standard (one-dimensional)
representation, and `H^*` is the rational cohomology defined in the question: the cohomology of
the complex whose `p`-cochains are the regular functions `Ĝ_m^p → V`, with the usual group
cohomology differential
`(δf)(t₁,…,t_{p+1}) = ρ(t₁) f(t₂,…,t_{p+1}) + Σ_{i=1}^{p} (-1)^i f(…,t_i t_{i+1},…)
  + (-1)^{p+1} f(t₁,…,t_p)`.

Concrete model used here.
* The ring of regular functions on `Ĝ_m^p` is the power series ring `k⟦x₀,…,x_{p-1}⟧`, with the
  coordinate `x = t - 1` at the identity (`Ĝ_m = Spf k⟦x⟧`, group law `t t' = 1 + (x + x' + x x')`).
* `V = k_std^{⊗ n}` is one-dimensional, so a cochain is a single power series, and
  `ρ(t) = t^n = (1 + x)^n` (for `n < 0` this is the power of the inverse power series).
* Composition `f(…, t_i t_{i+1}, …)` is power series substitution (`MvPowerSeries.subst`).
The source fixes an arbitrary field `k` (no restriction on the characteristic), so the statement
is for every field. Vanishing of all `H^p` (p ≥ 0) is stated as: every `0`-cocycle is zero, and
every `(q+1)`-cocycle is the coboundary of a `q`-cochain.
-/

namespace OMA.S_mo_266636

open MvPowerSeries

/-- The coordinate of the product `t_i t_j` in the formal multiplicative group:
`(1 + x_i)(1 + x_j) = 1 + (x_i + x_j + x_i x_j)`. -/
noncomputable def mulCoord (k : Type) [Field k] {τ : Type} (i j : τ) : MvPowerSeries τ k :=
  X i + X j + X i * X j

/-- The character `t ↦ t^n` of `Ĝ_m` (the representation `k_std^{⊗ n}`), evaluated at the
variable `t_i = 1 + x_i`. -/
noncomputable def charPow (k : Type) [Field k] (n : ℤ) {τ : Type} (i : τ) :
    MvPowerSeries τ k :=
  if 0 ≤ n then (1 + X i) ^ n.toNat else ((1 + X i)⁻¹) ^ (-n).toNat

/-- The `i`-th face substitution `Ĝ_m^{p+1} → Ĝ_m^p`, for `i = 0,…,p+1`:
`i = 0` drops `t₁`; `1 ≤ i ≤ p` multiplies `t_i t_{i+1}`; `i = p+1` drops `t_{p+1}`.
(Variables are indexed from `0` here, so `t_{j+1}` is the variable `j`.) -/
noncomputable def faceSubst (k : Type) [Field k] (p : ℕ) (i : Fin (p + 2)) :
    Fin p → MvPowerSeries (Fin (p + 1)) k :=
  fun j =>
    if (j : ℕ) + 1 < (i : ℕ) then X (Fin.castSucc j)
    else if (j : ℕ) + 1 = (i : ℕ) then mulCoord k (Fin.castSucc j) (Fin.succ j)
    else X (Fin.succ j)

/-- The differential `δ : C^p → C^{p+1}` of the rational cochain complex of `Ĝ_m` with
coefficients in `k_std^{⊗ n}`. -/
noncomputable def coboundary (k : Type) [Field k] (n : ℤ) (p : ℕ)
    (f : MvPowerSeries (Fin p) k) : MvPowerSeries (Fin (p + 1)) k :=
  ∑ i : Fin (p + 2), ((-1 : k) ^ (i : ℕ)) •
    ((if (i : ℕ) = 0 then charPow k n (0 : Fin (p + 1)) else 1) * subst (faceSubst k p i) f)

/-- `H^*(Ĝ_m, k_std^{⊗ n}) = 0` for every field `k` and every integer `n ≠ 0`. -/
theorem main : ∀ (k : Type) [Field k] (n : ℤ), n ≠ 0 →
    (∀ f : MvPowerSeries (Fin 0) k, coboundary k n 0 f = 0 → f = 0) ∧
    (∀ (q : ℕ) (f : MvPowerSeries (Fin (q + 1)) k), coboundary k n (q + 1) f = 0 →
      ∃ g : MvPowerSeries (Fin q) k, coboundary k n q g = f) := by
  sorry

end OMA.S_mo_266636
