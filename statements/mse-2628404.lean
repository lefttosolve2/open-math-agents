import Mathlib

/-!
# σ ↦ (σ(p) σ(q)) σ is a bijection of Sₙ

The question: for fixed `p < q` in `{1, …, n}`, show that `φ(σ) = (σ(p) σ(q)) σ` is a bijection of `Sₙ`. Here `p`, `q` are any two points of `Fin n`. The map is an involution: `φ(σ)` sends `p` to `σ(q)` and `q` to `σ(p)`, so `φ(φ(σ)) = (σ(q) σ(p))(σ(p) σ(q)) σ = σ`.

Source: https://math.stackexchange.com/questions/2628404
-/

namespace OMA.S_mse_2628404

theorem main : ∀ (n : ℕ) (p q : Fin n), Function.Bijective (fun σ : Equiv.Perm (Fin n) => Equiv.swap (σ p) (σ q) * σ) := by
  sorry

end OMA.S_mse_2628404
