import Mathlib

/-!
# When is a Function a Flow

Source: https://mathoverflow.net/questions/479212
Credit: @bufoproover

Let `f : ℝ^d → ℝ^d` be continuous and injective. Is there a way to verify
whether `f` is the time-one map of a time-homogeneous ODE? That is, does
there exist a globally Lipschitz, time-independent vector field
`V : ℝ^d → ℝ^d` whose solutions satisfy `Φ(0, x) = x`,
`∂ₜΦ(t, x) = V(Φ(t, x))`, and `f(x) = Φ(1, x)`?

The dimension `d` ranges over the natural numbers, with coordinates indexed
by `Fin d` and the Euclidean norm. The initial and time-one conditions
hold for every `x`, and the derivative is taken in real time at every
`t : ℝ`, with the same vector field for all initial points.

Here a way to verify means an exact criterion, not necessarily a finite
decision procedure. The criterion is that there are common bounds `L`
and `B` such that, for every natural number `N`, some natural number
`n > N` admits a self-map `g` whose `n`-fold composition is `f`.
The map `W(x) = n • (g(x) - x)`, with `n` viewed as a real scalar,
must be globally `L`-Lipschitz and satisfy `‖W(0)‖ ≤ B`. The roots
at different orders need not be compatible.
-/

namespace OMA.S_mo_479212

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsTimeOneMap {d : ℕ} (f : E d → E d) : Prop :=
  ∃ (V : E d → E d) (K : NNReal) (Φ : ℝ → E d → E d),
    LipschitzWith K V ∧
      ∀ x : E d,
        Φ 0 x = x ∧
          (∀ t : ℝ, HasDerivAt (fun s : ℝ => Φ s x) (V (Φ t x)) t) ∧
          f x = Φ 1 x

theorem main :
    ∀ (d : ℕ) (f : E d → E d), Continuous f → Function.Injective f →
      (IsTimeOneMap f ↔
        ∃ (L : NNReal) (B : ℝ), ∀ N : ℕ,
          ∃ (n : ℕ) (g : E d → E d),
            N < n ∧ Nat.iterate g n = f ∧
              (let W : E d → E d := fun x => (n : ℝ) • (g x - x)
               LipschitzWith L W ∧ ‖W 0‖ ≤ B)) := by
  sorry

end OMA.S_mo_479212
