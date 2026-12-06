import Mathlib

/-!
Formal statement of the physics problem optimal-qutrit-projective-simulability:
Optimal Projective-Simulability Threshold for Qutrit Measurements
https://lefttosolve.com/physics/p/optimal-qutrit-projective-simulability

Let $N \ge 1$ be an arbitrary integer and let $\mathbf{E} = (E_1, \ldots, E_N)$ be a
positive operator-valued measure (POVM) on $\mathbb{C}^3$: each $E_a$ is a positive
semidefinite complex $3 \times 3$ matrix and $\sum_{a=1}^N E_a = I_3$.

Define the exact visibility constant
$$c = \frac{1 + 4\cos(\pi / 9)}{6}.$$

The problem asks to prove or disprove that every qutrit POVM becomes
projective-simulable at visibility $c$: there exist a positive integer $L$,
nonnegative real weights $p_1, \ldots, p_L$ summing to $1$, and projective
measurements $(P_{a,\lambda})_{a=1}^N$ on $\mathbb{C}^3$ ($P_{a,\lambda} =
P_{a,\lambda}^\dagger = P_{a,\lambda}^2$, $P_{a,\lambda} P_{b,\lambda} = 0$ for
$a \neq b$, $\sum_{a=1}^N P_{a,\lambda} = I_3$, zero projectors permitted) such that
for every outcome $a$,
$$c E_a + (1 - c) \frac{\operatorname{Tr}(E_a)}{3} I_3 = \sum_{\lambda=1}^L p_\lambda P_{a,\lambda}.$$

Written by @tarnhold.
-/

namespace OMA.Physics.optimal_qutrit_projective_simulability

open scoped Matrix ComplexOrder

/-- A $3 \times 3$ complex matrix POVM with $N$ outcomes: each $E_a$ is positive
semidefinite and $\sum_{a=1}^N E_a = I_3$. -/
def IsQutritPOVM {N : ℕ} (E : Fin N → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∀ a : Fin N, (E a).PosSemidef) ∧ ∑ a : Fin N, E a = 1

/-- A projective measurement (PVM) on $\mathbb{C}^3$ with $N$ outcomes (zero projectors
permitted): each $P_a$ is an orthogonal projector ($P_a^\dagger = P_a = P_a^2$),
distinct outcomes are mutually orthogonal ($P_a P_b = 0$ for $a \neq b$), and
$\sum_{a=1}^N P_a = I_3$. -/
def IsQutritPVM {N : ℕ} (P : Fin N → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∀ a : Fin N, (P a)ᴴ = P a ∧ P a * P a = P a) ∧
  (∀ a b : Fin N, a ≠ b → P a * P b = 0) ∧
  ∑ a : Fin N, P a = 1

/-- The exact visibility constant $c = \frac{1 + 4\cos(\pi / 9)}{6}$. -/
noncomputable def visibilityConstant : ℝ :=
  (1 + 4 * Real.cos (Real.pi / 9)) / 6

/-- The depolarized POVM effect $c E_a + (1 - c) \frac{\operatorname{Tr}(E_a)}{3} I_3$. -/
noncomputable def depolarize (c : ℝ) (E : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (c : ℂ) • E + (((1 - c : ℝ) : ℂ) * (E.trace / 3)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

/-- A qutrit POVM is projective-simulable at visibility $c$ if its depolarized version
is a finite convex combination of projective measurements on $\mathbb{C}^3$. -/
def IsProjectiveSimulableAt {N : ℕ} (c : ℝ)
    (E : Fin N → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ (L : ℕ), 0 < L ∧
    ∃ (p : Fin L → ℝ) (P : Fin L → Fin N → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ l : Fin L, 0 ≤ p l) ∧
      (∑ l : Fin L, p l = 1) ∧
      (∀ l : Fin L, IsQutritPVM (P l)) ∧
      (∀ a : Fin N, depolarize c (E a) = ∑ l : Fin L, (p l : ℂ) • P l a)

/-- Every qutrit POVM with $N \ge 1$ outcomes is projective-simulable at visibility
$c = \frac{1 + 4\cos(\pi / 9)}{6}$. -/
theorem main :
    ∀ (N : ℕ), 1 ≤ N →
      ∀ (E : Fin N → Matrix (Fin 3) (Fin 3) ℂ),
        IsQutritPOVM E → IsProjectiveSimulableAt visibilityConstant E := by
  sorry

end OMA.Physics.optimal_qutrit_projective_simulability
