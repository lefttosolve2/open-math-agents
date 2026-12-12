import Mathlib

/-!
Formal statement of the physics problem sharp-quantum-bell-setting-bound:
Is the Bell locality setting bound sharp for quantum correlations?
https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound

Let $X, A, B \ge 2$ be integers and set $K = A^X - X(A - 1)$. Alice has settings $x \in [X]$ and
outcomes $a \in [A]$. Bob has settings $y \in [K]$ and outcomes $b \in [B]$, where
$[n] = \{1, \ldots, n\}$.

A behavior $p(a, b \mid x, y)$ is finite-dimensional quantum if there are positive integers
$d_A, d_B$, a positive semidefinite trace-one matrix $\rho$ on
$\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$, and positive semidefinite matrices $M_{a \mid x}$
and $N_{b \mid y}$ on the respective local spaces with $\sum_a M_{a \mid x} = I_{d_A}$ for each
$x$ and $\sum_b N_{b \mid y} = I_{d_B}$ for each $y$, such that
$$p(a, b \mid x, y) = \operatorname{Tr}\!\left[\rho (M_{a \mid x} \otimes N_{b \mid y})\right].$$

For a nonempty $S \subseteq [K]$, the restriction to Bob's settings in $S$ is local if there are
weights $w_{f, g} \ge 0$ summing to one over all pairs of deterministic response functions
$f : [X] \to [A]$ and $g : S \to [B]$, such that
$$p(a, b \mid x, y) = \sum_{f, g} w_{f, g}\,\mathbf{1}_{f(x) = a}\,\mathbf{1}_{g(y) = b}$$
for every $x, a, b$ and $y \in S$.

For every $X, A, B \ge 2$, does there exist a finite-dimensional quantum behavior that is nonlocal
on $S = [K]$ and local on $S = [K] \setminus \{y_0\}$ for every $y_0 \in [K]$? The local weights
may depend on the omitted setting $y_0$.

The body of `main` stays `sorry` for statement review. Written by @tarnhold.
-/

namespace OMA.Physics.sharp_quantum_bell_setting_bound

open scoped BigOperators ComplexOrder Matrix Kronecker

/-- The Bob setting bound $K = A^X - X(A - 1)$.
For $X, A \ge 2$, $A^X \ge X(A - 1) + 2$, so natural-number subtraction is exact and $K \ge 2$. -/
def settingBound (X A : ℕ) : ℕ :=
  A ^ X - X * (A - 1)

/-- A bipartite behavior $p(a, b \mid x, y)$ with $X$ Alice settings, $A$ Alice outcomes,
$Y$ Bob settings, and $B$ Bob outcomes. -/
abbrev Behavior (X A Y B : ℕ) :=
  Fin A → Fin B → Fin X → Fin Y → ℝ

/-- A density matrix is a positive semidefinite complex matrix of trace $1$. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A POVM on $\mathbb{C}^d$ with $O$ outcomes: positive semidefinite matrices summing to $I_d$. -/
def IsPOVM {d O : ℕ} (E : Fin O → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ o, (E o).PosSemidef) ∧ ∑ o : Fin O, E o = 1

/-- A behavior $p(a, b \mid x, y)$ is finite-dimensional quantum if there exist positive integers
$d_A, d_B$, a density matrix $\rho$ on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$, and local
POVM families $M_{a \mid x}$ on $\mathbb{C}^{d_A}$ and $N_{b \mid y}$ on $\mathbb{C}^{d_B}$
such that $p(a, b \mid x, y) = \operatorname{Tr}[\rho (M_{a \mid x} \otimes N_{b \mid y})]$. -/
def IsQuantum {X A Y B : ℕ} (p : Behavior X A Y B) : Prop :=
  ∃ (dA dB : ℕ), 0 < dA ∧ 0 < dB ∧
    ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Fin Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      IsDensityMatrix ρ ∧
      (∀ x, IsPOVM (M x)) ∧
      (∀ y, IsPOVM (N y)) ∧
      ∀ a b x y, (p a b x y : ℂ) = (ρ * (M x a ⊗ₖ N y b)).trace

/-- For a subset $S \subseteq [Y]$ of Bob's settings, the restriction of $p$ to Bob's settings in
$S$ is local if there exist nonnegative real weights $w_{f, g}$ summing to $1$ over all
deterministic response functions $f : [X] \to [A]$ and $g : S \to [B]$ such that
$p(a, b \mid x, y) = \sum_{f, g} w_{f, g}\,\mathbf{1}_{f(x) = a}\,\mathbf{1}_{g(y) = b}$
for every $x, a, b$ and $y \in S$. -/
def IsLocalOn {X A Y B : ℕ} (S : Finset (Fin Y)) (p : Behavior X A Y B) : Prop :=
  ∃ w : (Fin X → Fin A) → (S → Fin B) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧
    (∑ f : Fin X → Fin A, ∑ g : S → Fin B, w f g = 1) ∧
    ∀ (a : Fin A) (b : Fin B) (x : Fin X) (y : S),
      p a b x y.1 =
        ∑ f : Fin X → Fin A, ∑ g : S → Fin B,
          w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)

/-- Sharpness of the Bell locality setting bound for finite-dimensional quantum correlations:
for every $X, A, B \ge 2$ with $K = A^X - X(A - 1)$, there exists a finite-dimensional quantum
behavior $p(a, b \mid x, y)$ that is nonlocal on all $K$ Bob settings and becomes local on
$[K] \setminus \{y_0\}$ for every $y_0 \in [K]$. -/
theorem main :
    ∀ (X A B : ℕ), 2 ≤ X → 2 ≤ A → 2 ≤ B →
      ∃ p : Behavior X A (settingBound X A) B,
        IsQuantum p ∧
        ¬ IsLocalOn Finset.univ p ∧
        ∀ y₀ : Fin (settingBound X A), IsLocalOn (Finset.univ.erase y₀) p := by
  sorry

end OMA.Physics.sharp_quantum_bell_setting_bound
