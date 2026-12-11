import Mathlib

/-!
Formal statement of the physics problem two-ququint-maximal-stabilizer-entropy:
Exact maximum stabilizer Rényi entropy of two ququints
https://lefttosolve.com/physics/p/two-ququint-maximal-stabilizer-entropy

Let $F = \mathbb{Z}/5\mathbb{Z}$ and $\omega = e^{2\pi i/5}$. A pure state of two five-level
systems is a function $\psi : F^2 \to \mathbb{C}$ with $\sum_{x \in F^2} |\psi(x)|^2 = 1$.
For $u, v \in F^2$, the two-particle Weyl operator $W_{u,v}$ acts on the computational basis by
$W_{u,v}|x\rangle = \omega^{v \cdot x} |x + u\rangle$, with dot product and addition modulo $5$.

The stabilizer purity is
$$P(\psi) = \frac{1}{25} \sum_{u, v \in F^2}
  \left|\sum_{x \in F^2} \overline{\psi(x + u)}\,\omega^{v \cdot x} \psi(x)\right|^4.$$

Does $P(\psi) \ge 49/625$ hold for every normalized pure state $\psi$?

Written by @0jz.
-/

namespace OMA.Physics.two_ququint_maximal_stabilizer_entropy

/-- Primitive fifth root of unity $\omega = e^{2\pi i / 5}$. -/
noncomputable def omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

/-- Dot product on $(\mathbb{Z}/5\mathbb{Z})^2$ modulo $5$. -/
def dot (v x : ZMod 5 × ZMod 5) : ZMod 5 :=
  v.1 * x.1 + v.2 * x.2

/-- A pure state $\psi : (\mathbb{Z}/5\mathbb{Z})^2 \to \mathbb{C}$ is normalized if
$\sum_{x \in F^2} |\psi(x)|^2 = 1$. -/
def IsNormalized (ψ : ZMod 5 × ZMod 5 → ℂ) : Prop :=
  ∑ x : ZMod 5 × ZMod 5, Complex.normSq (ψ x) = 1

/-- The stabilizer purity
$P(\psi) = \frac{1}{25} \sum_{u, v \in F^2}
  \left|\sum_{x \in F^2} \overline{\psi(x + u)}\,\omega^{v \cdot x} \psi(x)\right|^4$. -/
noncomputable def stabilizerPurity (ψ : ZMod 5 × ZMod 5 → ℂ) : ℝ :=
  (1 / 25 : ℝ) * ∑ u : ZMod 5 × ZMod 5, ∑ v : ZMod 5 × ZMod 5,
    (Complex.normSq (∑ x : ZMod 5 × ZMod 5,
      starRingEnd ℂ (ψ (x + u)) * omega ^ (dot v x).val * ψ x)) ^ 2

/-- Does $P(\psi) \ge 49/625$ hold for every normalized two-ququint pure state $\psi$? -/
theorem main :
    ∀ ψ : ZMod 5 × ZMod 5 → ℂ,
      IsNormalized ψ → (49 / 625 : ℝ) ≤ stabilizerPurity ψ := by
  sorry

end OMA.Physics.two_ququint_maximal_stabilizer_entropy
