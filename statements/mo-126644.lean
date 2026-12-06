import Mathlib

/-! # Find a lower bound for a pre-invariant Fol(L(F_m), X_m)
https://mathoverflow.net/questions/126644

Coordinate Hilbert-Schmidt formulation: the range basis gives the projection
kernel P, of squared Hilbert-Schmidt norm k. Simultaneous left translation
of the two kernel indices is unitary conjugation (here by the inverse shift).
The squared distance to this translate is twice the difference between k and
the squared Hilbert-Schmidt norm of the compression. -/
namespace OMA.S_mo_126644

abbrev G (m : ℕ) := FreeGroup (Fin m)
abbrev D (m : ℕ) := G m × G m

def shift {m : ℕ} (l : Fin m) : D m ≃ D m :=
  (Equiv.mulLeft (FreeGroup.of l)).prodCongr (Equiv.mulLeft (FreeGroup.of l))

noncomputable def kernel {m k : ℕ} (v : Fin k → G m → ℂ) (x : D m) : ℂ :=
  ∑ i, v i x.1 * star (v i x.2)

def Q (m : ℕ) (ε : ℝ) : Prop := 0 < ε ∧ ∃ (k : ℕ) (v : Fin k → G m → ℂ),
  0 < k ∧ (∀ i j, HasSum (fun g => star (v i g) * v j g) (if i = j then 1 else 0)) ∧
  HasSum (fun x => ‖kernel v x‖ ^ 2) (k : ℝ) ∧
  (∀ l, Summable (fun x => ‖kernel v x - kernel v (shift l x)‖ ^ 2) ∧
    (∑' x, ‖kernel v x - kernel v (shift l x)‖ ^ 2) ≤ (k : ℝ) * ε ^ 2) ∧
  (∀ l : Fin m, ‖∑ i, ∑' g, star (v i (FreeGroup.of l * g)) * v i g‖ ≤ (k : ℝ) * ε)

theorem main : ∀ m : ℕ, 2 ≤ m →
  Real.sqrt (((m : ℝ) - 3 / 2) / (3 * m)) ∈ lowerBounds {ε | Q m ε} := by sorry

end OMA.S_mo_126644
