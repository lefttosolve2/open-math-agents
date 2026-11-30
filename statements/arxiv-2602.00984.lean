import Mathlib

/-!
# The commutator trace identity for the 4D ADHM equations

Noah Arbesfeld, Martijn Kool, and Woonam Lim,
*The geometry of Nekrasov's gauge origami theory*,
the commutator trace vanishing proved in Proposition 2.14, also credited there
to Kool–Rennemo, Lemma 3.1.
https://arxiv.org/abs/2602.00984

This is the displayed sum of traces of paired commutators in the volume basis
e₁ ∧ e₂ ∧ e₃ ∧ e₄. The complementary pairings 12|34, 13|24, and 14|23
have signs plus, minus, and plus, respectively.
-/

namespace OMA.S_arxiv_2602_00984

def commutator {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  X * Y - Y * X

theorem main : ∀ (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℂ),
    Matrix.trace (commutator A B * commutator C D) -
      Matrix.trace (commutator A C * commutator B D) +
      Matrix.trace (commutator A D * commutator B C) = 0 := by
  sorry

end OMA.S_arxiv_2602_00984
