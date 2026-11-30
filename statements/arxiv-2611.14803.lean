import Mathlib

/-!
# Scaling rational delta triples
Victor N. Schvöllner, Lemma 3.2(1): scaling all coordinates by a positive integer
is a bijection between rational delta triples for n and for k²n and preserves
z/y. The bound z < sqrt(n) is expressed equivalently by z² < n, as z > 0.
Source: https://arxiv.org/abs/2611.14803, Lemma 3.2(1).
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_14803

def triple (n x y z : ℚ) : Prop :=
  0 < x ∧ x < y ∧ y ≤ z ∧ z^2 < n ∧ n/x-x = (n/y-y)+(n/z-z)

def scale (k : ℚ) (p : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (k*p.1, k*p.2.1, k*p.2.2)

def triples (n : ℚ) : Set (ℚ × ℚ × ℚ) :=
  {p | triple n p.1 p.2.1 p.2.2}

theorem main : ∀ (n k : ℕ) (hk : 0 < k),
    Set.BijOn (scale k) (triples n) (triples ((k:ℚ)^2 * n)) ∧
    ∀ p ∈ triples n, (scale k p).2.2 / (scale k p).2.1 = p.2.2 / p.2.1 := by sorry

end OMA.S_arxiv_2611_14803
