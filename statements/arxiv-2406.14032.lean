import Mathlib

/-! Luis Cruz and Sergiy Koshkin, *Can the quadratrix truly square the circle?*
(arXiv:2406.14032), Question 1 and Theorem 2. -/

namespace OMA.S_arxiv_2406_14032

/-- The numbers constructible from a unit segment with a straightedge, compass,
right anglesector and reverse right anglesector, by Theorem 2. Each constructor
is one allowed finite step. -/
inductive Constructible : ℝ → Prop where
  | one : Constructible 1
  | add {x y : ℝ} : Constructible x → Constructible y → Constructible (x + y)
  | sub {x y : ℝ} : Constructible x → Constructible y → Constructible (x - y)
  | mul {x y : ℝ} : Constructible x → Constructible y → Constructible (x * y)
  | div {x y : ℝ} : Constructible x → Constructible y → y ≠ 0 → Constructible (x / y)
  | sqrt {x : ℝ} : Constructible x → 0 < x → Constructible (Real.sqrt x)
  | angle {x : ℝ} : Constructible x → Constructible (Real.sin (Real.pi * x))
  | reverseAngle {x : ℝ} : Constructible x → |x| ≤ 1 →
      Constructible (Real.arcsin x / Real.pi)

/-- The proposed negative answer to Question 1, without assuming Schanuel's
conjecture. A square of area π can be constructed exactly when π can. -/
theorem main : ¬ Constructible Real.pi := by
  sorry

end OMA.S_arxiv_2406_14032
