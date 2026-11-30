import Mathlib

/-!
# A maximal monotone differential inclusion need not admit a continuous selection

https://mathoverflow.net/questions/218345

The question asks for a continuous selection realizing a trajectory. The answer
proposes maximal monotonicity of the negative of the inclusion field and gives
an almost-everywhere least-norm formula. Here we test whether that hypothesis
also suffices for the requested continuity, even with almost-everywhere agreement.
-/

open Set MeasureTheory

namespace OMA.S_mo_218345

def GraphMonotone {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → Set H) : Prop :=
  ∀ x y u v, u ∈ A x → v ∈ A y → 0 ≤ inner ℝ (x - y) (u - v)

def GraphMaximalMonotone {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → Set H) : Prop :=
  GraphMonotone A ∧
    ∀ B : H → Set H, GraphMonotone B → (∀ x, A x ⊆ B x) → ∀ x, B x ⊆ A x

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (A : H → Set H), GraphMaximalMonotone A →
      ∀ (x : ℝ → H), (A (x 0)).Nonempty →
        (∀ T > 0, AbsolutelyContinuousOnInterval x 0 T) →
        (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∃ v ∈ A (x t), HasDerivAt x (-v) t) →
        ∃ F : H → H, ContinuousOn F {p | (A p).Nonempty} ∧
          (∀ p, (A p).Nonempty → -F p ∈ A p) ∧
          (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt x (F (x t)) t) := by
  sorry

end OMA.S_mo_218345
