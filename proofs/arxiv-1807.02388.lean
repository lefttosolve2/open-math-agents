import OMAStatements.S_arxiv_1807_02388
import Mathlib

/-!
Since `i ∈ X`, the decorated generator at `i` is `f i`. Iterating `x ↦ ⁅f i, x⁆` is additive
and commutes with scalars, and it commutes with the automorphism `θ` because `θ` fixes `f i`.
For `j ∈ X` the decorated generator is `f j`; otherwise it is `f j + γ • θ (f j)` and the two
facts give the formula.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02388.main := by
  intro I L _ _ X _ f θ γ i j hi hfix m _
  have hgi : OMA.S_arxiv_1807_02388.decoratedGenerator X f θ γ i = f i := by
    unfold OMA.S_arxiv_1807_02388.decoratedGenerator
    rw [dif_pos hi]
  have hlin : ∀ (k : ℕ) (x y : L) (c : ℂ),
      (fun z : L => ⁅f i, z⁆)^[k] (x + c • y)
        = (fun z : L => ⁅f i, z⁆)^[k] x + c • (fun z : L => ⁅f i, z⁆)^[k] y := by
    intro k
    induction k with
    | zero =>
      intro x y c
      rfl
    | succ k ih =>
      intro x y c
      simp only [Function.iterate_succ_apply', ih, lie_add, lie_smul]
  have hθ : ∀ (k : ℕ) (x : L),
      (fun z : L => ⁅f i, z⁆)^[k] (θ x) = θ ((fun z : L => ⁅f i, z⁆)^[k] x) := by
    intro k
    induction k with
    | zero =>
      intro x
      rfl
    | succ k ih =>
      intro x
      simp only [Function.iterate_succ_apply', ih, LieEquiv.map_lie, hfix]
  rw [hgi]
  by_cases hj : j ∈ X
  · rw [dif_pos hj]
    unfold OMA.S_arxiv_1807_02388.decoratedGenerator
    rw [dif_pos hj]
  · rw [dif_neg hj]
    unfold OMA.S_arxiv_1807_02388.decoratedGenerator
    rw [dif_neg hj, hlin, hθ]
