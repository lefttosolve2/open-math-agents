import OMAStatements.S_arxiv_2003_13651
import Mathlib

/-!
Induction on the formula, for all worlds, assignments and sets `Γ` at once. For an atom the two
assignments agree on every variable that occurs, since such a variable is free and so lies
outside `Γ`. Conjunction and the modality pass the hypotheses unchanged to the subformulas (for
the modality the two transported assignments still agree outside `Γ`). For a quantifier over
`x`, the two updated assignments agree outside `Γ \ {x}`, and the free variables of the body
avoid `Γ \ {x}` because those other than `x` are free in the quantified formula.
-/

open OMA.S_arxiv_2003_13651 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := by
  intro W D C S M w g h Γ p
  induction p generalizing w g h Γ with
  | truth =>
    intro _ _
    exact Iff.rfl
  | atom r ts =>
    intro hgh hd
    have e : (fun i => (ts i).elim g (M.const w)) = fun i => (ts i).elim h (M.const w) := by
      funext i
      show Sum.elim g (M.const w) (ts i) = Sum.elim h (M.const w) (ts i)
      cases hi : ts i with
      | inl x =>
        have hmem : x ∈ {y | ∃ j, ts j = Sum.inl y} := ⟨i, hi⟩
        exact hgh x fun hxΓ => Set.disjoint_left.mp hd hmem hxΓ
      | inr c => rfl
    exact iff_of_eq (congrArg (M.rel w r) e)
  | conj p q ihp ihq =>
    intro hgh hd
    have hd' : Disjoint (p.free ∪ q.free) Γ := hd
    rw [Set.disjoint_union_left] at hd'
    exact and_congr (ihp w g h Γ hgh hd'.1) (ihq w g h Γ hgh hd'.2)
  | diamond p ih =>
    intro hgh hd
    have hd' : Disjoint p.free Γ := hd
    show (∃ v, ∃ hv : M.access w v, M.holds p v (fun x => ⟨g x, M.included hv (g x).2⟩)) ↔
      (∃ v, ∃ hv : M.access w v, M.holds p v (fun x => ⟨h x, M.included hv (h x).2⟩))
    refine exists_congr fun v => exists_congr fun hv => ?_
    exact ih v _ _ Γ (fun x hx => Subtype.ext
      (show (g x).1 = (h x).1 from congrArg Subtype.val (hgh x hx))) hd'
  | all x p ih =>
    intro hgh hd
    have hd' : Disjoint (p.free \ {x}) Γ := hd
    show (∀ d, M.holds p w (Function.update g x d)) ↔
      (∀ d, M.holds p w (Function.update h x d))
    refine forall_congr' fun d => ?_
    refine ih w _ _ (Γ \ {x}) ?_ ?_
    · intro y hy
      by_cases hyx : y = x
      · rw [hyx, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
        exact hgh y fun hyΓ => hy ⟨hyΓ, hyx⟩
    · rw [Set.disjoint_left]
      intro y hy hyΓ
      exact Set.disjoint_left.mp hd' ⟨hy, hyΓ.2⟩ hyΓ.1
