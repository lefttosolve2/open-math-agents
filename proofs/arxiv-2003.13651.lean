import OMAStatements.S_arxiv_2003_13651
import Mathlib

namespace Ax200313651

open OMA.S_arxiv_2003_13651

theorem coincide {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S) (p : Formula C S) :
    ∀ (w : W) (g h : ℕ → M.dom w) (Γ : Set ℕ),
      (∀ x ∉ Γ, g x = h x) → Disjoint p.free Γ → (M.holds p w g ↔ M.holds p w h) := by
  induction p with
  | truth =>
    intro w g h Γ _ _
    exact Iff.rfl
  | atom r ts =>
    intro w g h Γ hgh hdis
    have heq : (fun i => (ts i).elim g (M.const w)) = (fun i => (ts i).elim h (M.const w)) := by
      funext i
      rcases hts : ts i with x | c
      · have hx : x ∈ (Formula.atom r ts : Formula C S).free := ⟨i, hts⟩
        have hxΓ : x ∉ Γ := fun hΓ => (Set.disjoint_left.mp hdis) hx hΓ
        show g x = h x
        exact hgh x hxΓ
      · rfl
    show M.rel w r (fun i => (ts i).elim g (M.const w)) ↔ M.rel w r (fun i => (ts i).elim h (M.const w))
    rw [heq]
  | conj p q ihp ihq =>
    intro w g h Γ hgh hdis
    have hp : Disjoint p.free Γ := Set.disjoint_of_subset_left Set.subset_union_left hdis
    have hq : Disjoint q.free Γ := Set.disjoint_of_subset_left Set.subset_union_right hdis
    show (M.holds p w g ∧ M.holds q w g) ↔ (M.holds p w h ∧ M.holds q w h)
    rw [ihp w g h Γ hgh hp, ihq w g h Γ hgh hq]
  | diamond p ih =>
    intro w g h Γ hgh hdis
    show (∃ v, ∃ hv : M.access w v, M.holds p v (fun x => ⟨g x, M.included hv (g x).2⟩))
      ↔ (∃ v, ∃ hv : M.access w v, M.holds p v (fun x => ⟨h x, M.included hv (h x).2⟩))
    have key : ∀ v (hv : M.access w v),
        (M.holds p v (fun x => ⟨g x, M.included hv (g x).2⟩)
          ↔ M.holds p v (fun x => ⟨h x, M.included hv (h x).2⟩)) := by
      intro v hv
      apply ih v _ _ Γ _ hdis
      intro x hx
      apply Subtype.ext
      show ((g x : M.dom w) : D) = ((h x : M.dom w) : D)
      rw [hgh x hx]
    constructor
    · rintro ⟨v, hv, hp⟩
      exact ⟨v, hv, (key v hv).mp hp⟩
    · rintro ⟨v, hv, hp⟩
      exact ⟨v, hv, (key v hv).mpr hp⟩
  | all x p ih =>
    intro w g h Γ hgh hdis
    show (∀ d, M.holds p w (Function.update g x d)) ↔ (∀ d, M.holds p w (Function.update h x d))
    have key : ∀ d, (M.holds p w (Function.update g x d) ↔ M.holds p w (Function.update h x d)) := by
      intro d
      apply ih w _ _ (Γ \ {x})
      · intro y hy
        by_cases hyx : y = x
        · subst hyx
          simp
        · have hyΓ : y ∉ Γ := fun hΓ => hy ⟨hΓ, hyx⟩
          rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
          exact hgh y hyΓ
      · rw [Set.disjoint_left]
        intro y hy hyΓ
        exact (Set.disjoint_left.mp hdis) ⟨hy, hyΓ.2⟩ hyΓ.1
    constructor
    · intro hall d
      exact (key d).mp (hall d)
    · intro hall d
      exact (key d).mpr (hall d)

end Ax200313651

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := fun M w g h Γ p hgh hdis => Ax200313651.coincide M p w g h Γ hgh hdis
