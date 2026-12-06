import OMAStatements.S_arxiv_2003_13651
import Mathlib

open OMA.S_arxiv_2003_13651 in
theorem OMA.aux {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S) (p : Formula C S) :
    ∀ (w : W) (g h : ℕ → M.dom w), (∀ x ∈ p.free, g x = h x) →
      (M.holds p w g ↔ M.holds p w h) := by
  induction p with
  | truth => intro w g h _; exact Iff.rfl
  | atom r ts =>
    intro w g h H
    simp only [Model.holds]
    have : (fun i => (ts i).elim g (M.const w)) = (fun i => (ts i).elim h (M.const w)) := by
      funext i
      cases hts : ts i with
      | inl x => exact H x ⟨i, hts⟩
      | inr c => rfl
    rw [this]
  | conj p q ihp ihq =>
    intro w g h H
    simp only [Model.holds]
    exact and_congr (ihp w g h fun x hx => H x (Or.inl hx))
      (ihq w g h fun x hx => H x (Or.inr hx))
  | diamond p ih =>
    intro w g h H
    simp only [Model.holds]
    refine exists_congr fun v => exists_congr fun hv => ih v _ _ ?_
    intro x hx
    apply Subtype.ext
    simp only
    rw [H x hx]
  | all x p ih =>
    intro w g h H
    simp only [Model.holds]
    refine forall_congr' fun d => ih w _ _ ?_
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
      exact H y ⟨hy, hyx⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := by
  intro W D C S M w g h Γ p hΓ hd
  exact OMA.aux M p w g h fun x hx => hΓ x (Set.disjoint_left.1 hd hx)
