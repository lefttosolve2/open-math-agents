import OMAStatements.S_arxiv_2003_13651

namespace OMA.P_arxiv_2003_13651
open OMA.S_arxiv_2003_13651

theorem solution : ∀ {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S)
    (w : W) (g h : ℕ → M.dom w) (Γ : Set ℕ) (p : Formula C S),
    (∀ x ∉ Γ, g x = h x) → Disjoint p.free Γ → (M.holds p w g ↔ M.holds p w h) := by
  intro W D C S M w g h Γ p
  induction p generalizing w g h Γ with
  | truth =>
    intro _ _
    exact Iff.rfl
  | atom r ts =>
    intro hgh hdisj
    simp only [Model.holds]
    have hfun : (fun i => (ts i).elim g (M.const w)) = (fun i => (ts i).elim h (M.const w)) := by
      funext i
      cases hti : ts i with
      | inl x =>
        simp only [Sum.elim_inl]
        refine hgh x fun hx => ?_
        exact hdisj.le_bot ⟨⟨i, hti⟩, hx⟩
      | inr c => rfl
    rw [hfun]
  | conj p q ihp ihq =>
    intro hgh hdisj
    simp only [Formula.free, Set.disjoint_union_left] at hdisj
    exact and_congr (ihp w g h Γ hgh hdisj.1) (ihq w g h Γ hgh hdisj.2)
  | diamond p ih =>
    intro hgh hdisj
    refine exists_congr fun v => exists_congr fun hacc => ?_
    exact ih v _ _ Γ (fun x hx => Subtype.ext (congrArg (fun a : M.dom w => a.1) (hgh x hx))) hdisj
  | all x p ih =>
    intro hgh hdisj
    refine forall_congr' fun d => ?_
    refine ih w (Function.update g x d) (Function.update h x d) (Γ \ {x}) ?_ ?_
    · intro y hy
      by_cases hyx : y = x
      · subst hyx
        simp only [Function.update_self]
      · have hyΓ : y ∉ Γ := fun hΓ => hy ⟨hΓ, hyx⟩
        simp only [Function.update_of_ne hyx, hgh y hyΓ]
    · rw [Set.disjoint_left]
      intro y hyp hyΓ
      exact hdisj.le_bot ⟨⟨hyp, hyΓ.2⟩, hyΓ.1⟩

end OMA.P_arxiv_2003_13651

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := OMA.P_arxiv_2003_13651.solution
