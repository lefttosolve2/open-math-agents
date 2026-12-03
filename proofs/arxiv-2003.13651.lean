import OMAStatements.S_arxiv_2003_13651

namespace OMAAux2003

open OMA.S_arxiv_2003_13651

theorem coin {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S) (p : Formula C S) :
    ∀ (w : W) (g h : ℕ → M.dom w) (Γ : Set ℕ), (∀ x ∉ Γ, g x = h x) →
      Disjoint p.free Γ → (M.holds p w g ↔ M.holds p w h) := by
  induction p with
  | truth => intros; exact Iff.rfl
  | @atom n r ts =>
    intro w g h Γ hgh hd
    simp only [Model.holds]
    have : (fun i => (ts i).elim g (M.const w)) = (fun i => (ts i).elim h (M.const w)) := by
      funext i
      cases hti : ts i with
      | inl x =>
        simp only [Sum.elim_inl]
        exact hgh x (fun hx => Set.disjoint_left.1 hd (show x ∈ (Formula.atom r ts).free from
          ⟨i, hti⟩) hx)
      | inr c => rfl
    rw [this]
  | conj p q ihp ihq =>
    intro w g h Γ hgh hd
    simp only [Model.holds]
    simp only [Formula.free, Set.disjoint_union_left] at hd
    rw [ihp w g h Γ hgh hd.1, ihq w g h Γ hgh hd.2]
  | diamond p ih =>
    intro w g h Γ hgh hd
    simp only [Model.holds]
    simp only [Formula.free] at hd
    exact exists_congr (fun v => exists_congr (fun hv => ih v _ _ Γ
      (fun x hx => Subtype.ext (by simp only [hgh x hx])) hd))
  | all x p ih =>
    intro w g h Γ hgh hd
    simp only [Model.holds]
    simp only [Formula.free] at hd
    refine forall_congr' (fun d => ih w _ _ (Γ \ {x}) ?_ ?_)
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
        exact hgh y (fun hyΓ => hy ⟨hyΓ, hyx⟩)
    · rw [Set.disjoint_left]
      intro y hyp hyΓ
      exact Set.disjoint_left.1 hd ⟨hyp, hyΓ.2⟩ hyΓ.1

end OMAAux2003

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := by
  intro W D C S M w g h Γ p hgh hd
  exact OMAAux2003.coin M p w g h Γ hgh hd
