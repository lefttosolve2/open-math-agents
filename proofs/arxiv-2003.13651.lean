import OMAStatements.S_arxiv_2003_13651

open OMA.S_arxiv_2003_13651

private lemma holds_iff_of_eq {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S)
    (p : Formula C S) :
    ∀ (w : W) (g h : ℕ → M.dom w) (Γ : Set ℕ),
      (∀ x ∉ Γ, g x = h x) → Disjoint p.free Γ → (M.holds p w g ↔ M.holds p w h) := by
  induction p with
  | truth =>
    intro _ _ _ _ _ _
    exact Iff.rfl
  | atom r ts =>
    intro w g h Γ hgh hdisj
    simp only [Model.holds]
    have hfun : (fun i => (ts i).elim g (M.const w)) = (fun i => (ts i).elim h (M.const w)) := by
      funext i
      cases hti : ts i with
      | inl x =>
        simp only [Sum.elim_inl]
        have hx : x ∈ (Formula.atom r ts).free := ⟨i, hti⟩
        have hxnot : x ∉ Γ := Set.disjoint_left.1 hdisj hx
        exact hgh x hxnot
      | inr c =>
        simp only [Sum.elim_inr]
    rw [hfun]
  | conj p q ihp ihq =>
    intro w g h Γ hgh hdisj
    simp only [Formula.free, Set.disjoint_union_left] at hdisj
    exact and_congr (ihp w g h Γ hgh hdisj.1) (ihq w g h Γ hgh hdisj.2)
  | diamond p ihp =>
    intro w g h Γ hgh hdisj
    simp only [Model.holds]
    refine exists_congr fun v => exists_congr fun hv => ?_
    refine ihp v _ _ Γ ?_ hdisj
    intro x hx
    simp [hgh x hx]
  | all x p ihp =>
    intro w g h Γ hgh hdisj
    simp only [Model.holds]
    refine forall_congr' fun d => ?_
    refine ihp w (Function.update g x d) (Function.update h x d) (Γ \ {x}) ?_ ?_
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp
      · have hynot : y ∉ Γ := fun hΓ => hy ⟨hΓ, hyx⟩
        simp [Function.update, hyx, hgh y hynot]
    · rw [Set.disjoint_left]
      intro y hyp hyΓ
      have hyp' : y ∈ (Formula.all x p).free := ⟨hyp, hyΓ.2⟩
      exact Set.disjoint_left.1 hdisj hyp' hyΓ.1

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main :=
  fun M w g h Γ p hgh hdisj => holds_iff_of_eq M p w g h Γ hgh hdisj
