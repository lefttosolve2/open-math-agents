import OMAStatements.S_arxiv_2003_13651

open OMA.S_arxiv_2003_13651

private theorem holds_congr {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S)
    (p : Formula C S) (w : W) (g h : ℕ → M.dom w)
    (agree : ∀ x ∈ p.free, g x = h x) : M.holds p w g ↔ M.holds p w h := by
  induction p generalizing w with
  | truth => rfl
  | atom r ts =>
    have ht : (fun i => (ts i).elim g (M.const w)) =
        (fun i => (ts i).elim h (M.const w)) := by
      funext i
      cases hi : ts i with
      | inl x => exact agree x ⟨i, hi⟩
      | inr c => rfl
    simp only [Model.holds, ht]
  | conj p q ihp ihq =>
    exact (ihp w g h (fun x hx => agree x (Or.inl hx))).and
      (ihq w g h (fun x hx => agree x (Or.inr hx)))
  | diamond p ih =>
    simp only [Model.holds]
    refine exists_congr fun v => exists_congr fun hv => ih v _ _ ?_
    intro x hx
    exact Subtype.ext (congrArg (fun a : M.dom w => (a : D)) (agree x hx))
  | all x p ih =>
    simp only [Model.holds]
    refine forall_congr' fun d => ih w _ _ ?_
    intro y hy
    by_cases hyx : y = x
    · subst y
      simp
    · simpa only [Function.update_of_ne hyx] using agree y ⟨hy, hyx⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := by
  intro W D C S M w g h Γ p agree disjoint
  exact holds_congr M p w g h fun x hx => agree x fun hΓ =>
    Set.disjoint_left.mp disjoint hx hΓ
