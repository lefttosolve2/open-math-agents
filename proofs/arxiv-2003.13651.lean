import OMAStatements.S_arxiv_2003_13651

open OMA.S_arxiv_2003_13651

namespace OMA.X_arxiv_2003_13651

lemma holds_of_agree {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S)
    (p : Formula C S) (w : W) (g h : ℕ → M.dom w)
    (ha : ∀ x ∈ p.free, g x = h x) : M.holds p w g ↔ M.holds p w h := by
  induction p generalizing w with
  | truth => rfl
  | atom r ts =>
    have he : (fun i => (ts i).elim g (M.const w)) = fun i => (ts i).elim h (M.const w) := by
      funext i
      cases ht : ts i with
      | inl x => exact ha x ⟨i, ht⟩
      | inr c => rfl
    simp only [Model.holds, he]
  | conj p q hp hq =>
    simp only [Model.holds]
    exact and_congr (hp w g h fun x hx => ha x (Or.inl hx))
      (hq w g h fun x hx => ha x (Or.inr hx))
  | diamond p ih =>
    simp only [Model.holds]
    apply exists_congr
    intro v
    apply exists_congr
    intro hv
    apply ih
    intro x hx
    exact Subtype.ext (congrArg (fun v : M.dom w => (v : D)) (ha x hx))
  | all y p ih =>
    simp only [Model.holds]
    apply forall_congr'
    intro d
    apply ih
    intro x hx
    by_cases hxy : x = y
    · simp [hxy]
    · rw [Function.update_of_ne hxy, Function.update_of_ne hxy]
      exact ha x ⟨hx, hxy⟩

end OMA.X_arxiv_2003_13651

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := by
  intro W D C S M w g h Γ p hgh hdis
  apply OMA.X_arxiv_2003_13651.holds_of_agree
  intro x hx
  apply hgh
  exact fun hΓ => Set.disjoint_left.mp hdis hx hΓ
