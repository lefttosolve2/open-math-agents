import OMAStatements.S_arxiv_2003_13651

/-!
Semantic free-variable coincidence, the whole formal root arxiv-2003.13651.

Source: Ana de Almeida Borges and Joost J. Joosten, "Quantified Reflection
Calculus with one modality", Remark 4.5, Advances in Modal Logic 13 (2020),
13-32; https://doi.org/10.48550/arXiv.2003.13651.
Proceedings publication verified; peer-review status not independently checked.
Canonical statement and definitions: @unbowedgod, PR #140254.
Uses: #140254 (definitions only).

Own proof code: structural induction proves the stronger coincidence lemma
for agreement on every free variable. Diamond transports preserve agreement;
both quantifier assignments are updated at the same variable/value. The exact
root follows from disjointness. No external proof code is copied. This proves
the selected semantic lemma, not arithmetic completeness of QRC1.
-/

namespace OMA.Logic200313651

open OMA.S_arxiv_2003_13651

lemma coincidence {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S)
    (p : Formula C S) : ∀ (w : W) (g h : ℕ → M.dom w),
      (∀ i ∈ p.free, g i = h i) → (M.holds p w g ↔ M.holds p w h) := by
  induction p with
  | truth => intro w g h he; rfl
  | atom r ts =>
    intro w g h he
    simp only [Model.holds]
    have hargs : (fun i => (ts i).elim g (M.const w)) =
        (fun i => (ts i).elim h (M.const w)) := by
      funext i
      cases hti : ts i with
      | inl z => simpa only [hti, Sum.elim_inl] using he z ⟨i, hti⟩
      | inr c => simp only [hti, Sum.elim_inr]
    rw [hargs]
  | conj p q ihp ihq =>
    intro w g h he
    exact and_congr (ihp w g h (fun i hi => he i (Or.inl hi)))
      (ihq w g h (fun i hi => he i (Or.inr hi)))
  | diamond p ih =>
    intro w g h he
    simp only [Model.holds]
    apply exists_congr
    intro v
    apply exists_congr
    intro access
    apply ih
    intro i hi
    apply Subtype.ext
    change (g i : D) = (h i : D)
    exact congrArg (fun z : M.dom w => (z : D)) (he i hi)
  | all z p ih =>
    intro w g h he
    simp only [Model.holds]
    apply forall_congr'
    intro d
    apply ih
    intro i hi
    by_cases hiz : i = z
    · subst i
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hiz]
      exact he i ⟨hi, by simpa using hiz⟩

end OMA.Logic200313651

open OMA.S_arxiv_2003_13651

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := by
  intro W D C S M w g h Γ p he hd
  apply OMA.Logic200313651.coincidence M p w g h
  intro i hi
  apply he i
  intro hg
  exact Set.disjoint_left.mp hd hi hg
