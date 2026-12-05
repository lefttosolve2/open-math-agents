import OMAStatements.S_arxiv_2006_10539

open OMA.S_arxiv_2006_10539

namespace RestrictedRealizations

/- Finite unions of definable singletons are definable using implication and falsity. -/
private theorem finiteDef {W κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (h : ∀ x, ∃ D : Formula κ, ∀ w, D.truth R M w ↔ w=x) (S : Finset W) :
    ∃ D : Formula κ, ∀ w, D.truth R M w ↔ w ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨.bot, by simp [Formula.truth]⟩
  | @insert x s _ ih =>
    obtain ⟨P,hP⟩ := h x
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨.imp (.imp P .bot) Q, ?_⟩
    intro w
    simp only [Formula.truth, hP, hQ, Finset.mem_insert]
    tauto

/- Modal induction needs agreement only on a successor-closed cone. -/
private theorem evalSubst {W α κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (V : α → W → Prop) (σ : α → Formula κ) (C : Set W)
    (closed : ∀ x ∈ C, ∀ y, R x y → y ∈ C)
    (atoms : ∀ p x, x ∈ C → ((σ p).truth R M x ↔ V p x)) (A : Formula α) :
    ∀ x ∈ C, (A.subst σ).truth R M x ↔ A.truth R V x := by
  induction A with
  | atom p => exact atoms p
  | bot => exact fun _ _ => Iff.rfl
  | imp A B ha hb =>
    intro x hx
    exact imp_congr (ha x hx) (hb x hx)
  | box A ih =>
    intro x hx
    exact forall_congr' fun y => forall_congr' fun h => ih y (closed x hx y h)

theorem result : type_of% @OMA.S_arxiv_2006_10539.main := by
  classical
  intro W α κ R trans M T agree finiteSucc defPt
  ext A
  constructor
  · intro hA V w
    let C := insert w {v | R w v}
    have hc : C.Finite := (finiteSucc w).insert w
    have hcl : ∀ x ∈ C, ∀ y, R x y → y ∈ C := by
      intro x hx y hxy
      rcases hx with h | h
      · subst x
        exact Or.inr hxy
      · exact Or.inr (trans h hxy)
    have hrep (p : α) : ∃ D : Formula κ, ∀ x ∈ C, D.truth R M x ↔ V p x := by
      obtain ⟨D,hD⟩ := finiteDef R M defPt (hc.toFinset.filter (V p))
      exact ⟨D, fun x hx => by simpa only [Finset.mem_filter, hc.mem_toFinset, hx, true_and] using hD x⟩
    choose σ hσ using hrep
    exact (evalSubst R M V σ C hcl hσ A w (Or.inl rfl)).mp ((agree _).mp (hA σ) w)
  · intro hA σ
    apply (agree _).mpr
    intro w
    let V := fun p x => (σ p).truth R M x
    exact (evalSubst R M V σ Set.univ (by simp) (by intros; rfl) A w (Set.mem_univ _)).mpr
      (hA V w)

end RestrictedRealizations

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main := RestrictedRealizations.result
