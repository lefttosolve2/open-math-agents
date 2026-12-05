import OMAStatements.S_arxiv_2006_10539
import Mathlib

open OMA.S_arxiv_2006_10539

theorem OMA.aux_subst {W : Type*} {α : Type*} {κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (σ : α → Formula κ) :
    ∀ (A : Formula α) (w : W),
      (A.subst σ).truth R M w ↔ A.truth R (fun p w => (σ p).truth R M w) w := by
  intro A
  induction A with
  | atom p => intro w; exact Iff.rfl
  | bot => intro w; exact Iff.rfl
  | imp A B ihA ihB =>
    intro w
    simp only [Formula.subst, Formula.truth]
    rw [ihA, ihB]
  | box A ih =>
    intro w
    simp only [Formula.subst, Formula.truth]
    exact forall_congr' fun v => imp_congr_right fun _ => ih v

theorem OMA.aux_agree {W : Type*} {α : Type*} (R : W → W → Prop) (S : Set W)
    (hS : ∀ x y, x ∈ S → R x y → y ∈ S)
    (V V' : α → W → Prop) (h : ∀ p, ∀ x ∈ S, (V p x ↔ V' p x)) :
    ∀ (A : Formula α) (w : W), w ∈ S → (A.truth R V w ↔ A.truth R V' w) := by
  intro A
  induction A with
  | atom p => intro w hw; exact h p w hw
  | bot => intro w hw; exact Iff.rfl
  | imp A B ihA ihB =>
    intro w hw
    simp only [Formula.truth]
    rw [ihA w hw, ihB w hw]
  | box A ih =>
    intro w hw
    simp only [Formula.truth]
    exact forall_congr' fun v => imp_congr_right fun hv => ih v (hS w v hw hv)

theorem OMA.aux_def {W : Type*} {κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (definable : ∀ x, ∃ D : Formula κ, ∀ w, D.truth R M w ↔ w = x) (P : W → Prop) :
    ∀ S : Finset W, ∃ D : Formula κ, ∀ v, D.truth R M v ↔ (v ∈ S ∧ P v) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Formula.bot, fun v => by simp [Formula.truth]⟩
  | insert x S hx ih =>
    obtain ⟨D, hD⟩ := ih
    by_cases hP : P x
    · obtain ⟨Dx, hDx⟩ := definable x
      refine ⟨Formula.imp (Formula.imp Dx Formula.bot) D, fun v => ?_⟩
      simp only [Formula.truth, hD, hDx, Finset.mem_insert]
      by_cases hv : v = x
      · subst hv
        simp [hP]
      · simp [hv]
    · refine ⟨D, fun v => ?_⟩
      rw [hD, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h1 ▸ h2) hP
        · exact ⟨h1, h2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main := by
  intro W α κ R htrans M T agree finSucc definable
  ext A
  simp only [restrictedLogic, frameLogic, Set.mem_setOf_eq]
  constructor
  · intro h V w
    classical
    have hfin : ({v | v = w ∨ R w v} : Set W).Finite :=
      ((Set.finite_singleton w).union (finSucc w)).subset (by intro v hv; simpa using hv)
    have hclosed : ∀ x y, x ∈ ({v | v = w ∨ R w v} : Set W) → R x y →
        y ∈ ({v | v = w ∨ R w v} : Set W) := by
      intro x y hx hxy
      simp only [Set.mem_setOf_eq] at hx ⊢
      rcases hx with hx | hx
      · right
        rw [hx] at hxy
        exact hxy
      · right
        exact htrans hx hxy
    have hσ : ∀ p : α, ∃ D : Formula κ, ∀ v, D.truth R M v ↔ (v ∈ hfin.toFinset ∧ V p v) :=
      fun p => OMA.aux_def R M definable (V p) hfin.toFinset
    choose σ hσ using hσ
    have h1 := (agree (A.subst σ)).mp (h σ) w
    have h2 := (OMA.aux_subst R M σ A w).mp h1
    refine (OMA.aux_agree R _ hclosed _ V ?_ A w (Or.inl rfl)).mp h2
    intro p x hx
    change (σ p).truth R M x ↔ V p x
    rw [hσ p x, Set.Finite.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨hx, hh⟩⟩
  · intro h σ
    rw [agree]
    intro w
    exact (OMA.aux_subst R M σ A w).mpr (h _ w)
