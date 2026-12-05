import OMAStatements.S_mo_203469

namespace ZetaAux203469

open CategoryTheory
universe u v

theorem sol : ∀ (C : Type u) [Category.{v} C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
    [Epi f] [Mono f] [Epi g], ¬ Mono g → ∀ [Epi (f ≫ g)] [Mono (f ≫ g)],
    ∃ (T : C) (k : T ⟶ B), ¬ ∃ (P : C) (e : P ⟶ T) (a : P ⟶ A), Epi e ∧ e ≫ k = a ≫ f := by
  intro C _ A B D f g _ _ _ hg _ _
  by_contra hcon
  push_neg at hcon
  apply hg
  constructor
  intro X u v huv
  obtain ⟨P, e, a, he, hea⟩ := hcon X u
  obtain ⟨P', e', a', he', hea'⟩ := hcon P (e ≫ v)
  have h1 : e' ≫ a = a' := by
    rw [← cancel_mono (f ≫ g)]
    calc (e' ≫ a) ≫ f ≫ g = e' ≫ (a ≫ f) ≫ g := by simp
      _ = e' ≫ (e ≫ u) ≫ g := by rw [hea]
      _ = e' ≫ (e ≫ v) ≫ g := by simp [huv]
      _ = (a' ≫ f) ≫ g := by rw [← hea']; simp
      _ = a' ≫ f ≫ g := by simp
  have h2 : (e' ≫ e) ≫ u = (e' ≫ e) ≫ v := by
    calc (e' ≫ e) ≫ u = e' ≫ (e ≫ u) := by simp
      _ = e' ≫ a ≫ f := by rw [hea]
      _ = (e' ≫ a) ≫ f := by simp
      _ = a' ≫ f := by rw [h1]
      _ = e' ≫ e ≫ v := hea'.symm
      _ = (e' ≫ e) ≫ v := by simp
  haveI : Epi (e' ≫ e) := epi_comp _ _
  exact (cancel_epi (e' ≫ e)).mp h2

end ZetaAux203469

theorem OMA.solution : type_of% @OMA.S_mo_203469.main := ZetaAux203469.sol
