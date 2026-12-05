import OMAStatements.S_mo_334446
open OMA.S_mo_334446
namespace OMAAux_S_mo_334446

theorem main_aux : ∀ (f₁ f₂ : unitInterval → ℝ), Continuous f₂ →
    ((∃ g : unitInterval → unitInterval,
      g 0 = 0 ∧ g 1 = 1 ∧ Monotone g ∧ ∀ x, f₂ (g x) = f₁ x) ↔
    (∀ S : Finset unitInterval, ∃ g : unitInterval → unitInterval,
      g 0 = 0 ∧ g 1 = 1 ∧ MonotoneOn g (S : Set unitInterval) ∧
        ∀ x ∈ S, f₂ (g x) = f₁ x))  := by
  intro f₁ f₂ hf
  constructor
  · rintro ⟨g, h0, h1, hm, h⟩ S
    exact ⟨g, h0, h1, hm.monotoneOn _, fun x _ => h x⟩
  · intro h
    let C : Finset unitInterval → Set (unitInterval → unitInterval) := fun S =>
      {g | g 0 = 0 ∧ g 1 = 1 ∧ (∀ x ∈ S, ∀ y ∈ S, x ≤ y → g x ≤ g y) ∧ ∀ x ∈ S, f₂ (g x) = f₁ x}
    have closed : ∀ S, IsClosed (C S) := by
      intro S
      have e : C S = {g | g 0 = 0} ∩ {g | g 1 = 1} ∩
          (⋂ x ∈ S, ⋂ y ∈ S, ⋂ _ : x ≤ y, {g : unitInterval → unitInterval | g x ≤ g y}) ∩
          ⋂ x ∈ S, {g : unitInterval → unitInterval | f₂ (g x) = f₁ x} := by
        ext g
        simp only [C, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
      rw [e]
      refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_
      · exact isClosed_eq (continuous_apply _) continuous_const
      · exact isClosed_eq (continuous_apply _) continuous_const
      · exact isClosed_biInter fun x _ => isClosed_biInter fun y _ => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply _) (continuous_apply _)
      · exact isClosed_biInter fun x _ => isClosed_eq (hf.comp (continuous_apply _)) continuous_const
    have anti : ∀ S T : Finset unitInterval, S ⊆ T → C T ⊆ C S := fun S T hst g hg =>
      ⟨hg.1, hg.2.1, fun x hx y hy => hg.2.2.1 x (hst hx) y (hst hy), fun x hx => hg.2.2.2 x (hst hx)⟩
    have ne : (⋂ S, C S).Nonempty := by
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C ?_ ?_ (fun S => (closed S).isCompact) closed
      · intro S T
        exact ⟨S ∪ T, anti _ _ Finset.subset_union_left, anti _ _ Finset.subset_union_right⟩
      · intro S
        obtain ⟨g, h0, h1, hm, he⟩ := h S
        exact ⟨g, h0, h1, fun x hx y hy hxy => hm hx hy hxy, he⟩
    obtain ⟨g, hg⟩ := ne
    rw [Set.mem_iInter] at hg
    refine ⟨g, (hg ∅).1, (hg ∅).2.1, fun x y hxy => ?_, fun x => ?_⟩
    · exact (hg {x, y}).2.2.1 x (by simp) y (by simp) hxy
    · exact (hg {x}).2.2.2 x (by simp)
end OMAAux_S_mo_334446

theorem OMA.solution : type_of% @OMA.S_mo_334446.main := by exact @OMAAux_S_mo_334446.main_aux
