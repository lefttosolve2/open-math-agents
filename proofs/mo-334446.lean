import OMAStatements.S_mo_334446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334446.main := by
  intro f₁ f₂ hf
  constructor
  · rintro ⟨g, h0, h1, hm, hg⟩ S
    exact ⟨g, h0, h1, hm.monotoneOn _, fun x _ => hg x⟩
  · intro h
    classical
    let C : Finset unitInterval → Set (unitInterval → unitInterval) := fun S =>
      {g | g 0 = 0 ∧ g 1 = 1 ∧ MonotoneOn g (S : Set unitInterval) ∧ ∀ x ∈ S, f₂ (g x) = f₁ x}
    have hcl : ∀ S, IsClosed (C S) := by
      intro S
      have e : C S = ({g | g 0 = 0} ∩ {g | g 1 = 1}) ∩
          ((⋂ x ∈ S, ⋂ y ∈ S, {g : unitInterval → unitInterval | x ≤ y → g x ≤ g y}) ∩
            (⋂ x ∈ S, {g : unitInterval → unitInterval | f₂ (g x) = f₁ x})) := by
        ext g
        simp only [C, MonotoneOn, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_coe]
        tauto
      rw [e]
      refine ((isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_eq (continuous_apply 1) continuous_const)).inter (IsClosed.inter ?_ ?_)
      · refine isClosed_biInter fun x _ => isClosed_biInter fun y _ => ?_
        by_cases hxy : x ≤ y
        · simpa [hxy] using isClosed_le (continuous_apply x) (continuous_apply y)
        · simp [hxy]
      · exact isClosed_biInter fun x _ =>
          isClosed_eq (hf.comp (continuous_apply x)) continuous_const
    have hdir : Directed (· ⊇ ·) C := by
      intro S T
      refine ⟨S ∪ T, ?_, ?_⟩
      · rintro g ⟨h0, h1, hm, hg⟩
        exact ⟨h0, h1, hm.mono (by simp), fun x hx => hg x (Finset.mem_union_left _ hx)⟩
      · rintro g ⟨h0, h1, hm, hg⟩
        exact ⟨h0, h1, hm.mono (by simp), fun x hx => hg x (Finset.mem_union_right _ hx)⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir
      (fun S => h S) (fun S => (hcl S).isCompact) hcl
    rw [Set.mem_iInter] at hg
    refine ⟨g, (hg ∅).1, (hg ∅).2.1, ?_, fun x => (hg {x}).2.2.2 x (by simp)⟩
    intro x y hxy
    exact (hg {x, y}).2.2.1 (by simp) (by simp) hxy
