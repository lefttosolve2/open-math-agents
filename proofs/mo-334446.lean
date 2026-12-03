import OMAStatements.S_mo_334446
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactness.Compact

theorem OMA.solution : type_of% @OMA.S_mo_334446.main := by
  intro f₁ f₂ h₂
  constructor
  · rintro ⟨g, h₀, h₁, hmono, hEq⟩ S
    exact ⟨g, h₀, h₁, hmono.monotoneOn _, fun x _ => hEq x⟩
  · intro localSol
    classical
    let D (S : Finset unitInterval) : Set (unitInterval → unitInterval) :=
      {g | g 0 = 0 ∧ g 1 = 1 ∧ MonotoneOn g (S : Set unitInterval) ∧
        ∀ x ∈ S, f₂ (g x) = f₁ x}
    have closed (S : Finset unitInterval) : IsClosed (D S) := by
      change IsClosed ({g : unitInterval → unitInterval | g 0 = 0} ∩
        ({g | g 1 = 1} ∩ ({g | MonotoneOn g (S : Set unitInterval)} ∩
          {g | ∀ x ∈ S, f₂ (g x) = f₁ x})))
      refine (isClosed_eq (continuous_apply 0) continuous_const).inter
        ((isClosed_eq (continuous_apply 1) continuous_const).inter (IsClosed.inter ?_ ?_))
      · change IsClosed {g : unitInterval → unitInterval |
          ∀ x ∈ S, ∀ y ∈ S, x ≤ y → g x ≤ g y}
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y =>
          isClosed_iInter fun _ => isClosed_iInter fun _ =>
            isClosed_le (continuous_apply x) (continuous_apply y)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_iInter fun _ =>
          isClosed_eq (h₂.comp (continuous_apply x)) continuous_const
    have anti : Antitone D := by
      intro S T hST g hg
      exact ⟨hg.1, hg.2.1, hg.2.2.1.mono (Finset.coe_subset.mpr hST),
        fun x hx => hg.2.2.2 x (hST hx)⟩
    have directed : Directed (· ⊇ ·) D := by
      intro S T
      exact ⟨S ∪ T, anti Finset.subset_union_left, anti Finset.subset_union_right⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D
      directed localSol (fun S => (closed S).isCompact) closed
    have inPart (S : Finset unitInterval) : g ∈ D S := Set.mem_iInter.mp hg S
    refine ⟨g, (inPart ∅).1, (inPart ∅).2.1, ?_, ?_⟩
    · intro x y hxy
      exact (inPart {x, y}).2.2.1 (by simp) (by simp) hxy
    · intro x
      exact (inPart {x}).2.2.2 x (by simp)
