import OMAStatements.S_mo_334446
import Mathlib

open unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_334446.main := by
  classical
  intro f₁ f₂ hf₂
  constructor
  · rintro ⟨g, h0, h1, hm, hg⟩ S
    exact ⟨g, h0, h1, hm.monotoneOn _, fun x _ => hg x⟩
  · intro H
    let C : Finset I → Set (I → I) := fun S =>
      {g | g 0 = 0} ∩ {g | g 1 = 1} ∩
        (⋂ x ∈ S, ⋂ y ∈ S, {g : I → I | x ≤ y → g x ≤ g y}) ∩
        (⋂ x ∈ S, {g : I → I | f₂ (g x) = f₁ x})
    have hmem : ∀ S g, g ∈ C S ↔ (g 0 = 0 ∧ g 1 = 1 ∧ (∀ x ∈ S, ∀ y ∈ S, x ≤ y → g x ≤ g y) ∧
        ∀ x ∈ S, f₂ (g x) = f₁ x) := by
      intro S g
      simp only [C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, and_assoc]
    have hcl : ∀ S, IsClosed (C S) := by
      intro S
      refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
      · exact isClosed_eq (continuous_apply 0) continuous_const
      · exact isClosed_eq (continuous_apply 1) continuous_const
      · refine isClosed_biInter fun x _ => isClosed_biInter fun y _ => ?_
        by_cases hxy : x ≤ y
        · simp only [hxy, true_implies]
          exact isClosed_le (continuous_apply x) (continuous_apply y)
        · simp only [hxy, false_implies, Set.setOf_true]
          exact isClosed_univ
      · exact isClosed_biInter fun x _ => isClosed_eq (hf₂.comp (continuous_apply x)) continuous_const
    have hmono : ∀ S T : Finset I, S ⊆ T → C T ⊆ C S := by
      intro S T hST g hg
      rw [hmem] at hg ⊢
      obtain ⟨a, b, c, d⟩ := hg
      exact ⟨a, b, fun x hx y hy => c x (hST hx) y (hST hy), fun x hx => d x (hST hx)⟩
    have hne : ∀ S, (C S).Nonempty := by
      intro S
      obtain ⟨g, h0, h1, hm, hg⟩ := H S
      exact ⟨g, (hmem S g).2 ⟨h0, h1, fun x hx y hy hxy => hm hx hy hxy, hg⟩⟩
    have hdir : Directed (· ⊇ ·) C := by
      intro S T
      exact ⟨S ∪ T, hmono S (S ∪ T) Finset.subset_union_left,
        hmono T (S ∪ T) Finset.subset_union_right⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
      (fun S => (hcl S).isCompact) hcl
    rw [Set.mem_iInter] at hg
    refine ⟨g, ((hmem ∅ g).1 (hg ∅)).1, ((hmem ∅ g).1 (hg ∅)).2.1, ?_, ?_⟩
    · intro x y hxy
      have := ((hmem {x, y} g).1 (hg {x, y})).2.2.1
      exact this x (by simp) y (by simp) hxy
    · intro x
      exact ((hmem {x} g).1 (hg {x})).2.2.2 x (by simp)
