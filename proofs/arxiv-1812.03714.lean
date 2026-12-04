import OMAStatements.S_arxiv_1812_03714
import Mathlib

def opus43T : Type := Bool

instance : Fintype opus43T := inferInstanceAs (Fintype Bool)

instance opus43PO : PartialOrder opus43T where
  le a b := a = b
  le_refl a := rfl
  le_trans a b c h1 h2 := h1.trans h2
  le_antisymm a b h1 _ := h1

theorem opus43_le (a b : opus43T) : a ≤ b ↔ a = b := Iff.rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro h
  have H := h opus43T
  have hR : ∀ f g : opus43T, (∃ j, IsLUB ({f, g} : Set opus43T) j) ∨
      upperBounds ({f, g} : Set opus43T) = ∅ := by
    intro f g
    by_cases hfg : f = g
    · subst hfg
      left
      refine ⟨f, ?_, ?_⟩
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hx
        rw [opus43_le]; exact hx
      · intro u hu
        exact hu (Set.mem_insert f _)
    · right
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hu
      have h1 : f ≤ u := hu (Set.mem_insert f _)
      have h2 : g ≤ u := hu (Set.mem_insert_of_mem f rfl)
      rw [opus43_le] at h1 h2
      exact hfg (h1.trans h2.symm)
  obtain ⟨m, hm, _⟩ := H.mpr hR (show opus43T from true) (show opus43T from false)
  have h1 : m = (show opus43T from true) := hm (Set.mem_insert _ _)
  have h2 : m = (show opus43T from false) := hm (Set.mem_insert_of_mem _ rfl)
  exact Bool.noConfusion (h1.symm.trans h2)
