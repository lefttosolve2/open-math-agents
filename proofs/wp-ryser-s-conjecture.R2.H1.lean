import OMAReductions.R_wp_ryser_s_conjecture_R2
import Mathlib

-- READY step wp-ryser-s-conjecture.R2.H1 | PR 101033 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3ryser

theorem H1 : ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)), H.card ≤ r - 1 →
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card := by
  intro r hr V _ _ part H hH hpart
  have hne : ∀ e ∈ H, ∃ v, v ∈ e := by
    intro e he
    obtain ⟨v, ⟨hv, _⟩, _⟩ := hpart e he ⟨0, by omega⟩
    exact ⟨v, hv⟩
  choose f hf using hne
  refine ⟨H.attach.image (fun e => f e.1 e.2), ?_, ?_⟩
  · intro e he
    exact ⟨f e he, Finset.mem_inter.mpr ⟨hf e he,
      Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩⟩⟩
  · have hT : (H.attach.image (fun e => f e.1 e.2)).card ≤ H.card :=
      (Finset.card_image_le).trans (by simp)
    rcases H.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
    · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      subst h0
      simp
    · refine ⟨{e0}, Finset.singleton_subset_iff.mpr he0, ?_, ?_⟩
      · intro e he g hg hne
        rw [Finset.mem_singleton] at he hg
        exact absurd (he.trans hg.symm) hne
      · rw [Finset.card_singleton, mul_one]
        omega

end LB3ryser

theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R2.H1 := LB3ryser.H1
