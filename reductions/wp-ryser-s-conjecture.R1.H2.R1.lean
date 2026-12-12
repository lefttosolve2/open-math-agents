import OMAReductions.R_wp_ryser_s_conjecture_R1
import Mathlib

-- Reduction wp-ryser-s-conjecture.R1.H2.R1 of step wp-ryser-s-conjecture.R1.H2
-- Credit: @para1lel

/-!
Transversals and matchings combine across components of the edge-intersection graph.
A part whose occupied vertices are few enough provides a transversal directly.
For the remaining connected families, separate the case of intersecting edges from
that of matching number at least two.
-/

namespace OMA.R_wp_ryser_s_conjecture_R1_H2_R1

open Finset

private theorem combine {V : Type} [DecidableEq V] {r : ℕ}
    {H A : Finset (Finset V)} {T₁ T₂ : Finset V} {M₁ M₂ : Finset (Finset V)}
    (hA : A ⊆ H) (hcross : ∀ e ∈ A, ∀ f ∈ H \ A, Disjoint e f)
    (hT₁ : ∀ e ∈ A, (e ∩ T₁).Nonempty) (hT₂ : ∀ e ∈ H \ A, (e ∩ T₂).Nonempty)
    (hM₁ : M₁ ⊆ A) (hM₂ : M₂ ⊆ H \ A)
    (hd₁ : ∀ e ∈ M₁, ∀ f ∈ M₁, e ≠ f → Disjoint e f)
    (hd₂ : ∀ e ∈ M₂, ∀ f ∈ M₂, e ≠ f → Disjoint e f)
    (hc₁ : T₁.card ≤ (r - 1) * M₁.card) (hc₂ : T₂.card ≤ (r - 1) * M₂.card) :
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
      ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card := by
  have hm : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun _ he hf =>
    (Finset.mem_sdiff.mp (hM₂ hf)).2 (hM₁ he)
  refine ⟨T₁ ∪ T₂, ?_, M₁ ∪ M₂, union_subset (hM₁.trans hA) (hM₂.trans sdiff_subset), ?_, ?_⟩
  · intro e he
    by_cases ha : e ∈ A
    · obtain ⟨v, hv⟩ := hT₁ e ha
      exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_left _ (mem_inter.mp hv).2⟩⟩
    · obtain ⟨v, hv⟩ := hT₂ e (mem_sdiff.mpr ⟨he, ha⟩)
      exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_right _ (mem_inter.mp hv).2⟩⟩
  · intro e he f hf hne
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact hd₁ e he f hf hne
    · exact hcross e (hM₁ he) f (hM₂ hf)
    · exact (hcross f (hM₁ hf) e (hM₂ he)).symm
    · exact hd₂ e he f hf hne
  · rw [card_union_of_disjoint hm, Nat.mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add hc₁ hc₂)

/-- In a nonempty intersecting family there is a transversal of size at most `r - 1`. -/
def H1 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)), H.Nonempty →
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
    (∀ e ∈ H, ∀ f ∈ H, e ≠ f → ¬ Disjoint e f) →
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧ T.card ≤ r - 1

/-- For the residual case the edge-intersection graph is connected, there are two
disjoint edges, and the occupied vertices in each part exceed the target bound. -/
def H2 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)),
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
    (∀ A ⊂ H, A.Nonempty → ∃ e ∈ A, ∃ f ∈ H \ A, ¬ Disjoint e f) →
    (∃ e ∈ H, ∃ f ∈ H, e ≠ f ∧ Disjoint e f) →
    (∀ (i : Fin r) (M : Finset (Finset V)), M ⊆ H →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) →
      (r - 1) * M.card < (H.biUnion fun e => e.filter fun v => part v = i).card) →
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
      ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card

theorem main : H1 → H2 → OMA.R_wp_ryser_s_conjecture_R1.H2 := by
  classical
  intro intersecting residual r hr V _ _ part H hpart _
  have solve (K : Finset (Finset V)) :
      (∀ e ∈ K, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
      ∃ T : Finset V, (∀ e ∈ K, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ K, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card := by
    refine K.strongInductionOn ?_
    intro K ih hp
    by_cases connected : ∀ A ⊂ K, A.Nonempty → ∃ e ∈ A, ∃ f ∈ K \ A, ¬ Disjoint e f
    · by_cases small : ∃ (i : Fin r) (M : Finset (Finset V)), M ⊆ K ∧
          (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
          (K.biUnion fun e => e.filter fun v => part v = i).card ≤ (r - 1) * M.card
      · obtain ⟨i, M, hMK, hd, hb⟩ := small
        refine ⟨_, ?_, M, hMK, hd, hb⟩
        intro e he
        obtain ⟨v, ⟨hve, hvi⟩, _⟩ := hp e he i
        exact ⟨v, mem_inter.mpr ⟨hve, mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hve, hvi⟩⟩⟩⟩
      · by_cases cross : ∃ e ∈ K, ∃ f ∈ K, e ≠ f ∧ Disjoint e f
        · apply residual r hr V part K hp connected cross
          intro i M hMK hd
          exact lt_of_not_ge fun h => small ⟨i, M, hMK, hd, h⟩
        · rcases K.eq_empty_or_nonempty with rfl | ⟨e, he⟩
          · simp
          · have hall : ∀ f ∈ K, ∀ g ∈ K, f ≠ g → ¬ Disjoint f g :=
              fun f hf g hg hne hd => cross ⟨f, hf, g, hg, hne, hd⟩
            obtain ⟨T, hT, hb⟩ := intersecting r hr V part K ⟨e, he⟩ hp hall
            refine ⟨T, hT, {e}, singleton_subset_iff.mpr he, ?_, by simpa using hb⟩
            intro f hf g hg hne
            exact (hne ((mem_singleton.mp hf).trans (mem_singleton.mp hg).symm)).elim
    · push_neg at connected
      obtain ⟨A, hAK, hA, hcross⟩ := connected
      have hsub := (Finset.ssubset_iff_subset_ne.mp hAK).1
      obtain ⟨T₁, hT₁, M₁, hM₁, hd₁, hc₁⟩ := ih A hAK fun e he => hp e (hsub he)
      obtain ⟨T₂, hT₂, M₂, hM₂, hd₂, hc₂⟩ :=
        ih (K \ A) (sdiff_ssubset hsub hA) fun e he => hp e (mem_sdiff.mp he).1
      exact combine hsub hcross hT₁ hT₂ hM₁ hM₂ hd₁ hd₂ hc₁ hc₂
  exact solve H hpart

end OMA.R_wp_ryser_s_conjecture_R1_H2_R1
