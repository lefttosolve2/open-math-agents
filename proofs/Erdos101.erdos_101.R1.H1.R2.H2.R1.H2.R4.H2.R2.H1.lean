import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R4.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R4.H2.R2
-- Credit: @joffewilliam
-- Induction on the set of (slot, point) pairs: while some pair is used by fewer than t lines,
-- delete those lines and the pair. There are 4 |S| pairs and t = δ |S| / 8.

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

namespace OMA.ScoutSlotPrune

lemma prune {α ι V : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq V]
    (v : α → ι → V) (t : ℝ) (ht : 0 ≤ t) (K : Finset (ι × V)) :
    ∀ E : Finset α, (∀ e ∈ E, ∀ i, (i, v e i) ∈ K) →
      ∃ E' ⊆ E, (E.card : ℝ) ≤ (E'.card : ℝ) + t * (K.card : ℝ) ∧
        ∀ e ∈ E', ∀ i, t ≤ ((E'.filter (fun f => v f i = v e i)).card : ℝ) := by
  induction K using Finset.strongInduction with
  | H K ih =>
    intro E hE
    by_cases hgood : ∀ e ∈ E, ∀ i, t ≤ ((E.filter (fun f => v f i = v e i)).card : ℝ)
    · refine ⟨E, Finset.Subset.refl E, ?_, hgood⟩
      have : 0 ≤ t * (K.card : ℝ) := mul_nonneg ht (Nat.cast_nonneg _)
      linarith
    · obtain ⟨e, he⟩ := not_forall.1 hgood
      obtain ⟨heE, he⟩ := Classical.not_imp.1 he
      obtain ⟨i, hi⟩ := not_forall.1 he
      have hlow : ((E.filter (fun f => v f i = v e i)).card : ℝ) < t := not_le.1 hi
      have hk : (i, v e i) ∈ K := hE e heE i
      have hE1 : ∀ f ∈ E.filter (fun f => ¬ v f i = v e i), ∀ j,
          (j, v f j) ∈ K.erase (i, v e i) := by
        intro f hf j
        obtain ⟨hfE, hne⟩ := Finset.mem_filter.1 hf
        refine Finset.mem_erase.2 ⟨fun h => ?_, hE f hfE j⟩
        obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ h
        subst h1
        exact hne h2
      obtain ⟨E', hsub, hloss, hdeg⟩ := ih _ (Finset.erase_ssubset hk) _ hE1
      refine ⟨E', hsub.trans (Finset.filter_subset _ _), ?_, hdeg⟩
      have hsplit : (E.filter (fun f => v f i = v e i)).card
          + (E.filter (fun f => ¬ v f i = v e i)).card = E.card :=
        Finset.card_filter_add_card_filter_not _
      have hsplit' : ((E.filter (fun f => v f i = v e i)).card : ℝ)
          + ((E.filter (fun f => ¬ v f i = v e i)).card : ℝ) = (E.card : ℝ) := by
        exact_mod_cast hsplit
      have hKc : ((K.erase (i, v e i)).card : ℝ) + 1 = (K.card : ℝ) := by
        exact_mod_cast Finset.card_erase_add_one hk
      have eq : t * (K.card : ℝ) = t * ((K.erase (i, v e i)).card : ℝ) + t := by
        rw [← hKc]
        ring
      linarith

end OMA.ScoutSlotPrune

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R2.H1 := by
  intro δ hδ S D pt hD hpt
  have ht : 0 ≤ (δ / 8) * (S.card : ℝ) := by positivity
  obtain ⟨D', hsub, hloss, hdeg⟩ := OMA.ScoutSlotPrune.prune (fun L i => pt L i)
    ((δ / 8) * (S.card : ℝ)) ht ((Finset.univ : Finset (Fin 4)) ×ˢ S) D
    (fun L hL i => Finset.mem_product.2 ⟨Finset.mem_univ _, hpt L hL i⟩)
  refine ⟨D', hsub, ?_, hdeg⟩
  have hc : (((Finset.univ : Finset (Fin 4)) ×ˢ S).card : ℝ) = 4 * (S.card : ℝ) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  rw [hc] at hloss
  have e : δ / 8 * (S.card : ℝ) * (4 * (S.card : ℝ)) = (δ / 2) * (S.card : ℝ) ^ 2 := by ring
  rw [e] at hloss
  linarith
