import OMAReductions.R_Green69_green_69_R3
import Mathlib

/-!
Greedy deletion. While some point p of the current set B has fewer than c = (δ/6)|A|
partners q (pairs pq with a third point of B on line pq), delete it. Deleting p destroys
at most 3·deg(p) ordered triple pairs: the pairs (p, q), the pairs (q, p), and the pairs
(x, y) whose only third point was p; the last ones are injective in x, since x, p, y are
collinear and two choices of y would give a second third point. Each deletion costs less
than 3c, so at most 3c|A| = (δ/2)|A|² pairs are lost in total, and every remaining point
has degree at least c.
-/

namespace OMA.P_Green69_green_69_R3_H2
open scoped Classical

noncomputable def nb (B : Finset (ℝ × ℝ)) (p : ℝ × ℝ) : Finset (ℝ × ℝ) :=
  B.filter (fun q => p ≠ q ∧ ∃ z ∈ B, z ≠ p ∧ z ≠ q ∧ z ∈ line[ℝ, p, q])

noncomputable def S (B : Finset (ℝ × ℝ)) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (B ×ˢ B).filter (fun pq => pq.1 ≠ pq.2 ∧ ∃ z ∈ B, z ≠ pq.1 ∧ z ≠ pq.2 ∧ z ∈ line[ℝ, pq.1, pq.2])

lemma pairs_eq (B : Finset (ℝ × ℝ)) : Green69.numPairsWithThird B = (S B).card := by
  unfold Green69.numPairsWithThird S
  congr 1

lemma del (B : Finset (ℝ × ℝ)) (p : ℝ × ℝ) (hp : p ∈ B) :
    (S B).card ≤ (S (B.erase p)).card + 3 * (nb B p).card := by
  let X1 := (nb B p).image (fun q => (p, q))
  let X2 := (nb B p).image (fun q => (q, p))
  let X3 := (S B).filter (fun pq => pq.1 ≠ p ∧ pq.2 ≠ p ∧ pq ∉ S (B.erase p))
  have hsub : S B ⊆ S (B.erase p) ∪ X1 ∪ X2 ∪ X3 := by
    intro pq hpq
    have hpq' := hpq
    simp only [S, Finset.mem_filter, Finset.mem_product] at hpq'
    obtain ⟨⟨h1, h2⟩, hne, z, hz, hz1, hz2, hzl⟩ := hpq'
    by_cases ha : pq.1 = p
    · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨pq.2, ?_, ?_⟩
      · simp only [nb, Finset.mem_filter]
        refine ⟨h2, ha ▸ hne, z, hz, ha ▸ hz1, hz2, ha ▸ hzl⟩
      · exact Prod.ext ha.symm rfl
    by_cases hb : pq.2 = p
    · apply Finset.mem_union_left; apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨pq.1, ?_, ?_⟩
      · simp only [nb, Finset.mem_filter]
        refine ⟨h1, fun h => hne (h ▸ hb).symm, z, hz, hb ▸ hz2, hz1, ?_⟩
        rw [AffineSubspace.affineSpan_pair_comm, ← hb]
        exact hzl
      · exact Prod.ext rfl hb.symm
    by_cases hc : pq ∈ S (B.erase p)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpq, ha, hb, hc⟩)
  have hX3 : X3.card ≤ (nb B p).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro pq hpq
      simp only [X3, Finset.coe_filter, Set.mem_ofPred_eq] at hpq
      obtain ⟨hS, ha, hb, hc⟩ := hpq
      simp only [S, Finset.mem_filter, Finset.mem_product] at hS
      obtain ⟨⟨h1, h2⟩, hne, z, hz, hz1, hz2, hzl⟩ := hS
      have hzp : z = p := by
        by_contra hzp
        apply hc
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
        exact ⟨⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩, hne, z, ⟨hzp, hz⟩, hz1, hz2, hzl⟩
      subst hzp
      simp only [Finset.coe_filter, nb, Set.mem_ofPred_eq]
      refine ⟨h1, fun h => ha h.symm, pq.2, h2, hb, fun h => hne h.symm, ?_⟩
      have hcol := collinear_insert_of_mem_affineSpan_pair hzl
      exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (fun h => ha h.symm)
    · intro a ha b hb hab
      simp only [X3, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      obtain ⟨haS, haa, hab', hac⟩ := ha
      obtain ⟨hbS, hba, hbb, hbc⟩ := hb
      simp only [S, Finset.mem_filter, Finset.mem_product] at haS hbS
      obtain ⟨⟨ha1, ha2⟩, hane, za, hza, hza1, hza2, hzal⟩ := haS
      obtain ⟨⟨hb1, hb2⟩, hbne, zb, hzb, hzb1, hzb2, hzbl⟩ := hbS
      -- the only third point is p
      have only : ∀ (x y : ℝ × ℝ), x ∈ B → y ∈ B → x ≠ p → y ≠ p → x ≠ y →
          (x, y) ∉ S (B.erase p) → ∀ z ∈ B, z ≠ x → z ≠ y → z ∈ line[ℝ, x, y] → z = p := by
        intro x y hx hy hxp hyp hxy hS z hz hzx hzy hzl
        by_contra hzp
        apply hS
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
        exact ⟨⟨⟨hxp, hx⟩, ⟨hyp, hy⟩⟩, hxy, z, ⟨hzp, hz⟩, hzx, hzy, hzl⟩
      have hpa : p ∈ line[ℝ, a.1, a.2] := by
        have := only a.1 a.2 ha1 ha2 haa hab' hane hac za hza hza1 hza2 hzal
        rw [← this]; exact hzal
      have hpb : p ∈ line[ℝ, b.1, b.2] := by
        have := only b.1 b.2 hb1 hb2 hba hbb hbne hbc zb hzb hzb1 hzb2 hzbl
        rw [← this]; exact hzbl
      rw [hab] at hpa
      -- b.2 ∈ line[a.1, p] ⊆ line[a.1, a.2]
      have hb2l : b.2 ∈ line[ℝ, b.1, p] :=
        (collinear_insert_of_mem_affineSpan_pair hpb).mem_affineSpan_of_mem_of_ne
          (by simp) (by simp) (by simp) (fun h => hba h)
      have hle : line[ℝ, b.1, p] ≤ line[ℝ, b.1, a.2] :=
        affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _) hpa
      have hb2in : b.2 ∈ line[ℝ, b.1, a.2] := hle hb2l
      by_contra hne'
      have h2ne : b.2 ≠ a.2 := by
        intro h; apply hne'; exact Prod.ext hab (h.symm)
      have := only a.1 a.2 ha1 ha2 haa hab' hane hac b.2 hb2 (by rw [hab]; exact fun h => hbne h.symm) h2ne
        (by rw [hab]; exact hb2in)
      exact hbb this
  calc (S B).card ≤ (S (B.erase p) ∪ X1 ∪ X2 ∪ X3).card := Finset.card_le_card hsub
    _ ≤ (S (B.erase p) ∪ X1 ∪ X2).card + X3.card := Finset.card_union_le _ _
    _ ≤ (S (B.erase p) ∪ X1).card + X2.card + X3.card := by
        gcongr; exact Finset.card_union_le _ _
    _ ≤ (S (B.erase p)).card + X1.card + X2.card + X3.card := by
        gcongr; exact Finset.card_union_le _ _
    _ ≤ (S (B.erase p)).card + (nb B p).card + (nb B p).card + (nb B p).card := by
        gcongr
        · exact Finset.card_image_le
        · exact Finset.card_image_le
    _ = (S (B.erase p)).card + 3 * (nb B p).card := by ring

lemma core (c : ℝ) : ∀ n : ℕ, ∀ B : Finset (ℝ × ℝ), B.card = n →
    ∃ C ⊆ B, ((S B).card : ℝ) - 3 * c * ((B.card : ℝ) - C.card) ≤ (S C).card ∧
      ∀ p ∈ C, c ≤ ((nb C p).card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hB
    by_cases hall : ∀ p ∈ B, c ≤ ((nb B p).card : ℝ)
    · exact ⟨B, subset_rfl, by simp, hall⟩
    push Not at hall
    obtain ⟨p, hp, hlt⟩ := hall
    have hcard := Finset.card_erase_add_one hp
    obtain ⟨C, hCsub, hC, hCdeg⟩ := ih (B.erase p).card (by omega) (B.erase p) rfl
    refine ⟨C, hCsub.trans (Finset.erase_subset _ _), ?_, hCdeg⟩
    have hdel := del B p hp
    have hdel' : ((S B).card : ℝ) ≤ (S (B.erase p)).card + 3 * (nb B p).card := by
      exact_mod_cast hdel
    have hcard' : ((B.card : ℕ) : ℝ) = (B.erase p).card + 1 := by
      rw [← hcard]; push_cast; ring
    rw [hcard']
    linarith

theorem extract : OMA.R_Green69_green_69_R3.H2 := by
  intro δ hδ A hA
  obtain ⟨C, hCA, hC, hCdeg⟩ := core ((δ / 6) * A.card) A.card A rfl
  refine ⟨C, hCA, ?_, ?_⟩
  · rw [pairs_eq] at hA ⊢
    have h3 : 0 ≤ δ * (A.card : ℝ) * C.card := by positivity
    linarith
  · intro p hp
    exact hCdeg p hp
end OMA.P_Green69_green_69_R3_H2

theorem OMA.solution : OMA.R_Green69_green_69_R3.H2 :=
  OMA.P_Green69_green_69_R3_H2.extract
