import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H2_R1

open EuclideanGeometry Finset
open scoped Classical

private lemma finrank_direction_affineSpan_pair {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    Module.finrank ℝ (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

private lemma affineSpan_pair_eq_of_mem {a b p q : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))))
    (hq : q ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))) :
    affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hle : affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ≤
      affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hdir_le : (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction ≤
      (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction :=
    AffineSubspace.direction_le hle
  have hdir_eq : (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction =
      (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction := by
    apply Submodule.eq_of_le_of_finrank_eq hdir_le
    rw [finrank_direction_affineSpan_pair hpq, finrank_direction_affineSpan_pair hab]
  have hp_span : p ∈ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_affineSpan ℝ _ (by simp)
  ext x
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp_span,
      ← AffineSubspace.vsub_right_mem_direction_iff_mem hp, hdir_eq]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H2_R1.H1 := by
  intro S D hD
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hPcard : ∀ L ∈ D, (P L).card = 12 := by
    intro L hL
    have h4 : ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard = 4 :=
      (hD L hL).2
    have hset : (↑(S.filter (fun p => p ∈ L)) : Set (EuclideanSpace ℝ (Fin 2))) =
        (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      simp [and_comm]
    have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, hset, h4]
    simp [P, Finset.offDiag_card, hcard4]
  have hPsub : ∀ L ∈ D, P L ⊆ S.offDiag := by
    intro L _ x hx
    rcases Finset.mem_offDiag.mp hx with ⟨h1, h2, hne⟩
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
  have hdisj : Set.PairwiseDisjoint (D : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) P := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (P L₁) (P L₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_offDiag.mp hx₁ with ⟨h1a, h1b, hxy⟩
    rcases Finset.mem_offDiag.mp hx₂ with ⟨h2a, h2b, _⟩
    obtain ⟨a₁, _, b₁, _, hab₁, rfl⟩ := (hD L₁ hL₁).1
    obtain ⟨a₂, _, b₂, _, hab₂, rfl⟩ := (hD L₂ hL₂).1
    have e1 := affineSpan_pair_eq_of_mem hab₁ hxy (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h1b).2
    have e2 := affineSpan_pair_eq_of_mem hab₂ hxy (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h2b).2
    exact hne (e1.symm.trans e2)
  calc
    12 * D.card = ∑ _L ∈ D, 12 := by simp [mul_comm]
    _ = ∑ L ∈ D, (P L).card := Finset.sum_congr rfl fun L hL => (hPcard L hL).symm
    _ = (D.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card (Finset.biUnion_subset.mpr hPsub)
    _ = S.card * (S.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
