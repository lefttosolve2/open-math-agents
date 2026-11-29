import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R2.H3.R3
-- Credit: @wilchesjose
-- Each line of A through p carries exactly three points of S other than p, and two distinct
-- lines through p share no point other than p. So the 3 * (number of such lines) points are
-- distinct points of S other than p. The no-five-collinear hypothesis is not needed.

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R2_H3_R3.H1 := by
  classical
  intro S _ A hA p hp
  -- A line of A through p and through another point x is the line spanned by p and x.
  have key : ∀ L ∈ A, ∀ x : EuclideanSpace ℝ (Fin 2), p ∈ L → x ∈ L → x ≠ p →
      L = affineSpan ℝ {p, x} := by
    intro L hLA x hpL hxL hxp
    obtain ⟨⟨a, _, b, _, _, rfl⟩, -⟩ := hA L hLA
    apply le_antisymm
    · have hcol : Collinear ℝ ({p, x, a, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
        collinear_insert_insert_of_mem_affineSpan_pair hpL hxL
      have ha' : a ∈ affineSpan ℝ ({p, x} : Set (EuclideanSpace ℝ (Fin 2))) :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm hxp)
      have hb' : b ∈ affineSpan ℝ ({p, x} : Set (EuclideanSpace ℝ (Fin 2))) :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm hxp)
      exact affineSpan_pair_le_of_mem_of_mem ha' hb'
    · exact affineSpan_pair_le_of_mem_of_mem hpL hxL
  -- The points of S on L other than p.
  let T : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun L => (S.filter (fun x => x ∈ L)).erase p
  have hcard : ∀ L ∈ A.filter (fun L => p ∈ L), (T L).card = 3 := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    obtain ⟨-, h4⟩ := hA L hLA
    have hset : ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))) =
        ((S.filter (fun x => x ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      simp [and_comm]
    rw [hset, Set.ncard_coe_finset] at h4
    have hpmem : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
    show ((S.filter (fun x => x ∈ L)).erase p).card = 3
    rw [Finset.card_erase_of_mem hpmem, h4]
  have hdisj : ((A.filter (fun L => p ∈ L) : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) :
      Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint T := by
    intro L hL L' hL' hne
    have hLm := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
    have hLm' := Finset.mem_filter.mp (Finset.mem_coe.mp hL')
    show Disjoint (T L) (T L')
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hx1 := Finset.mem_erase.mp hx
    have hx2 := Finset.mem_erase.mp hx'
    have hxL : x ∈ L := (Finset.mem_filter.mp hx1.2).2
    have hxL' : x ∈ L' := (Finset.mem_filter.mp hx2.2).2
    exact hne ((key L hLm.1 x hLm.2 hxL hx1.1).trans (key L' hLm'.1 x hLm'.2 hxL' hx1.1).symm)
  have hsub : (A.filter (fun L => p ∈ L)).biUnion T ⊆ S.erase p := by
    intro x hx
    obtain ⟨L, _, hxT⟩ := Finset.mem_biUnion.mp hx
    have hx1 := Finset.mem_erase.mp hxT
    exact Finset.mem_erase.mpr ⟨hx1.1, (Finset.mem_filter.mp hx1.2).1⟩
  have h1 : ((A.filter (fun L => p ∈ L)).biUnion T).card = 3 * (A.filter (fun L => p ∈ L)).card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have h2 := Finset.card_le_card hsub
  rw [h1, Finset.card_erase_of_mem hp] at h2
  have h3 : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega
