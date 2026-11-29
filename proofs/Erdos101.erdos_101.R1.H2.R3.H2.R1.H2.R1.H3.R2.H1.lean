import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H3.R2
-- Credit: @trnorga
-- Double counting: a four-point line of S carries 4*3 ordered pairs of distinct points of S, and two
-- distinct lines share no such pair, while S itself has S.card * (S.card - 1) of them.

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2.H1 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2.H1
  intro S D hD
  -- two distinct points of a line of D determine that line
  have hline : ∀ L ∈ D, ∀ a b : ℝ², a ∈ L → b ∈ L → a ≠ b → line[ℝ, a, b] = L := by
    intro L hL a b ha hb hab
    obtain ⟨⟨p, -, q, -, hpq, rfl⟩, -⟩ := hD L hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab
  -- a four-point line has exactly four points of S
  have hcard : ∀ L ∈ D, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    obtain ⟨-, hnc⟩ := hD L hL
    have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
        ((L : Set ℝ²) ∩ (S : Set ℝ²)) := by
      ext x
      simp [and_comm]
    have := Set.ncard_coe_finset (S.filter (fun p => p ∈ L))
    rw [hset, hnc] at this
    exact this.symm
  -- three further points per line through p, and these are disjoint for distinct lines
  have hper : ∀ p ∈ S, 3 * (D.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
    intro p hp
    have hcard3 : ∀ L ∈ D.filter (fun L => p ∈ L),
        (S.filter (fun q => q ≠ p ∧ q ∈ L)).card = 3 := by
      intro L hL
      rw [Finset.mem_filter] at hL
      have h4 := hcard L hL.1
      have heq : S.filter (fun q => q ≠ p ∧ q ∈ L) = (S.filter (fun q => q ∈ L)).erase p := by
        ext x
        simp [Finset.mem_filter, Finset.mem_erase, and_assoc, and_comm]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL.2⟩), h4]
    have hdisj : ∀ L ∈ D.filter (fun L => p ∈ L), ∀ L' ∈ D.filter (fun L => p ∈ L), L ≠ L' →
        Disjoint (S.filter (fun q => q ≠ p ∧ q ∈ L)) (S.filter (fun q => q ≠ p ∧ q ∈ L')) := by
      intro L hL L' hL' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_filter] at hx hx' hL hL'
      exact hne ((hline L hL.1 x p hx.2.2 hL.2 hx.2.1).symm.trans
        (hline L' hL'.1 x p hx'.2.2 hL'.2 hx'.2.1))
    have hsub : (D.filter (fun L => p ∈ L)).biUnion (fun L => S.filter (fun q => q ≠ p ∧ q ∈ L)) ⊆
        S.erase p := by
      intro x hx
      obtain ⟨L, -, hxL⟩ := Finset.mem_biUnion.mp hx
      rw [Finset.mem_filter] at hxL
      exact Finset.mem_erase.mpr ⟨hxL.2.1, hxL.1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hp] at hc
    have hsum : ∑ L ∈ D.filter (fun L => p ∈ L), (S.filter (fun q => q ≠ p ∧ q ∈ L)).card
        = 3 * (D.filter (fun L => p ∈ L)).card := by
      rw [Finset.sum_congr rfl (fun L hL => hcard3 L hL), Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum] at hc
    exact hc
  -- sum over the points of S: both sides count the incidences of (point, line)
  have hdc : ∑ p ∈ S, (D.filter (fun L => p ∈ L)).card = ∑ L ∈ D, (S.filter (fun q => q ∈ L)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hb : ∑ L ∈ D, (S.filter (fun q => q ∈ L)).card = 4 * D.card := by
    rw [Finset.sum_congr rfl (fun L hL => hcard L hL), Finset.sum_const, smul_eq_mul, mul_comm]
  have hA : ∑ p ∈ S, 3 * (D.filter (fun L => p ∈ L)).card ≤ S.card * (S.card - 1) := by
    have h := Finset.sum_le_card_nsmul S (fun p => 3 * (D.filter (fun L => p ∈ L)).card)
      (S.card - 1) hper
    rwa [smul_eq_mul] at h
  rw [← Finset.mul_sum, hdc, hb] at hA
  omega
