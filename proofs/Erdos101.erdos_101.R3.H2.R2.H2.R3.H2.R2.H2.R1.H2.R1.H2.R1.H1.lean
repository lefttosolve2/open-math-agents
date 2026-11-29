import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @i-kacba

open EuclideanGeometry Finset
open scoped Classical

private theorem collinear_line_points (a b : ℝ²) :
    Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩

private theorem secant_capacity (T B : Finset ℝ²) (hT : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ((T \ B).filter fun p => p ∈ line[ℝ, a, b]).card ≤ 2 := by
  classical
  let U := (T \ B).filter fun p => p ∈ line[ℝ, a, b]
  change U.card ≤ 2
  by_contra hn
  obtain ⟨F,hFU,hcard⟩ := exists_subset_card_eq (show 3 ≤ U.card by omega)
  have hTF (p) (hp : p ∈ F) : p ∈ T ∧ p ∉ B ∧ p ∈ line[ℝ, a, b] := by
    obtain ⟨hpU,hpL⟩ := mem_filter.mp (hFU hp)
    exact ⟨(mem_sdiff.mp hpU).1, (mem_sdiff.mp hpU).2, hpL⟩
  have haF : a ∉ F := fun hp => (hTF a hp).2.1 ha
  have hbF : b ∉ F := fun hp => (hTF b hp).2.1 hb
  let G := insert a (insert b F)
  have hg : G.card = 5 := by
    dsimp [G]
    rw [card_insert_of_notMem (by simp [hab, haF]), card_insert_of_notMem hbF, hcard]
  have hGT : (G : Set ℝ²) ⊆ T := by
    intro p hp
    change p ∈ G at hp
    simp only [G, mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact hBT ha
    · exact hBT hb
    · exact (hTF p hp).1
  have hGL : (G : Set ℝ²) ⊆ line[ℝ, a, b] := by
    intro p hp
    change p ∈ G at hp
    simp only [G, mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · exact (hTF p hp).2.2
  exact hT G hGT G.finite_toSet (by simpa using hg) ((collinear_line_points a b).subset hGL)

private theorem secant_degree (B : Finset ℝ²) (p : ℝ²)
    {a b c d : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (hab : a ≠ b) (hcd : c ≠ d) (hLines : line[ℝ, a, b] ≠ line[ℝ, c, d])
    (hpab : p ∈ line[ℝ, a, b]) (hpcd : p ∈ line[ℝ, c, d]) :
    4 ≤ (B.offDiag.filter fun ab => p ∈ line[ℝ, ab.1, ab.2]).card := by
  classical
  let L (ab : ℝ² × ℝ²) := line[ℝ, ab.1, ab.2]
  have hba : L (b,a) = L (a,b) := AffineSubspace.affineSpan_pair_comm
  have hdc : L (d,c) = L (c,d) := AffineSubspace.affineSpan_pair_comm
  have h01 : (a,b) ≠ (b,a) := fun h => hab (congrArg Prod.fst h)
  have h23 : (c,d) ≠ (d,c) := fun h => hcd (congrArg Prod.fst h)
  have h02 : (a,b) ≠ (c,d) := mt (congrArg L) hLines
  have h03 : (a,b) ≠ (d,c) := fun h => hLines ((congrArg L h).trans hdc)
  have h12 : (b,a) ≠ (c,d) := fun h => hLines (hba.symm.trans (congrArg L h))
  have h13 : (b,a) ≠ (d,c) := fun h => hLines (hba.symm.trans ((congrArg L h).trans hdc))
  let F : Finset (ℝ² × ℝ²) := {(a,b),(b,a),(c,d),(d,c)}
  have hF : F.card = 4 := by
    simp [F, card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
  rw [← hF]
  apply card_le_card
  intro x hx
  simp only [F, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,hab⟩, hpab⟩
  · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,hab.symm⟩, by change p ∈ L (b,a); rw [hba]; exact hpab⟩
  · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hc,hd,hcd⟩, hpcd⟩
  · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hd,hc,hcd.symm⟩, by change p ∈ L (d,c); rw [hdc]; exact hpcd⟩

private theorem orderedSecantIncidences (T B : Finset ℝ²) (hT : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T)
    (hW : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    2 * (T \ B).card ≤ B.card * (B.card - 1) := by
  classical
  let U := T \ B
  have hlo : ∀ p ∈ U, 4 ≤ (B.offDiag.filter fun ab => p ∈ line[ℝ, ab.1, ab.2]).card := by
    intro p hp
    obtain ⟨hpT,hpB⟩ := mem_sdiff.mp hp
    obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hLines,hpab,hpcd⟩ := (hW p hpT).resolve_left hpB
    exact secant_degree B p ha hb hc hd hab hcd hLines hpab hpcd
  have hup : ∀ ab ∈ B.offDiag, (U.filter fun p => p ∈ line[ℝ, ab.1, ab.2]).card ≤ 2 := by
    intro ab hab
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
    exact secant_capacity T B hT hBT ha hb hne
  have hcount : 4 * U.card ≤ 2 * B.offDiag.card := by
    calc
      4 * U.card = ∑ p ∈ U, 4 := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ U, (B.offDiag.filter fun ab => p ∈ line[ℝ, ab.1, ab.2]).card := sum_le_sum hlo
      _ = ∑ ab ∈ B.offDiag, (U.filter fun p => p ∈ line[ℝ, ab.1, ab.2]).card := by
        simp only [card_filter]
        exact sum_comm
      _ ≤ ∑ ab ∈ B.offDiag, 2 := sum_le_sum hup
      _ = 2 * B.offDiag.card := by simp [Nat.mul_comm]
  rw [offDiag_card] at hcount
  change 2 * U.card ≤ B.card * (B.card - 1)
  rw [Nat.mul_sub_left_distrib, mul_one]
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1 :=
  orderedSecantIncidences
