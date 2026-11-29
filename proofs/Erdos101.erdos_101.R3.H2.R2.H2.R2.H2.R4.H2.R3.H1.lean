import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3
/-! High-degree extraction for @mattdorman. Finite line and incidence lemmas from Erdos101.R3.H2.R12. -/
open EuclideanGeometry Finset
open scoped Classical

namespace Core81513
lemma four_lines_finite (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem sum_deg_eq_four_mul {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∑ p ∈ T, (A.filter (fun L => p ∈ L)).card = 4 * A.card := by
  calc
    ∑ p ∈ T, (A.filter (fun L => p ∈ L)).card
        = ∑ p ∈ T, ∑ L ∈ A, if p ∈ L then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
    _ = ∑ L ∈ A, ∑ p ∈ T, if p ∈ L then 1 else 0 := Finset.sum_comm
    _ = ∑ L ∈ A, (T.filter (fun p => p ∈ L)).card := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.card_filter]
    _ = ∑ _L ∈ A, 4 := Finset.sum_congr rfl fun L hL => four_points (hA4 L hL)
    _ = 4 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem star (U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (p) (hp : p ∈ U) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ U.card := by
  classical
  let S := A.filter (fun L => p ∈ L)
  let f := fun (L : AffineSubspace ℝ ℝ²) => (U.filter (fun q => q ∈ L)).erase p
  have dj : (S : Set _).PairwiseDisjoint f := by
    intro L hL M hM ne
    apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨qp,ql⟩ := mem_erase.mp hq
    obtain ⟨_,qm⟩ := mem_erase.mp hq'
    exact ne ((line_through (rich _ (mem_filter.mp hL).1) (mem_filter.mp ql).2 (mem_filter.mp hL).2 qp).symm.trans
      (line_through (rich _ (mem_filter.mp hM).1) (mem_filter.mp qm).2 (mem_filter.mp hM).2 qp))
  have sz L (hl : L ∈ S) : (f L).card = 3 := by
    simp only [f, card_erase_of_mem (mem_filter.mpr ⟨hp,(mem_filter.mp hl).2⟩), four_points (rich _ (mem_filter.mp hl).1)]
  have sub : S.biUnion f ⊆ U := by
    intro q hq
    obtain ⟨L,_,hl⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp (mem_erase.mp hl).2).1
  have le := card_le_card sub
  rw [card_biUnion dj,sum_congr rfl sz] at le
  simpa [S,mul_comm] using le

end Core81513
open Core81513
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3.H1 := by
  classical
  intro s hs T B ht _ _ U htu dense cap gen
  let L := (four_lines_finite U).toFinset
  have rich : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) := fun _ hl => (four_lines_finite U).mem_toFinset.mp hl
  have subU : U ⊆ T := sdiff_subset
  have density : 3*U.card^2 ≤ 4*s*L.card := by
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite U)] at dense
    exact (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (card_le_card subU) 2)).trans dense
  let d := fun p : ℝ² => (L.filter (fun l => p ∈ l)).card
  let V := U.filter (fun p => 3*U.card ≤ 2*s*d p)
  refine ⟨V,filter_subset ..,L,rich,density,?_,fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · have tot : ∑ p ∈ U, d p = 4*L.card := sum_deg_eq_four_mul rich
    have le (p) (hp : p ∈ U) : 6*s*d p ≤ 9*U.card + (if p ∈ V then 2*s*U.card else 0) := by
      by_cases hv : p ∈ V
      · rw [if_pos hv]
        have h := Nat.mul_le_mul_left (2*s) (star U L rich p hp)
        dsimp [d]; nlinarith only [h]
      · rw [if_neg hv]
        have low : ¬3*U.card ≤ 2*s*d p := fun h => hv (mem_filter.mpr ⟨hp,h⟩)
        nlinarith only [Nat.lt_of_not_ge low]
    have h := sum_le_sum le
    rw [←mul_sum,tot,sum_add_distrib] at h
    have inter : U ∩ V = V := inter_eq_right.mpr (filter_subset ..)
    simp [inter] at h
    have pos : 0 < U.card := by omega
    have fin : U.card * (9 * U.card) ≤ U.card * (2 * s * V.card) := by nlinarith only [density,h]
    exact Nat.le_of_mul_le_mul_left fin pos
  · let rel := fun (p : ℝ²) (e : ℝ² × ℝ²) => p ∈ line[ℝ,e.1,e.2]
    have lo (p) (hp : p ∈ U) : 4 ≤ (B.offDiag.filter (rel p)).card := by
      obtain ⟨a,ha,b,hb,c,hc,d',hd,ab,ac,ad,bc,bd,cd,_,h1,h2⟩ := gen p hp
      let K : Finset (ℝ² × ℝ²) := {(a,b),(b,a),(c,d'),(d',c)}
      have sz : K.card = 4 := by simp [K, ab,ab.symm,ac,ad,bc,bd,cd,cd.symm]
      rw [←sz]
      apply card_le_card
      intro e he
      simp only [K,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,ab⟩,h1⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,ab.symm⟩,by change p ∈ line[ℝ,b,a]; rw [Set.pair_comm]; exact h1⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hc,hd,cd⟩,h2⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hd,hc,cd.symm⟩,by change p ∈ line[ℝ,d',c]; rw [Set.pair_comm]; exact h2⟩
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := B.offDiag) rel
    have lower := sum_le_sum lo
    have upper := sum_le_sum (s := B.offDiag) (g := fun _ => 2) (fun e he => cap e.1 (mem_offDiag.mp he).1 e.2 (mem_offDiag.mp he).2.1 (mem_offDiag.mp he).2.2)
    change (∑ p ∈ U, (B.offDiag.filter (rel p)).card) = ∑ e ∈ B.offDiag, (U.filter (fun p => rel p e)).card at h
    rw [h] at lower
    have le := lower.trans upper
    simp [offDiag_card] at le
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    omega
  · intro l hl a ha b hb ab eq
    have bound := cap a ha b hb ab
    rw [eq,four_points (rich _ hl)] at bound
    omega
