import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1_H2_R1

/-! A minimum-degree bound for closed walks of length four on incident points. -/

open EuclideanGeometry

namespace OMA.FourWalks

open scoped Classical

theorem four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    [DecidablePred fun p : ℝ² => p ∈ L]
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem line_thru {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  have hcol : Collinear ℝ ({p, q, a, b} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  rw [hcol.affineSpan_eq_of_ne (by simp) (by simp) hne,
    hcol.affineSpan_eq_of_ne (by simp) (by simp) hab]

theorem pencil {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²}
    [DecidablePred fun L : AffineSubspace ℝ ℝ² => p ∈ L] (hp : p ∈ S) :
    (A.filter (fun L => p ∈ L)).card ≤
      (S.filter (fun q => p ≠ q ∧ ∃ L ∈ A, p ∈ L ∧ q ∈ L)).card := by
  classical
  let T : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hT : ∀ L ∈ A.filter (fun L => p ∈ L), (T L).card = 3 := by
    intro L hL
    rw [Finset.mem_filter] at hL
    have hm : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hL.2⟩
    simp only [T]
    rw [Finset.card_erase_of_mem hm, four_pts (hA L hL.1)]
  have hdisj : ∀ L ∈ A.filter (fun L => p ∈ L), ∀ L' ∈ A.filter (fun L => p ∈ L),
      L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.mem_filter] at hL hL'
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [T, Finset.mem_erase, Finset.mem_filter] at hq hq'
    exact hne ((line_thru (hA L hL.1) hL.2 hq.2.2 (Ne.symm hq.1)).symm.trans
      (line_thru (hA L' hL'.1) hL'.2 hq'.2.2 (Ne.symm hq'.1)))
  have hsub : (A.filter (fun L => p ∈ L)).biUnion T ⊆
      S.filter (fun q => p ≠ q ∧ ∃ L ∈ A, p ∈ L ∧ q ∈ L) := by
    intro q hq
    obtain ⟨L, hl, hq⟩ := Finset.mem_biUnion.mp hq
    simp only [T, Finset.mem_erase, Finset.mem_filter] at hq
    exact Finset.mem_filter.mpr ⟨hq.2.1, hq.1.symm, L, (Finset.mem_filter.mp hl).1,
      (Finset.mem_filter.mp hl).2, hq.2.2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul] at hc
  omega

end OMA.FourWalks

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n s k U A _ hA _ hsize hmin
  let V := fun p : ℝ² => U.filter (fun q => p ≠ q ∧ ∃ L ∈ A, p ∈ L ∧ q ∈ L)
  change n ^ 4 ≤ (4 * s * k) ^ 4 * (∑ p ∈ U, ∑ q ∈ U, (V p ∩ V q).card ^ 2)
  by_cases hk0 : k = 0
  · simp [hk0] at hsize
    simp [hsize]
  by_cases hu : U.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hu] at hsize
    simp [hsize]
  obtain ⟨v, hv, hleast⟩ := U.exists_min_image (fun p => (V p).card) hu
  let d := (V v).card
  have hn : n ≤ 4 * s * d := (hmin v hv).trans
    (Nat.mul_le_mul_left _ (FourWalks.pencil hA hv))
  have symmMem {p q : ℝ²} (hp : p ∈ U) (hq : q ∈ V p) : p ∈ V q := by
    obtain ⟨_, hne, L, hl, hpl, hql⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hp, hne.symm, L, hl, hql, hpl⟩
  have row (p) (hp : p ∈ U) :
      d ^ 2 ≤ ∑ q ∈ U, (V p ∩ V q).card := by
    calc
      d ^ 2 ≤ (V p).card * d := by rw [sq]; exact Nat.mul_le_mul_right _ (hleast p hp)
      _ ≤ ∑ r ∈ V p, (V r).card := by
        simpa using Finset.sum_le_sum (s := V p) (fun r hr =>
          hleast r (Finset.mem_filter.mp hr).1)
      _ = ∑ q ∈ U, (V p ∩ V q).card := by
        have he (r) (hr : r ∈ V p) : V r = U.filter (fun q => r ∈ V q) := by
          ext q
          exact ⟨fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
            symmMem (Finset.mem_filter.mp hr).1 h⟩, fun h =>
              symmMem (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2⟩
        simp_rw [Finset.card_eq_sum_ones]
        exact (calc
          _ = ∑ r ∈ V p, ∑ q ∈ U, if r ∈ V q then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [he r hr, Finset.sum_filter]
          _ = _ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro q _
            rw [← Finset.sum_filter]
            simp [Finset.filter_mem_eq_inter])
  have rows (p) (hp : p ∈ U) :
      d ^ 4 ≤ U.card * ∑ q ∈ U, (V p ∩ V q).card ^ 2 := by
    calc
      d ^ 4 = (d ^ 2) ^ 2 := by ring
      _ ≤ _ := (Nat.pow_le_pow_left (row p hp) 2).trans
        (sq_sum_le_card_mul_sum_sq (s := U) (f := fun q => (V p ∩ V q).card))
  have total := Finset.sum_le_sum rows
  simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at total
  have bound := Nat.le_of_mul_le_mul_left total (Finset.card_pos.mpr hu)
  calc
    n ^ 4 ≤ (4 * s * d) ^ 4 := Nat.pow_le_pow_left hn _
    _ ≤ (4 * s * k) ^ 4 * (∑ p ∈ U, ∑ q ∈ U, (V p ∩ V q).card ^ 2) := by
      have hk : 1 ≤ k := by omega
      have hfac : 4 * s ≤ 4 * s * k := by simpa using Nat.mul_le_mul_left (4*s) hk
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hfac _) bound
