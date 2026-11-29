import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3

/-!
# Pairwise disjointness of axis-parallel 4-rich lines

Any affine line in `ℝ²` containing two distinct points with the same `i`-th coordinate
(`i = 0` vertical or `i = 1` horizontal) equals the full axis-parallel line `{x | x i = c}`.
Hence distinct axis-parallel lines in `A` are pairwise disjoint, and since each lies in
`linesWithPointsFor 4 T` (meeting `T` in 4 points), summing over their intersections with `T`
gives `4 * card ≤ T.card`.
-/

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R3
-- Credit: @tarnhold

open EuclideanGeometry
open scoped Classical

private lemma line_eq_of_mem_of_ne {a b p q : ℝ²} (hp : p ∈ line[ℝ, a, b])
    (hq : q ∈ line[ℝ, a, b]) (hpq : p ≠ q) : line[ℝ, a, b] = line[ℝ, p, q] := by
  obtain ⟨tp, htp⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨tq, htq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have hne : tq - tp ≠ 0 := by
    intro h0
    have hteq : tp = tq := by linarith
    exact hpq (by rw [← htp, ← htq, hteq])
  ext x
  simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - tp) / (tq - tp), ?_⟩
    rw [← htp, ← htq]
    ext i
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  · rintro ⟨s, rfl⟩
    refine ⟨tp + s * (tq - tp), ?_⟩
    rw [← htp, ← htq]
    ext i
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring

private lemma axis_line_mem_iff {p q : ℝ²} (i : Fin 2) (hpq : p ≠ q) (hcoord : p i = q i)
    (x : ℝ²) : x ∈ line[ℝ, p, q] ↔ x i = p i := by
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hcoord]
    ring
  · intro hx
    let j : Fin 2 := if i = 0 then 1 else 0
    have hji : j ≠ i := by fin_cases i <;> decide
    have hne : q j - p j ≠ 0 := by
      intro h0
      apply hpq
      ext k
      fin_cases i <;> fin_cases k
      · exact hcoord
      · have : q 1 = p 1 := by simpa [j] using sub_eq_zero.mp h0
        exact this.symm
      · have : q 0 = p 0 := by simpa [j] using sub_eq_zero.mp h0
        exact this.symm
      · exact hcoord
    refine ⟨(x j - p j) / (q j - p j), ?_⟩
    ext k
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    fin_cases i <;> fin_cases k
    · rw [hx, hcoord]; ring
    · dsimp [j] at hne ⊢; field_simp; ring
    · dsimp [j] at hne ⊢; field_simp; ring
    · rw [hx, hcoord]; ring

private lemma axis_bound (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (i : Fin 2) :
    4 * (A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p i = q i)).card ≤ T.card := by
  let V := A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p i = q i)
  have hdisj : Set.PairwiseDisjoint (V : Set (AffineSubspace ℝ ℝ²))
      (fun L => T.filter fun x => x ∈ L) := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    apply hne
    obtain ⟨hL1A, p1, _, q1, _, hp1L, hq1L, hpq1, hc1⟩ := Finset.mem_filter.mp hL1
    obtain ⟨hL2A, p2, _, q2, _, hp2L, hq2L, hpq2, hc2⟩ := Finset.mem_filter.mp hL2
    obtain ⟨⟨a1, _, b1, _, _, rfl⟩, _⟩ := hA L1 hL1A
    obtain ⟨⟨a2, _, b2, _, _, rfl⟩, _⟩ := hA L2 hL2A
    have h1 := line_eq_of_mem_of_ne hp1L hq1L hpq1
    have h2 := line_eq_of_mem_of_ne hp2L hq2L hpq2
    have hxL1 : x ∈ line[ℝ, p1, q1] := h1 ▸ (Finset.mem_filter.mp hx1).2
    have hxL2 : x ∈ line[ℝ, p2, q2] := h2 ▸ (Finset.mem_filter.mp hx2).2
    have hxi1 : x i = p1 i := (axis_line_mem_iff i hpq1 hc1 x).mp hxL1
    have hxi2 : x i = p2 i := (axis_line_mem_iff i hpq2 hc2 x).mp hxL2
    rw [h1, h2]
    ext y
    simp only [SetLike.mem_coe, axis_line_mem_iff i hpq1 hc1, axis_line_mem_iff i hpq2 hc2]
    rw [← hxi1, ← hxi2]
  have hcard4 : ∀ L ∈ V, (T.filter fun x => x ∈ L).card = 4 := by
    intro L hL
    have hLA := (Finset.mem_filter.mp hL).1
    have hncard := (hA L hLA).2
    have hset : ((L : Set ℝ²) ∩ (T : Set ℝ²)) = ((T.filter fun x => x ∈ L) : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe, Finset.mem_filter]
      exact and_comm
    rw [hset, Set.ncard_coe_finset] at hncard
    exact hncard
  have hsub : V.biUnion (fun L => T.filter fun x => x ∈ L) ⊆ T := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxL).1
  calc 4 * V.card
      = ∑ _L ∈ V, 4 := by simp [mul_comm]
    _ = ∑ L ∈ V, (T.filter fun x => x ∈ L).card := Finset.sum_congr rfl fun L hL => (hcard4 L hL).symm
    _ = (V.biUnion (fun L => T.filter fun x => x ∈ L)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3.H1 := by
  intro T A hA
  exact ⟨axis_bound T A hA 0, axis_bound T A hA 1⟩
