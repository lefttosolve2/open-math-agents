import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R1
-- Credit: @tylerdegroff
-- H1 := ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card ∧     ∀ r : ℝ², (A.filter (fun L => r ∈ L ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ 1

open EuclideanGeometry
open scoped Classical

lemma OMA.verticalLineFiber {L : AffineSubspace ℝ ℝ²}
    (hL : ∃ a b : ℝ², L = line[ℝ, a, b]) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) (hx : p 0 = q 0)
    (r : ℝ²) : r ∈ L ↔ r 0 = p 0 := by
  obtain ⟨a, b, rfl⟩ := hL
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne]
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply_module, hx, ← add_mul]
  · intro hr
    have hy : q 1 - p 1 ≠ 0 := by
      intro he
      apply hne
      ext i
      fin_cases i
      · exact hx
      · exact (sub_eq_zero.mp he).symm
    refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply_module, hx, hr, ← add_mul]
    · simp [AffineMap.lineMap_apply_module]
      field_simp
      ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1.H1 := by
  classical
  intro S A hA
  let V := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let points := fun L : AffineSubspace ℝ ℝ² => S.filter (fun r => r ∈ L)
  have unique {L M : AffineSubspace ℝ ℝ²} (hL : L ∈ V) (hM : M ∈ V)
      {r : ℝ²} (hrL : r ∈ L) (hrM : r ∈ M) : L = M := by
    obtain ⟨hLA, p, _, q, _, hp, hq, hne, hx⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, u, _, v, _, hu, hv, hne', hx'⟩ := Finset.mem_filter.mp hM
    obtain ⟨a, _, b, _, _, ha⟩ := (hA L hLA).1
    obtain ⟨c, _, d, _, _, hc⟩ := (hA M hMA).1
    have f := OMA.verticalLineFiber ⟨a, b, ha.symm⟩ hp hq hne hx
    have g := OMA.verticalLineFiber ⟨c, d, hc.symm⟩ hu hv hne' hx'
    ext z
    rw [f z, g z, ← (f r).mp hrL, ← (g r).mp hrM]
  have hdisj : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint points := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro r hrL hrM
    exact hne (unique hL hM (Finset.mem_filter.mp hrL).2 (Finset.mem_filter.mp hrM).2)
  have hcard (L) (hL : L ∈ V) : 4 ≤ (points L).card := by
    have h := (hA L (Finset.mem_filter.mp hL).1).2
    have hs : (L : Set ℝ²) ∩ (S : Set ℝ²) = (points L : Set ℝ²) := by
      ext x
      simp [points, and_comm]
    rw [hs, Set.ncard_coe_finset] at h
    omega
  refine ⟨?_, ?_⟩
  · calc
      4 * V.card = ∑ _L ∈ V, 4 := by simp [mul_comm]
      _ ≤ ∑ L ∈ V, (points L).card := Finset.sum_le_sum hcard
      _ = (V.biUnion points).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card (by
        intro r hr
        obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
        exact (Finset.mem_filter.mp hrL).1)
  · intro r
    apply Finset.card_le_one.mpr
    intro L hL M hM
    obtain ⟨hLA, hrL, hvL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hrM, hvM⟩ := Finset.mem_filter.mp hM
    exact unique (Finset.mem_filter.mpr ⟨hLA, hvL⟩)
      (Finset.mem_filter.mpr ⟨hMA, hvM⟩) hrL hrM
