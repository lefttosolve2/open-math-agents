import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1
-- Credit: @rossallandahl
-- H2 := ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1)).card ≤ S.card

open EuclideanGeometry

-- A line through two distinct points a, b that carries two distinct points with equal x 0 - x 1
-- is exactly a level set of x 0 - x 1.
lemma OMA.unitSlope_level (a b : ℝ²) (hab : a ≠ b)
    (h : ∃ p q : ℝ², p ∈ affineSpan ℝ {a, b} ∧ q ∈ affineSpan ℝ {a, b} ∧ p ≠ q ∧
      p 0 - p 1 = q 0 - q 1) :
    ∃ c : ℝ, ∀ x : ℝ², x ∈ affineSpan ℝ {a, b} ↔ x 0 - x 1 = c := by
  obtain ⟨p, q, hp, hq, hne, hpq⟩ := h
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have hst : s ≠ t := by
    rintro rfl
    exact hne rfl
  have hco : ∀ (r : ℝ) (i : Fin 2),
      (AffineMap.lineMap a b r : ℝ²) i = a i + r * (b i - a i) := by
    intro r i
    simp [AffineMap.lineMap_apply]
    ring
  simp only [hco] at hpq
  have hd : b 0 - b 1 = a 0 - a 1 := by
    have h0 : (s - t) * ((b 0 - b 1) - (a 0 - a 1)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hst
    · linarith
  have hu : b 0 - a 0 ≠ 0 := by
    intro h0
    apply hab
    ext i
    fin_cases i
    · simp
      linarith
    · simp
      linarith
  refine ⟨a 0 - a 1, fun x => ?_⟩
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [hco]
    have h1 : b 1 - a 1 = b 0 - a 0 := by linarith
    rw [h1]
    ring
  · intro hx
    refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
    have h1 : b 1 - a 1 = b 0 - a 0 := by linarith
    have h2 : x 1 - a 1 = x 0 - a 0 := by linarith
    ext i
    rw [hco]
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      rw [h1]
      field_simp
      linarith

-- Unit-slope four-point lines are level sets of x 0 - x 1, so two different ones share no point,
-- and each carries four points of S.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  intro S A hA
  have key : ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, L ∈ A ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1) →
      4 * B.card ≤ S.card := by
    intro B hB
    have hlev : ∀ L ∈ B, ∃ c : ℝ, ∀ x : ℝ², x ∈ L ↔ x 0 - x 1 = c := by
      intro L hL
      obtain ⟨hLA, p, -, q, -, hrest⟩ := hB L hL
      obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := hA L hLA
      exact OMA.unitSlope_level a b hab ⟨p, q, hrest⟩
    have hfour : ∀ L ∈ B, (S.filter (fun x => x ∈ L)).card = 4 := by
      intro L hL
      have h4 := (hA L (hB L hL).1).2
      rw [← h4, ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp [and_comm]
    have hdisj : ∀ L ∈ B, ∀ L' ∈ B, L ≠ L' →
        Disjoint (S.filter (fun x => x ∈ L)) (S.filter (fun x => x ∈ L')) := by
      intro L hL L' hL' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      apply hne
      obtain ⟨c, hc⟩ := hlev L hL
      obtain ⟨c', hc'⟩ := hlev L' hL'
      have h1 := (hc x).mp (Finset.mem_filter.mp hx).2
      have h2 := (hc' x).mp (Finset.mem_filter.mp hx').2
      have hcc : c = c' := h1.symm.trans h2
      ext y
      rw [hc, hc', hcc]
    have hsub : B.biUnion (fun L => S.filter (fun x => x ∈ L)) ⊆ S := by
      intro x hx
      obtain ⟨L, -, hxL⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hxL).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfour, Finset.sum_const,
      smul_eq_mul] at hcard
    omega
  exact key _ (fun L hL => Finset.mem_filter.mp hL)
