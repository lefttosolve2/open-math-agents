import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1_H3_R1

open EuclideanGeometry Finset
open scoped Classical

private noncomputable def VLine (p : ℝ²) : AffineSubspace ℝ ℝ² :=
  AffineSubspace.mk' p ((PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0 : ℝ² →ₗ[ℝ] ℝ).ker)

private lemma mem_vline {p x : ℝ²} : x ∈ VLine p ↔ x 0 = p 0 := by
  simp only [VLine, AffineSubspace.mem_mk', LinearMap.mem_ker]
  constructor
  · intro h
    have h3 : (x -ᵥ p) 0 = 0 := by simpa using h
    have h4 : x 0 - p 0 = 0 := by simpa [vsub_eq_sub] using h3
    linarith
  · intro h
    have h4 : x 0 - p 0 = 0 := by linarith
    have h3 : (x -ᵥ p) 0 = 0 := by simp [vsub_eq_sub, h4]
    simpa using h3

private lemma mem_vline_of_pair {p q y : ℝ²} (hpq : p ≠ q) (hx : p 0 = q 0) (hy : y 0 = p 0) :
    y ∈ affineSpan ℝ ({p, q} : Set ℝ²) := by
  have hq1 : q 1 - p 1 ≠ 0 := by
    intro h0
    apply hpq
    have hcomp : ∀ i : Fin 2, p i = q i := by
      rw [Fin.forall_fin_two]
      exact ⟨hx, by linarith⟩
    ext i
    exact hcomp i
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(y 1 - p 1) / (q 1 - p 1), ?_⟩
  rw [AffineMap.lineMap_apply]
  have hcomp : ∀ i : Fin 2,
      (((y 1 - p 1) / (q 1 - p 1)) • (q -ᵥ p) +ᵥ p : ℝ²) i = y i := by
    rw [Fin.forall_fin_two]
    constructor
    · simp [hx, hy, vsub_eq_sub, vadd_eq_add]
    · simp [vsub_eq_sub, vadd_eq_add]
      field_simp
      ring
  ext i
  exact hcomp i

private lemma span_pair_eq {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ ({a, b} : Set ℝ²)) (hq : q ∈ affineSpan ℝ ({a, b} : Set ℝ²)) :
    affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
  have hle : affineSpan ℝ ({p, q} : Set ℝ²) ≤ affineSpan ℝ ({a, b} : Set ℝ²) := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hdir_le : (affineSpan ℝ ({p, q} : Set ℝ²)).direction ≤
      (affineSpan ℝ ({a, b} : Set ℝ²)).direction := AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hfin2 : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hdir_eq : (affineSpan ℝ ({p, q} : Set ℝ²)).direction =
      (affineSpan ℝ ({a, b} : Set ℝ²)).direction := by
    apply Submodule.eq_of_le_of_finrank_eq hdir_le
    rw [hfin1, hfin2]
  have hp_span : p ∈ affineSpan ℝ ({p, q} : Set ℝ²) := subset_affineSpan ℝ _ (by simp)
  ext x
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp_span,
      ← AffineSubspace.vsub_right_mem_direction_iff_mem hp, hdir_eq]


set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1_H3_R1.H3 := by
  intro S A hA
  let A' := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have hex : ∀ L ∈ A', ∃ pq : ℝ² × ℝ²,
      pq.1 ∈ S ∧ pq.2 ∈ S ∧ pq.1 ∈ L ∧ pq.2 ∈ L ∧ pq.1 ≠ pq.2 ∧ pq.1 0 = pq.2 0 := by
    intro L hL
    obtain ⟨p, hpS, q, hqS, hpL, hqL, hpq, hx⟩ := (Finset.mem_filter.mp hL).2
    exact ⟨(p, q), hpS, hqS, hpL, hqL, hpq, hx⟩
  let pick : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : L ∈ A' then Classical.choose (hex L h) else (0, 0)
  have hpick : ∀ L (h : L ∈ A'),
      (pick L).1 ∈ S ∧ (pick L).2 ∈ S ∧ (pick L).1 ∈ L ∧ (pick L).2 ∈ L ∧
      (pick L).1 ≠ (pick L).2 ∧ (pick L).1 0 = (pick L).2 0 := by
    intro L h
    simp only [pick, dif_pos h]
    exact Classical.choose_spec (hex L h)
  have hvert : ∀ L (h : L ∈ A'), ∀ x ∈ L, x 0 = (pick L).1 0 := by
    intro L h x hxL
    obtain ⟨h1S, h2S, h1L, h2L, hne12, hx12⟩ := hpick L h
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := hA L (Finset.mem_filter.mp h).1
    obtain ⟨a, _, b, _, hab, hLab⟩ := hL4.1
    have hspan : affineSpan ℝ ({(pick L).1, (pick L).2} : Set ℝ²) =
        affineSpan ℝ ({a, b} : Set ℝ²) := span_pair_eq hab hne12 (hLab ▸ h1L) (hLab ▸ h2L)
    have hmem : x ∈ affineSpan ℝ ({(pick L).1, (pick L).2} : Set ℝ²) := by
      rw [hspan, hLab]
      exact hxL
    have hle : affineSpan ℝ ({(pick L).1, (pick L).2} : Set ℝ²) ≤ VLine (pick L).1 := by
      rw [affineSpan_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact mem_vline.mpr rfl
      · exact mem_vline.mpr hx12.symm
    exact mem_vline.mp (hle hmem)
  let T : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun x => x ∈ L)
  have hTcard : ∀ L ∈ A', (T L).card = 4 := by
    intro L h
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := hA L (Finset.mem_filter.mp h).1
    have h4 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL4.2
    have hset : (↑(T L) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x
      simp [T, and_comm]
    rw [← Set.ncard_coe_finset, hset, h4]
  have hdisj : Set.PairwiseDisjoint (A' : Set (AffineSubspace ℝ ℝ²)) T := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (T L₁) (T L₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx₁L : x ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp hx₁).2
    have hx₂L : x ∈ (L₂ : Set ℝ²) := (Finset.mem_filter.mp hx₂).2
    have hc1 : x 0 = (pick L₁).1 0 := hvert L₁ hL₁ x hx₁L
    have hc2 : x 0 = (pick L₂).1 0 := hvert L₂ hL₂ x hx₂L
    obtain ⟨_, _, h1L₁, h2L₁, hne₁, hx₁₂⟩ := hpick L₁ hL₁
    obtain ⟨_, _, h1L₂, h2L₂, hne₂, hx₂₂⟩ := hpick L₂ hL₂
    have hL4₁ : L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²) := hA L₁ (Finset.mem_filter.mp hL₁).1
    have hL4₂ : L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²) := hA L₂ (Finset.mem_filter.mp hL₂).1
    obtain ⟨a₁, _, b₁, _, hab₁, hLab₁⟩ := hL4₁.1
    obtain ⟨a₂, _, b₂, _, hab₂, hLab₂⟩ := hL4₂.1
    have hspan₁ : affineSpan ℝ ({(pick L₁).1, (pick L₁).2} : Set ℝ²) =
        affineSpan ℝ ({a₁, b₁} : Set ℝ²) := span_pair_eq hab₁ hne₁ (hLab₁ ▸ h1L₁) (hLab₁ ▸ h2L₁)
    have hspan₂ : affineSpan ℝ ({(pick L₂).1, (pick L₂).2} : Set ℝ²) =
        affineSpan ℝ ({a₂, b₂} : Set ℝ²) := span_pair_eq hab₂ hne₂ (hLab₂ ▸ h1L₂) (hLab₂ ▸ h2L₂)
    apply hne
    rw [← hLab₁, ← hLab₂, ← hspan₁, ← hspan₂]
    apply le_antisymm
    · rw [affineSpan_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact mem_vline_of_pair hne₂ hx₂₂ (hc1.symm.trans hc2)
      · exact mem_vline_of_pair hne₂ hx₂₂ (hx₁₂.symm.trans (hc1.symm.trans hc2))
    · rw [affineSpan_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact mem_vline_of_pair hne₁ hx₁₂ (hc2.symm.trans hc1)
      · exact mem_vline_of_pair hne₁ hx₁₂ (hx₂₂.symm.trans (hc2.symm.trans hc1))
  have hsub : A'.biUnion T ⊆ S := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxL).1
  calc
    4 * A'.card = ∑ _L ∈ A', 4 := by simp [mul_comm]
    _ = ∑ L ∈ A', (T L).card := Finset.sum_congr rfl fun L hL => (hTcard L hL).symm
    _ = (A'.biUnion T).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

