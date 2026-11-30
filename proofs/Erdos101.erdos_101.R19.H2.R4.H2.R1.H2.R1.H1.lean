import OMAReductions.R_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1

open EuclideanGeometry

-- The determinant-to-multiple lemma is from @ubuwaits's proof of Erdos101.erdos_101.R20.H2.R2.H1.
private def wedge (v w : ℝ²) : ℝ := v 0 * w 1 - v 1 * w 0
private theorem exists_smul_of_wedge_zero {v w : ℝ²} (hv : v ≠ 0) (h : wedge v w = 0) :
    ∃ s : ℝ, w = s • v := by
  unfold wedge at h
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have hw : w 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left h1
    refine ⟨w 1 / v 1, ?_⟩
    ext i
    fin_cases i
    · change w 0 = w 1 / v 1 * v 0
      simp [h0, hw]
    · change w 1 = w 1 / v 1 * v 1
      field_simp
  · refine ⟨w 0 / v 0, ?_⟩
    ext i
    fin_cases i
    · change w 0 = w 0 / v 0 * v 0
      field_simp
    · change w 1 = w 0 / v 0 * v 1
      field_simp
      linarith only [h]

private theorem collinear_of_determinants {G : Finset ℝ²} (size : G.card = 5)
    (det : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, wedge (b - a) (c - a) = 0) :
    Collinear ℝ (G : Set ℝ²) := by
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  refine (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr ⟨a, b - a, ?_⟩
  intro c hc
  obtain ⟨t, ht⟩ := exists_smul_of_wedge_zero (sub_ne_zero.mpr ab.symm) (det a ha b hb c hc)
  exact ⟨t, by simpa only [vadd_eq_add] using sub_eq_iff_eq_add.mp ht⟩

private theorem determinant_of_collinear {G : Finset ℝ²} (col : Collinear ℝ (G : Set ℝ²))
    {a b c : ℝ²} (ha : a ∈ G) (hb : b ∈ G) (hc : c ∈ G) : wedge (b - a) (c - a) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (k := ℝ) (show a ∈ (G : Set ℝ²) from ha)).mp col
  obtain ⟨s, hs⟩ := hv b hb
  obtain ⟨t, ht⟩ := hv c hc
  have hb' : b - a = s • v := sub_eq_iff_eq_add.mpr (by simpa only [vadd_eq_add] using hs)
  have hc' : c - a = t • v := sub_eq_iff_eq_add.mpr (by simpa only [vadd_eq_add] using ht)
  rw [hb', hc']
  change (s * v 0) * (t * v 1) - (s * v 1) * (t * v 0) = 0
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1.H1 := by
  classical
  intro S
  constructor
  · intro cap G hG size det
    exact cap (G : Set ℝ²) (Finset.coe_subset.mpr hG) G.finite_toSet
      (by simpa only [Set.ncard_coe_finset] using size) (collinear_of_determinants size det)
  · intro clear T hT hfinite size col
    let G := hfinite.toFinset
    have hG : (G : Set ℝ²) = T := hfinite.coe_toFinset
    have sub : G ⊆ S := Finset.coe_subset.mp (by rwa [hG])
    have card : G.card = 5 := (Set.ncard_eq_toFinset_card T hfinite).symm.trans size
    have col' : Collinear ℝ (G : Set ℝ²) := by rwa [hG]
    exact clear G sub card fun a ha b hb c hc => determinant_of_collinear col' ha hb hc
