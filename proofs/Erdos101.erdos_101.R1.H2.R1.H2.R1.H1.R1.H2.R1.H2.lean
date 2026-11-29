import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @rossallandahl
-- H2 := ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),     (∀ t ∈ T', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧       (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧       Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →     ∀ t ∈ T', ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧       (t.2.2 : ℝ²) = (1 - r) • (t.1 : ℝ²) + r • (t.2.1 : ℝ²) ∧       r = ((t.2.2 : ℝ²) 0 - (t.1 : ℝ²) 0) / ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0)

open EuclideanGeometry

-- Collinear a, b, c with distinct first coordinates: c lies on the line through a and b, so
-- c = a + r (b - a), and reading off the first coordinate gives r, which is neither 0 nor 1.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro S T' h t ht
  obtain ⟨hab, hac, hbc, hcol⟩ := h t ht
  have hne : (t.1 : ℝ²) ≠ (t.2.1 : ℝ²) := fun e => hab (by rw [e])
  have hmem : (t.2.2 : ℝ²) ∈ affineSpan ℝ {(t.1 : ℝ²), (t.2.1 : ℝ²)} :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have hco : ∀ i : Fin 2,
      (t.2.2 : ℝ²) i = (t.1 : ℝ²) i + r * ((t.2.1 : ℝ²) i - (t.1 : ℝ²) i) := by
    intro i
    rw [← hr]
    simp [AffineMap.lineMap_apply]
    ring
  have h0 := hco 0
  have hd : (t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hreq : r = ((t.2.2 : ℝ²) 0 - (t.1 : ℝ²) 0) / ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) := by
    rw [eq_div_iff hd, h0]
    ring
  refine ⟨r, ?_, ?_, ?_, hreq⟩
  · intro hr0
    apply hac
    rw [h0, hr0]
    ring
  · intro hr1
    apply hbc
    rw [h0, hr1]
    ring
  · ext i
    rw [hco i]
    first
      | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      | (simp; ring)
