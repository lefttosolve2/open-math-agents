import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1
import Mathlib

/-- Step H1: transfer the cross-multiplied integer average-degree form to the real form. -/
theorem OMA.solution : OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1.H1 := by
  intro hcore g k hg hk
  obtain ⟨d, hd⟩ := hcore g k hg hk
  refine ⟨d, ?_⟩
  intro V _ G hreal
  have hnat : d * Fintype.card V ≤ 2 * G.edgeSet.ncard := by
    by_cases hzero : Fintype.card V = 0
    · simp [hzero]
    · have hposNat : 0 < Fintype.card V := Nat.pos_of_ne_zero hzero
      have hpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hposNat
      have hmul := mul_le_mul_of_nonneg_right hreal hpos.le
      have hcancel : 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) * (Fintype.card V : ℝ) =
          2 * (G.edgeSet.ncard : ℝ) := by
        field_simp [ne_of_gt hpos]
      rw [hcancel] at hmul
      exact_mod_cast hmul
  obtain ⟨H, hne, hkint, hgirth⟩ := hd V G hnat
  refine ⟨H, hne, ?_, hgirth⟩
  have hvposNat : 0 < H.verts.ncard := ((Set.ncard_pos (Set.toFinite _)).mpr hne)
  have hvpos : (0 : ℝ) < H.verts.ncard := by exact_mod_cast hvposNat
  have hkreal : (k : ℝ) * (H.verts.ncard : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) := by
    exact_mod_cast hkint
  calc
    (k : ℝ) = (k : ℝ) * (H.verts.ncard : ℝ) / (H.verts.ncard : ℝ) := by
      field_simp [ne_of_gt hvpos]
    _ ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) := by
      exact div_le_div_of_nonneg_right hkreal hvpos.le
