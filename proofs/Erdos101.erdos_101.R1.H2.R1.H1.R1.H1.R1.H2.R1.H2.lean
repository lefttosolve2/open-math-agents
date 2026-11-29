import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMAProof59818H2
open EuclideanGeometry MvPolynomial

lemma coll3 (a b c : ℝ²) (h : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    ∃ v : ℝ², ∃ rb rc : ℝ, b = rb • v + a ∧ c = rc • v + a := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  exact ⟨v, rb, rc, hb, hc⟩

theorem main : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro S T' hT t ht
  obtain ⟨hab, hac, hbc, hcol⟩ := hT t ht
  generalize (t.1 : ℝ²) = a at *
  generalize (t.2.1 : ℝ²) = b at *
  generalize (t.2.2 : ℝ²) = c at *
  refine ⟨(c 0 - a 0) / (b 0 - a 0), div_ne_zero (sub_ne_zero.mpr (Ne.symm hac))
    (sub_ne_zero.mpr (Ne.symm hab)), ?_, ?_, rfl⟩
  · intro h
    rw [div_eq_one_iff_eq (sub_ne_zero.mpr (Ne.symm hab))] at h
    exact hbc (by linarith)
  · obtain ⟨v, rb, rc, rfl, rfl⟩ := coll3 a b c hcol
    simp at hab hac hbc ⊢
    obtain ⟨hrb, hv0⟩ := hab
    ext i
    simp
    field_simp
    ring

end OMAProof59818H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := OMAProof59818H2.main
