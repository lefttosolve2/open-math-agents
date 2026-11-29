import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMAProof59818H3
open EuclideanGeometry MvPolynomial

lemma coll3 (a b c : ℝ²) (h : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    ∃ v : ℝ², ∃ rb rc : ℝ, b = rb • v + a ∧ c = rc • v + a := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  exact ⟨v, rb, rc, hb, hc⟩

theorem main : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro S T' hT t ht
  obtain ⟨_, hcol⟩ := hT t ht
  generalize (t.1 : ℝ²) = a at *
  generalize (t.2.1 : ℝ²) = b at *
  generalize (t.2.2 : ℝ²) = c at *
  obtain ⟨v, rb, rc, rfl, rfl⟩ := coll3 a b c hcol
  simp
  ring

end OMAProof59818H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := OMAProof59818H3.main
