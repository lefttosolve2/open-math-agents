import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4.H1

Axis-general-position linear equivalence for any finite point set in `ℝ²`.
-/

namespace OMA.Proof_Erdos101_shear

open EuclideanGeometry

private noncomputable def shearEquiv (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun v := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![v 0 + t * v 1, v 0 + (t + 1) * v 1]
  invFun u := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(t + 1) * u 0 - t * u 1, u 1 - u 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv u := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma main_proof : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H1 := by
  classical
  intro T
  let bad : Finset ℝ :=
    ((T ×ˢ T).image (fun pq : ℝ² × ℝ² => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))) ∪
    ((T ×ˢ T).image (fun pq : ℝ² × ℝ² => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1) - 1))
  obtain ⟨t, _, ht⟩ := Set.infinite_univ.exists_notMem_finset bad
  refine ⟨shearEquiv t, fun p hp q hq hpq => ?_⟩
  have hnot1 : t ∉ (T ×ˢ T).image (fun pq : ℝ² × ℝ² => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)) :=
    fun h => ht (Finset.mem_union_left _ h)
  have hnot2 : t ∉ (T ×ˢ T).image (fun pq : ℝ² × ℝ² => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1) - 1) :=
    fun h => ht (Finset.mem_union_right _ h)
  have hpair : (p, q) ∈ T ×ˢ T := Finset.mem_product.mpr ⟨hp, hq⟩
  have ht1 : t ≠ -(p 0 - q 0) / (p 1 - q 1) := by
    intro heq
    exact hnot1 (Finset.mem_image.mpr ⟨(p, q), hpair, heq.symm⟩)
  have ht2 : t ≠ -(p 0 - q 0) / (p 1 - q 1) - 1 := by
    intro heq
    exact hnot2 (Finset.mem_image.mpr ⟨(p, q), hpair, heq.symm⟩)
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 ≠ q 0 := by
      intro h0eq
      apply hpq
      ext i
      fin_cases i
      · exact h0eq
      · exact h1
    constructor
    · intro heq
      simp [shearEquiv] at heq
      rw [h1] at heq
      apply h0
      linarith
    · intro heq
      simp [shearEquiv] at heq
      rw [h1] at heq
      apply h0
      linarith
  · have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    constructor
    · intro heq
      simp [shearEquiv] at heq
      apply ht1
      field_simp [hsub]
      linarith
    · intro heq
      simp [shearEquiv] at heq
      apply ht2
      field_simp [hsub]
      linarith

end OMA.Proof_Erdos101_shear

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H1 :=
  OMA.Proof_Erdos101_shear.main_proof
