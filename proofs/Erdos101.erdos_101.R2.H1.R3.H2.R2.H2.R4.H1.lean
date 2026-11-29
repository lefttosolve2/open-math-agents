import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4
-- Credit: @diesimones
-- H1 := ∀ S : Finset ℝ², ∃ e : ℝ² ≃ₗ[ℝ] ℝ²,     ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (e p) 0 ≠ (e q) 0 ∧ (e p) 1 ≠ (e q) 1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := by
  classical
  intro S
  let D : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := S ×ˢ S
  let Bc : Finset ℝ := D.image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset Bc
  have heq : ∀ p q : EuclideanSpace ℝ (Fin 2), p 0 = q 0 → p 1 = q 1 → p = q := by
    intro p q h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hu : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p 0 - q 0) + c * (p 1 - q 1) ≠ 0 := by
    intro p hp q hq hpq h
    by_cases hy : p 1 - q 1 = 0
    · apply hpq
      apply heq
      · rw [hy, mul_zero, add_zero] at h
        linarith
      · linarith
    · apply hc
      rw [Finset.mem_image]
      refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      field_simp
      linarith
  let Bd : Finset ℝ := D.image
    (fun pq => -(pq.1 1 - pq.2 1) / ((pq.1 0 - pq.2 0) + c * (pq.1 1 - pq.2 1)))
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset Bd
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, c; d, 1 + d * c]
  let M' : Matrix (Fin 2) (Fin 2) ℝ := !![1 + d * c, -c; -d, 1]
  have h1 : M * M' = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, M', Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h2 : M' * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, M', Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  let e0 : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofLinear (Matrix.toLin' M) (Matrix.toLin' M')
    (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (e0.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm)
  have he0 : ∀ p : EuclideanSpace ℝ (Fin 2), (e p) 0 = p 0 + c * p 1 := by
    intro p
    simp [e, e0, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have he1 : ∀ p : EuclideanSpace ℝ (Fin 2), (e p) 1 = d * (p 0 + c * p 1) + p 1 := by
    intro p
    simp [e, e0, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨e, fun p hp q hq hpq => ⟨?_, ?_⟩⟩
  · rw [he0, he0]
    intro h
    exact hu p hp q hq hpq (by linarith)
  · rw [he1, he1]
    intro h
    have hu' := hu p hp q hq hpq
    apply hd
    rw [Finset.mem_image]
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    dsimp only
    rw [div_eq_iff hu']
    linear_combination -h
