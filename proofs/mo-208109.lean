import OMAStatements.S_mo_208109

-- Problem: Relation between Euclidean distance matrices and squared-distance matrices
-- Upstream: formal-conjectures statements/mo-208109.lean:0 (declaration OMA.S_mo_208109.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
For a real symmetric matrix `A`, the spectral theorem `A = U Λ Uᵀ` gives
`Σ λᵢ² = tr(A A) = Σᵢⱼ Aᵢⱼ²`. With `hᵢⱼ = dᵢⱼ² ≥ 0` this yields `sD = Σ hᵢⱼ` and
`sH = Σ hᵢⱼ²`; then `Σ h² ≤ (Σ h)²` (nonnegative terms) and `(Σ h)² ≤ n² Σ h²`
(Cauchy–Schwarz over the `n²` pairs).
-/

namespace OMA.MO208109
open Matrix OMA.S_mo_208109

theorem trace_sq_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, (hA.eigenvalues i)^2 := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  set Λ : Matrix (Fin n) (Fin n) ℝ := diagonal (RCLike.ofReal ∘ hA.eigenvalues) with hΛ
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  conv_lhs => rw [hs]
  have h1 : U * Λ * star U * (U * Λ * star U) = U * (Λ * Λ * star U) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
  rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one, hΛ,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

theorem sum_sq_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i)^2 = ∑ i, ∑ j, (A i j)^2 := by
  rw [← trace_sq_eq A hA]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : A j i = A i j := by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [h, sq]

theorem herm_of_symm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i j, A j i = A i j) :
    A.IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, h]

theorem solution_main' : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hDs : ∀ i j, D x j i = D x i j := fun i j => by simp [D, dist_comm]
  have hHs : ∀ i j, H x j i = H x i j := fun i j => by simp [H, dist_comm]
  refine ⟨herm_of_symm _ hDs, herm_of_symm _ hHs, ?_⟩
  intro sD sH
  have hsD : sD = ∑ i, ∑ j, H x i j := by
    simp only [sD]
    rw [sum_sq_eigenvalues]
    simp [D, H]
  have hsH : sH = ∑ i, ∑ j, (H x i j)^2 := by
    simp only [sH]
    rw [sum_sq_eigenvalues]
  -- pass to sums over pairs
  set h : Fin n × Fin n → ℝ := fun p => H x p.1 p.2 with hh
  have hpos : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), 0 ≤ h p := fun p _ => by
    simp [hh, H]
  have e1 : ∑ i, ∑ j, H x i j = ∑ p, h p :=
    (Fintype.sum_prod_type' (fun i j => H x i j)).symm
  have e2 : ∑ i, ∑ j, (H x i j)^2 = ∑ p, (h p)^2 :=
    (Fintype.sum_prod_type' (fun i j => (H x i j)^2)).symm
  refine ⟨hsD, ?_, ?_⟩
  · rw [hsH, hsD, e1, e2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg hpos
  · rw [hsH, hsD, e1, e2]
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n × Fin n))) (f := h)
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using this

end OMA.MO208109

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := OMA.MO208109.solution_main'
