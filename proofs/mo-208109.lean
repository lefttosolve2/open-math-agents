import OMAStatements.S_mo_208109
import Mathlib

open Matrix

theorem OMA.sum_eig_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i)^2 = ∑ i, ∑ j, (A i j)^2 := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hUU : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := Unitary.coe_star_mul_self _
  generalize (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = U at hspec hUU
  have h1 : (A * A).trace = ∑ i, (hA.eigenvalues i)^2 := by
    have h2 : A * A = U * (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
        diagonal (RCLike.ofReal ∘ hA.eigenvalues)) * star U := by
      calc A * A = (U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) *
            (U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) := by rw [← hspec]
        _ = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star U * U) *
            diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    rw [h2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    simp [sq]
  rw [← h1, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h3 := hA.apply i j
  simp only [star_trivial] at h3
  rw [h3, sq]

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hD : (OMA.S_mo_208109.D x).IsHermitian :=
    Matrix.IsHermitian.ext (fun i j => by simp [OMA.S_mo_208109.D, dist_comm])
  have hH : (OMA.S_mo_208109.H x).IsHermitian :=
    Matrix.IsHermitian.ext (fun i j => by simp [OMA.S_mo_208109.H, dist_comm])
  refine ⟨hD, hH, ?_⟩
  have e1 : ∑ i, (hD.eigenvalues i)^2 = ∑ i, ∑ j, OMA.S_mo_208109.H x i j := by
    rw [OMA.sum_eig_sq]; rfl
  have e2 : ∑ i, (hH.eigenvalues i)^2 = ∑ i, ∑ j, (OMA.S_mo_208109.H x i j)^2 :=
    OMA.sum_eig_sq _ hH
  show ∑ i, (hD.eigenvalues i)^2 = ∑ i, ∑ j, OMA.S_mo_208109.H x i j ∧
    ∑ i, (hH.eigenvalues i)^2 ≤ (∑ i, (hD.eigenvalues i)^2)^2 ∧
    (∑ i, (hD.eigenvalues i)^2)^2 ≤ (n : ℝ)^2 * ∑ i, (hH.eigenvalues i)^2
  rw [e1, e2]
  have hnn : ∀ p : Fin n × Fin n, 0 ≤ OMA.S_mo_208109.H x p.1 p.2 := fun p => by
    simp only [OMA.S_mo_208109.H, Matrix.of_apply]; positivity
  have c1 : ∑ i, ∑ j, OMA.S_mo_208109.H x i j =
      ∑ p : Fin n × Fin n, OMA.S_mo_208109.H x p.1 p.2 :=
    (Fintype.sum_prod_type' (fun i j => OMA.S_mo_208109.H x i j)).symm
  have c2 : ∑ i, ∑ j, (OMA.S_mo_208109.H x i j)^2 =
      ∑ p : Fin n × Fin n, (OMA.S_mo_208109.H x p.1 p.2)^2 :=
    (Fintype.sum_prod_type' (fun i j => (OMA.S_mo_208109.H x i j)^2)).symm
  rw [c1, c2]
  refine ⟨rfl, Finset.sum_sq_le_sq_sum_of_nonneg (fun p _ => hnn p), ?_⟩
  have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n × Fin n)))
    (f := fun p => OMA.S_mo_208109.H x p.1 p.2)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h4
  rw [sq (n : ℝ)]
  exact h4
