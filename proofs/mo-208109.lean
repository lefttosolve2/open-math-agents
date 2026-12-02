import OMAStatements.S_mo_208109
import Mathlib

open Matrix OMA.S_mo_208109

theorem OMA.sumeig208109 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i) ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin n) (Fin n) ℝ,
      V = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := ⟨_, rfl⟩
  have hVV : star V * V = 1 := by
    rw [hV]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = V * diagonal hA.eigenvalues * star V := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [hV]
    have e : (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℝ) = hA.eigenvalues := by
      funext i
      rfl
    rw [e] at h
    exact h
  have h1 : A * A = V * (diagonal hA.eigenvalues * diagonal hA.eigenvalues) * star V := by
    have h0 : (V * diagonal hA.eigenvalues * star V) * (V * diagonal hA.eigenvalues * star V)
        = V * (diagonal hA.eigenvalues * diagonal hA.eigenvalues) * star V := by
      calc (V * diagonal hA.eigenvalues * star V) * (V * diagonal hA.eigenvalues * star V)
          = V * diagonal hA.eigenvalues * (star V * V) * diagonal hA.eigenvalues * star V := by
            simp only [Matrix.mul_assoc]
        _ = V * (diagonal hA.eigenvalues * diagonal hA.eigenvalues) * star V := by
            rw [hVV]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [← hspec] at h0
    exact h0
  have h2 : (A * A).trace = ∑ i, (hA.eigenvalues i) ^ 2 := by
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have h3 : (A * A).trace = ∑ i, ∑ j, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hs : A j i = A i j := by
      have h4 := hA.apply i j
      simpa using h4
    rw [hs]
    ring
  rw [← h2, h3]

theorem OMA.sqsum208109 {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hD : (D x).IsHermitian := by
    ext i j
    simp [D, dist_comm]
  have hH : (H x).IsHermitian := by
    ext i j
    simp [H, dist_comm]
  refine ⟨hD, hH, ?_⟩
  have e1 := OMA.sumeig208109 (D x) hD
  have e2 := OMA.sumeig208109 (H x) hH
  have eD : ∀ i j, (D x i j) ^ 2 = H x i j := fun i j => rfl
  simp only [eD] at e1
  have hnn : ∀ i j, 0 ≤ H x i j := fun i j => by
    rw [← eD]
    exact sq_nonneg _
  show (∑ i, (hD.eigenvalues i) ^ 2) = ∑ i, ∑ j, H x i j ∧
    (∑ i, (hH.eigenvalues i) ^ 2) ≤ (∑ i, (hD.eigenvalues i) ^ 2) ^ 2 ∧
    (∑ i, (hD.eigenvalues i) ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ i, (hH.eigenvalues i) ^ 2
  rw [e1, e2]
  refine ⟨rfl, ?_, ?_⟩
  · calc ∑ i, ∑ j, (H x i j) ^ 2 ≤ ∑ i, (∑ j, H x i j) ^ 2 :=
        Finset.sum_le_sum fun i _ => OMA.sqsum208109 Finset.univ (fun j => H x i j)
          (fun j _ => hnn i j)
      _ ≤ (∑ i, ∑ j, H x i j) ^ 2 :=
        OMA.sqsum208109 Finset.univ (fun i => ∑ j, H x i j)
          (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)
  · have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => ∑ j, H x i j)
    have h2 : ∀ i : Fin n, (∑ j, H x i j) ^ 2 ≤ (n : ℝ) * ∑ j, (H x i j) ^ 2 := by
      intro i
      have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun j => H x i j)
      simpa using h3
    have h4 : ∑ i : Fin n, (∑ j, H x i j) ^ 2 ≤ ∑ i : Fin n, (n : ℝ) * ∑ j, (H x i j) ^ 2 :=
      Finset.sum_le_sum fun i _ => h2 i
    rw [← Finset.mul_sum] at h4
    have h5 : (∑ i : Fin n, ∑ j, H x i j) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (∑ j, H x i j) ^ 2 := by
      simpa using h1
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [mul_le_mul_of_nonneg_left h4 hn]
