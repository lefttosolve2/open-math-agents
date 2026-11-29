import OMAStatements.S_mo_377940
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Complex.Basic

/-!
# Proof of mo-377940

We prove the Gershgorin disk eigenvalue bound for the scaled saddle-point block matrix
by taking an eigenvector `v` for `z`, choosing an index `idx` maximizing `‖v idx‖`,
and applying the triangle inequality to the `idx`-th row of `(T.map ofReal) *ᵥ v = z • v`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_377940.main := by
  intro n m A B a b _hmn _hA T z hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hv_eq : (T.map Complex.ofReal) *ᵥ v = z • v := by
    simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
  obtain ⟨idx0, hidx0⟩ := Function.ne_iff.mp hv.2
  have hne : (Finset.univ : Finset (Fin n ⊕ Fin m)).Nonempty := ⟨idx0, Finset.mem_univ idx0⟩
  obtain ⟨idx, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun x => ‖v x‖) hne
  have hpos : 0 < ‖v idx‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hidx0) (hmax idx0 (Finset.mem_univ idx0))
  cases idx with
  | inl i =>
    left
    refine ⟨i, ?_⟩
    have hrow :
        (∑ j : Fin n, ((a * A i j : ℝ) : ℂ) * v (Sum.inl j)) +
        (∑ j : Fin m, ((a * B j i : ℝ) : ℂ) * v (Sum.inr j)) = z * v (Sum.inl i) := by
      have h := congr_fun hv_eq (Sum.inl i)
      simpa [T, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h
    have hsplit :
        ((a * A i i : ℝ) : ℂ) * v (Sum.inl i) +
        (∑ j ∈ Finset.univ.erase i, ((a * A i j : ℝ) : ℂ) * v (Sum.inl j)) =
        ∑ j : Fin n, ((a * A i j : ℝ) : ℂ) * v (Sum.inl j) :=
      Finset.add_sum_erase Finset.univ (fun j => ((a * A i j : ℝ) : ℂ) * v (Sum.inl j))
        (Finset.mem_univ i)
    have hdiff :
        (z - ((a * A i i : ℝ) : ℂ)) * v (Sum.inl i) =
        (∑ j ∈ Finset.univ.erase i, ((a * A i j : ℝ) : ℂ) * v (Sum.inl j)) +
        (∑ j : Fin m, ((a * B j i : ℝ) : ℂ) * v (Sum.inr j)) := by
      linear_combination -hrow - hsplit
    have hnorm : ‖z - ((a * A i i : ℝ) : ℂ)‖ * ‖v (Sum.inl i)‖ ≤
        (|a| * ((∑ j ∈ Finset.univ.erase i, |A i j|) + ∑ j, |B j i|)) * ‖v (Sum.inl i)‖ := by
      calc ‖z - ((a * A i i : ℝ) : ℂ)‖ * ‖v (Sum.inl i)‖
          = ‖(z - ((a * A i i : ℝ) : ℂ)) * v (Sum.inl i)‖ := (norm_mul _ _).symm
        _ = ‖(∑ j ∈ Finset.univ.erase i, ((a * A i j : ℝ) : ℂ) * v (Sum.inl j)) +
              (∑ j : Fin m, ((a * B j i : ℝ) : ℂ) * v (Sum.inr j))‖ := by rw [hdiff]
        _ ≤ ‖∑ j ∈ Finset.univ.erase i, ((a * A i j : ℝ) : ℂ) * v (Sum.inl j)‖ +
            ‖∑ j : Fin m, ((a * B j i : ℝ) : ℂ) * v (Sum.inr j)‖ := norm_add_le _ _
        _ ≤ (∑ j ∈ Finset.univ.erase i, ‖((a * A i j : ℝ) : ℂ) * v (Sum.inl j)‖) +
            (∑ j : Fin m, ‖((a * B j i : ℝ) : ℂ) * v (Sum.inr j)‖) :=
            add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
        _ ≤ (∑ j ∈ Finset.univ.erase i, (|a| * |A i j|) * ‖v (Sum.inl i)‖) +
            (∑ j : Fin m, (|a| * |B j i|) * ‖v (Sum.inl i)‖) := by
            apply add_le_add
            · apply Finset.sum_le_sum
              intro j _
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (hmax (Sum.inl j) (Finset.mem_univ _)) (by positivity)
            · apply Finset.sum_le_sum
              intro j _
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (hmax (Sum.inr j) (Finset.mem_univ _)) (by positivity)
        _ = (|a| * ((∑ j ∈ Finset.univ.erase i, |A i j|) + ∑ j, |B j i|)) * ‖v (Sum.inl i)‖ := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
            ring
    exact le_of_mul_le_mul_right hnorm hpos
  | inr k =>
    right
    refine ⟨k, ?_⟩
    have hrow :
        (∑ j : Fin n, ((b * B k j : ℝ) : ℂ) * v (Sum.inl j)) = z * v (Sum.inr k) := by
      have h := congr_fun hv_eq (Sum.inr k)
      simpa [T, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h
    have hnorm : ‖z‖ * ‖v (Sum.inr k)‖ ≤ (|b| * ∑ j, |B k j|) * ‖v (Sum.inr k)‖ := by
      calc ‖z‖ * ‖v (Sum.inr k)‖
          = ‖z * v (Sum.inr k)‖ := (norm_mul _ _).symm
        _ = ‖∑ j : Fin n, ((b * B k j : ℝ) : ℂ) * v (Sum.inl j)‖ := by rw [← hrow]
        _ ≤ ∑ j : Fin n, ‖((b * B k j : ℝ) : ℂ) * v (Sum.inl j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, (|b| * |B k j|) * ‖v (Sum.inr k)‖ := by
            apply Finset.sum_le_sum
            intro j _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hmax (Sum.inl j) (Finset.mem_univ _)) (by positivity)
        _ = (|b| * ∑ j, |B k j|) * ‖v (Sum.inr k)‖ := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
    exact le_of_mul_le_mul_right hnorm hpos
