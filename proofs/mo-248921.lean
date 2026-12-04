import OMAStatements.S_mo_248921
import Mathlib

/-!
Comparing the optimal decomposition with `w = 0` gives `l1 u + t * l2 v ≤ l1 a`, and the triangle
inequality with the Cauchy-Schwarz bound `l1 v ≤ √n * l2 v` gives `l1 a ≤ l1 u + √n * l2 v`. These
two inequalities are the first claim, and they force `l2 v = 0` when `√n < t`. Comparing with the
constant vector `w = δ`, for which `l1 (a - w) = l1 a - n δ` and `l2 w = √n δ`, gives the lower
bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ hpos _ hopt
  obtain ⟨huv, hmin⟩ := hopt
  show (0 ≤ OMA.S_mo_248921.l1 a - (OMA.S_mo_248921.l1 u + t * OMA.S_mo_248921.l2 v) ∧
      OMA.S_mo_248921.l1 a - (OMA.S_mo_248921.l1 u + t * OMA.S_mo_248921.l2 v) ≤
        (Real.sqrt n - t) * OMA.S_mo_248921.l2 v) ∧
    (∀ δ : ℝ, 0 ≤ δ → (∀ i, δ ≤ a i) →
      (Real.sqrt n - t) * (Real.sqrt n * δ) ≤
        OMA.S_mo_248921.l1 a - (OMA.S_mo_248921.l1 u + t * OMA.S_mo_248921.l2 v)) ∧
    (Real.sqrt n < t → OMA.S_mo_248921.l1 u = OMA.S_mo_248921.l1 a ∧
      OMA.S_mo_248921.l2 v = 0)
  have hy0 : 0 ≤ OMA.S_mo_248921.l2 v := Real.sqrt_nonneg _
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hA : OMA.S_mo_248921.l1 u + t * OMA.S_mo_248921.l2 v ≤ OMA.S_mo_248921.l1 a := by
    have h := hmin 0
    have h2 : OMA.S_mo_248921.l2 (0 : Fin n → ℝ) = 0 := by
      unfold OMA.S_mo_248921.l2
      simp
    rw [sub_zero, h2, mul_zero, add_zero] at h
    exact h
  have hB : OMA.S_mo_248921.l1 a ≤
      OMA.S_mo_248921.l1 u + Real.sqrt n * OMA.S_mo_248921.l2 v := by
    have h1 : OMA.S_mo_248921.l1 a ≤ OMA.S_mo_248921.l1 u + OMA.S_mo_248921.l1 v := by
      unfold OMA.S_mo_248921.l1
      rw [← huv, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => abs_add_le (u i) (v i))
    have h2 : OMA.S_mo_248921.l1 v ≤ Real.sqrt n * OMA.S_mo_248921.l2 v := by
      unfold OMA.S_mo_248921.l1 OMA.S_mo_248921.l2
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      have h3 : (∑ i, |v i|) ^ 2 ≤ (n : ℝ) * ∑ i, v i ^ 2 := by
        have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => |v i|)
        simpa [sq_abs] using h4
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    linarith
  have e1 : (Real.sqrt n - t) * OMA.S_mo_248921.l2 v =
      Real.sqrt n * OMA.S_mo_248921.l2 v - t * OMA.S_mo_248921.l2 v := sub_mul _ _ _
  refine ⟨⟨by linarith, by rw [e1]; linarith⟩, ?_, ?_⟩
  · intro δ hδ0 hδ
    have h := hmin (fun _ => δ)
    have h1 : OMA.S_mo_248921.l1 (a - fun _ : Fin n => δ) =
        OMA.S_mo_248921.l1 a - n * δ := by
      unfold OMA.S_mo_248921.l1
      have e : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          |(a - fun _ : Fin n => δ) i| = |a i| - δ := by
        intro i _
        show |a i - δ| = |a i| - δ
        rw [abs_of_nonneg (sub_nonneg.mpr (hδ i)), abs_of_pos (hpos i)]
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have h2 : OMA.S_mo_248921.l2 (fun _ : Fin n => δ) = Real.sqrt n * δ := by
      unfold OMA.S_mo_248921.l2
      show Real.sqrt (∑ _i : Fin n, δ ^ 2) = Real.sqrt n * δ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ0]
    rw [h1, h2] at h
    have e2 : (Real.sqrt n - t) * (Real.sqrt n * δ) = n * δ - t * (Real.sqrt n * δ) := by
      linear_combination δ * hsn
    rw [e2]
    linarith
  · intro hlt
    have hy : OMA.S_mo_248921.l2 v = 0 := by
      by_contra hne
      have hpos' : 0 < OMA.S_mo_248921.l2 v := lt_of_le_of_ne hy0 (Ne.symm hne)
      have h5 := mul_pos (sub_pos.mpr hlt) hpos'
      rw [sub_mul] at h5
      linarith
    refine ⟨?_, hy⟩
    rw [hy] at hA hB
    linarith
