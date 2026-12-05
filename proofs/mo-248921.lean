import OMAStatements.S_mo_248921

open OMA.S_mo_248921 in
theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ hpos ht ⟨huv, hopt⟩
  simp only
  have hl1a : l1 a = ∑ i, a i := by
    unfold l1; exact Finset.sum_congr rfl (fun i _ => abs_of_pos (hpos i))
  have hy0 : 0 ≤ l2 v := Real.sqrt_nonneg _
  -- l1 a ≤ l1 u + √n * l2 v
  have hCS : l1 v ≤ Real.sqrt n * l2 v := by
    unfold l1 l2
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|)
    simpa [sq_abs] using this
  have htri : l1 a ≤ l1 u + l1 v := by
    rw [← huv]; unfold l1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by simpa using abs_add_le (u i) (v i))
  have h0 := hopt 0
  have hl10 : l1 (a - 0) = l1 a := by simp
  have hl20 : l2 (0 : Fin n → ℝ) = 0 := by simp [l2]
  rw [hl10, hl20, mul_zero, add_zero] at h0
  have hA : 0 ≤ l1 a - (l1 u + t * l2 v) := by linarith
  have hB : l1 a - (l1 u + t * l2 v) ≤ (Real.sqrt n - t) * l2 v := by nlinarith
  refine ⟨⟨hA, hB⟩, ?_, ?_⟩
  · intro δ hδ hδa
    have h1 := hopt (fun _ => δ)
    have e1 : l1 (a - fun _ => δ) = l1 a - n * δ := by
      rw [hl1a]; unfold l1
      rw [Finset.sum_congr rfl (fun i _ => abs_of_nonneg (show (0:ℝ) ≤ (a - fun (_ : Fin n) => δ) i by
        simp only [Pi.sub_apply]; linarith [hδa i]))]
      simp [Finset.sum_sub_distrib]
    have e2 : l2 (fun _ : Fin n => δ) = Real.sqrt n * δ := by
      unfold l2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hδ]
    rw [e1, e2] at h1
    have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
    nlinarith
  · intro hlt
    have hy : l2 v = 0 := by
      by_contra hne
      have : 0 < l2 v := lt_of_le_of_ne hy0 (Ne.symm hne)
      nlinarith
    refine ⟨?_, hy⟩
    rw [hy] at hA hB; simp at hA hB; linarith
