import OMAStatements.S_arxiv_2505_08211

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08211.main := by
  intro k i j hi1 hik hj1 hjk hij M z I hI h
  unfold OMA.S_arxiv_2505_08211.minor
  set f := I.orderEmbOfFin (rfl : I.card = I.card)
  set g := (OMA.S_arxiv_2505_08211.firstIndices k i).orderEmbOfFin h
  set p : Fin k := ⟨j - 1, by omega⟩
  set q : Fin k := ⟨j, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]; omega
  have hB : OMA.S_arxiv_2505_08211.braidMatrix k j z =
      transvection p q (z - 1) * transvection q p 1 * transvection p q (-1) := by
    have hqp : q ≠ p := hpq.symm
    ext a b
    by_cases hbq : b = q
    · rw [hbq, mul_transvection_apply_same, mul_transvection_apply_of_ne _ _ _ _ hqp,
        mul_transvection_apply_same]
      simp only [OMA.S_arxiv_2505_08211.braidMatrix, transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.ext_iff, p, q]
      split_ifs <;> first | omega | (simp only [and_true] at *; omega) | (simp; done) | ring
    · rw [mul_transvection_apply_of_ne _ _ _ _ hbq]
      by_cases hbp : b = p
      · rw [hbp, mul_transvection_apply_same]
        simp only [OMA.S_arxiv_2505_08211.braidMatrix, transvection, Matrix.add_apply,
          Matrix.one_apply, Matrix.single_apply, Fin.ext_iff, p, q]
        split_ifs <;> first | omega | (simp only [and_true] at *; omega) | (simp; done) | ring
      · rw [mul_transvection_apply_of_ne _ _ _ _ hbp]
        simp only [OMA.S_arxiv_2505_08211.braidMatrix, transvection, Matrix.add_apply,
          Matrix.one_apply, Matrix.single_apply, Fin.ext_iff, p, q] at hbp hbq ⊢
        split_ifs <;> first | omega | (simp only [and_true] at *; omega) | (simp; done) | ring
  rw [hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hg : Function.Injective g := g.injective
  -- columns fixed: transvection affecting a column outside the range of g
  have hout : ∀ (A : Matrix (Fin k) (Fin k) ℂ) (a b : Fin k) (c : ℂ),
      (∀ t, g t ≠ b) → (A * transvection a b c).submatrix f g = A.submatrix f g := by
    intro A a b c hb
    ext r t
    simp [mul_transvection_apply_of_ne _ _ _ _ (hb t)]
  have hin : ∀ (A : Matrix (Fin k) (Fin k) ℂ) (a b : Fin I.card) (c : ℂ),
      (A * transvection (g a) (g b) c).submatrix f g = A.submatrix f g * transvection a b c := by
    intro A a b c
    ext r t
    by_cases ht : t = b
    · subst ht; simp
    · have : g t ≠ g b := fun e => ht (hg e)
      simp [mul_transvection_apply_of_ne _ _ _ _ this, mul_transvection_apply_of_ne _ _ _ _ ht]
  have hmemg : ∀ t, (g t).val < i := by
    intro t
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ h t)).2
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · -- i < j: the affected columns lie outside [i]
    have hp : ∀ t, g t ≠ p := fun t e => by
      have := hmemg t; rw [e] at this; simp [p] at this; omega
    have hq : ∀ t, g t ≠ q := fun t e => by
      have := hmemg t; rw [e] at this; simp [q] at this; omega
    rw [hout _ _ _ _ hq, hout _ _ _ _ hp, hout _ _ _ _ hq]
  · -- j < i: both affected columns lie in [i]
    have hrange : ∀ x : Fin k, x.val < i → ∃ t, g t = x := by
      intro x hx
      have : x ∈ Set.range g := by
        rw [Finset.range_orderEmbOfFin]
        simp [OMA.S_arxiv_2505_08211.firstIndices, hx]
      exact this
    obtain ⟨p', hp'⟩ := hrange p (by simp [p]; omega)
    obtain ⟨q', hq'⟩ := hrange q (by simp [q]; omega)
    have hpq' : p' ≠ q' := fun e => hpq (by rw [← hp', ← hq', e])
    rw [← hp', ← hq', hin, hin, hin, det_mul, det_mul, det_mul,
      det_transvection_of_ne _ _ hpq', det_transvection_of_ne _ _ hpq'.symm]
    simp [det_transvection_of_ne _ _ hpq']
