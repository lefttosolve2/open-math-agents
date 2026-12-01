import OMAStatements.S_arxiv_2406_06094

open Matrix OMA.S_arxiv_2406_06094

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06094.main := by
  classical
  intro ι _ _ A B U V d last hd _ hsmith hB
  have hscale (B' : Matrix ι ι ℤ) (n : ℤ) (h : A * B' = n • (1 : Matrix ι ι ℤ)) :
      d last ∣ n := by
    let C := V.inv * B' * U.inv
    have heq : diagonal d * C = n • (1 : Matrix ι ι ℤ) := by
      rw [← hsmith]
      calc
        _ = U.val * (A * B') * U.inv := by
          simp only [C, mul_assoc]
          rw [← mul_assoc V.val V.inv, V.val_inv, one_mul]
        _ = _ := by rw [h, Matrix.mul_smul, Matrix.smul_mul, mul_one, U.val_inv]
    refine ⟨C last last, ?_⟩
    simpa [Matrix.diagonal_mul] using (congrArg (fun M : Matrix ι ι ℤ => M last last) heq).symm
  refine ⟨hscale, fun p hp => ?_⟩
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℤ) < p := by linarith
  have hw : ∃ j i, ¬ (p : ℤ) ∣ B i j := by
    by_contra! hall
    choose c hc using hall
    let C : Matrix ι ι ℤ := of fun i j => c j i
    have hC : B = (p : ℤ) • C := by
      ext i j
      simpa only [Matrix.smul_apply, smul_eq_mul, C, Matrix.of_apply] using hc j i
    rw [hC, Matrix.mul_smul] at hB
    have hentry := congrArg (fun M : Matrix ι ι ℤ => M last last) hB
    have ht : d last = (p : ℤ) * (A * C) last last := by
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] using hentry.symm
    let n := (A * C) last last
    have hn : 0 < n := by
      change d last = (p : ℤ) * n at ht
      exact pos_of_mul_pos_right (ht ▸ hd last) hp0.le
    have hc' : A * C = n • (1 : Matrix ι ι ℤ) := by
      rw [show d last = (p : ℤ) * n from ht, mul_smul] at hB
      ext i j
      apply mul_left_cancel₀ (ne_of_gt hp0)
      simpa only [Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Matrix ι ι ℤ => M i j) hB
    have hle := Int.le_of_dvd hn (hscale C n hc')
    change d last = (p : ℤ) * n at ht
    nlinarith [mul_lt_mul_of_pos_right hp1 hn]
  obtain ⟨j, i, hi⟩ := hw
  refine ⟨j, fun k ⟨v, hv⟩ => hi ⟨v (some i), ?_⟩⟩
  simpa [dualColumn, omittedDirection, Pi.smul_apply, smul_eq_mul] using congrFun hv (some i)
