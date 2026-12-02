import OMAStatements.S_arxiv_1902_07301

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  open OMA.S_arxiv_1902_07301 Finset Function in
  classical
  intro P _ _ δ h I k hk hcycle
  let O (i : ℕ) := row^[i] I
  let w (J : LowerSet P) : ℝ := ((range k).filter (fun i => O i = J)).card
  have weighted (g : LowerSet P → ℝ) : (∑ J, w J * g J) = ∑ i ∈ range k, g (O i) := by
    rw [← sum_fiberwise' (range k) O g]
    apply sum_congr rfl
    intro J _
    simp [w,nsmul_eq_mul]
  have rotate (g : LowerSet P → ℝ) :
      (∑ i ∈ range k, g (O (i+1))) = ∑ i ∈ range k, g (O i) := by
    have h1 := sum_range_succ' (fun i => g (O i)) k
    have h2 := sum_range_succ (fun i => g (O i)) k
    rw [h2] at h1
    have hO : O k = O 0 := by simpa [O] using hcycle
    rw [hO] at h1
    linarith
  have toggle (p : P) (J : LowerSet P) : enter p J = leave p (row J) := by
    have h' := (setOfPred_minimal_antichain (fun q : P => q ∉ J)).maximal_mem_lowerClosure_iff_mem
      (x := p)
    change Maximal (· ∈ row J) p ↔ Minimal (· ∉ J) p at h'
    unfold enter leave
    exact if_congr h'.symm rfl rfl
  have balance (p : P) : (∑ J, w J * enter p J) = ∑ J, w J * leave p J := by
    rw [weighted,weighted,← rotate (leave p)]
    apply sum_congr rfl
    intro i _
    rw [toggle,show O (i+1) = row (O i) by simp [O,Function.iterate_succ_apply']]
  have eq := h w (fun _ => by dsimp [w]; positivity) balance
  have hw : (∑ J, w J) = (k : ℝ) := by
    simpa [sum_const,nsmul_eq_mul] using weighted (fun _ => 1)
  rw [weighted,hw,mul_comm] at eq
  exact eq
