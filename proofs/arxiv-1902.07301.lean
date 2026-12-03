import OMAStatements.S_arxiv_1902_07301

open OMA.S_arxiv_1902_07301 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  intro P _ _ δ hcde I k hk hper
  have hrow : ∀ (J : LowerSet P) (p : P), leave p (row J) = enter p J := by
    intro J p
    have key : Maximal (· ∈ row J) p ↔ Minimal (· ∉ J) p :=
      (setOfPred_minimal_antichain _).maximal_mem_lowerClosure_iff_mem
    unfold leave enter
    by_cases h : Minimal (· ∉ J) p
    · rw [if_pos (key.2 h), if_pos h]
    · rw [if_neg (mt key.1 h), if_neg h]
  classical
  let w : LowerSet P → ℝ := fun J => (((Finset.range k).filter (fun i => row^[i] I = J)).card : ℝ)
  have hsum : ∀ f : LowerSet P → ℝ, ∑ J, w J * f J = ∑ i ∈ Finset.range k, f (row^[i] I) := by
    intro f
    rw [← Finset.sum_fiberwise' (Finset.range k) (fun i => row^[i] I) f]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hw : ∀ J, 0 ≤ w J := fun J => Nat.cast_nonneg _
  have hbal : ∀ p, (∑ J, w J * enter p J) = ∑ J, w J * leave p J := by
    intro p
    rw [hsum, hsum]
    have h1 : ∀ i, enter p (row^[i] I) = leave p (row^[i + 1] I) := by
      intro i
      rw [Function.iterate_succ_apply', hrow]
    simp only [h1]
    have h2 := Finset.sum_range_succ' (fun i => leave p (row^[i] I)) k
    have h3 := Finset.sum_range_succ (fun i => leave p (row^[i] I)) k
    simp only [hper, Function.iterate_zero, id] at h2 h3
    linarith
  have := hcde w hw hbal
  rw [hsum] at this
  have hw1 : ∑ J, w J = ∑ J, w J * 1 := by simp
  rw [this, hw1, hsum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring
