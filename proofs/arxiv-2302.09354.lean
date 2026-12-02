import OMAStatements.S_arxiv_2302_09354

open OMA.S_arxiv_2302_09354

private lemma qfact_ne_zero (n : ℕ) : qfact n ≠ 0 := by
  unfold qfact
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hmap : (algebraMap (Polynomial ℚ) (RatFunc ℚ))
      (∑ k ∈ Finset.range (i + 1), Polynomial.X ^ k) = qint (i + 1) := by
    simp [qint, map_sum, map_pow]
  rw [← hmap]
  apply RatFunc.algebraMap_ne_zero
  intro h
  have h₀ := congrArg (Polynomial.constantCoeff : Polynomial ℚ →+* ℚ) h
  simp [Finset.sum_range_succ'] at h₀

private lemma prefix_castSucc {n : ℕ} (j : Fin (n + 1) → ℕ) (k : Fin n) :
    (∑ i ∈ Finset.univ.filter (fun i => i ≤ k.castSucc), j i) =
      ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), j i.castSucc := by
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp

/-- The final prefix contains every index, adapted from `B1` in proofs/oeis-a005158.lean. -/
private lemma final_prefix (n : ℕ) :
    Finset.univ.filter (fun i : Fin (n + 1) => i ≤ Fin.last n) = Finset.univ := by
  ext i
  simp [Fin.le_last]

/-- The intermediate quantum factorials cancel in the product. -/
private lemma gaussProd_eq (n : ℕ) (j : Fin n → ℕ) :
    gaussProd n j = qfact (∑ i, j i) / ∏ i, qfact (j i) := by
  induction n with
  | zero => simp [gaussProd, qfact]
  | succ n ih =>
      rw [gaussProd, Fin.prod_univ_castSucc]
      have hprod :
          (∏ k : Fin n, gauss (∑ i ∈ Finset.univ.filter (fun i => i ≤ k.castSucc), j i)
            (j k.castSucc)) = gaussProd n (fun i => j i.castSucc) := by
        unfold gaussProd
        simp only [prefix_castSucc]
      rw [hprod, ih, Fin.prod_univ_castSucc, final_prefix, gauss,
        Fin.sum_univ_castSucc j, Nat.add_sub_cancel]
      field_simp [qfact_ne_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354.main := by
  intro n j ω
  simp only [gaussProd_eq, Function.comp_apply, Equiv.sum_comp,
    Equiv.prod_comp ω (fun i => qfact (j i))]
