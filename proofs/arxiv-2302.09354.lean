import OMAStatements.S_arxiv_2302_09354

open scoped BigOperators

namespace D8QuantumMultinomial

open OMA.S_arxiv_2302_09354

theorem qint_succ_ne_zero (n : ℕ) : qint (n + 1) ≠ 0 := by
  let P : Polynomial ℚ := ∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i
  have hm : algebraMap (Polynomial ℚ) (RatFunc ℚ) P = qint (n + 1) := by
    simp [P, qint, map_sum, map_pow]
  intro h
  have hp : P = 0 := (RatFunc.algebraMap_injective ℚ) (by rw [hm, h, map_zero])
  have he := congrArg (Polynomial.eval (0 : ℚ)) hp
  simp [P, Finset.sum_range_succ', Polynomial.eval_finsetSum] at he

theorem qfact_ne_zero (n : ℕ) : qfact n ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => qint_succ_ne_zero i)

theorem prefix_castSucc {n : ℕ} (j : Fin (n + 1) → ℕ) (k : Fin n) :
    (∑ i ∈ Finset.univ.filter (fun i => i ≤ k.castSucc), j i) =
      ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), j i.castSucc := by
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  have hn : ¬ Fin.last n ≤ k.castSucc := by
    simp only [Fin.le_iff_val_le_val, Fin.val_last, Fin.val_castSucc]
    omega
  simp only [Fin.castSucc_le_castSucc_iff, if_neg hn, add_zero]

theorem prod_succ (n : ℕ) (j : Fin (n + 1) → ℕ) :
    gaussProd (n + 1) j = gaussProd n (fun i => j i.castSucc) *
      gauss (∑ i, j i) (j (Fin.last n)) := by
  unfold gaussProd
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    rw [prefix_castSucc]
  · congr 1
    apply Finset.sum_congr
    · ext i
      simp [Fin.le_last]
    · intro i _
      rfl

theorem factorial_formula (n : ℕ) (j : Fin n → ℕ) :
    gaussProd n j = qfact (∑ i, j i) / ∏ i, qfact (j i) := by
  induction n with
  | zero => simp [gaussProd, qfact]
  | succ n ih =>
    rw [prod_succ, ih, gauss, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    rw [Nat.add_sub_cancel]
    have hp : (∏ i : Fin n, qfact (j i.castSucc)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun _ _ => qfact_ne_zero _)
    field_simp [qfact_ne_zero, hp]

theorem whole (n : ℕ) (j : Fin n → ℕ) (ω : Equiv.Perm (Fin n)) :
    gaussProd n j = gaussProd n (j ∘ ω) := by
  rw [factorial_formula, factorial_formula]
  have hs : (∑ i, j (ω i)) = ∑ i, j i := Equiv.sum_comp ω j
  have hp : (∏ i, qfact (j (ω i))) = ∏ i, qfact (j i) :=
    Equiv.prod_comp ω (fun i => qfact (j i))
  simpa only [Function.comp_apply, hs, hp]

end D8QuantumMultinomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354.main := D8QuantumMultinomial.whole
