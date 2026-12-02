import OMAStatements.S_arxiv_2302_09354

open Finset OMA.S_arxiv_2302_09354

namespace OMA.X_arxiv_2302_09354

private theorem qint_ne (n : ℕ) : qint (n + 1) ≠ 0 := by
  let p : Polynomial ℚ := ∑ i ∈ range (n + 1), Polynomial.X ^ i
  have he : qint (n+1) = algebraMap (Polynomial ℚ) (RatFunc ℚ) p := by
    simp [qint, p, RatFunc.algebraMap_X]
  have hp : p ≠ 0 := by
    intro hz
    have h := congrArg (Polynomial.eval (1 : ℚ)) hz
    simp [p, Polynomial.eval_finsetSum] at h
    have hn : (n+1 : ℚ) ≠ 0 := by positivity
    exact hn h
  rw [he]
  exact RatFunc.algebraMap_ne_zero hp

private theorem qfact_ne (n : ℕ) : qfact n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => qint_ne i)

private theorem telescope (F : ℕ → RatFunc ℚ) (hF : ∀ n, F n ≠ 0) (n : ℕ) :
    (∏ i : Fin n, F (i.val + 1) / F i.val) = F n / F 0 := by
  induction n with
  | zero => simp [hF]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ i : Fin n, F (i.val + 1) / F i.val) * (F (n + 1) / F n) = _
    rw [ih]
    field_simp [hF]

private theorem closedProduct (n : ℕ) (j : Fin n → ℕ) :
    gaussProd n j = qfact (∑ i, j i) / ∏ i, qfact (j i) := by
  let s (k : ℕ) : ℕ := ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.val < k), j i
  have hs0 : s 0 = 0 := by simp [s]
  have hsn : s n = ∑ i, j i := by simp [s, Fin.isLt]
  have hs (k : Fin n) : s (k.val + 1) = s k.val + j k := by
    have hfin : (univ : Finset (Fin n)).filter (fun i => i.val < k.val + 1) =
        insert k (univ.filter (fun i => i.val < k.val)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    simp only [s, hfin]
    rw [sum_insert (by simp)]
    exact Nat.add_comm _ _
  unfold gaussProd
  calc
    _ = ∏ k : Fin n, (qfact (s (k.val+1)) / qfact (s k.val)) / qfact (j k) := by
      apply prod_congr rfl
      intro k _
      have he : (univ.filter (fun i : Fin n => i ≤ k)) =
          (univ.filter (fun i : Fin n => i.val < k.val+1)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]
      rw [he]
      change gauss (s (k.val + 1)) (j k) = _
      have hsk := hs k
      rw [gauss, show s (k.val+1) - j k = s k.val by omega, div_div]
      rw [mul_comm]
    _ = (∏ k : Fin n, qfact (s (k.val+1)) / qfact (s k.val)) /
          ∏ k : Fin n, qfact (j k) := prod_div_distrib _ _
    _ = _ := by
      have ht := telescope (fun i => qfact (s i)) (fun _ => qfact_ne _) n
      rw [ht]
      simp [hsn, hs0, qfact]

end OMA.X_arxiv_2302_09354

open OMA.X_arxiv_2302_09354

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354.main := by
  intro n j ω
  rw [closedProduct, closedProduct]
  have hsum : (∑ i, j (ω i)) = ∑ i, j i := Equiv.sum_comp ω j
  have hprod : (∏ i, qfact (j (ω i))) = ∏ i, qfact (j i) := Equiv.prod_comp ω (fun i => qfact (j i))
  simpa only [Function.comp_apply, hsum, hprod]
