import OMAStatements.S_arxiv_2302_09354

open OMA.S_arxiv_2302_09354

namespace OMA.P_arxiv_2302_09354

theorem qint_ne_zero (n : ℕ) (hn : 0 < n) : qint n ≠ 0 := by
  intro h
  have h1 : qint n * (RatFunc.X - 1) = RatFunc.X ^ n - 1 := by
    unfold qint; exact geom_sum_mul _ _
  rw [h, zero_mul] at h1
  have h2 : (RatFunc.X : RatFunc ℚ) ^ n = 1 := by
    have := h1.symm; exact sub_eq_zero.mp this
  have h3 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n) = algebraMap _ _ 1 := by
    rw [map_pow, RatFunc.algebraMap_X, map_one, h2]
  have h4 := RatFunc.algebraMap_injective ℚ h3
  have := congrArg Polynomial.natDegree h4
  simp at this
  omega

theorem qfact_ne_zero (n : ℕ) : qfact n ≠ 0 := by
  unfold qfact
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact qint_ne_zero _ (by omega)

theorem gaussProd_eq (n : ℕ) (j : Fin n → ℕ) :
    gaussProd n j = qfact (∑ i, j i) / ∏ k, qfact (j k) := by
  induction n with
  | zero => simp [gaussProd, qfact]
  | succ n ih =>
    unfold gaussProd
    rw [Fin.prod_univ_castSucc]
    have hS : ∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i => i ≤ Fin.castSucc k), j i)
        = ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), (j ∘ Fin.castSucc) i := by
      intro k
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp [Fin.castSucc_le_castSucc_iff]
    have hL : (∑ i ∈ Finset.univ.filter (fun i => i ≤ Fin.last n), j i) = ∑ i, j i := by
      rw [Finset.filter_true_of_mem (fun i _ => Fin.le_last i)]
    simp only [hS, hL]
    have := ih (j ∘ Fin.castSucc)
    unfold gaussProd at this
    simp only [Function.comp] at this ⊢
    rw [this]
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    unfold gauss
    rw [Nat.add_sub_cancel]
    have h1 := qfact_ne_zero (∑ i : Fin n, j (Fin.castSucc i))
    have h2 := qfact_ne_zero (j (Fin.last n))
    have h3 : ∏ i : Fin n, qfact (j (Fin.castSucc i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => qfact_ne_zero _)
    field_simp

end OMA.P_arxiv_2302_09354

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354.main := by
  intro n j ω
  rw [OMA.P_arxiv_2302_09354.gaussProd_eq, OMA.P_arxiv_2302_09354.gaussProd_eq]
  simp only [Function.comp]
  rw [Equiv.sum_comp ω j, Equiv.prod_comp ω (fun k => qfact (j k))]
