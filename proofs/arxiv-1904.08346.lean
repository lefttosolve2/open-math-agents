import OMAStatements.S_arxiv_1904_08346

namespace OMA.S_arxiv_1904_08346

open scoped BigOperators
open MvPolynomial

lemma generator_sq {n : ℕ} (i : Fin n) :
    generator i ^ 2 = (-2 : ℂ) •
      ∑ j ∈ Finset.univ.filter (· < i), generator i * generator j := by
  have h : Ideal.Quotient.mk (relations n)
      (X i ^ 2 + 2 * X i * ∑ j ∈ Finset.univ.filter (· < i), X j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  simp only [map_add, map_mul, map_pow, map_ofNat, map_sum] at h
  calc
    generator i ^ 2 = -(2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j) :=
      eq_neg_of_add_eq_zero_left h
    _ = _ := by
      rw [← Finset.mul_sum, neg_smul, ofNat_smul_eq_nsmul, two_nsmul, mul_assoc, two_mul]

lemma squarefree_span_eq_top (n : ℕ) :
    Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
  classical
  let q := Ideal.Quotient.mk (relations n)
  let S := Submodule.span ℂ (Set.range (squarefree (n := n)))
  let weight := Finsupp.weight (R := ℕ) (fun i : Fin n => i.val + 1)
  have add_single_exponent (e : Fin n →₀ ℕ) (i : Fin n) (k : ℕ) :
      q (monomial (e + Finsupp.single i k) 1) = q (monomial e 1) * generator i ^ k := by
    rw [monomial_add_single, map_mul, map_pow, generator]
  have hmon (d : Fin n →₀ ℕ) : q (monomial d 1) ∈ S := by
    induction d using (measure fun d : Fin n →₀ ℕ => weight d).wf.induction with
    | h d ih =>
      by_cases h : ∃ i, 2 ≤ d i
      · obtain ⟨i, hi⟩ := h
        let e := d - Finsupp.single i 2
        have he : e + Finsupp.single i 2 = d :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
        rw [← he, add_single_exponent, generator_sq, mul_smul_comm, Finset.mul_sum]
        apply S.smul_mem
        refine S.sum_mem fun j hj => ?_
        have hj' : j.val < i.val := (Finset.mem_filter.mp hj).2
        rw [← mul_assoc, ← pow_one (generator i), ← add_single_exponent,
          ← pow_one (generator j), ← add_single_exponent]
        refine ih _ ?_
        show weight (e + Finsupp.single i 1 + Finsupp.single j 1) < weight d
        rw [← he]
        simp only [map_add, Finsupp.weight_single, one_smul, two_smul, weight]
        omega
      · have hd (i : Fin n) (hi : i ∈ d.support) : d i = 1 := by
          have hn := Finsupp.mem_support_iff.mp hi
          have ht : ¬ 2 ≤ d i := fun hle => h ⟨i, hle⟩
          omega
        apply Submodule.subset_span
        refine ⟨d.support, ?_⟩
        rw [← prod_X_pow_eq_monomial, map_prod, squarefree]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [hd i hi, pow_one, generator]
  apply top_unique
  intro x hx
  clear hx
  change x ∈ S
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := relations n) x
  change q p ∈ S
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hc : monomial d c = c • monomial d (1 : ℂ) := by simp [smul_monomial]
    rw [hc]
    change Ideal.Quotient.mkₐ ℂ (relations n) (c • monomial d 1) ∈ S
    rw [map_smul]
    exact S.smul_mem c (hmon d)
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add]
    exact S.add_mem h₁ h₂

end OMA.S_arxiv_1904_08346

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  have h := OMA.S_arxiv_1904_08346.squarefree_span_eq_top n
  refine ⟨h, ?_⟩
  simpa only [Fintype.card_finset, Fintype.card_fin] using finrank_le_of_span_eq_top h
