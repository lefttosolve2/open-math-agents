import OMAStatements.S_arxiv_1904_08346

namespace OMA.P_arxiv_1904_08346

open OMA.S_arxiv_1904_08346
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  let W : Submodule ℂ (DotLine n) := Submodule.span ℂ (Set.range (squarefree (n := n)))
  have hmem_sq : ∀ s : Finset (Fin n), squarefree s ∈ W :=
    fun s => Submodule.subset_span ⟨s, rfl⟩
  have hrel : ∀ i : Fin n,
      generator i ^ 2 = -(2 : ℂ) • (generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j) := by
    intro i
    have hmem : MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
        ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j ∈ relations n :=
      Ideal.subset_span ⟨i, rfl⟩
    have h0 : Ideal.Quotient.mk (relations n)
        (MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
          ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp only [map_add, map_mul, map_pow, map_ofNat, map_sum] at h0
    have h0' : generator i ^ 2 + 2 * generator i *
        ∑ j ∈ Finset.univ.filter (· < i), generator j = 0 := h0
    have heq := eq_neg_of_add_eq_zero_left h0'
    rw [heq, mul_assoc, neg_smul]
    congr 1
    rw [two_mul, two_smul]
  -- Strong induction on i.val: multiplying any element of W by generator i stays in W!
  have hmul_gen : ∀ (k : ℕ) (hk : k < n) (x : DotLine n), x ∈ W →
      generator ⟨k, hk⟩ * x ∈ W := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk x hx
      let i : Fin n := ⟨k, hk⟩
      have hgen_sq : ∀ s : Finset (Fin n), generator i * squarefree s ∈ W := by
        intro s
        by_cases hi : i ∈ s
        · let s' : Finset (Fin n) := s.erase i
          have hnot : i ∉ s' := Finset.notMem_erase i s
          have hins : insert i s' = s := Finset.insert_erase hi
          have hsq : squarefree s = generator i * squarefree s' := by
            unfold squarefree
            rw [← hins, Finset.prod_insert hnot]
          have hprod : generator i * squarefree s =
              ∑ j ∈ Finset.univ.filter (· < i), (-(2 : ℂ)) • (generator j * squarefree s) := by
            rw [hsq, ← mul_assoc, ← sq, hrel i, smul_mul_assoc, mul_assoc, Finset.sum_mul,
              Finset.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            ring
          rw [hprod]
          refine Submodule.sum_mem W fun j hj => ?_
          have hji : j < i := (Finset.mem_filter.mp hj).2
          refine Submodule.smul_mem W _ ?_
          exact ih j.val hji j.isLt (squarefree s) (hmem_sq s)
        · have hprod : generator i * squarefree s = squarefree (insert i s) := by
            unfold squarefree
            rw [Finset.prod_insert hi]
          rw [hprod]
          exact hmem_sq (insert i s)
      -- Extend from generators of W to all of W by Submodule.span_induction
      refine Submodule.span_induction (p := fun y _ => generator i * y ∈ W) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨s, rfl⟩
        exact hgen_sq s
      · rw [mul_zero]; exact W.zero_mem
      · intro a b _ _ ha hb
        rw [mul_add]; exact W.add_mem ha hb
      · intro c a _ ha
        rw [mul_smul_comm]; exact W.smul_mem c ha
  have h1 : (1 : DotLine n) ∈ W := by
    have : (1 : DotLine n) = squarefree ∅ := by simp [squarefree]
    rw [this]
    exact hmem_sq ∅
  have hW_top : W = ⊤ := by
    have hall : ∀ p : MvPolynomial (Fin n) ℂ, Ideal.Quotient.mk (relations n) p ∈ W := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hC : Ideal.Quotient.mk (relations n) (MvPolynomial.C c) = c • (1 : DotLine n) := by
          change Ideal.Quotient.mkₐ ℂ (relations n) (algebraMap ℂ (MvPolynomial (Fin n) ℂ) c) =
            c • (1 : DotLine n)
          rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        rw [hC]
        exact W.smul_mem c h1
      | add p q hp hq =>
        rw [map_add]
        exact W.add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, mul_comm]
        exact hmul_gen i.val i.isLt _ hp
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hall p
  refine ⟨hW_top, ?_⟩
  let φ : (Finset (Fin n) → ℂ) →ₗ[ℂ] DotLine n :=
    Fintype.linearCombination ℂ (squarefree (n := n))
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact hW_top
  have hle : Module.finrank ℂ (DotLine n) ≤ Module.finrank ℂ (Finset (Fin n) → ℂ) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_pi] using hle

end OMA.P_arxiv_1904_08346

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main :=
  OMA.P_arxiv_1904_08346.solution
