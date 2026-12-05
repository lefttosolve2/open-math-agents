import OMAStatements.S_arxiv_1904_08346

open OMA.S_arxiv_1904_08346

namespace OMA.P_arxiv_1904_08346

open MvPolynomial

lemma gen_sq {n : ℕ} (i : Fin n) :
    (generator i * generator i : DotLine n) =
      -(2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j) := by
  have h : (Ideal.Quotient.mk (relations n))
      (X i ^ 2 + 2 * X i * ∑ j ∈ Finset.univ.filter (· < i), X j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  simp only [map_add, map_mul, map_pow, map_sum, map_ofNat] at h
  unfold generator
  linear_combination h

lemma gen_mul_sqf {n : ℕ} : ∀ (m : ℕ) (i : Fin n), i.val = m → ∀ s : Finset (Fin n),
    generator i * squarefree s ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi s
    by_cases his : i ∈ s
    · have h1 : squarefree s = generator i * squarefree (s.erase i) := by
        unfold squarefree
        rw [Finset.mul_prod_erase s _ his]
      have h2 : generator i * squarefree s =
          -((∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s) +
            (∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s)) := by
        rw [← Finset.sum_mul]
        have h3 : generator i * (generator i * squarefree (s.erase i)) =
            -((∑ j ∈ Finset.univ.filter (· < i), generator j) *
                (generator i * squarefree (s.erase i)) +
              (∑ j ∈ Finset.univ.filter (· < i), generator j) *
                (generator i * squarefree (s.erase i))) := by
          rw [← mul_assoc, gen_sq]
          ring
        rw [h1]
        exact h3
      rw [h2]
      have h4 : ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s ∈
          Submodule.span ℂ (Set.range (squarefree (n := n))) := by
        apply Submodule.sum_mem
        intro j hj
        have hji : j < i := (Finset.mem_filter.1 hj).2
        exact ih j.val (by rw [← hi]; exact hji) j rfl s
      exact Submodule.neg_mem _ (Submodule.add_mem _ h4 h4)
    · have h1 : generator i * squarefree s = squarefree (insert i s) := by
        unfold squarefree
        rw [Finset.prod_insert his]
      rw [h1]
      exact Submodule.subset_span ⟨_, rfl⟩

lemma gen_mul_mem {n : ℕ} (i : Fin n) (x : DotLine n)
    (hx : x ∈ Submodule.span ℂ (Set.range (squarefree (n := n)))) :
    generator i * x ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact gen_mul_sqf i.val i rfl s
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

lemma all_mem {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Ideal.Quotient.mk (relations n) p ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : (1 : DotLine n) ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) :=
      Submodule.subset_span ⟨∅, by simp [squarefree]⟩
    have h2 : Ideal.Quotient.mk (relations n) (C a) = a • (1 : DotLine n) := by
      have h3 : (C a : MvPolynomial (Fin n) ℂ) = a • 1 := by
        rw [MvPolynomial.smul_eq_C_mul, mul_one]
      have h4 := map_smul (Ideal.Quotient.mkₐ ℂ (relations n)) a (1 : MvPolynomial (Fin n) ℂ)
      rw [map_one] at h4
      rw [h3]
      exact h4
    rw [h2]
    exact Submodule.smul_mem _ a h1
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, mul_comm]
    exact gen_mul_mem i _ hp

end OMA.P_arxiv_1904_08346

open OMA.P_arxiv_1904_08346 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  have htop : Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact all_mem p
  refine ⟨htop, ?_⟩
  have h := finrank_range_le_card (R := ℂ) (squarefree (n := n))
  unfold Set.finrank at h
  rw [htop, finrank_top, Fintype.card_finset, Fintype.card_fin] at h
  exact h
