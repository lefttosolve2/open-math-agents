import OMAStatements.S_arxiv_1904_08346
import Mathlib

noncomputable section

namespace OMA.S_arxiv_1904_08346

open scoped BigOperators

lemma gen_sq {n : ℕ} (i : Fin n) : generator i * generator i =
    -2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j := by
  have h : MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
      ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j ∈ relations n :=
    Ideal.subset_span ⟨i, rfl⟩
  have h2 := (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  simp only [map_add, map_mul, map_pow, map_sum, map_ofNat] at h2
  unfold generator
  linear_combination h2

lemma mul_sq_mem_aux {n : ℕ} (k : ℕ) : ∀ i : Fin n, i.val = k → ∀ s : Finset (Fin n),
    generator i * squarefree s ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i hik s
  by_cases hi : i ∈ s
  · have hs : squarefree s = generator i * squarefree (s.erase i) := by
      unfold squarefree; rw [Finset.mul_prod_erase s _ hi]
    have heq : generator i * squarefree s =
        ∑ j ∈ Finset.univ.filter (· < i), (-2 : ℂ) • (generator j * squarefree s) := by
      rw [← Finset.smul_sum, ← Finset.sum_mul, neg_smul, two_smul, hs, ← mul_assoc, gen_sq]
      ring
    rw [heq]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have hj' : j < i := (Finset.mem_filter.mp hj).2
    exact ih j.val (hik ▸ hj') j rfl s
  · have : generator i * squarefree s = squarefree (insert i s) := by
      unfold squarefree; rw [Finset.prod_insert hi]
    rw [this]
    exact Submodule.subset_span ⟨_, rfl⟩

lemma mul_mem_span {n : ℕ} (i : Fin n) (y : DotLine n)
    (hy : y ∈ Submodule.span ℂ (Set.range (squarefree (n := n)))) :
    generator i * y ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨s, rfl⟩ := hx; exact mul_sq_mem_aux _ i rfl s
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

end OMA.S_arxiv_1904_08346

open OMA.S_arxiv_1904_08346 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  have htop : Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h1 : (Ideal.Quotient.mk (relations n)) (MvPolynomial.C a) = a • squarefree ∅ := by
        rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
          Algebra.algebraMap_eq_smul_one]
        simp [squarefree]
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, mul_comm]
      exact mul_mem_span i _ hp
  refine ⟨htop, ?_⟩
  have h := finrank_range_le_card (R := ℂ) (squarefree (n := n))
  unfold Set.finrank at h
  rw [htop, finrank_top, Fintype.card_finset, Fintype.card_fin] at h
  exact h
