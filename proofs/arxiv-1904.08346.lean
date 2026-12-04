import OMAStatements.S_arxiv_1904_08346
import Mathlib

noncomputable section
end

namespace OMA.X_arxiv_1904_08346
open OMA.S_arxiv_1904_08346

lemma rel {n : ℕ} (i : Fin n) :
    generator i ^ 2 + 2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j = 0 := by
  have h : Ideal.Quotient.mk (relations n) (MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
      ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  simpa [generator, map_sum, map_ofNat] using h

lemma step {n : ℕ} : ∀ (k : ℕ) (i : Fin n), i.val = k → ∀ s : Finset (Fin n),
    generator i * squarefree s ∈
      Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik s
    by_cases hi : i ∈ s
    · obtain ⟨e, hie, rfl⟩ : ∃ e, i ∉ e ∧ s = insert i e :=
        ⟨s.erase i, Finset.notMem_erase i s, (Finset.insert_erase hi).symm⟩
      have hsq : squarefree (insert i e) = generator i * squarefree e := by
        simp [squarefree, Finset.prod_insert hie]
      have heq : generator i * squarefree (insert i e) =
          -(∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree (insert i e) +
            ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree (insert i e)) := by
        rw [← Finset.sum_mul, hsq]
        linear_combination (squarefree e) * rel i
      rw [heq]
      have hmem : ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree (insert i e) ∈
          Submodule.span ℂ (Set.range (squarefree (n := n))) := by
        refine Submodule.sum_mem _ (fun j hj => ?_)
        have hj' : j < i := (Finset.mem_filter.1 hj).2
        exact ih j.val (by rw [← hik]; exact hj') j rfl _
      exact Submodule.neg_mem _ (Submodule.add_mem _ hmem hmem)
    · have : generator i * squarefree s = squarefree (insert i s) := by
        simp [squarefree, Finset.prod_insert hi]
      rw [this]
      exact Submodule.subset_span ⟨_, rfl⟩

theorem sol : ∀ (n : ℕ), 0 < n →
    Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ ∧
    Module.finrank ℂ (DotLine n) ≤ 2 ^ n := by
  intro n _
  set S := Submodule.span ℂ (Set.range (squarefree (n := n))) with hS
  have hmul : ∀ (i : Fin n) (y : DotLine n), y ∈ S → y * generator i ∈ S := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      rw [mul_comm]; exact step _ i rfl s
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact S.add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact S.smul_mem a hx
  have hall : ∀ p : MvPolynomial (Fin n) ℂ, Ideal.Quotient.mk (relations n) p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h1 : Ideal.Quotient.mk (relations n) (MvPolynomial.C a) = a • squarefree ∅ := by
        rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
          Algebra.algebraMap_eq_smul_one]
        simp [squarefree]
      rw [h1]
      exact S.smul_mem a (Submodule.subset_span ⟨∅, rfl⟩)
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact hmul i _ hp
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hall p
  refine ⟨htop, ?_⟩
  have h1 := finrank_range_le_card (R := ℂ) (squarefree (n := n))
  rw [Set.finrank, ← hS, htop, finrank_top, Fintype.card_finset, Fintype.card_fin] at h1
  exact h1

end OMA.X_arxiv_1904_08346

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := OMA.X_arxiv_1904_08346.sol
