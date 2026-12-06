import OMAStatements.S_arxiv_1904_08346
import Mathlib

namespace OMA.S_arxiv_1904_08346

private lemma quad {n} (i : Fin n) : generator i ^ 2 + 2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j = 0 := by
  have h := (Ideal.Quotient.eq_zero_iff_mem (I := relations n)).2 (Ideal.subset_span (Set.mem_range_self i))
  aesop

private noncomputable abbrev V (n : ℕ) := Submodule.span ℂ (Set.range (squarefree (n := n)))

private lemma basic {n} (s : Finset (Fin n)) : squarefree s ∈ V n := Submodule.subset_span ⟨s,rfl⟩

private lemma step {n} (i : Fin n) (s : Finset (Fin n)) : squarefree s * generator i ∈ V n := by
  classical
  induction i using WellFoundedLT.induction generalizing s with
  | ind i ih =>
    by_cases hi : i ∈ s
    · have he : squarefree (s.erase i) * generator i = squarefree s := Finset.prod_erase_mul s generator hi
      let t := Finset.univ.filter (· < i)
      have hq : generator i ^ 2 = -(2 * generator i * ∑ j ∈ t, generator j) := eq_neg_of_add_eq_zero_left (quad i)
      have eqn : squarefree s * generator i = -((∑ j ∈ t, squarefree s * generator j) + (∑ j ∈ t, squarefree s * generator j)) := by
        rw [← Finset.mul_sum, ← he, mul_assoc, ← sq, hq]
        ring
      rw [eqn]
      have hs := (V n).sum_mem (t := t) (f := fun j => squarefree s * generator j) (fun j hj => ih j (Finset.mem_filter.mp hj).2 s)
      exact (V n).neg_mem ((V n).add_mem hs hs)
    · simpa [squarefree, Finset.prod_insert hi, mul_comm] using basic (insert i s)

private lemma stable {n} (i : Fin n) {x : DotLine n} (hx : x ∈ V n) : x * generator i ∈ V n := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨s,rfl⟩ := h; exact step i s
  | zero => simp
  | add x y hx hy a b => simpa [add_mul] using (V n).add_mem a b
  | smul c x hx a => simpa [smul_mul_assoc] using (V n).smul_mem c a

private lemma full (n : ℕ) : V n = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, Algebra.algebraMap_eq_smul_one]
    exact (V n).smul_mem c (by simpa [squarefree] using basic (∅ : Finset (Fin n)))
  | add p q hp hq => simpa using (V n).add_mem hp hq
  | mul_X p i hp => simpa [generator] using stable i hp
end OMA.S_arxiv_1904_08346

open OMA.S_arxiv_1904_08346 in

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  refine ⟨full n, ?_⟩
  have h := finrank_range_le_card (R := ℂ) (squarefree (n := n))
  change Module.finrank ℂ (V n) ≤ _ at h
  rw [full] at h
  simpa using h
