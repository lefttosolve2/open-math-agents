import OMAStatements.S_arxiv_2103_05618

open OMA.S_arxiv_2103_05618 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05618.main := by
  intro K _ n r d V _ f hf i
  classical
  let e := Sym.equivNatSumOfFintype (Fin (n + 1)) d
  let g (b : Sym (Fin (n + 1)) d) (x : V) : K :=
    ∏ j : Fin n, x.val j ^ (e b).val j.succ
  have hp (a : (Fin (r + 1) × Fin n) →₀ ℕ) (ha : a ∈ f.support) :
      ∑ j : Fin n, a (i, j) ≤ d := by
    have h := (le_totalDegree ha).trans hf
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type] at h
    rw [Fin.sum_univ_succAbove _ i] at h
    omega
  let b (a : (Fin (r + 1) × Fin n) →₀ ℕ) (ha : a ∈ f.support) :
      Sym (Fin (n + 1)) d :=
    e.symm ⟨Fin.cons (d - ∑ j : Fin n, a (i, j)) (fun j => a (i, j)), by
      rw [Fin.sum_univ_succ]
      simpa using Nat.sub_add_cancel (hp a ha)⟩
  let c (y : Fin r → V) (a : (Fin (r + 1) × Fin n) →₀ ℕ) : K :=
    f.coeff a * ∏ k : Fin r, ∏ j : Fin n, (y k).val j ^ a (i.succAbove k, j)
  have hspan : Submodule.span K (Set.range (flatteningColumn (V := V) f i)) ≤
      Submodule.span K (Set.range g) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    have hcol : flatteningColumn f i y =
        ∑ a ∈ f.support.attach, c y a.val • g (b a.val a.property) := by
      ext x
      rw [flatteningColumn, eval_eq', ← Finset.sum_attach f.support]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.prod_prod_type, Fin.prod_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      simp only [c, g, b, Equiv.apply_symm_apply, Fin.cons_succ]
      ring
    rw [hcol]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  let : Module.Finite K (Submodule.span K (Set.range g)) :=
    Module.Finite.span_of_finite K (Set.finite_range g)
  apply (Submodule.finrank_mono hspan).trans
  refine (finrank_range_le_card (R := K) g).trans ?_
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show n + 1 + d - 1 = n + d by omega]
