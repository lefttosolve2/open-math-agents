import OMAStatements.S_arxiv_1808_00582

open OMA.S_arxiv_1808_00582 MvPolynomial Finset

private abbrev R := MvPolynomial (Fin 2) ℚ

private lemma cell_count (l : List ℕ) (k : ℕ) :
    ((l.zipIdx k).flatMap fun p => (List.range p.1).map fun a => (X 0:R)^a*X 1^p.2).length = l.sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih => simp [List.zipIdx_cons,ih]

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00582.main := by
  classical
  intro n hn μ
  let s := cellWeights μ
  have hr : ((rows μ : List ℕ) : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
  have hsum : (rows μ).sum = n := (congrArg Multiset.sum hr).trans μ.parts_sum
  have hc : s.card = n := (cell_count (rows μ) 0).trans hsum
  have hprod := congrArg (Polynomial.eval (-X 1 : R)) (Multiset.prod_X_add_C_eq_sum_esymm s)
  simp only [Polynomial.eval_multiset_prod,Multiset.map_map,Function.comp_def,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,hc] at hprod
  have he : (∑ j ∈ range (n+1), (-X 1:R)^j*s.esymm (n-j)) = (s.map fun z => -X 1+z).prod := by
    rw [hprod,← sum_range_reflect (fun j => s.esymm j * (-X 1:R)^(n-j)) (n+1)]
    apply sum_congr rfl
    intro j hj
    have hj' : j≤n := by have := mem_range.mp hj; omega
    simp [Nat.sub_sub_self hj',mul_comm]
  rw [show cellWeights μ = s from rfl,he]
  split
  next h =>
    subst μ
    simp [s,cellWeights,rows,Nat.Partition.indiscrete_parts (by omega : n ≠ 0),
      List.zipIdx_cons,Multiset.map_coe,List.map_map,Function.comp_def]
    rw [← List.prod_toFinset _ List.nodup_range]
    simp [sub_eq_add_neg,add_comm,show (List.range n).toFinset = range n by ext; simp]
  next h =>
    have hmem : (X 1:R) ∈ s := by
      change _ ∈ (((rows μ).zipIdx.flatMap _) : List R)
      cases hrow : rows μ with
      | nil => simp [hrow] at hsum; omega
      | cons a l =>
        cases l with
        | nil =>
          have heq : μ.parts = {n} := by rw [← hr,hrow]; simp [hrow] at hsum; simp [hsum]
          exact False.elim (h (Nat.Partition.ext (by simpa [Nat.Partition.indiscrete_parts (by omega : n ≠ 0)] using heq)))
        | cons b l =>
          have hb : 0 < b := μ.parts_pos (by rw [← hr,hrow]; simp)
          simp only [List.zipIdx_cons,List.flatMap_cons,List.mem_append]
          right; left
          exact List.mem_map.mpr ⟨0,List.mem_range.mpr hb,by simp⟩
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨X 1,hmem,by simp⟩)

