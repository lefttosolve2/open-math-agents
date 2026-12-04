import OMAStatements.S_arxiv_2108_00226

open Finset OMA.S_arxiv_2108_00226

lemma cauchy_single_factor {R : Type*} [CommSemiring R] {m : ℕ} (p : Fin m → R) (x : R) :
    (∑ k : Fin (m+1), ((univ : Finset (Fin m)).val.map p).esymm k.val * x ^ k.val) =
      ∏ j, (1 + p j * x) := by
  classical
  rw [Fin.sum_univ_eq_sum_range
    (fun r => ((univ : Finset (Fin m)).val.map p).esymm r * x ^ r) (m+1),
    Finset.prod_one_add, Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.esymm_map_val, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00226.main := by
  classical
  intro R inst m n p v
  let c (i : Fin n) (r : Fin (m+1)) :=
    ((univ : Finset (Fin m)).val.map p).esymm r.val * v i ^ r.val
  trans ∑ k : Fin n → Fin (m+1), ∏ i, c i (k i)
  · refine Finset.sum_image' _ ?_
    intro k hk
    rw [monomialSymmetric, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have he : parts q = parts k := (Finset.mem_filter.mp hq).2
    rw [← he]
    simp only [elementaryProduct, parts, Multiset.map_map, Finset.prod_map_val,
      Function.comp_apply, c, Finset.prod_mul_distrib]
  · trans ∏ i, ∑ r, c i r
    · simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
    · apply Finset.prod_congr rfl
      intro i hi
      exact cauchy_single_factor p (v i)
