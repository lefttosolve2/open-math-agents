import OMAStatements.S_arxiv_2011_04915

open OMA.S_arxiv_2011_04915 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915.main := by
  intro V W E F _ _ _ _ K _ G H _ _ hG hH k
  have hpart : (G.disjointUnion H).partition = G.partition * H.partition := by
    classical
    have key := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W (Fin K))
      (fun φ => (∏ v, (G.disjointUnion H).vertex v (φ v)) *
        ∏ e, (G.disjointUnion H).edge e (φ ((G.disjointUnion H).ends e).1)
          (φ ((G.disjointUnion H).ends e).2))
      (fun p => ((∏ v, G.vertex v (p.1 v)) * ∏ e, G.edge e (p.1 (G.ends e).1) (p.1 (G.ends e).2)) *
        ((∏ w, H.vertex w (p.2 w)) * ∏ f, H.edge f (p.2 (H.ends f).1) (p.2 (H.ends f).2)))
      (fun φ => by
        simp only [Decoration.disjointUnion, Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow,
          Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
        ring)
    rw [Fintype.sum_prod_type] at key
    unfold Decoration.partition
    rw [Finset.sum_mul_sum]
    convert key using 2
    all_goals first | rfl | exact Subsingleton.elim _ _ | congr! | skip
  have hG0 : G.partition ≠ 0 := fun h => hG (by rw [h, coeff_zero])
  have hH0 : H.partition ≠ 0 := fun h => hH (by rw [h, coeff_zero])
  unfold inverseRootSum
  rw [hpart, roots_mul (mul_ne_zero hG0 hH0), Multiset.map_add, Multiset.sum_add]
