import OMAStatements.S_arxiv_2607_14837

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main := by
  open OMA.S_arxiv_2607_14837 MvPolynomial Finset in
  classical
  intro n G t ht C L hL
  let p := graphPolynomial G
  have hp : p.IsHomogeneous ((orderedEdges G).card) := by
    simpa [p,graphPolynomial] using IsHomogeneous.prod (orderedEdges G)
      (fun e => (X e.1 - X e.2 : MvPolynomial (Fin n) ℚ)) (fun _ => 1)
      (fun e _ => (isHomogeneous_X ℚ e.1).sub (isHomogeneous_X ℚ e.2))
  have he : p.totalDegree = t.degree := by
    have h := hp.totalDegree (fun hz => ht (by simp [← show p = graphPolynomial G from rfl,hz]))
    rw [h]
    by_contra hn
    exact ht (hp.coeff_eq_zero (Ne.symm hn))
  let A : Finset C := univ.biUnion L
  have hA (i : Fin n) {c : C} (hc : c ∈ L i) : c ∈ A :=
    mem_biUnion.2 ⟨i,mem_univ _,hc⟩
  let e := Fintype.equivFin ↥A
  let code (c : C) : ℚ := if hc : c ∈ A then ((e ⟨c,hc⟩).val : ℚ) else 0
  have hcode (i : Fin n) : Set.InjOn code (L i : Set C) := by
    intro c hc d hd he
    simp [code,hA i hc,hA i hd] at he
    exact congrArg Subtype.val (e.injective (Fin.ext he))
  let T (i : Fin n) := (L i).image code
  have hT (i : Fin n) : t i < (T i).card := by
    rw [show T i = (L i).image code from rfl, card_image_of_injOn (hcode i)]
    exact hL i
  obtain ⟨a,ha,hpa⟩ := combinatorial_nullstellensatz_exists_eval_nonzero p t ht he T hT
  have hEdges (i j : Fin n) (hij : i < j) (hAdj : G.Adj i j) : a i ≠ a j := by
    have hm : (i,j) ∈ orderedEdges G := by simp [orderedEdges,hij,hAdj]
    have hprod : (∏ e ∈ orderedEdges G, (a e.1 - a e.2)) ≠ 0 := by
      simpa [p,graphPolynomial,map_prod] using hpa
    intro hab
    exact hprod (prod_eq_zero hm (sub_eq_zero.mpr hab))
  have hc (i : Fin n) : ∃ c ∈ L i, code c = a i := mem_image.1 (ha i)
  choose c hci hca using hc
  refine ⟨SimpleGraph.Coloring.mk (G := G) c ?_,hci⟩
  intro i j hij hsame
  have hEq : a i = a j := by rw [← hca i, ← hca j, hsame]
  rcases lt_or_gt_of_ne hij.ne with hl|hl
  · exact hEdges i j hl hij hEq
  · exact hEdges j i hl hij.symm hEq.symm
