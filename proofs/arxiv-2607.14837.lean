import OMAStatements.S_arxiv_2607_14837

open MvPolynomial OMA.S_arxiv_2607_14837 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main := by
  classical
  intro n G t ht C L hL
  have hhom : (graphPolynomial G).IsHomogeneous (orderedEdges G).card := by
    unfold graphPolynomial
    have := IsHomogeneous.prod (orderedEdges G)
      (fun e => (X e.1 - X e.2 : MvPolynomial (Fin n) ℚ)) (fun _ => 1)
      (fun e _ => (isHomogeneous_X ℚ e.1).sub (isHomogeneous_X ℚ e.2))
    simpa using this
  have hne : graphPolynomial G ≠ 0 := by
    intro h; apply ht; rw [h, coeff_zero]
  have htd : (graphPolynomial G).totalDegree = t.degree := by
    rw [hhom.totalDegree hne, Finsupp.degree_eq_weight_one]
    exact (hhom ht).symm
  -- encode the colours into ℚ
  set U : Finset C := Finset.univ.biUnion L with hU
  let e : C → ℚ := fun c => if h : c ∈ U then ((U.equivFin ⟨c, h⟩ : ℕ) : ℚ) else 0
  have he : Set.InjOn e U := by
    intro a ha b hb hab
    simp only [e, dif_pos (show a ∈ U from ha), dif_pos (show b ∈ U from hb)] at hab
    have h1 : ((U.equivFin ⟨a, ha⟩ : ℕ)) = (U.equivFin ⟨b, hb⟩ : ℕ) := by exact_mod_cast hab
    have h2 := U.equivFin.injective (Fin.ext h1)
    exact congrArg Subtype.val h2
  have hLU : ∀ i, (L i : Set C) ⊆ U := by
    intro i c hc
    simp only [hU, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion]
    exact ⟨i, hc⟩
  have hcard : ∀ i, t i < ((L i).image e).card := by
    intro i
    rw [Finset.card_image_of_injOn (he.mono (hLU i))]
    have := hL i; omega
  obtain ⟨s, hs, hev⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (graphPolynomial G) t ht htd (fun i => (L i).image e) hcard
  have hchoose : ∀ i, ∃ c ∈ L i, e c = s i := by
    intro i
    simpa using hs i
  choose c hcL hce using hchoose
  refine ⟨SimpleGraph.Coloring.mk c ?_, hcL⟩
  intro i j hij hcij
  apply hev
  have hsij : s i = s j := by rw [← hce i, ← hce j, hcij]
  unfold graphPolynomial
  rw [map_prod]
  rcases lt_or_gt_of_ne hij.ne with hlt | hlt
  · apply Finset.prod_eq_zero (i := (i, j))
    · simp [orderedEdges, hlt, hij]
    · simp [hsij]
  · apply Finset.prod_eq_zero (i := (j, i))
    · simp [orderedEdges, hlt, hij.symm]
    · simp [hsij]
