import OMAStatements.S_arxiv_2607_14837

-- Problem: arxiv-2607.14837: D-coloring of planar graphs (Alon's combinatorial
-- nullstellensatz list-colouring lemma, paper Lemma 2.2).
-- Upstream: formal-conjectures statements/arxiv-2607.14837.lean (declaration OMA.S_arxiv_2607_14837.main)
-- Credit: @sdphadke
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MvPolynomial Finset OMA.S_arxiv_2607_14837

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main := by
  intro n G t ht C L hL
  classical
  have hmem : ∀ e : Fin n × Fin n,
      e ∈ orderedEdges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
    intro e
    simp only [orderedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfac : ∀ e ∈ orderedEdges G,
      (X e.1 - X e.2 : MvPolynomial (Fin n) ℚ) ≠ 0 := by
    intro e he
    have hlt : e.1 < e.2 := ((hmem e).mp he).1
    have hne : e.1 ≠ e.2 := ne_of_lt hlt
    exact sub_ne_zero.mpr (fun h => hne ((MvPolynomial.X_inj e.1 e.2).mp h))
  have hP0 : graphPolynomial G ≠ 0 := by
    unfold graphPolynomial
    exact Finset.prod_ne_zero_iff.mpr hfac
  have hHom : (graphPolynomial G).IsHomogeneous (orderedEdges G).card := by
    unfold graphPolynomial
    have h := IsHomogeneous.prod (orderedEdges G)
      (fun e => (X e.1 - X e.2 : MvPolynomial (Fin n) ℚ)) (fun _ => 1)
      (fun e _ => (isHomogeneous_X ℚ e.1).sub (isHomogeneous_X ℚ e.2))
    have hsum : ∑ _e ∈ orderedEdges G, (1 : ℕ) = (orderedEdges G).card := by simp
    rwa [hsum] at h
  have htdP : (graphPolynomial G).totalDegree = (orderedEdges G).card :=
    hHom.totalDegree hP0
  have htdeg : t.degree = (orderedEdges G).card := by
    have htmem : t ∈ (graphPolynomial G).support := MvPolynomial.mem_support_iff.mpr ht
    have h := hHom.degree_eq_sum_deg_support htmem
    rw [Finsupp.degree_apply]
    exact h.symm
  have htd : (graphPolynomial G).totalDegree = t.degree := by rw [htdP, htdeg]
  -- inject the finite union of the lists into ℚ
  set U : Finset C := Finset.univ.biUnion L with hUdef
  set g : C → ℚ := fun c =>
    if h : c ∈ U then (((Fintype.equivFin ↥U) ⟨c, h⟩).val : ℚ) else 0 with hgdef
  have hLU : ∀ i, ∀ c ∈ L i, c ∈ U := by
    intro i c hc
    rw [hUdef]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩
  have hg_inj : Set.InjOn g U := by
    intro c₁ hc₁ c₂ hc₂ h
    have e1 : g c₁ = (((Fintype.equivFin ↥U) ⟨c₁, hc₁⟩).val : ℚ) := by
      simp only [hgdef]
      exact dif_pos hc₁
    have e2 : g c₂ = (((Fintype.equivFin ↥U) ⟨c₂, hc₂⟩).val : ℚ) := by
      simp only [hgdef]
      exact dif_pos hc₂
    rw [e1, e2] at h
    have hval : ((Fintype.equivFin ↥U) ⟨c₁, hc₁⟩).val =
        ((Fintype.equivFin ↥U) ⟨c₂, hc₂⟩).val := by
      exact_mod_cast h
    have hfin : (Fintype.equivFin ↥U) ⟨c₁, hc₁⟩ =
        (Fintype.equivFin ↥U) ⟨c₂, hc₂⟩ :=
      Fin.ext hval
    have hsub : (⟨c₁, hc₁⟩ : U) = ⟨c₂, hc₂⟩ :=
      (Fintype.equivFin ↥U).injective hfin
    exact congrArg Subtype.val hsub
  set S : Fin n → Finset ℚ := fun i => (L i).image g with hSdef
  have hcard : ∀ i, (S i).card = (L i).card := by
    intro i
    rw [hSdef]
    apply Finset.card_image_of_injOn
    intro c₁ hc₁ c₂ hc₂ h
    exact hg_inj (hLU i c₁ hc₁) (hLU i c₂ hc₂) h
  obtain ⟨x, hxS, hxne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (graphPolynomial G) t ht htd S (fun i => by rw [hcard i]; exact hL i)
  have hmem2 : ∀ i, ∃ c ∈ L i, g c = x i := by
    intro i
    have hi := hxS i
    rw [hSdef] at hi
    exact Finset.mem_image.mp hi
  choose c hcL hcx using hmem2
  refine ⟨SimpleGraph.Coloring.mk c ?_, fun i => hcL i⟩
  intro i j hij hcij
  apply hxne
  have hxx : x i = x j := by rw [← hcx i, ← hcx j, hcij]
  have heval : MvPolynomial.eval x (graphPolynomial G) = 0 := by
    unfold graphPolynomial
    rw [MvPolynomial.eval_prod]
    by_cases hijlt : i < j
    · refine Finset.prod_eq_zero (i := (i, j)) ?_ ?_
      · exact (hmem (i, j)).mpr ⟨hijlt, hij⟩
      · simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, hxx, sub_self]
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hijlt) hij.ne.symm
      refine Finset.prod_eq_zero (i := (j, i)) ?_ ?_
      · exact (hmem (j, i)).mpr ⟨hji, hij.symm⟩
      · simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, hxx, sub_self]
  exact heval
