import OMAStatements.S_arxiv_2607_14837

open MvPolynomial OMA.S_arxiv_2607_14837

private lemma rational_list_coloring {n : ℕ} (G : SimpleGraph (Fin n)) (t : Fin n →₀ ℕ)
    (hcoeff : (graphPolynomial G).coeff t ≠ 0)
    (L : Fin n → Finset ℚ) (hL : ∀ i, t i + 1 ≤ (L i).card) :
    ∃ c : G.Coloring ℚ, ∀ i, c i ∈ L i := by
  have hProduct (s : Finset (Fin n × Fin n)) :
      (∏ e ∈ s, (X e.1 - X e.2) : MvPolynomial (Fin n) ℚ).IsHomogeneous s.card := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (isHomogeneous_one (Fin n) ℚ)
    | @insert e s he ih =>
      rw [Finset.prod_insert he, Finset.card_insert_of_notMem he, Nat.add_comm]
      exact ((isHomogeneous_X ℚ e.1).sub (isHomogeneous_X ℚ e.2)).mul ih
  have hhom := hProduct (orderedEdges G)
  have ht : t.degree = (orderedEdges G).card := by
    by_contra h
    exact hcoeff (hhom.coeff_eq_zero h)
  have hne : graphPolynomial G ≠ 0 := by
    intro h
    simp [h] at hcoeff
  have hdegree : (graphPolynomial G).totalDegree = t.degree :=
    (hhom.totalDegree hne).trans ht.symm
  obtain ⟨c, hc, hval⟩ :=
    combinatorial_nullstellensatz_exists_eval_nonzero (graphPolynomial G) t hcoeff hdegree L hL
  have hlt (i j : Fin n) (hij : i < j) (hadj : G.Adj i j) : c i ≠ c j := by
    classical
    intro heq
    apply hval
    rw [graphPolynomial, eval_prod]
    apply Finset.prod_eq_zero (i := (i, j))
    · simpa [orderedEdges] using And.intro hij hadj
    · simp [heq]
  refine ⟨SimpleGraph.Coloring.mk c ?_, hc⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij.ne with h | h
  · exact hlt i j h hij
  · exact (hlt j i h hij.symm).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main := by
  intro n G t hcoeff C L hL
  classical
  let palette := Finset.univ.biUnion L
  let index := Fintype.equivFin ↥palette
  let encode : ↥palette ↪ ℚ :=
    ⟨fun a => ((index a).val : ℚ), fun _ _ h => index.injective (Fin.ext (Nat.cast_injective h))⟩
  let includeColor (i : Fin n) : ↥(L i) ↪ ↥palette :=
    ⟨fun a => ⟨a.val, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, a.property⟩⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : ↥palette => x.val) h)⟩
  let encoded (i : Fin n) := (L i).attach.map ((includeColor i).trans encode)
  obtain ⟨c, hc⟩ := rational_list_coloring G t hcoeff encoded (fun i => by simpa [encoded] using hL i)
  have hex (i : Fin n) : ∃ a : ↥(L i), encode (includeColor i a) = c i :=
    (Finset.mem_map.mp (hc i)).imp fun _ h => h.2
  choose a ha using hex
  refine ⟨SimpleGraph.Coloring.mk (fun i => (a i).val) ?_, fun i => (a i).property⟩
  intro i j hadj heq
  exact c.valid hadj ((ha i).symm.trans ((congrArg encode (Subtype.ext heq)).trans (ha j)))
