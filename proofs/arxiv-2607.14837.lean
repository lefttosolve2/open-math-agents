import OMAStatements.S_arxiv_2607_14837

-- Problem: D-coloring of planar graphs
-- Upstream: formal-conjectures statements/arxiv-2607.14837.lean:0 (declaration OMA.S_arxiv_2607_14837.main)
-- Credit: @poyih (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Arxiv2607_14837

open OMA.S_arxiv_2607_14837 MvPolynomial

lemma graphPolynomial_isHomogeneous {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphPolynomial G).IsHomogeneous (orderedEdges G).card := by
  classical
  simpa [graphPolynomial] using
    (MvPolynomial.IsHomogeneous.prod (orderedEdges G)
      (fun e => X e.1 - X e.2) (fun _ => 1)
      (fun e _ => (MvPolynomial.isHomogeneous_X ℚ e.1).sub
        (MvPolynomial.isHomogeneous_X ℚ e.2)))

lemma graphPolynomial_totalDegree {n : ℕ} (G : SimpleGraph (Fin n))
    (t : Fin n →₀ ℕ) (ht : (graphPolynomial G).coeff t ≠ 0) :
    (graphPolynomial G).totalDegree = t.degree := by
  have hg := graphPolynomial_isHomogeneous G
  have hp : graphPolynomial G ≠ 0 := by
    intro hp
    exact ht (by rw [hp, coeff_zero])
  have htd : t.degree = (orderedEdges G).card := by
    by_contra h
    exact ht (hg.coeff_eq_zero h)
  exact (hg.totalDegree hp).trans htd.symm

lemma eval_graphPolynomial_eq_zero_of_adj_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Fin n → ℚ) {u v : Fin n} (huv : G.Adj u v) (heq : s u = s v) :
    MvPolynomial.eval s (graphPolynomial G) = 0 := by
  have hne : u ≠ v := G.ne_of_adj huv
  have eval_prod : MvPolynomial.eval s (graphPolynomial G) =
      ∏ e ∈ orderedEdges G, (s e.1 - s e.2) := by
    simp [graphPolynomial, map_prod]
  rw [eval_prod]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (u, v) ∈ orderedEdges G := by
      simp [orderedEdges, hlt, huv]
    exact Finset.prod_eq_zero hmem (sub_eq_zero.mpr heq)
  · have hmem : (v, u) ∈ orderedEdges G := by
      simp [orderedEdges, hgt, G.adj_symm huv]
    exact Finset.prod_eq_zero hmem (sub_eq_zero.mpr heq.symm)

theorem solution_proof : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : Fin n →₀ ℕ),
    (graphPolynomial G).coeff t ≠ 0 →
    ∀ (C : Type) (L : Fin n → Finset C), (∀ i, t i + 1 ≤ (L i).card) →
    ∃ c : G.Coloring C, ∀ i, c i ∈ L i := by
  intro n G t ht C L hL
  classical
  let U : Finset C := Finset.univ.biUnion L
  let e := Fintype.equivFin { x // x ∈ U }
  let φ : C → ℚ := fun x => if hx : x ∈ U then ((e ⟨x, hx⟩).val : ℚ) else 0
  have hφ_inj : Set.InjOn φ (U : Set C) := by
    intro x hx y hy hxy
    have hx' : x ∈ U := Finset.mem_coe.mp hx
    have hy' : y ∈ U := Finset.mem_coe.mp hy
    simp only [φ, dif_pos hx', dif_pos hy'] at hxy
    have hnat : (e ⟨x, hx'⟩).val = (e ⟨y, hy'⟩).val := Nat.cast_injective hxy
    have hfin : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := Fin.ext hnat
    have hsub : (⟨x, hx'⟩ : { x // x ∈ U }) = ⟨y, hy'⟩ := e.injective hfin
    exact congrArg Subtype.val hsub
  let S : Fin n → Finset ℚ := fun i => (L i).image φ
  have hS_card : ∀ i, (S i).card = (L i).card := by
    intro i
    apply Finset.card_image_of_injOn
    refine hφ_inj.mono ?_
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hx⟩)
  have htS : ∀ i, t i < (S i).card := by
    intro i
    rw [hS_card i]
    have hi := hL i
    omega
  have hdeg : (graphPolynomial G).totalDegree = t.degree :=
    graphPolynomial_totalDegree G t ht
  obtain ⟨s, hs_mem, hs_ne⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
      (graphPolynomial G) t ht hdeg S htS
  have h_ex : ∀ i, ∃ x ∈ L i, φ x = s i := fun i => Finset.mem_image.mp (hs_mem i)
  let cFun : Fin n → C := fun i => Classical.choose (h_ex i)
  have hc_mem : ∀ i, cFun i ∈ L i := fun i => (Classical.choose_spec (h_ex i)).1
  have hc_eq : ∀ i, φ (cFun i) = s i := fun i => (Classical.choose_spec (h_ex i)).2
  refine ⟨SimpleGraph.Coloring.mk cFun ?_, hc_mem⟩
  intro u v huv heq
  apply hs_ne
  apply eval_graphPolynomial_eq_zero_of_adj_eq G s huv
  rw [← hc_eq u, ← hc_eq v, heq]

end Arxiv2607_14837

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main :=
  Arxiv2607_14837.solution_proof
