import OMAStatements.S_arxiv_2607_14837

-- Problem: arxiv-2607.14837, Lemma 2.2 (Alon's graph polynomial criterion for list colouring).
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- Idea: the graph polynomial is homogeneous of degree #edges, so a nonzero coefficient at t forces
-- totalDegree = t.degree and Mathlib's combinatorial Nullstellensatz applies after moving the lists
-- into ℚ by an injection; a nonzero evaluation is a proper colouring.

open MvPolynomial

namespace OMA.P_arxiv_2607_14837

open OMA.S_arxiv_2607_14837

theorem graphPolynomial_isHomogeneous {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphPolynomial G).IsHomogeneous (orderedEdges G).card := by
  unfold graphPolynomial
  have := IsHomogeneous.prod (orderedEdges G) (fun e => (X e.1 - X e.2 : MvPolynomial (Fin n) ℚ))
    (fun _ => 1) (fun e _ => (isHomogeneous_X ℚ e.1).sub (isHomogeneous_X ℚ e.2))
  simpa using this

end OMA.P_arxiv_2607_14837

open OMA.S_arxiv_2607_14837 OMA.P_arxiv_2607_14837 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main := by
  classical
  intro n G t ht C L hL
  have hhom := graphPolynomial_isHomogeneous G
  have hne : graphPolynomial G ≠ 0 := fun h => ht (by rw [h, coeff_zero])
  have htdeg : (graphPolynomial G).totalDegree = t.degree := by
    rw [hhom.totalDegree hne]
    have := hhom ht
    rw [Finsupp.degree_eq_weight_one]
    exact this.symm
  -- move the colours into ℚ
  set S : Finset C := Finset.univ.biUnion L with hS
  let e : S ≃ Fin S.card := S.equivFin
  let g : C → ℚ := fun x => if h : x ∈ S then ((e ⟨x, h⟩ : ℕ) : ℚ) else 0
  have hmemS : ∀ i, ∀ x ∈ L i, x ∈ S := fun i x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have hginj : Set.InjOn g S := by
    intro x hx y hy hxy
    simp only [g, dif_pos (show x ∈ S from hx), dif_pos (show y ∈ S from hy)] at hxy
    have h1 : (e ⟨x, hx⟩ : ℕ) = e ⟨y, hy⟩ := by exact_mod_cast hxy
    have h2 := e.injective (Fin.ext h1)
    simpa using h2
  let L' : Fin n → Finset ℚ := fun i => (L i).image g
  have hcard : ∀ i, (L' i).card = (L i).card := fun i =>
    Finset.card_image_of_injOn (hginj.mono (fun x hx => hmemS i x hx))
  obtain ⟨s, hs, heval⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (graphPolynomial G) t ht htdeg L' (fun i => by rw [hcard i]; exact hL i)
  have hpick : ∀ i, ∃ x ∈ L i, g x = s i := fun i => by
    simpa [L'] using hs i
  choose c hcL hcg using hpick
  have hadj : ∀ {v w : Fin n}, G.Adj v w → c v ≠ c w := by
    intro v w hvw hc
    apply heval
    have hsvw : s v = s w := by rw [← hcg v, ← hcg w, hc]
    unfold graphPolynomial
    rw [map_prod]
    rcases lt_trichotomy v w with h | h | h
    · apply Finset.prod_eq_zero (i := (v, w))
      · simp [orderedEdges, h, hvw]
      · simp [hsvw]
    · exact absurd h (G.ne_of_adj hvw)
    · apply Finset.prod_eq_zero (i := (w, v))
      · simp [orderedEdges, h, hvw.symm]
      · simp [hsvw]
  exact ⟨SimpleGraph.Coloring.mk c hadj, hcL⟩
