import OMAStatements.S_arxiv_2607_14837
import Mathlib

open MvPolynomial OMA.S_arxiv_2607_14837

private lemma graphHom {n : ℕ} (G : SimpleGraph (Fin n)) : (graphPolynomial G).IsHomogeneous (orderedEdges G).card := by
  unfold graphPolynomial
  simpa using (MvPolynomial.IsHomogeneous.prod (s := orderedEdges G) (φ := fun e : Fin n × Fin n => X (R := ℚ) e.1 - X e.2) (n := fun _ => 1) (fun e _ => (isHomogeneous_X ℚ e.1).sub (isHomogeneous_X ℚ e.2)))

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main := by
  classical
  intro n G t ht C L hL
  let U := Finset.univ.biUnion L
  let enc (a : U) : ℚ := ((Fintype.equivFin U a).val : ℚ)
  have hinj : Function.Injective enc := by
    intro a b h
    apply (Fintype.equivFin U).injective
    apply Fin.ext
    simp_all [U, enc, orderedEdges, graphPolynomial]
  let f (a : C) := if h : a ∈ U then enc ⟨a,h⟩ else 0
  have hf (i : Fin n) : Set.InjOn f (L i) := by
    intro a ha b hb hab
    have h₁ : a ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩
    have h₂ : b ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hb⟩
    exact congrArg Subtype.val (hinj (by simpa [f,h₁,h₂] using hab) : (⟨a,h₁⟩ : U) = ⟨b,h₂⟩)
  have hd : (graphPolynomial G).totalDegree = t.degree := by
    have h := graphHom G
    exact (h.totalDegree (by intro hz; simp [hz] at ht)).trans (by simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using (h ht).symm)
  obtain ⟨x, hx, hn⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (graphPolynomial G) t ht hd (fun i => (L i).image f) (by intro i; rw [Finset.card_image_of_injOn (hf i)]; exact hL i)
  choose c hc he using fun i => Finset.mem_image.mp (hx i)
  refine ⟨SimpleGraph.Coloring.mk c ?_, hc⟩
  intro i j hij eqc
  have eqx : x i = x j := (he i).symm.trans ((congrArg f eqc).trans (he j))
  apply hn
  simp only [graphPolynomial, map_prod, map_sub, eval_X]
  rcases lt_or_gt_of_ne hij.ne with h | h
  · apply Finset.prod_eq_zero (i := (i,j))
    · simp [orderedEdges,h,hij]
    · exact sub_eq_zero.mpr eqx
  · apply Finset.prod_eq_zero (i := (j,i))
    · simp [orderedEdges,h,hij.symm]
    · exact sub_eq_zero.mpr eqx.symm
