import OMAStatements.S_mo_279790
import Mathlib

open scoped IntermediateField.algebraAdjoinAdjoin

/-- If `trdeg k E = 1` then any transcendental `t` gives a one-element transcendence basis,
so `E` is algebraic over `k(t)`. -/
theorem OMA.aux_B (k : Type) (E : Type) [Field k] [Field E] [Algebra k E]
    (h : Algebra.trdeg k E = 1) (t : E) (ht : Transcendental k t) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) E := by
  have hx : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.2 ht
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    hx.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [h]; simp)
  exact hb.isAlgebraic_field

/-- If `t` is transcendental and `E` is algebraic over `k(t)`, then `{t}` is a transcendence
basis, so `trdeg k E = 1`. -/
theorem OMA.aux_A (k : Type) (E : Type) [Field k] [Field E] [Algebra k E]
    (t : E) (ht : Transcendental k t)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) E) :
    Algebra.trdeg k E = 1 := by
  have hx : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.2 ht
  have halg' : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) E :=
    (IsFractionRing.comap_isAlgebraic_iff
      (K := IntermediateField.adjoin k (Set.range fun _ : Unit => t))).2 halg
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨hx, halg'⟩
  have hc := hb.cardinalMk_eq_trdeg
  rw [← hc]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_279790.main := by
  intro k L _ _ _ _ K
  refine ⟨⟨fun h => ?_, fun ⟨t, ht, halg⟩ => OMA.aux_A k K t ht halg⟩,
    fun h t ht => OMA.aux_B k K h t ht⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  have hc := hs.cardinalMk_eq_trdeg
  rw [h] at hc
  have hne : Nonempty s := by
    rw [← Cardinal.mk_ne_zero_iff, hc]
    exact one_ne_zero
  obtain ⟨i⟩ := hne
  exact ⟨(i : K), hs.1.transcendental i, OMA.aux_B k K h _ (hs.1.transcendental i)⟩
