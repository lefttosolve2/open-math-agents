import OMAStatements.S_arxiv_2011_11077

/-!
Restricted bilinear radical quotient as a subquotient.
Source: Mikhail Khovanov and Louis-Hadrien Robert, Conical SL(3) foams, proof of Proposition2.5, Journal of Combinatorial Algebra6(2022)79-108, https://arxiv.org/abs/2011.11077, https://doi.org/10.4171/JCA/61. Refereed journal article, published CC BY4.0. Published section numbering differs from preprint section2.5.
New argument and all Lean authored here; no external target code is used.
-/

namespace OwnRadical

lemma own_root : type_of% @OMA.S_arxiv_2011_11077.main := by
  intro R W _ _ _ B V
  let N := LinearMap.ker B
  let I := N.comap V.subtype
  let K := LinearMap.ker (B.compl₁₂ V.subtype V.subtype)
  change (∃ f : (V ⧸ I) →ₗ[R] (W ⧸ N), Function.Injective f) ∧
    (∃ g : (V ⧸ I) →ₗ[R] (V ⧸ K), Function.Surjective g)
  have hIK : I ≤ K := by
    intro v hv
    change B (v : W) = 0 at hv
    change (B.compl₁₂ V.subtype V.subtype) v = 0
    ext w
    change B (v : W) (w : W) = 0
    rw [hv]
    rfl
  constructor
  · refine ⟨I.mapQ N V.subtype le_rfl,?_⟩
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.ker_mapQ]
    exact Submodule.mkQ_map_self I
  · exact ⟨Submodule.factor hIK,Submodule.factor_surjective hIK⟩

end OwnRadical

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11077.main := OwnRadical.own_root
