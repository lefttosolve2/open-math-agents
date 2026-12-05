import OMAStatements.S_arxiv_2206_11111
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_11111.main := by
  intro k _ n M _ _ _ N
  have h : Module.annihilator (OMA.S_arxiv_2206_11111.GroupRing k n) M ≤
      Module.annihilator (OMA.S_arxiv_2206_11111.GroupRing k n) N :=
    LinearMap.annihilator_le_of_injective N.subtype Subtype.val_injective
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor h)
    (Ideal.Quotient.factor_surjective h)
