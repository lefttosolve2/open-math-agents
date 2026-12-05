import OMAStatements.S_arxiv_1905_01868
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01868.main := by
  intro B C E _ _ _ rest extend incl approx coassembly assembly hc hu X Y W φ τ
  have FFe : extend.FullyFaithful := coassembly.fullyFaithfulROfIsIsoCounit
  have FFi : incl.FullyFaithful := assembly.fullyFaithfulLOfIsIsoUnit
  -- Reduction: the equation for extend.map l is equivalent to l ≫ counit = rest.map τ.
  have R : ∀ l : rest.obj X ⟶ incl.obj (approx.obj (rest.obj Y)),
      (coassembly.unit.app X ≫ extend.map l ≫ extend.map (assembly.counit.app (rest.obj Y)) =
        τ ≫ coassembly.unit.app Y) ↔ l ≫ assembly.counit.app (rest.obj Y) = rest.map τ := by
    intro l
    have h1 : coassembly.unit.app X ≫ extend.map l ≫
        extend.map (assembly.counit.app (rest.obj Y)) =
        coassembly.homEquiv X _ (l ≫ assembly.counit.app (rest.obj Y)) := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp]
    have h2 : τ ≫ coassembly.unit.app Y = coassembly.homEquiv X _ (rest.map τ) := by
      rw [Adjunction.homEquiv_unit]
      exact coassembly.unit.naturality τ
    rw [h1, h2]
    exact (coassembly.homEquiv X _).injective.eq_iff
  -- Existence.
  have key : incl.map (assembly.homEquiv W (rest.obj Y) (φ.hom ≫ rest.map τ)) ≫
      assembly.counit.app (rest.obj Y) = φ.hom ≫ rest.map τ := by
    have h := (assembly.homEquiv W (rest.obj Y)).symm_apply_apply (φ.hom ≫ rest.map τ)
    rw [Adjunction.homEquiv_counit] at h
    exact h
  have hl : (φ.inv ≫ incl.map (assembly.homEquiv W (rest.obj Y) (φ.hom ≫ rest.map τ))) ≫
      assembly.counit.app (rest.obj Y) = rest.map τ :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun t => φ.inv ≫ t) key).trans (Iso.inv_hom_id_assoc _ _))
  refine ⟨extend.map (φ.inv ≫ incl.map (assembly.homEquiv W (rest.obj Y) (φ.hom ≫ rest.map τ))),
    (R _).2 hl, ?_⟩
  -- Uniqueness.
  intro lift' hlift'
  obtain ⟨l', rfl⟩ : ∃ l', extend.map l' = lift' :=
    ⟨FFe.preimage lift', FFe.map_preimage lift'⟩
  have hl' := (R _).1 hlift'
  obtain ⟨m', hm'⟩ : ∃ m', incl.map m' = φ.hom ≫ l' :=
    ⟨FFi.preimage (φ.hom ≫ l'), FFi.map_preimage _⟩
  have hmm : m' = assembly.homEquiv W (rest.obj Y) (φ.hom ≫ rest.map τ) := by
    apply (assembly.homEquiv W (rest.obj Y)).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, hm', Category.assoc]
    exact congrArg (fun t => φ.hom ≫ t) hl'
  have hll : l' = φ.inv ≫ incl.map (assembly.homEquiv W (rest.obj Y) (φ.hom ≫ rest.map τ)) := by
    rw [← hmm, hm', Iso.inv_hom_id_assoc]
  rw [hll]
