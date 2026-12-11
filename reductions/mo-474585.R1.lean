import OMAStatements.S_mo_474585

-- Reduction mo-474585.R1 of Is there a substructure-preservation result for FOL in finite model theory?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_474585_R1

open OMA.S_mo_474585

/-- A total computable listing of representatives. Membership in the range of
the listing need not be decidable, and repetitions are allowed. -/
def H1 : Prop :=
  ∀ (k : ℕ) (ar : Fin k → ℕ), ∃ f : ℕ → Fml k ar,
    Computable (fun i => (f i).code) ∧
    (∀ i, (f i).IsSentence ∧ (f i).PreservedFin) ∧
    (∀ φ : Fml k ar, φ.IsSentence → φ.PreservedFin → ∃ i, φ.EquivFin (f i))

/-- A sentence can carry a recoverable index in its syntax without changing
its finite models. The transformations are on the existing Gödel codes. -/
def H2 : Prop :=
  ∃ (pad : ℕ × ℕ → ℕ) (index : ℕ → ℕ),
    Computable pad ∧ Computable index ∧
    ∀ (k : ℕ) (ar : Fin k → ℕ) (i : ℕ) (φ : Fml k ar), φ.IsSentence →
      ∃ ψ : Fml k ar, ψ.IsSentence ∧ φ.EquivFin ψ ∧
        ψ.code = pad (i, φ.code) ∧ index ψ.code = i

theorem main : H1 → H2 → type_of% @OMA.S_mo_474585.main := by
  intro enumerate padding k ar
  obtain ⟨f, fComp, fSound, fComplete⟩ := enumerate k ar
  obtain ⟨pad, index, padComp, indexComp, padSpec⟩ := padding
  choose g hgSentence hgEquiv hgCode hgIndex using
    (fun i => padSpec k ar i (f i) (fSound i).1)
  let replay : ℕ → ℕ := fun n => pad (index n, (f (index n)).code)
  have replayComp : Computable replay :=
    padComp.comp (indexComp.pair (fComp.comp indexComp))
  have replayPred : ComputablePred (fun n => replay n = n) := by
    have compare : Computable (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
      Primrec.eq.decide.to_comp
    exact (compare.comp (replayComp.pair Computable.id)).computablePred
  refine ⟨Set.range g, replayPred.of_eq ?_, ?_, ?_⟩
  · intro n
    constructor
    · intro h
      exact ⟨g (index n), Set.mem_range_self _, (hgCode (index n)).trans h⟩
    · rintro ⟨ψ, ⟨i, rfl⟩, rfl⟩
      exact (congrArg (fun j => pad (j, (f j).code)) (hgIndex i)).trans (hgCode i).symm
  · rintro ψ ⟨i, rfl⟩
    refine ⟨hgSentence i, ?_⟩
    intro A B _ _ _ _ I J emb hEmb hRel hModels
    exact (hgEquiv i B J).mp
      ((fSound i).2 A B I J emb hEmb hRel ((hgEquiv i A I).mpr hModels))
  · intro φ hSentence hPreserved
    obtain ⟨i, hi⟩ := fComplete φ hSentence hPreserved
    exact ⟨g i, Set.mem_range_self _, fun M _ _ I => (hi M I).trans (hgEquiv i M I)⟩

end OMA.R_mo_474585_R1
