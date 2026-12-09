import OMAStatements.S_mo_468334

/-!
# A pseudomonic and pseudoepic functor that is not an equivalence

This formalizes the Cauchy-completion counterexample from MathOverflow 468334.
The Karoubi envelope embedding is fully faithful and pseudoepic but fails
essential surjectivity because the zero idempotent does not split in the source.

Prior submissions: #182153 and #193211 (already merged).
-/

open CategoryTheory CategoryTheory.Idempotents OMA.S_mo_468334

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468334.main) := by
  intro h
  let M := ULift ℕ
  let C := ULift (SingleObj M)
  letI : Category C := uliftCategory _
  let F := toKaroubi C
  letI : F.IsEquivalence := h C (Karoubi C) F
    (by
      intro X _ φ ψ
      let e := (fullyFaithfulToKaroubi C).whiskeringRight X
      exact ⟨fun _ _ => e.map_injective,
        fun β => ⟨e.preimageIso β, Iso.ext (e.map_preimage β.hom).symm⟩⟩)
    (by
      intro X _ φ ψ
      let e := whiskeringLeftObjToKaroubiFullyFaithful (C := C) (D := X)
      exact ⟨fun _ _ => e.map_injective,
        fun β => ⟨e.preimageIso β, Iso.ext (e.map_preimage β.hom).symm⟩⟩)
  let Z : Karoubi C := ⟨⟨SingleObj.star _⟩, (0 : M), zero_mul (0 : M)⟩
  let e := F.objObjPreimageIso Z
  have hc := congrArg (fun f : M => f.down) e.hom.comm
  have hi := congrArg (fun f : M => f.down) (congrArg Karoubi.Hom.f e.hom_inv_id)
  change (0 : ℕ) * ULift.down e.hom.f * 1 = _ at hc
  change _ * ULift.down e.hom.f = (1 : ℕ) at hi
  simp at hc
  simp [← hc] at hi
