import OMAStatements.S_mo_368086
import Mathlib

open OMA.S_mo_368086 in
theorem OMA.solution : type_of% @OMA.S_mo_368086.main := by
  intro X H _ R ρ
  constructor
  · rintro ⟨φ, hφ⟩
    have hs : ∀ x, ∃ a : MulAut H, (QuotientGroup.mk a : Outer H) = φ (PresentedGroup.of x) :=
      fun x => QuotientGroup.mk_surjective _
    choose s hs using hs
    refine ⟨s, ?_, ?_⟩
    · intro x
      have h1 : (outerAction H) (QuotientGroup.mk (s x) : Outer H) = abelianized H (s x) := rfl
      rw [← h1, hs x, ← hφ]; rfl
    · intro r hr
      have hmk : (QuotientGroup.mk' (Inner H)).comp (FreeGroup.lift s)
          = φ.comp (PresentedGroup.mk R) := by
        apply FreeGroup.ext_hom
        intro x
        simp [hs x]
        rfl
      have h2 : (QuotientGroup.mk (FreeGroup.lift s r) : Outer H) = 1 := by
        have := congrArg (fun f => f r) hmk
        simp only [MonoidHom.comp_apply] at this
        have h3 : (PresentedGroup.mk R r : PresentedGroup R) = 1 := by
          exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure hr)
        rw [h3] at this
        simpa using this
      exact (QuotientGroup.eq_one_iff _).1 h2
  · rintro ⟨s, hs1, hs2⟩
    have hrel : ∀ r ∈ R, FreeGroup.lift (fun x => (QuotientGroup.mk (s x) : Outer H)) r = 1 := by
      intro r hr
      have : FreeGroup.lift (fun x => (QuotientGroup.mk (s x) : Outer H)) r
          = QuotientGroup.mk' (Inner H) (FreeGroup.lift s r) := by
        have := congrArg (fun f => f r) (show (FreeGroup.lift (fun x => (QuotientGroup.mk (s x) : Outer H)))
          = (QuotientGroup.mk' (Inner H)).comp (FreeGroup.lift s) from by
            apply FreeGroup.ext_hom; intro x; simp)
        simpa using this
      rw [this]
      exact (QuotientGroup.eq_one_iff _).2 (hs2 r hr)
    refine ⟨PresentedGroup.toGroup hrel, ?_⟩
    apply PresentedGroup.ext
    intro x
    simp only [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    exact hs1 x
