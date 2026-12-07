import OMAReductions.R_mo_180238_R1

/-! A nonzero totally reflexive module has full support dimension if
the ring is a domain or has Krull dimension zero. -/

namespace OMA.R_mo_180238_R1_H2_R1

open OMA.S_mo_180238

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M : Type)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M],
    IsTotallyReflexive R M → (IsDomain R ∨ ringKrullDim R = 0) →
      ringKrullDim R ≤ Module.supportDim R M

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M : Type)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M],
    IsTotallyReflexive R M → ¬ IsDomain R → ringKrullDim R ≠ 0 →
      ringKrullDim R ≤ Module.supportDim R M

theorem main : H1 → H2 → OMA.R_mo_180238_R1.H2 := by
  intro small other R _ _ _ M _ _ _ _ h
  by_cases hd : IsDomain R
  · exact small R M h (Or.inl hd)
  · by_cases h0 : ringKrullDim R = 0
    · exact small R M h (Or.inr h0)
    · exact other R M h hd h0

end OMA.R_mo_180238_R1_H2_R1
