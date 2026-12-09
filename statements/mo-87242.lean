import Mathlib

theorem main (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (h : ∀ p : Ideal R, ∀ _ : p.IsPrime, IsDomain (Localization.AtPrime p)) :
    IsDomain R := by sorry