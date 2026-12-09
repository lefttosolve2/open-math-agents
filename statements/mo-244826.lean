import Mathlib

/-!
# Galois cohomology of GL_n(E^s \hat{\otimes} R)

Source: https://mathoverflow.net/questions/244826

Let `E = 𝔽_p((u))`, let `E^s` be a separable closure of `E`, let `G_E = Gal(E^s / E)` be the
absolute Galois group of `E` (equipped with the Krull topology), and let `R` be a Noetherian
`𝔽_p`-algebra. For each finite subextension `E ⊆ K ⊆ E^s`, the `u`-adic completion
`K ⊗̂_{𝔽_p} R` of `K ⊗_{𝔽_p} R` identifies canonically with `K ⊗_E R[[u]][1/u]`, so the directed
colimit `E^s ⊗̂_{𝔽_p} R = lim_{K/E finite} (K ⊗̂_{𝔽_p} R)` identifies with `E^s ⊗_E R((u))`
(where `R((u)) = LaurentSeries R`).

The question asks whether `H¹(G_E, GL_n(E^s ⊗̂_{𝔽_p} R)) = {1}`, i.e., whether every continuous
1-cocycle `G_E → GL_n(E^s ⊗̂_{𝔽_p} R)` is a 1-coboundary.
-/

namespace OMA.S_mo_244826

noncomputable section

/-- The local field `E = 𝔽_p((u))` of formal Laurent series over `ZMod p`. -/
abbrev LocalField (p : ℕ) := LaurentSeries (ZMod p)

/-- A separable closure `E^s` of `E = 𝔽_p((u))`. -/
abbrev SepClos (p : ℕ) [Fact p.Prime] := SeparableClosure (LocalField p)

/-- The absolute Galois group `G_E = Gal(E^s / E)`. -/
abbrev AbsGal (p : ℕ) [Fact p.Prime] := SepClos p ≃ₐ[LocalField p] SepClos p

/-- The canonical ring homomorphism `𝔽_p((u)) →+* R((u))` induced by `ZMod p →+* R`. -/
def laurentAlgebraMap (p : ℕ) (R : Type) [CommRing R] [Algebra (ZMod p) R] :
    LocalField p →+* LaurentSeries R where
  toFun x := x.map (algebraMap (ZMod p) R)
  map_one' := HahnSeries.map_one (algebraMap (ZMod p) R).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap (ZMod p) R).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap (ZMod p) R).toZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap (ZMod p) R).toAddMonoidHom

/-- The `𝔽_p((u))`-algebra structure on `R((u)) = R[[u]][1/u]`. -/
instance laurentAlgebra {p : ℕ} {R : Type} [CommRing R] [Algebra (ZMod p) R] :
    Algebra (LocalField p) (LaurentSeries R) :=
  (laurentAlgebraMap p R).toAlgebra

/-- The ring `E^s ⊗̂_{𝔽_p} R ≅ E^s ⊗_E R((u))`. -/
abbrev EsHatTensor (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra (ZMod p) R] :=
  TensorProduct (LocalField p) (SepClos p) (LaurentSeries R)

/-- The `G_E`-action on `E^s ⊗_E R((u))` acting on the first tensor factor. -/
def galActRingHom (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra (ZMod p) R]
    (g : AbsGal p) : EsHatTensor p R →+* EsHatTensor p R :=
  (Algebra.TensorProduct.map g.toAlgHom (AlgHom.id (LocalField p) (LaurentSeries R))).toRingHom

/-- The induced `G_E`-action on `GL_n(E^s ⊗_E R((u)))`. -/
def galActGL (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra (ZMod p) R]
    (n : ℕ) (g : AbsGal p) :
    Matrix.GeneralLinearGroup (Fin n) (EsHatTensor p R) →*
      Matrix.GeneralLinearGroup (Fin n) (EsHatTensor p R) :=
  Units.map (RingHom.mapMatrix (galActRingHom p R g)).toMonoidHom

/-- A continuous 1-cocycle `G_E → GL_n(E^s ⊗̂_{𝔽_p} R)` with respect to the Krull topology on
`G_E` and the discrete topology on `GL_n(E^s ⊗̂_{𝔽_p} R)`. -/
def IsContinuousCocycle (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra (ZMod p) R]
    (n : ℕ) (c : AbsGal p → Matrix.GeneralLinearGroup (Fin n) (EsHatTensor p R)) : Prop :=
  (∀ g h : AbsGal p, c (g * h) = c g * galActGL p R n g (c h)) ∧
  @Continuous (AbsGal p) (Matrix.GeneralLinearGroup (Fin n) (EsHatTensor p R))
    (krullTopology (LocalField p) (SepClos p)) ⊥ c

/-- A 1-cocycle is a 1-coboundary when `c(g) = B⁻¹ · g(B)` for some `B ∈ GL_n`. -/
def IsCoboundary (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra (ZMod p) R]
    (n : ℕ) (c : AbsGal p → Matrix.GeneralLinearGroup (Fin n) (EsHatTensor p R)) : Prop :=
  ∃ B : Matrix.GeneralLinearGroup (Fin n) (EsHatTensor p R),
    ∀ g : AbsGal p, c g = B⁻¹ * galActGL p R n g B

/-- MO 244826: Is `H¹(G_E, GL_n(E^s ⊗̂_{𝔽_p} R)) = {1}` for every prime `p`, every `n ≥ 1`, and
every Noetherian `𝔽_p`-algebra `R`? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (_ : 1 ≤ n)
      (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra (ZMod p) R]
      (c : AbsGal p → Matrix.GeneralLinearGroup (Fin n) (EsHatTensor p R)),
      IsContinuousCocycle p R n c → IsCoboundary p R n c := by
  sorry

end

end OMA.S_mo_244826
