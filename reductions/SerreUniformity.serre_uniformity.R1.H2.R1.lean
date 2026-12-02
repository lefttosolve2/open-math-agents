import OMAReductions.R_SerreUniformity_serre_uniformity_R1

-- Reduction SerreUniformity.serre_uniformity.R1.H2.R1 of step SerreUniformity.serre_uniformity.R1.H2

/-!
# Isogeny character extraction for Mazur's rational `p`-isogeny theorem (`SerreUniformity.R1.H2`)

In Mazur's 1978 proof that a non-CM elliptic curve `E/ℚ` admits no rational `p`-isogeny for
`p > 37`, the first structural step associates to every Galois-stable subgroup `L ≤ E[p]` of prime
order `p` its **isogeny character** `χ : Gal(ℚ̄/ℚ) →* (ZMod p)ˣ`, describing the action of every
`σ ∈ Gal(ℚ̄/ℚ)` on `L` by scalar multiplication `σ(P) = (χ σ : ZMod p).val • P`.

* `H1` (proved): For any group `G` acting by additive endomorphisms `φ : G → (A →+ A)` on an
  `AddCommGroup A` and preserving a subgroup `L ≤ A` of prime order `p`, there exists a group
  homomorphism `χ : G →* (ZMod p)ˣ` realizing the `G`-action on `L` via scalar multiplication.
* `H2` (Mazur's theorem in isogeny-character form): No non-CM `E/ℚ` and prime `p > 37` admit a
  subgroup `L ≤ E[p]` of order `p` together with an isogeny character `χ : Gal(ℚ̄/ℚ) →* (ZMod p)ˣ`
  giving the Galois action on `L`.

Note that `H2` is mathematically equivalent to `SerreUniformity.serre_uniformity.R1.H2` (scalar
action by `χ` automatically implies Galois stability `L.map (map σ) ≤ L`).
-/

namespace OMA.R_SerreUniformity_serre_uniformity_R1_H2_R1

open scoped Classical

/-- Prime-order isogeny character theorem: any group `G` acting additively on a subgroup `L` of
prime order `p` acts through a character `χ : G →* (ZMod p)ˣ`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (A : Type) [AddCommGroup A]
    (φ : G → (A →+ A)),
    (∀ x : A, φ 1 x = x) →
    (∀ g h : G, ∀ x : A, φ (g * h) x = φ g (φ h x)) →
    ∀ p : ℕ, p.Prime →
    ∀ L : AddSubgroup A, Nat.card L = p →
    (∀ g : G, L.map (φ g) ≤ L) →
    ∃ χ : G →* (ZMod p)ˣ,
      ∀ g : G, ∀ x ∈ L, φ g x = ((χ g : ZMod p).val) • x

/-- Mazur (1978) in isogeny-character form: a non-CM elliptic curve over `ℚ` has no prime-order
subgroup `L ≤ E[p]` (`p > 37`) on which `Gal(ℚ̄/ℚ)` acts via a character `χ : Gal(ℚ̄/ℚ) →* (ZMod p)ˣ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ¬ ∃ (L : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point)
          (χ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (ZMod p)ˣ),
        L ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L = p ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          ∀ P ∈ L, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P =
            ((χ σ : ZMod p).val) • P

theorem main : H1 → H2 → OMA.R_SerreUniformity_serre_uniformity_R1.H2 := by
  intro h1 h2 E _ hj p hp hp37 ⟨L, hLtors, hLcard, hLinv⟩
  obtain ⟨χ, hχ⟩ :=
    h1 (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point
      (fun σ => WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom)
      (fun P => by cases P <;> rfl)
      (fun σ τ P => by cases P <;> rfl)
      p hp L hLcard hLinv
  exact h2 E hj p hp hp37 ⟨L, χ, hLtors, hLcard, hχ⟩

end OMA.R_SerreUniformity_serre_uniformity_R1_H2_R1
