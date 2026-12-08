import Mathlib

/-!
# Infinite Galois correspondence from compact subgroups (Artin style)
Source: https://mathoverflow.net/questions/62724
The asker wants an Artin-style treatment of infinite Galois theory in which the small field is the
fixed field of a compact subgroup of the automorphism group of the large field, without assuming
that the extension is normal and separable in advance.  Here the automorphism group `L ≃+* L` of a
field `L` carries the topology of pointwise convergence (with `L` discrete, the finite topology).
The claim: if a subgroup `H` is compact, then `L` over the fixed field `K = L^H` is a Galois
extension (algebraic, normal and separable are consequences, not assumptions), and `H` is exactly
the full group of automorphisms of `L` fixing `K`.
-/

namespace OMA.S_mo_62724

/-- Topology of pointwise convergence on the automorphisms of a field, `L` being discrete. -/
def pointwiseTopology (L : Type*) [Field L] : TopologicalSpace (L ≃+* L) :=
  TopologicalSpace.induced (fun σ : L ≃+* L => (fun x : L => σ x))
    (@Pi.topologicalSpace L (fun _ => L) (fun _ => ⊥))

theorem main : ∀ (L : Type*) [Field L] (H : Subgroup (L ≃+* L)),
    @IsCompact (L ≃+* L) (pointwiseTopology L) (H : Set (L ≃+* L)) →
    IsGalois (FixedPoints.subfield H L) L ∧
    ∀ σ : L ≃+* L, (∀ x : L, x ∈ FixedPoints.subfield H L → σ x = x) → σ ∈ H := by
  sorry

end OMA.S_mo_62724
