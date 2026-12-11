import Mathlib

/-!
# Closed and geometric fibers at an unramified prime

https://mathoverflow.net/questions/61062/tame-covers-of-arithmetic-schemes

In the finite flat Galois extension underlying the arithmetic cover,
the closed points over p are the primes lying over p. Their count equals
the group order exactly when the common residue degree is one. At a
perfect residue field, the stabilizer of a closed point has that residue
degree as its order, while the inertia group fixing its residue field
pointwise is trivial.
-/

namespace OMA.S_mo_61062

open scoped Pointwise

theorem main :
    ∀ (R S : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
      [Algebra R S] [Module.Finite R S] [Module.Flat R S]
      (G : Type*) [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]
      (p : Ideal R) [p.IsMaximal] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
      [Algebra.IsUnramifiedAt R P],
      (p.primesOver S).ncard * P.inertiaDeg R = Nat.card G ∧
      ((p.primesOver S).ncard = Nat.card G ↔ P.inertiaDeg R = 1) ∧
      (∀ [PerfectField p.ResidueField],
        P.inertia G = ⊥ ∧ Nat.card (MulAction.stabilizer G P) = P.inertiaDeg R) := by
  sorry

end OMA.S_mo_61062
