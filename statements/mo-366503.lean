import Mathlib

namespace OMA.S_mo_366503

open MvPolynomial

abbrev RingN (n : ℕ) := MvPolynomial (Fin n) ℂ

def circuitPolys {n : ℕ} (P : Ideal (RingN n)) : Set (RingN n) :=
  {p | ∃ (S : Finset (Fin n)) (q : MvPolynomial S ℂ),
    P.comap (rename ((↑) : S → Fin n)).toRingHom = Ideal.span {q} ∧
    rename ((↑) : S → Fin n) q = p}

noncomputable def separator {n m : ℕ} (g : Fin m → RingN n) :
    MvPolynomial (Fin n ⊕ Fin m) ℂ :=
  1 - ∑ j, X (Sum.inr j) * rename Sum.inl (g j)

noncomputable def testIdeal {n m : ℕ} (P : Ideal (RingN n)) (g : Fin m → RingN n) :
    Ideal (MvPolynomial (Fin n ⊕ Fin m) ℂ) :=
  Ideal.span (insert (separator g) (rename Sum.inl '' circuitPolys P))

theorem main : ∀ (n : ℕ) (P : Ideal (RingN n)), P.IsPrime →
    ∀ (m : ℕ) (g : Fin m → RingN n), Ideal.span (Set.range g) = P →
      ((Ideal.span (circuitPolys P)).radical = P ↔ (1 : _) ∈ testIdeal P g) := by sorry

end OMA.S_mo_366503
