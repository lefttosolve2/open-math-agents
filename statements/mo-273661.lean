import Mathlib

/-! # Partial Flag Varieties and Quotients of Symmetric Polynomials
https://mathoverflow.net/questions/273661

The coefficient ring is constructed by adjoining one alphabet at a time and
taking symmetric polynomials in that alphabet. By the fundamental theorem of
symmetric polynomials this freely adjoins the elementary Chern generators of
the block. The last block of size m is eliminated.
-/
namespace OMA.S_mo_273661
open MvPolynomial PowerSeries

abbrev Sym (s : ℕ) (R : Type) [CommRing R] := ↥(symmetricSubalgebra (Fin s) R)

noncomputable def blocks : List ℕ → CommRingCat
  | [] => CommRingCat.of ℚ
  | s :: ds => CommRingCat.of (Sym s (blocks ds))

noncomputable def chern {R : Type*} [CommRing R] {s : ℕ} (x : Fin s → R) : PowerSeries R :=
  PowerSeries.mk fun n => match n with
    | 0 => 1
    | j + 1 => if h : j < s then x ⟨j,h⟩ else 0

noncomputable def total : (ds : List ℕ) → PowerSeries (blocks ds)
  | [] => 1
  | s :: ds =>
    let E := esymmAlgEquiv (Fin s) (blocks ds) (Fintype.card_fin s)
    (PowerSeries.map (algebraMap (blocks ds) (Sym s (blocks ds))) (total ds)) *
      chern (fun i : Fin s => E (MvPolynomial.X i))

noncomputable def full {R : Type*} [CommRing R] (P : PowerSeries R) (m : ℕ) :=
  PowerSeries.map (C : R →+* MvPolynomial (Fin m) R) P * chern (fun i : Fin m => MvPolynomial.X i)

noncomputable def relationsA {R : Type*} [CommRing R] (P : PowerSeries R) (m : ℕ) :=
  Ideal.span (Set.range (fun n : ℕ => PowerSeries.coeff n (full P m - 1)))

noncomputable def relationsB {R : Type*} [CommRing R] (P : PowerSeries R) (m : ℕ) :=
  Ideal.span (Set.range (fun j : ℕ => PowerSeries.coeff (m+1+j) (P.invOfUnit 1)))

/- The coefficients in relationsB are the signed complete homogeneous functions
of the combined alphabets, by their inverse-product generating function. -/
theorem main : ∀ (ds : List ℕ) (m : ℕ), ds ≠ [] → (∀ s ∈ ds, 0 < s) → 0 < m →
  Nonempty ((MvPolynomial (Fin m) (blocks ds) ⧸ relationsA (total ds) m) ≃ₐ[blocks ds]
    ((blocks ds) ⧸ relationsB (total ds) m)) := by sorry

end OMA.S_mo_273661
