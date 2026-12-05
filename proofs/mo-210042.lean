import OMAStatements.S_mo_210042

/-!
# Proof for MathOverflow 210042

We characterize the surjectivity locus of multiplication by `t * X - 1` on the fibers
`p.asIdeal.ResidueField[X]` as `p` varies over `PrimeSpectrum k[X]`:
1. When `t ∈ p.asIdeal`, `algebraMap k[X] p.asIdeal.ResidueField t = 0`, so the map is
   multiplication by `-1`, which is surjective.
2. When `t ∉ p.asIdeal`, its image `a` in `p.asIdeal.ResidueField` is nonzero, so
   `C a * X - 1` has degree `1` and cannot divide `1` in `p.asIdeal.ResidueField[X]`.
3. The locus `{p | X ∈ p.asIdeal}` is nonempty (containing `ker (eval 0)`) and is not
   open because every nonempty open subset of `PrimeSpectrum k[X]` contains the generic
   point `⊥`.
-/

open Polynomial Set

namespace OMA.Proof_mo_210042

/-- An element of a commutative ring vanishes in the residue field of a prime ideal
if and only if it belongs to the ideal. -/
private lemma algebraMap_residueField_eq_zero_iff {R : Type*} [CommRing R]
    (I : Ideal R) [I.IsPrime] (x : R) :
    algebraMap R I.ResidueField x = 0 ↔ x ∈ I :=
  RingHom.mem_ker.symm.trans (by simp [Ideal.ker_algebraMap_residueField])

end OMA.Proof_mo_210042

/-- Proof of `OMA.S_mo_210042.main`: the surjectivity locus of `t * X - 1` equals the
closed subset `{p | t ∈ p.asIdeal}`, which is nonempty and not open in `PrimeSpectrum k[X]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_210042.main := by
  intro k _
  dsimp only
  have hlocus :
      ({p : PrimeSpectrum k[X] |
        Function.Surjective
          (fun f : p.asIdeal.ResidueField[X] =>
            (C (algebraMap k[X] p.asIdeal.ResidueField X) * X - 1) * f)} :
        Set (PrimeSpectrum k[X])) =
      {p : PrimeSpectrum k[X] | X ∈ p.asIdeal} := by
    ext p
    simp only [mem_ofPred_eq]
    constructor
    · intro hsurj
      by_contra hmem
      obtain ⟨f, hf1⟩ := hsurj 1
      dsimp only at hf1
      have hg : C (algebraMap k[X] p.asIdeal.ResidueField X) * X - 1 ≠ 0 := by
        intro hzero
        rw [hzero, zero_mul] at hf1
        exact one_ne_zero hf1.symm
      have hf : f ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at hf1
        exact one_ne_zero hf1.symm
      have hdeg := Polynomial.natDegree_mul hg hf
      rw [hf1, Polynomial.natDegree_one] at hdeg
      have hg0 : (C (algebraMap k[X] p.asIdeal.ResidueField X) * X - 1).natDegree = 0 := by
        omega
      have hc : (C (algebraMap k[X] p.asIdeal.ResidueField X) * X - 1).coeff 1 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [Polynomial.coeff_one] at hc
      exact hmem hc
    · intro hmem g
      have ha : algebraMap k[X] p.asIdeal.ResidueField X = 0 :=
        (OMA.Proof_mo_210042.algebraMap_residueField_eq_zero_iff p.asIdeal X).2 hmem
      refine ⟨-g, ?_⟩
      simp [ha]
  refine ⟨hlocus, ?_, ?_⟩
  · refine ⟨⟨RingHom.ker (Polynomial.evalRingHom (0 : k)), RingHom.ker_isPrime _⟩, ?_⟩
    rw [hlocus]
    simp
  · intro hopen
    have hp0 :
        (⟨RingHom.ker (Polynomial.evalRingHom (0 : k)), RingHom.ker_isPrime _⟩ :
          PrimeSpectrum k[X]) ∈
          ({p : PrimeSpectrum k[X] |
            Function.Surjective
              (fun f : p.asIdeal.ResidueField[X] =>
                (C (algebraMap k[X] p.asIdeal.ResidueField X) * X - 1) * f)} :
            Set (PrimeSpectrum k[X])) := by
      rw [hlocus]
      simp
    obtain ⟨U, ⟨r, rfl⟩, hrp0, hUsub⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := k[X])).isOpen_iff.1 hopen _ hp0
    have hrne : r ≠ 0 := by
      intro hzero
      subst hzero
      simp at hrp0
    have hq : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k[X]) ∈ PrimeSpectrum.basicOpen r := by
      simpa [PrimeSpectrum.mem_basicOpen] using hrne
    have hqlocus := hUsub hq
    rw [hlocus] at hqlocus
    simp only [mem_ofPred_eq, Ideal.mem_bot] at hqlocus
    exact Polynomial.X_ne_zero hqlocus
