import OMAStatements.S_mo_78777
import Mathlib

namespace Mo78777

open OMA.S_mo_78777 MvPolynomial

private lemma mem_radical_iff_eval_zero (I : Ideal (MvPolynomial (Fin 2) ℂ))
    (q : MvPolynomial (Fin 2) ℂ) :
    q ∈ I.radical ↔ ∀ z ∈ zeroLocus ℂ I, eval z q = 0 := by
  have h : vanishingIdeal ℂ (zeroLocus ℂ I) = I.radical := vanishingIdeal_zeroLocus_eq_radical I
  rw [← h, mem_vanishingIdeal_iff]
  simp [MvPolynomial.aeval_eq_eval]

private theorem proof_main :
    ∀ p : MvPolynomial (Fin 2) ℝ,
      ((zeroLocus ℂ (swappedIdeal p)).Finite ∧
        ∀ z ∈ zeroLocus ℂ (swappedIdeal p), z 0 = star (z 1)) ↔
      ∃ s t : Finset ℝ,
        realFactorProduct symmetricCoordinate s ∈ (swappedIdeal p).radical ∧
        realFactorProduct antisymmetricCoordinate t ∈ (swappedIdeal p).radical := by
  classical
  intro p
  constructor
  · rintro ⟨hfin, hconj⟩
    let Z : Finset (Fin 2 → ℂ) := hfin.toFinset
    refine ⟨Z.image (fun z => (z 0).re), Z.image (fun z => (z 0).im), ?_, ?_⟩
    · rw [mem_radical_iff_eval_zero]
      intro z hz
      have hz1 : z 1 = star (z 0) := by
        have := congrArg star (hconj z hz)
        simpa using this.symm
      have hev : eval z symmetricCoordinate = ((z 0).re : ℂ) := by
        simp only [symmetricCoordinate, map_mul, map_add, eval_C, eval_X, hz1, RCLike.star_def]
        have hre := Complex.add_conj (z 0)
        rw [hre]
        push_cast
        ring
      unfold realFactorProduct
      rw [map_prod]
      refine Finset.prod_eq_zero (i := (z 0).re) ?_ ?_
      · exact Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩
      · simp [hev]
    · rw [mem_radical_iff_eval_zero]
      intro z hz
      have hz1 : z 1 = star (z 0) := by
        have := congrArg star (hconj z hz)
        simpa using this.symm
      have hev : eval z antisymmetricCoordinate = ((z 0).im : ℂ) := by
        simp only [antisymmetricCoordinate, map_mul, map_sub, eval_C, eval_X, hz1, RCLike.star_def]
        have him := Complex.sub_conj (z 0)
        rw [him]
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        push_cast
        field_simp [hI]
      unfold realFactorProduct
      rw [map_prod]
      refine Finset.prod_eq_zero (i := (z 0).im) ?_ ?_
      · exact Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩
      · simp [hev]
  · rintro ⟨s, t, hs, ht⟩
    rw [mem_radical_iff_eval_zero] at hs ht
    have hcoords : ∀ z ∈ zeroLocus ℂ (swappedIdeal p),
        ∃ u ∈ s, ∃ v ∈ t,
          z 0 = (u : ℂ) + Complex.I * (v : ℂ) ∧ z 1 = (u : ℂ) - Complex.I * (v : ℂ) := by
      intro z hz
      have hsz := hs z hz
      have htz := ht z hz
      unfold realFactorProduct at hsz htz
      rw [map_prod, Finset.prod_eq_zero_iff] at hsz htz
      obtain ⟨u, hus, hu⟩ := hsz
      obtain ⟨v, hvt, hv⟩ := htz
      simp only [symmetricCoordinate, antisymmetricCoordinate, map_sub, map_mul, map_add,
        eval_C, eval_X, sub_eq_zero] at hu hv
      have hsum : z 0 + z 1 = 2 * (u : ℂ) := by
        have := congrArg (fun w : ℂ => 2 * w) hu
        ring_nf at this ⊢
        exact this
      have hdiff : z 0 - z 1 = 2 * Complex.I * (v : ℂ) := by
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have := congrArg (fun w : ℂ => 2 * Complex.I * w) hv
        field_simp [hI] at this
        linear_combination this
      refine ⟨u, hus, v, hvt, ?_, ?_⟩
      · linear_combination (1 / 2 : ℂ) * hsum + (1 / 2 : ℂ) * hdiff
      · linear_combination (1 / 2 : ℂ) * hsum - (1 / 2 : ℂ) * hdiff
    constructor
    · refine Set.Finite.subset
        (((s ×ˢ t).image (fun p : ℝ × ℝ =>
          ![(p.1 : ℂ) + Complex.I * (p.2 : ℂ), (p.1 : ℂ) - Complex.I * (p.2 : ℂ)]) : Finset (Fin 2 → ℂ)).finite_toSet) ?_
      intro z hz
      obtain ⟨u, hus, v, hvt, hz0, hz1⟩ := hcoords z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
      refine ⟨(u, v), ⟨hus, hvt⟩, ?_⟩
      ext i
      fin_cases i
      · exact hz0.symm
      · exact hz1.symm
    · intro z hz
      obtain ⟨u, _, v, _, hz0, hz1⟩ := hcoords z hz
      rw [hz0, hz1]
      simp [RCLike.star_def]

end Mo78777

theorem OMA.solution : type_of% @OMA.S_mo_78777.main := Mo78777.proof_main
