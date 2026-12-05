import OMAStatements.S_mo_78777
import Mathlib

namespace OMA.S_mo_78777

open MvPolynomial ComplexConjugate

lemma eval_rfp (q : MvPolynomial (Fin 2) ℂ) (s : Finset ℝ) (z : Fin 2 → ℂ) :
    aeval z (realFactorProduct q s) = ∏ r ∈ s, (aeval z q - (r : ℂ)) := by
  simp [realFactorProduct, map_prod]

lemma eval_sym (z : Fin 2 → ℂ) : aeval z symmetricCoordinate = 1 / 2 * (z 0 + z 1) := by
  simp [symmetricCoordinate]

lemma eval_anti (z : Fin 2 → ℂ) :
    aeval z antisymmetricCoordinate = 1 / (2 * Complex.I) * (z 0 - z 1) := by
  simp [antisymmetricCoordinate]

lemma eval_rad {I : Ideal (MvPolynomial (Fin 2) ℂ)} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f ∈ I.radical) {z : Fin 2 → ℂ} (hz : z ∈ zeroLocus ℂ I) : aeval z f = 0 :=
  radical_le_vanishingIdeal_zeroLocus (K := ℂ) I hf z hz

lemma mem_rad {I : Ideal (MvPolynomial (Fin 2) ℂ)} {f : MvPolynomial (Fin 2) ℂ}
    (h : ∀ z ∈ zeroLocus ℂ I, aeval z f = 0) : f ∈ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  exact h

theorem sol : ∀ p : MvPolynomial (Fin 2) ℝ,
    ((zeroLocus ℂ (swappedIdeal p)).Finite ∧
      ∀ z ∈ zeroLocus ℂ (swappedIdeal p), z 0 = star (z 1)) ↔
    ∃ s t : Finset ℝ,
      realFactorProduct symmetricCoordinate s ∈ (swappedIdeal p).radical ∧
      realFactorProduct antisymmetricCoordinate t ∈ (swappedIdeal p).radical := by
  intro p
  set Z := zeroLocus ℂ (swappedIdeal p) with hZ
  constructor
  · rintro ⟨hfin, hstar⟩
    refine ⟨hfin.toFinset.image (fun z => (z 0).re), hfin.toFinset.image (fun z => (z 0).im),
      mem_rad fun z hz => ?_, mem_rad fun z hz => ?_⟩
    · rw [eval_rfp, eval_sym]
      apply Finset.prod_eq_zero (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hz))
      have h1 : z 1 = conj (z 0) := by rw [hstar z hz]; simp
      rw [h1, Complex.add_conj]
      push_cast
      ring
    · rw [eval_rfp, eval_anti]
      apply Finset.prod_eq_zero (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hz))
      have h1 : z 1 = conj (z 0) := by rw [hstar z hz]; simp
      rw [h1, Complex.sub_conj]
      push_cast
      field_simp
      ring
  · rintro ⟨s, t, hs, ht⟩
    have key : ∀ z ∈ Z, ∃ r ∈ s, ∃ r' ∈ t,
        z 0 = (r : ℂ) + r' * Complex.I ∧ z 1 = (r : ℂ) - r' * Complex.I := by
      intro z hz
      have h1 := eval_rad hs hz
      have h2 := eval_rad ht hz
      rw [eval_rfp, eval_sym, Finset.prod_eq_zero_iff] at h1
      rw [eval_rfp, eval_anti, Finset.prod_eq_zero_iff] at h2
      obtain ⟨r, hr, e1⟩ := h1
      obtain ⟨r', hr', e2⟩ := h2
      refine ⟨r, hr, r', hr', ?_, ?_⟩
      · field_simp at e1 e2
        linear_combination e1 / 2 + e2 / 2
      · field_simp at e1 e2
        linear_combination e1 / 2 - e2 / 2
    constructor
    · apply Set.Finite.subset ((s ×ˢ t : Finset (ℝ × ℝ)).finite_toSet.image
        (fun x : ℝ × ℝ => ![(x.1 : ℂ) + x.2 * Complex.I, (x.1 : ℂ) - x.2 * Complex.I]))
      intro z hz
      obtain ⟨r, hr, r', hr', e1, e2⟩ := key z hz
      refine ⟨(r, r'), by simp [hr, hr'], ?_⟩
      funext i
      fin_cases i <;> simp [e1, e2]
    · intro z hz
      obtain ⟨r, hr, r', hr', e1, e2⟩ := key z hz
      rw [e1, e2]
      apply Complex.ext <;> simp

end OMA.S_mo_78777

theorem OMA.solution : type_of% @OMA.S_mo_78777.main := OMA.S_mo_78777.sol
