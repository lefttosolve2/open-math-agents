import OMAStatements.S_mo_99150
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  intro f g hf hg
  have hdeg : ∀ p : Polynomial ℚ, p ≠ Polynomial.C (p.coeff 0) → 0 < p.natDegree := by
    intro p hp
    by_contra h0
    exact hp (Polynomial.eq_C_of_natDegree_eq_zero (by omega))
  have mkEquiv : ∀ p : Polynomial ℚ, 0 < p.natDegree →
      Nonempty (Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ ({p} : Set (Polynomial ℚ))) := by
    intro p hp
    have hcomp : ∀ q : Polynomial ℚ, Polynomial.aeval p q = q.comp p := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, Polynomial.add_comp, ha, hb]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Polynomial.monomial_comp, Polynomial.algebraMap_eq]
    have hinj : Function.Injective (Polynomial.aeval p : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ) := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      by_contra hq0
      rw [hcomp] at hq
      have hne : (q.comp p).natDegree = q.natDegree * p.natDegree := Polynomial.natDegree_comp
      by_cases hqd : q.natDegree = 0
      · have hqC := Polynomial.eq_C_of_natDegree_eq_zero hqd
        rw [hqC, Polynomial.C_comp] at hq
        exact hq0 (by rw [hqC, hq])
      · have hpos : 0 < (q.comp p).natDegree := by rw [hne]; exact Nat.mul_pos (by omega) hp
        rw [hq, Polynomial.natDegree_zero] at hpos
        omega
    have hrange : (Polynomial.aeval p : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ).range =
        Algebra.adjoin ℚ ({p} : Set (Polynomial ℚ)) :=
      (Algebra.adjoin_singleton_eq_range_aeval ℚ p).symm
    exact ⟨(AlgEquiv.ofInjective (Polynomial.aeval p) hinj).trans (Subalgebra.equivOfEq _ _ hrange)⟩
  obtain ⟨ef⟩ := mkEquiv f (hdeg f hf)
  obtain ⟨eg⟩ := mkEquiv g (hdeg g hg)
  exact ⟨ef.symm.trans eg⟩
