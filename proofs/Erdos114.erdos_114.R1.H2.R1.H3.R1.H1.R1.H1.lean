import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1
-- Credit: @nunukim
-- The normalized k-th derivative has the roots of derivative^[k] G; that polynomial has degree n - k,
-- splits over ℂ, and its next coefficient is a multiple of G.coeff (n - 1) = 0 (Vieta).

open Polynomial

namespace OMA.E114H1

lemma ofFn_of_length (m : ℕ) (l : List ℂ) (h : l.length = m) :
    ∃ ξ : Fin m → ℂ, List.ofFn ξ = l := by
  subst h; exact ⟨l.get, List.ofFn_get l⟩

theorem main : ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 7 ≤ k → k + 21 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∃ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots ∧
        ∑ i, ξ i = 0 := by
  intro n k _ _ _ hkn G hG hdeg h0
  have hc : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.descFactorial_eq_zero_iff_lt.not.2 (by omega))
  set D := derivative^[k] G with hD
  have hlead : D.coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [hD, coeff_iterate_derivative, Nat.sub_add_cancel (by omega), ← hdeg,
      hG.coeff_natDegree, nsmul_eq_mul, mul_one]
  have hnd : D.natDegree = n - k :=
    le_antisymm (hdeg ▸ natDegree_iterate_derivative G k)
      (le_natDegree_of_ne_zero (hlead ▸ hc))
  have hsp : D.Splits := IsAlgClosed.splits D
  have hnext : D.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega), hnd, hD, coeff_iterate_derivative,
      show n - k - 1 + k = n - 1 by omega, h0, smul_zero]
  have hsum : D.roots.sum = 0 := by
    have h := hsp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    rw [hnext, leadingCoeff, hnd, hlead] at h
    simpa [hc] using h.symm
  rw [roots_C_mul _ (inv_ne_zero hc)]
  obtain ⟨ξ, hξ⟩ := ofFn_of_length (n - k) D.roots.toList
    (by rw [Multiset.length_toList, ← hsp.natDegree_eq_card_roots, hnd])
  refine ⟨ξ, by rw [hξ, Multiset.coe_toList], ?_⟩
  rw [← List.sum_ofFn, hξ, Multiset.sum_toList, hsum]

end OMA.E114H1

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1.H1 := OMA.E114H1.main
