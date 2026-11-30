import OMAStatements.S_arxiv_1904_00702
import Mathlib

-- Strong induction on the degree. If F(0) = 0, then F = X · divX F, where divX F has at most as
-- many monomials and z is not a root of X. Otherwise F' has at most t - 1 monomials (the
-- constant term disappears, characteristic 0 keeps the others), and the multiplicity of z
-- drops by exactly one.

namespace OMA.Proof_arxiv_1904_00702

open Polynomial

theorem key (n : ℕ) : ∀ F : ℂ[X], F.natDegree = n → F ≠ 0 → ∀ z : ℂ, z ≠ 0 →
    F.rootMultiplicity z ≤ F.support.card - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hF z hz
  by_cases hroot : F.IsRoot z
  swap
  · rw [rootMultiplicity_eq_zero hroot]; exact Nat.zero_le _
  by_cases h0 : F.coeff 0 = 0
  · set G := F.divX with hGdef
    have hFG : F = X * G := by
      have := X_mul_divX_add F
      rw [h0, C_0, add_zero] at this
      exact this.symm
    have hG : G ≠ 0 := by
      intro h; apply hF; rw [hFG, h, mul_zero]
    have hn0 : n ≠ 0 := by
      intro h
      apply hF
      rw [eq_C_of_natDegree_eq_zero (hn.trans h), h0, C_0]
    have hdeg : G.natDegree < n := by
      rw [hGdef, natDegree_divX_eq_natDegree_tsub_one, hn]; omega
    have hcard : G.support.card ≤ F.support.card := by
      refine Finset.card_le_card_of_injOn (· + 1) ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, mem_support_iff, hGdef, coeff_divX] at ha ⊢
        exact ha
      · intro a _ b _ h
        simpa using h
    have hm : F.rootMultiplicity z = G.rootMultiplicity z := by
      rw [hFG, rootMultiplicity_mul (hFG ▸ hF), rootMultiplicity_eq_zero (by simp [hz]),
        zero_add]
    have := ih _ hdeg G rfl hG z hz
    omega
  · have hn0 : n ≠ 0 := by
      intro h
      have hc := eq_C_of_natDegree_eq_zero (hn.trans h)
      rw [hc, IsRoot, eval_C] at hroot
      exact h0 hroot
    have hD : derivative F ≠ 0 := by
      intro h
      have := natDegree_eq_zero_of_derivative_eq_zero h
      omega
    have hdeg : (derivative F).natDegree < n := hn ▸ natDegree_derivative_lt (hn ▸ hn0)
    have hcard : (derivative F).support.card ≤ (F.support.erase 0).card := by
      refine Finset.card_le_card_of_injOn (· + 1) ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, mem_support_iff, coeff_derivative] at ha
        simp only [Finset.mem_coe, Finset.mem_erase, mem_support_iff]
        refine ⟨by omega, ?_⟩
        intro h
        rw [h, zero_mul] at ha
        exact ha rfl
      · intro a _ b _ h
        simpa using h
    rw [Finset.card_erase_of_mem (mem_support_iff.2 h0)] at hcard
    have hm := derivative_rootMultiplicity_of_root hroot
    have hpos : 0 < F.rootMultiplicity z := (rootMultiplicity_pos hF).2 hroot
    have := ih _ hdeg _ rfl hD z hz
    have hc1 : 1 ≤ (derivative F).support.card :=
      Finset.card_pos.2 (nonempty_support_iff.2 hD)
    omega

theorem main_proof : ∀ (F : ℂ[X]) (z : ℂ), F ≠ 0 → z ≠ 0 → F.IsRoot z →
    F.rootMultiplicity z ≤ F.support.card - 1 :=
  fun F z hF hz _ => key _ F rfl hF z hz

end OMA.Proof_arxiv_1904_00702

open OMA.Proof_arxiv_1904_00702 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main := main_proof
