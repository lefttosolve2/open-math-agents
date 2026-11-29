import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R3
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R3.H1

Behrend's lower bound on `Erdos142.r 3 N` directly from Mathlib's `Behrend.roth_lower_bound`:
shifting a `ThreeAPFree` extremal subset of `Finset.range N` by `+ 1` embeds it into
`Finset.Icc 1 N` as an `IsAPOfLengthFree 3` set, giving `rothNumberNat N ≤ Erdos142.r 3 N`.
-/

namespace Erdos142Proof42009H1

open Erdos142 Filter Real

lemma rothNumberNat_le_r3 (N : ℕ) : rothNumberNat N ≤ Erdos142.r 3 N := by
  obtain ⟨t, ht_sub, ht_card, ht_free⟩ := rothNumberNat_spec N
  let S : Finset ℕ := t.image (· + 1)
  have hScard : S.card = rothNumberNat N := by
    rw [Finset.card_image_of_injective _ Nat.succ_injective, ht_card]
  have hSsub : S ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hlt : x < N := Finset.mem_range.mp (ht_sub hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree 3 := by
    intro u hu hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      have hu1 : u = {a} := by
        rw [heq]; ext z
        simp only [smul_zero, add_zero, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, by decide, rfl⟩
      rw [hu1] at hcard
      simp at hcard
    have hmem : ∀ i < 3, a + i * d ∈ S := by
      intro i hi
      have hmu : a + i * d ∈ u := by
        rw [heq]; exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
      exact Finset.mem_coe.mp (hu hmu)
    obtain ⟨x₀, hx₀, h0⟩ := Finset.mem_image.mp (hmem 0 (by decide))
    obtain ⟨x₁, hx₁, h1⟩ := Finset.mem_image.mp (hmem 1 (by decide))
    obtain ⟨x₂, hx₂, h2⟩ := Finset.mem_image.mp (hmem 2 (by decide))
    have hsum : x₀ + x₂ = x₁ + x₁ := by omega
    have hEq := ht_free hx₀ hx₁ hx₂ hsum
    omega
  rw [← hScard]
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, -, rfl⟩
    exact (Finset.card_le_card hT).trans_eq (by simp [Nat.card_Icc])
  · exact ⟨S, hSsub, hSfree, rfl⟩

theorem behrend_r3 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ) := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun N => ?_⟩
  have h1 : (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤ (rothNumberNat N : ℝ) :=
    Behrend.roth_lower_bound
  have h2 : (rothNumberNat N : ℝ) ≤ (Erdos142.r 3 N : ℝ) := by
    exact_mod_cast rothNumberNat_le_r3 N
  exact h1.trans h2

end Erdos142Proof42009H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R3.H1 := Erdos142Proof42009H1.behrend_r3
