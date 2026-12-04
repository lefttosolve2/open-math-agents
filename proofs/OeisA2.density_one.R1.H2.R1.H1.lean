/-
Proof of the open step `OeisA2.density_one.R1.H2.R1.H1`. No sorry, no axiom, no native_decide.

The step is hypothesis `H1` of the merged reduction `OeisA2.density_one.R1.H2.R1`
(credit @Oceanswave for the reduction, whose statement is imported and used verbatim): the pure-ℕ
lower prefix-count hypothesis implies the eventual real bound 1/2 - ε ≤ partialDensity.
The proof picks k ≥ 3 with 1 ≤ k·ε, so that 2k(1/2-ε) ≤ k-2, and converts the counting inequality
into the density bound by casting and `nlinarith`.
-/
import OMAReductions.R_OeisA2_density_one_R1_H2_R1

open Filter

namespace OMA.A11OeisA2H2

/-- `ncard` of a prefix of `{n | OeisA2.a n = 1}` is the `Finset.range` cardinality. -/
lemma ncard_prefix (b : ℕ) :
    (({n : ℕ | OeisA2.a n = 1} ∩ Set.Iio b).ncard)
      = ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card := by
  rw [← Set.ncard_coe_finset ((Finset.range b).filter (fun n => OeisA2.a n = 1))]
  congr 1
  ext x
  simp [Set.mem_Iio, and_comm]

/-- The denominator: `univ ∩ Iio b` has `b` elements. -/
lemma ncard_univ_Iio (b : ℕ) : (Set.univ ∩ Set.Iio b : Set ℕ).ncard = b := by
  simp

/-- `partialDensity` of the Kolakoski-1 set is the counted proportion. -/
lemma partialDensity_eq (b : ℕ) :
    ({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b
      = (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) / (b : ℝ) := by
  simp only [Set.partialDensity, Set.univ_inter]
  congr 2
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Set.mem_Iio, and_comm]
  · simp

end OMA.A11OeisA2H2

open OMA.A11OeisA2H2

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H2_R1.H1 := by
  intro hcount ε hε
  -- choose k ≥ 3 with 1 ≤ k·ε
  obtain ⟨k, hk3, hkε⟩ : ∃ k : ℕ, 3 ≤ k ∧ (1 : ℝ) ≤ (k : ℝ) * ε := by
    refine ⟨⌈1 / ε⌉₊ + 3, by omega, ?_⟩
    have hceil : 1 / ε ≤ ((⌈1 / ε⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hk : ((⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ ((⌈1 / ε⌉₊ + 3 : ℕ) : ℝ) := by push_cast; linarith
    have hmul : (1 / ε) * ε = 1 := by field_simp
    nlinarith [hceil, hk, hε]
  obtain ⟨B, hB⟩ := hcount k (by omega)
  filter_upwards [eventually_ge_atTop (max B 1)] with b hb
  have hbB : B ≤ b := le_trans (le_max_left _ _) hb
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hc : (k : ℝ) * (b : ℝ)
      ≤ 2 * ((k : ℝ) * (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) + (b : ℝ)) := by
    exact_mod_cast hB b hbB
  rw [partialDensity_eq b, le_div_iff₀ hbpos]
  have hkey : (2 * (k : ℝ)) * ((1 / 2 - ε) * (b : ℝ)) ≤ ((k : ℝ) - 2) * (b : ℝ) := by
    have h2 : (2 * (k : ℝ)) * (1 / 2 - ε) ≤ (k : ℝ) - 2 := by nlinarith [hkε]
    nlinarith [h2, hbpos.le]
  have hmid : ((k : ℝ) - 2) * (b : ℝ)
      ≤ (2 * (k : ℝ)) * (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) := by
    nlinarith [hc]
  nlinarith [hkey, hmid, hkpos]



