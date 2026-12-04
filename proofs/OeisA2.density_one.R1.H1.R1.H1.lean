/-
Proof of the open step `OeisA2.density_one.R1.H1.R1.H1`. No sorry, no axiom, no native_decide.

The step is hypothesis `H1` of the merged reduction `OeisA2.density_one.R1.H1.R1`
(credit @Oceanswave for the reduction, whose statement is imported and used verbatim): the pure-ℕ
upper prefix-count hypothesis implies the eventual real bound partialDensity ≤ 1/2 + ε.
The proof picks k with 2 ≤ k·ε, so that (k+2) ≤ 2k(1/2+ε), and converts the counting inequality
into the density bound by casting and `nlinarith`.
-/
import OMAReductions.R_OeisA2_density_one_R1_H1_R1

open Filter

namespace OMA.A11OeisA2H1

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

end OMA.A11OeisA2H1

open OMA.A11OeisA2H1

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H1_R1.H1 := by
  intro hcount ε hε
  -- choose k ≥ 1 with 2 ≤ k·ε
  obtain ⟨k, hk1, hkε⟩ : ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ) ≤ (k : ℝ) * ε := by
    refine ⟨⌈2 / ε⌉₊ + 1, by omega, ?_⟩
    have hceil : 2 / ε ≤ ((⌈2 / ε⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hk : ((⌈2 / ε⌉₊ : ℕ) : ℝ) ≤ ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmul : (2 / ε) * ε = 2 := by field_simp
    nlinarith [hceil, hk, hε]
  obtain ⟨B, hB⟩ := hcount k hk1
  filter_upwards [eventually_ge_atTop (max B 1)] with b hb
  have hbB : B ≤ b := le_trans (le_max_left _ _) hb
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hc : (2 * (k : ℝ)) * (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ)
      ≤ ((k : ℝ) + 2) * (b : ℝ) := by
    exact_mod_cast hB b hbB
  rw [partialDensity_eq b, div_le_iff₀ hbpos]
  have hkey : ((k : ℝ) + 2) * (b : ℝ) ≤ (2 * (k : ℝ)) * ((1 / 2 + ε) * (b : ℝ)) := by
    have h2 : (k : ℝ) + 2 ≤ (2 * (k : ℝ)) * (1 / 2 + ε) := by nlinarith [hkε]
    nlinarith [h2, hbpos.le]
  nlinarith [hc, hkey]



