import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3
import Mathlib

/-!
# Step H1 of the reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R3

Behrend's construction with C = 4. Mathlib provides the bound
N exp(-4 sqrt(log N)) <= rothNumberNat N for every N. A three-progression-free subset of
range N realising rothNumberNat N, shifted up by one, lies in [1, N] and has no
non-trivial three-term progression, so rothNumberNat N <= r 3 N.
-/

namespace OMA.Helpers

/-- Shifting a three-progression-free set of naturals up by one keeps it free of three-term
progressions in the sense of `Set.IsAPOfLengthFree`. -/
theorem e142_behrend_shift_free (t : Finset ℕ) (ht : ThreeAPFree (t : Set ℕ)) :
    ((t.image (· + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num)
  rintro ⟨a, d, hd, hap⟩
  have h0 := hap 0 (by norm_num)
  have h1 := hap 1 (by norm_num)
  have h2 := hap 2 (by norm_num)
  simp only [Finset.mem_image] at h0 h1 h2
  obtain ⟨x, hx, ex⟩ := h0
  obtain ⟨y, hy, ey⟩ := h1
  obtain ⟨z, hz, ez⟩ := h2
  have hxyz : x + z = y + y := by omega
  have hxy : x = y := ht (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
    (Finset.mem_coe.mpr hz) hxyz
  omega

/-- The Roth number of `range N` is at most the Erdős 142 extremal count `r 3 N`. -/
theorem e142_rothNumberNat_le_r3 (N : ℕ) : rothNumberNat N ≤ Erdos142.r 3 N := by
  obtain ⟨t, htN, hcard, hfree⟩ := rothNumberNat_spec N
  have hsub : t.image (· + 1) ⊆ Finset.Icc 1 N := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyN := Finset.mem_range.mp (htN hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : (t.image (· + 1)).card = t.card :=
    Finset.card_image_of_injective _ (fun a b h => by simpa using h)
  rw [← hcard, ← hinj]
  exact OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hsub
    (e142_behrend_shift_free t hfree)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3.H1 := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun N => ?_⟩
  calc (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤ (rothNumberNat N : ℝ) :=
        Behrend.roth_lower_bound
    _ ≤ (Erdos142.r 3 N : ℝ) := by exact_mod_cast OMA.Helpers.e142_rothNumberNat_le_r3 N
-- Re-run after the statement or reduction merged upstream.
