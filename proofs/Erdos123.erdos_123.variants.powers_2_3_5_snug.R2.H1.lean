import OMAReductions.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R2

-- Proof of Erdos123.erdos_123.variants.powers_2_3_5_snug.R2.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos123.erdos_123.variants.powers_2_3_5_snug.R2.H1`

Proves:
1. `m ∈ ↑(powers 2) * ↑(powers 3) * ↑(powers 5) ↔ ∃ a b c, m = 2 ^ a * 3 ^ b * 5 ^ c`.
2. Pure-`ℕ` snugness criterion: `1 ≤ k`, `1 / k ≤ ε`, `A.Nonempty`, and `∀ x ∈ A, m ≤ x ∧ k * x < (k + 1) * m`
   implies `Erdos123.IsSnug ε A`.
-/

namespace OMA.P_Erdos123_erdos_123_variants_powers_2_3_5_snug_R2_H1

open Submonoid
open scoped Pointwise

lemma mem_five_smooth (m : ℕ) :
    m ∈ ((powers (2 : ℕ) : Set ℕ) * (powers (3 : ℕ) : Set ℕ) * (powers (5 : ℕ) : Set ℕ)) ↔
      ∃ a b c : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c := by
  constructor
  · intro hm
    obtain ⟨u, hu, z, hz, rfl⟩ := Set.mem_mul.mp hm
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hu
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := hz
    exact ⟨a, b, c, rfl⟩
  · rintro ⟨a, b, c, rfl⟩
    refine Set.mem_mul.mpr ⟨2 ^ a * 3 ^ b, ?_, 5 ^ c, Submonoid.pow_mem _ (Submonoid.mem_powers 5) c, rfl⟩
    exact Set.mem_mul.mpr ⟨2 ^ a, Submonoid.pow_mem _ (Submonoid.mem_powers 2) a,
      3 ^ b, Submonoid.pow_mem _ (Submonoid.mem_powers 3) b, rfl⟩

lemma snug_of_nat_bound (k : ℕ) (ε : ℝ) (A : Finset ℕ) (m : ℕ)
    (hk : 1 ≤ k) (hε : 1 / (k : ℝ) ≤ ε) (hA : A.Nonempty)
    (hm : ∀ x ∈ A, m ≤ x ∧ k * x < (k + 1) * m) :
    Erdos123.IsSnug ε A := by
  refine ⟨hA, fun a ha => ?_⟩
  have hmin_ge : m ≤ A.min' hA := (hm (A.min' hA) (Finset.min'_mem A hA)).1
  have ha_lt : k * a < (k + 1) * m := (hm a ha).2
  have ha_lt' : k * a < (k + 1) * A.min' hA :=
    lt_of_lt_of_le ha_lt (Nat.mul_le_mul_left (k + 1) hmin_ge)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcast : (k : ℝ) * (a : ℝ) < ((k : ℝ) + 1) * (A.min' hA : ℝ) := by exact_mod_cast ha_lt'
  have hstep : (a : ℝ) < (1 + 1 / (k : ℝ)) * (A.min' hA : ℝ) := by
    have heq : (1 + 1 / (k : ℝ)) * (k : ℝ) = (k : ℝ) + 1 := by field_simp
    nlinarith
  have hmon : (1 + 1 / (k : ℝ)) * (A.min' hA : ℝ) ≤ (1 + ε) * (A.min' hA : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact lt_of_lt_of_le hstep hmon

end OMA.P_Erdos123_erdos_123_variants_powers_2_3_5_snug_R2_H1

theorem OMA.solution : OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R2.H1 :=
  ⟨OMA.P_Erdos123_erdos_123_variants_powers_2_3_5_snug_R2_H1.mem_five_smooth,
   OMA.P_Erdos123_erdos_123_variants_powers_2_3_5_snug_R2_H1.snug_of_nat_bound⟩
