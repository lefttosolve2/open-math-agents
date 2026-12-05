import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1

/-!
Bridge for Erdős 126 (`o(n / log n)` variant): the cleared-denominator natural-number bound
`m * k * ω ≤ 2 ^ k` (for every `m ≥ 1`, eventually in `k`) implies the real bound
`ω ≤ ε * 2 ^ k / k` eventually in `k` for every `ε > 0`. Pick `m ≥ 1` with `1 ≤ ε * m`
(Archimedes), cast the inequality to `ℝ`, and divide by `k > 0`.
-/

namespace OMAErdos126Bridge

open Filter

theorem bridge : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  obtain ⟨K, hK1, hK⟩ := h (m + 1) hm1
  rw [eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨A, hA, hle⟩ := hK k hk
  refine ⟨A, hA, ?_⟩
  set c := (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hK1 hk)
  have hR : ((m + 1 : ℕ) : ℝ) * k * c ≤ (2 : ℝ) ^ k := by exact_mod_cast hle
  have hεm : 1 ≤ ε * ((m + 1 : ℕ) : ℝ) := by
    have h1 : 1 / ε < (m : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at h1
    push_cast; linarith
  rw [le_div_iff₀ hkpos]
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hkc : (0 : ℝ) ≤ (c : ℝ) * k := mul_nonneg hc hkpos.le
  calc (c : ℝ) * k ≤ ε * ((m + 1 : ℕ) : ℝ) * ((c : ℝ) * k) := by nlinarith
    _ = ε * (((m + 1 : ℕ) : ℝ) * k * c) := by ring
    _ ≤ ε * (2 : ℝ) ^ k := by exact mul_le_mul_of_nonneg_left hR hε.le

end OMAErdos126Bridge

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1.H1 :=
  OMAErdos126Bridge.bridge
