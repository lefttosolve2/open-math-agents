import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R2

-- Proof of ABC.abc.variants.lt_constant_mul.R2.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `ABC.abc.variants.lt_constant_mul.R2.H1`

Proves that finiteness of the *abc* exception set for `ε > 0` implies the existence of a constant
`K > 1` (namely `K = 2 + sup c` over the finite exception set) such that
`c < K * (ABC.radical (a * b * c) : ℝ) ^ (1 + ε)` for all coprime positive triples `a + b = c`.
-/

namespace OMA.P_ABC_abc_variants_lt_constant_mul_R2_H1

lemma one_le_radical (n : ℕ) : 1 ≤ ABC.radical n := by
  unfold ABC.radical
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero)

end OMA.P_ABC_abc_variants_lt_constant_mul_R2_H1

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R2.H1 := by
  intro ε hε hfin
  let S := hfin.toFinset
  let M : ℕ := S.sup (fun t : ℕ × ℕ × ℕ => t.2.2)
  refine ⟨(M : ℝ) + 2, fun a b c ha hb hc hpair habc => ?_⟩
  have hrad1 : (1 : ℝ) ≤ (ABC.radical (a * b * c) : ℝ) := by
    exact_mod_cast OMA.P_ABC_abc_variants_lt_constant_mul_R2_H1.one_le_radical (a * b * c)
  have hpow1 : (1 : ℝ) ≤ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow hrad1 (by linarith)
  by_cases hgt : (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)
  · have hmem : (a, b, c) ∈ S := hfin.mem_toFinset.mpr ⟨ha, hb, hc, hpair, habc, hgt⟩
    have hcM : c ≤ M := Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.2) hmem
    have hcM_real : (c : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcM
    have hK_pos : (0 : ℝ) < (M : ℝ) + 2 := by positivity
    calc (c : ℝ) < (M : ℝ) + 2 := by linarith
      _ = ((M : ℝ) + 2) * 1 := by ring
      _ ≤ ((M : ℝ) + 2) * (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hpow1 (le_of_lt hK_pos)
  · have hle : (c : ℝ) ≤ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) := not_lt.mp hgt
    have hpow_pos : (0 : ℝ) < (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) := by linarith
    have hK_gt : (1 : ℝ) < (M : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    calc (c : ℝ) ≤ 1 * (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) := by linarith
      _ < ((M : ℝ) + 2) * (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) :=
          mul_lt_mul_of_pos_right hK_gt hpow_pos
