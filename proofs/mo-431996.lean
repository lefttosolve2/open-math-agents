import OMAStatements.S_mo_431996
import Mathlib

/-!
# Proof of MO 431996: Trace inequality for A + B = I in the commuting case

Proves the inequality termwise: since `0 ≤ a i ≤ 1` and `0 ≤ b i ≤ 1` with `0 < s < 1`,
`(a i) ^ s ≤ 1` and `b i ≤ (b i) ^ s`, yielding `(c i * a i * c i) ^ (1 + s) * b i ≤
(c i * b i * c i) ^ s * (c i * a i * c i)` for every index `i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs0 hs1
  refine Finset.sum_le_sum fun i _ => ?_
  have ha1 : a i ≤ 1 := by linarith [hab i, hb i]
  have hb1 : b i ≤ 1 := by linarith [hab i, ha i]
  have hcc : 0 ≤ c i * c i := mul_nonneg (hc i) (hc i)
  have hcac : c i * a i * c i = (c i * c i) * a i := by ring
  have hcbc : c i * b i * c i = (c i * c i) * b i := by ring
  have hcac0 : 0 ≤ c i * a i * c i := by rw [hcac]; exact mul_nonneg hcc (ha i)
  have hadd : (c i * a i * c i) ^ (1 + s) = (c i * a i * c i) ^ (1 : ℝ) * (c i * a i * c i) ^ s := by
    by_cases h0 : c i * a i * c i = 0
    · rw [h0, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num), zero_mul]
    · exact Real.rpow_add (lt_of_le_of_ne hcac0 (Ne.symm h0)) 1 s
  rw [hadd, Real.rpow_one]
  calc
    (c i * a i * c i) * (c i * a i * c i) ^ s * b i
        = (c i * a i * c i) * (((c i * c i) * a i) ^ s * b i) := by rw [hcac]; ring
    _ = (c i * a i * c i) * (((c i * c i) ^ s * (a i) ^ s) * b i) := by
          rw [Real.mul_rpow hcc (ha i)]
    _ ≤ (c i * a i * c i) * (((c i * c i) ^ s * 1) * (b i) ^ s) := by
          refine mul_le_mul_of_nonneg_left ?_ hcac0
          refine mul_le_mul ?_ ?_ (hb i) ?_
          · exact mul_le_mul_of_nonneg_left (Real.rpow_le_one (ha i) ha1 hs0.le)
              (Real.rpow_nonneg hcc s)
          · by_cases hb0 : b i = 0
            · rw [hb0, Real.zero_rpow hs0.ne']
            · calc
                b i = (b i) ^ (1 : ℝ) := (Real.rpow_one (b i)).symm
                _ ≤ (b i) ^ s := Real.rpow_le_rpow_of_exponent_ge
                    (lt_of_le_of_ne (hb i) (Ne.symm hb0)) hb1 hs1.le
          · exact mul_nonneg (Real.rpow_nonneg hcc s) zero_le_one
    _ = (c i * b i * c i) ^ s * (c i * a i * c i) := by
          rw [hcbc, Real.mul_rpow hcc (hb i)]; ring
