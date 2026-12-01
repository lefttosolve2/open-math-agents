import OMAStatements.S_mo_198141
import Mathlib

namespace OMA.P198141

open Polynomial OMA.S_mo_198141

lemma block_mul_sub (q : ℂ[X]) (m : ℕ) : block q m * (q - 1) = q ^ m - 1 := by
  unfold block
  exact geom_sum_mul q m

lemma X_sub_one_ne : (X - 1 : ℂ[X]) ≠ 0 := by
  simpa using X_sub_C_ne_zero (1 : ℂ)

lemma block_mul (s t : ℕ) : block X (s * t) = block X s * block (X ^ s) t := by
  apply mul_right_cancel₀ X_sub_one_ne
  calc block X (s * t) * (X - 1) = X ^ (s * t) - 1 := block_mul_sub X (s * t)
    _ = (X ^ s) ^ t - 1 := by rw [pow_mul]
    _ = block (X ^ s) t * (X ^ s - 1) := (block_mul_sub (X ^ s) t).symm
    _ = block (X ^ s) t * (block X s * (X - 1)) := by rw [← block_mul_sub X s]
    _ = _ := by ring

lemma block_ne_zero (m : ℕ) (hm : 0 < m) : block X m ≠ (0 : ℂ[X]) := by
  intro h
  have := congrArg (eval (1 : ℂ)) h
  simp [block, eval_finsetSum] at this
  omega

lemma eval_block (z : ℂ) (m : ℕ) : eval z (block X m) = ∑ i ∈ Finset.range m, z ^ i := by
  simp [block, eval_finsetSum]

end OMA.P198141

open Polynomial OMA.S_mo_198141 in
theorem OMA.solution : type_of% @OMA.S_mo_198141.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro s N hs hsN W
    have hN : 0 < N := lt_of_lt_of_le hs hsN
    have hc : ((s : ℂ) / N) ≠ 0 := by
      have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      positivity
    constructor
    · intro h
      have hdvd : s ∣ N := by
        by_cases hs1 : s = 1
        · subst hs1; exact one_dvd _
        · have hs2 : 1 < s := by omega
          have hprim := Complex.isPrimitiveRoot_exp s hs.ne'
          have h1 := congrArg (eval (Complex.exp (2 * Real.pi * Complex.I / s))) h
          rw [eval_mul, eval_mul, eval_C, OMA.P198141.eval_block, OMA.P198141.eval_block,
            hprim.geom_sum_eq_zero hs2, mul_zero] at h1
          have h2 := (mul_eq_zero.1 h1.symm).resolve_left hc
          have h3 := geom_sum_mul (Complex.exp (2 * Real.pi * Complex.I / s)) N
          rw [h2, zero_mul] at h3
          have h4 : Complex.exp (2 * Real.pi * Complex.I / s) ^ N = 1 := by
            linear_combination -h3
          exact hprim.dvd_of_pow_eq_one N h4
      refine ⟨hdvd, ?_⟩
      obtain ⟨t, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left t hs]
      rw [OMA.P198141.block_mul] at h
      apply mul_right_cancel₀ (OMA.P198141.block_ne_zero s hs)
      rw [h]; ring
    · rintro ⟨⟨t, rfl⟩, rfl⟩
      rw [Nat.mul_div_cancel_left t hs, OMA.P198141.block_mul]
      ring
  · refine ⟨fun S => (if S = {0} then 1 / 2 else 0) + (if S = {1, 2} then 1 / 2 else 0),
      fun S => by dsimp only; split_ifs <;> norm_num, ?_, ?_, ?_⟩
    · rw [Finset.sum_add_distrib]
      simp
      norm_num
    · intro S hS
      by_cases h1 : S = {0}
      · subst h1; decide
      · by_cases h2 : S = {1, 2}
        · subst h2; decide
        · simp [h1, h2] at hS
    · intro i
      rw [Finset.sum_eq_add_of_mem ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
        (Finset.mem_univ _) (Finset.mem_univ _) (by decide)]
      · fin_cases i <;> simp <;> (try norm_num) <;> decide
      · intro c _ hc
        simp [hc.1, hc.2]
  · rintro ⟨w, hw0, hw1, hw⟩
    have := hw 2 ⟨1, by norm_num⟩
    simp [Fin.sum_univ_six, starts, sizes] at this
