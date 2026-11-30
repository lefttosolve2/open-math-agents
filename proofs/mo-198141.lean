import OMAStatements.S_mo_198141

namespace OMA.X_mo_198141

open Polynomial OMA.S_mo_198141

theorem block_mul (m : ℕ) : block X m * (X - 1) = (X : ℂ[X]) ^ m - 1 := by
  unfold block; exact geom_sum_mul X m

theorem block_pow_mul (s q : ℕ) : block (X ^ s) q * block X s = block (X : ℂ[X]) (s * q) := by
  have hX : (X - 1 : ℂ[X]) ≠ 0 := X_sub_C_ne_zero 1
  apply mul_right_cancel₀ hX
  rw [mul_assoc, block_mul, block_mul]
  unfold block; rw [geom_sum_mul, pow_mul]

theorem block_ne (s : ℕ) (hs : 0 < s) : block (X : ℂ[X]) s ≠ 0 := by
  intro h
  have := block_mul s
  rw [h, zero_mul] at this
  have h2 : ((X : ℂ[X]) ^ s - 1).natDegree = s := by
    rw [show (1 : ℂ[X]) = C 1 by simp]; exact natDegree_X_pow_sub_C
  rw [← this] at h2; simp at h2; omega

theorem dvd_imp (s N : ℕ) (hs : 0 < s) (h : block (X : ℂ[X]) s ∣ block X N) : s ∣ N := by
  have h1 : (X : ℂ[X]) ^ s - 1 ∣ X ^ N - 1 := by
    rw [← block_mul, ← block_mul]; exact mul_dvd_mul_right h _
  have h2 : (X : ℂ[X]) ^ s - 1 ∣ X ^ (s * (N / s)) - 1 := pow_one_sub_dvd_pow_mul_sub_one _ _ _
  have hN : N = s * (N / s) + N % s := (Nat.div_add_mod N s).symm
  have h3 : (X : ℂ[X]) ^ s - 1 ∣ X ^ (N % s) - 1 := by
    have : (X : ℂ[X]) ^ (N % s) - 1 = (X ^ N - 1) - X ^ (N % s) * (X ^ (s * (N / s)) - 1) := by
      rw [show (X : ℂ[X]) ^ N = X ^ (s * (N / s)) * X ^ (N % s) by rw [← pow_add, ← hN]]
      ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_right h2 _)
  by_contra hd
  have hr : 0 < N % s := Nat.pos_of_ne_zero (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0))
  have hrs : N % s < s := Nat.mod_lt _ hs
  have hne : (X : ℂ[X]) ^ (N % s) - 1 ≠ 0 := by
    intro h0
    have h2 : ((X : ℂ[X]) ^ (N % s) - 1).natDegree = N % s := by
      rw [show (1 : ℂ[X]) = C 1 by simp]; exact natDegree_X_pow_sub_C
    rw [h0] at h2; simp at h2; omega
  have := natDegree_le_of_dvd h3 hne
  rw [show (1 : ℂ[X]) = C 1 by simp, natDegree_X_pow_sub_C, natDegree_X_pow_sub_C] at this
  omega

theorem part1 : ∀ s N : ℕ, 0 < s → s ≤ N → ∀ W : ℂ[X],
      W * block X s = C ((s : ℂ)/N) * block X N ↔
        s ∣ N ∧ W = C ((s : ℂ)/N) * block (X^s) (N/s) := by
  intro s N hs hsN W
  have hc : ((s : ℂ) / N) ≠ 0 := by
    have h1 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have h2 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    exact div_ne_zero h1 h2
  constructor
  · intro h
    have hd : s ∣ N := by
      apply dvd_imp s N hs
      refine ⟨C ((s : ℂ) / N)⁻¹ * W, ?_⟩
      have : block (X : ℂ[X]) N = C ((s : ℂ) / N)⁻¹ * (W * block X s) := by
        rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      rw [this]; ring
    refine ⟨hd, ?_⟩
    apply mul_right_cancel₀ (block_ne s hs)
    rw [h, mul_assoc, block_pow_mul, Nat.mul_div_cancel' hd]
  · rintro ⟨hd, rfl⟩
    rw [mul_assoc, block_pow_mul, Nat.mul_div_cancel' hd]

theorem part2 : exactFair := by
  refine ⟨fun S => if S = {0} ∨ S = {1, 2} then (1/2 : ℝ) else 0, ?_, ?_, ?_, ?_⟩
  · intro S; dsimp only; split_ifs <;> norm_num
  · rw [Finset.sum_ite]; simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter (fun S : Finset (Fin 3) => S = {0} ∨ S = {1, 2})).card = 2 := by decide
    rw [this]; norm_num
  · intro S hS
    dsimp only at hS
    split_ifs at hS with h
    · rcases h with rfl | rfl <;> decide
    · norm_num at hS
  · intro i
    simp only [← ite_and]
    rw [Finset.sum_ite]; simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : ∀ i : Fin 3, (Finset.univ.filter (fun S : Finset (Fin 3) => i ∈ S ∧ (S = {0} ∨ S = {1, 2}))).card = 1 := by decide
    rw [this]; norm_num

theorem part3 : ¬ fairOrder := by
  rintro ⟨w, hw0, hs, h⟩
  have a21 := h 2 1
  simp [Fin.sum_univ_succ, starts, sizes] at a21

end OMA.X_mo_198141

theorem OMA.solution : type_of% @OMA.S_mo_198141.main :=
  ⟨OMA.X_mo_198141.part1, OMA.X_mo_198141.part2, OMA.X_mo_198141.part3⟩
