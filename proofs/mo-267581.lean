import OMAStatements.S_mo_267581
import Mathlib

-- Problem: mo-267581
-- Upstream: https://mathoverflow.net/questions/267581
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_267581.main := by
  intro n hn l
  have hn0 : n ≠ 0 := by omega
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  constructor
  · rintro ⟨x, hx, -, hgrad⟩
    have key : ∀ i, x i ^ n = l * ∏ j, x j := by
      intro i
      have h1 : x i ^ (n - 1) = l * ∏ j ∈ Finset.univ.erase i, x j := by
        have := hgrad i
        rw [mul_assoc] at this
        exact mul_left_cancel₀ hnC this
      rw [← pow_sub_one_mul hn0 (x i), h1, ← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
      ring
    have hP : ∏ j, x j ≠ 0 := by
      intro hP
      apply hx
      funext i
      have := key i
      rw [hP, mul_zero] at this
      simpa using pow_eq_zero_iff hn0 |>.mp this
    have h2 : (∏ j, x j) ^ n = l ^ n * (∏ j, x j) ^ n := by
      calc (∏ j, x j) ^ n = ∏ j, x j ^ n := (Finset.prod_pow _ _ _).symm
        _ = ∏ _j : Fin n, (l * ∏ j, x j) := Finset.prod_congr rfl (fun i _ => key i)
        _ = l ^ n * (∏ j, x j) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    have h3 : (∏ j, x j) ^ n ≠ 0 := pow_ne_zero _ hP
    exact mul_right_cancel₀ h3 (by rw [one_mul]; exact h2.symm)
  · intro hl
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [zero_pow hn0] at hl
      exact zero_ne_one hl
    let i0 : Fin n := ⟨0, by omega⟩
    let x : Fin n → ℂ := Function.update (fun _ => (1 : ℂ)) i0 l⁻¹
    have hxn : ∀ i, x i ^ n = 1 := by
      intro i
      by_cases h : i = i0
      · simp [x, h, hl]
      · simp [x, h]
    have hx0 : ∀ i, x i ≠ 0 := by
      intro i h
      have := hxn i
      rw [h, zero_pow hn0] at this
      exact zero_ne_one this
    have hP : ∏ j, x j = l⁻¹ := by
      simp [x, Finset.prod_update_of_mem]
    refine ⟨x, ?_, ?_, ?_⟩
    · intro h
      exact hx0 i0 (by rw [h]; rfl)
    · rw [Finset.sum_congr rfl (fun i _ => hxn i), hP]
      simp [hl0]
    · intro i
      have h1 : x i ^ (n - 1) * x i = (l * ∏ j ∈ Finset.univ.erase i, x j) * x i := by
        rw [pow_sub_one_mul hn0, hxn i, mul_assoc, mul_comm _ (x i),
          Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i), hP, mul_inv_cancel₀ hl0]
      rw [mul_assoc, mul_right_cancel₀ (hx0 i) h1]
