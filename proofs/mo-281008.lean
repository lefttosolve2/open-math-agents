import OMAStatements.S_mo_281008
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (6 / c ^ 2 + 1)
  have hN1 : (1:ℝ) ≤ N := by
    have : (0:ℝ) ≤ 6 / c ^ 2 := by positivity
    linarith
  have hcN : 6 ≤ c ^ 2 * N := by
    have h6 : 6 / c ^ 2 ≤ N := by linarith
    rw [div_le_iff₀ (by positivity)] at h6
    linarith
  set x : Fin (N+2) → ℝ := fun i => if i.val = 0 then 1 else 0 with hx
  have hsum : ∑ i, x i = 1 := by
    rw [Fin.sum_univ_succ]
    simp [hx, Fin.succ_ne_zero]
  have key := h (N+2) 1 x one_pos (by omega)
    (fun i => by simp only [hx]; split_ifs <;> norm_num) ((N+2:ℕ) - 1 : ℝ)
    (by push_cast; linarith)
  have hmean : OMA.S_mo_281008.sampleMean (N+2) 1 x = 1 / ((N:ℝ)+2) := by
    simp [OMA.S_mo_281008.sampleMean, hsum]
  have hpos : (0:ℝ) < (N:ℝ) + 2 := by positivity
  have hmem : ({0} : Finset (Fin (N+2))) ∈ ((Finset.univ : Finset (Fin (N+2))).powersetCard 1).filter
      (fun S => (1 + (((N+2:ℕ) - 1 : ℝ))) * OMA.S_mo_281008.sampleMean (N+2) 1 x ≤ S.sum x) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, Finset.card_singleton _⟩, ?_⟩
    rw [hmean, Finset.sum_singleton]
    simp
    field_simp
    norm_num
  have hcard : 1 ≤ (((Finset.univ : Finset (Fin (N+2))).powersetCard 1).filter
      (fun S => (1 + (((N+2:ℕ) - 1 : ℝ))) * OMA.S_mo_281008.sampleMean (N+2) 1 x ≤ S.sum x)).card :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  have htail : 1 / ((N:ℝ)+2) ≤ OMA.S_mo_281008.sampleTail (N+2) 1 x ((N+2:ℕ) - 1 : ℝ) := by
    unfold OMA.S_mo_281008.sampleTail
    rw [Nat.choose_one_right]
    push_cast
    apply div_le_div_of_nonneg_right _ hpos.le
    exact_mod_cast hcard
  rw [hmean] at key
  set y : ℝ := c * (((N+2:ℕ) - 1 : ℝ)) ^ 2 * (1 / ((N:ℝ)+2)) with hy
  have hyN : c * N ≤ y := by
    rw [hy]; push_cast
    rw [show c * ((N:ℝ) + 2 - 1) ^ 2 * (1 / ((N:ℝ) + 2)) = c * (((N:ℝ)+1)^2 / ((N:ℝ)+2)) by ring]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [le_div_iff₀ hpos]; nlinarith
  have hy0 : 0 ≤ y := by nlinarith
  have hexp := Real.quadratic_le_exp_of_nonneg hy0
  have hbig : (N:ℝ) + 2 < Real.exp y := by
    have : 3 * (N:ℝ) ≤ y ^ 2 / 2 := by
      have h1 : (c * N) ^ 2 ≤ y ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hyN
      nlinarith
    linarith
  have key2 : Real.exp (-c * ((N+2:ℕ) - 1 : ℝ) ^ 2 * (1 / ((N:ℝ)+2))) = (Real.exp y)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; rw [hy]; ring
  rw [key2] at key
  have : (Real.exp y)⁻¹ < 1 / ((N:ℝ)+2) := by
    rw [one_div]; exact inv_strictAnti₀ hpos hbig
  linarith
