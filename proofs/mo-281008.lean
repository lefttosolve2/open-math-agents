import OMAStatements.S_mo_281008
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  rintro ⟨c, hc, H⟩
  set m : ℕ := ⌈64 / c ^ 2⌉₊ + 2 with hmdef
  have hm2 : 2 ≤ m := by omega
  have hM2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hM0 : (0 : ℝ) < m := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hcM : 64 ≤ c ^ 2 * m := by
    have h1 : 64 / c ^ 2 ≤ (⌈64 / c ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (⌈64 / c ^ 2⌉₊ : ℝ) + 2 := by rw [hmdef]; push_cast; ring
    rw [div_le_iff₀ hc2] at h1
    nlinarith
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set x : Fin m → ℝ := fun i => if i = i0 then 1 else 0 with hx
  have hsum : ∑ i, x i = 1 := by simp [hx]
  have hmean : OMA.S_mo_281008.sampleMean m 1 x = 1 / m := by
    unfold OMA.S_mo_281008.sampleMean
    rw [hsum]
    push_cast
    ring
  have key := H m 1 x one_pos (by omega)
    (fun i => by simp only [hx]; split_ifs <;> norm_num) ((m : ℝ) - 1) (by linarith)
  rw [hmean] at key
  have hlow : 1 / (m : ℝ) ≤ OMA.S_mo_281008.sampleTail m 1 x ((m : ℝ) - 1) := by
    unfold OMA.S_mo_281008.sampleTail
    rw [Nat.choose_one_right, div_le_div_iff_of_pos_right hM0]
    have hmem : ({i0} : Finset (Fin m)) ∈ ((Finset.univ : Finset (Fin m)).powersetCard 1).filter
        (fun S => (1 + ((m : ℝ) - 1)) * OMA.S_mo_281008.sampleMean m 1 x ≤ S.sum x) := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, Finset.card_singleton _⟩, ?_⟩
      rw [hmean, Finset.sum_singleton]
      have e : (1 + ((m : ℝ) - 1)) * (1 / (m : ℝ)) = 1 := by field_simp; ring
      rw [e]
      simp [hx]
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
    exact_mod_cast hpos
  have hle := le_trans hlow key
  set y := c * ((m : ℝ) - 1) ^ 2 * (1 / m) with hy
  have hexp : Real.exp (-c * ((m : ℝ) - 1) ^ 2 * (1 / m)) = 1 / Real.exp y := by
    rw [show -c * ((m : ℝ) - 1) ^ 2 * (1 / m) = -y by rw [hy]; ring, Real.exp_neg, one_div]
  rw [hexp, one_div_le_one_div hM0 (Real.exp_pos y)] at hle
  have ht : c * ((m : ℝ) - 1) / 4 ≤ y / 2 := by
    have e : y / 2 - c * ((m : ℝ) - 1) / 4 = c * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (4 * m) := by
      rw [hy]
      field_simp
      ring
    have hnn : 0 ≤ c * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (4 * m) := by
      apply div_nonneg
      · apply mul_nonneg
        · apply mul_nonneg hc.le
          linarith
        · linarith
      · linarith
    linarith
  have hct : 0 ≤ c * ((m : ℝ) - 1) / 4 := by
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg hc.le
    linarith
  have hy0 : 0 ≤ y / 2 := le_trans hct ht
  have h1 : 1 + y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have h2 : Real.exp y = Real.exp (y / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have h3 : (1 + y / 2) ^ 2 ≤ Real.exp (y / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h4 : (c * ((m : ℝ) - 1) / 4) ^ 2 ≤ (y / 2) ^ 2 := pow_le_pow_left₀ hct ht 2
  have hm1 : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
  have h6 : (c * ((m : ℝ) / 2)) ^ 2 ≤ (c * ((m : ℝ) - 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm1 hc.le) 2
  have h5 : (m : ℝ) ≤ (c * ((m : ℝ) - 1) / 4) ^ 2 := by
    have e1 : (c * ((m : ℝ) - 1) / 4) ^ 2 = (c * ((m : ℝ) - 1)) ^ 2 / 16 := by ring
    have e2 : (c * ((m : ℝ) / 2)) ^ 2 = c ^ 2 * m * m / 4 := by ring
    have e3 : 64 * (m : ℝ) ≤ c ^ 2 * m * m := by nlinarith
    rw [e1]
    linarith
  nlinarith
