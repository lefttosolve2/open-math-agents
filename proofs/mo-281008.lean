import OMAStatements.S_mo_281008
import Mathlib

open OMA.S_mo_281008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (32 / c ^ 2 + 2)
  have hc2 : 0 < c ^ 2 := by positivity
  have h32 : 0 < 32 / c ^ 2 := by positivity
  have hmR : (2 : ℝ) < (m : ℝ) := by linarith
  have hm2 : 2 < m := by exact_mod_cast hmR
  have hm0 : 0 < m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmc : 32 < c ^ 2 * (m : ℝ) := by
    have h1 : 32 / c ^ 2 < (m : ℝ) := by linarith
    rw [div_lt_iff₀ hc2] at h1
    linarith
  classical
  obtain ⟨x, hxdef⟩ : ∃ x : Fin m → ℝ, ∀ i, x i = if i = ⟨0, hm0⟩ then 1 else 0 :=
    ⟨fun i => if i = ⟨0, hm0⟩ then 1 else 0, fun _ => rfl⟩
  have hsum : ∑ i, x i = 1 := by
    simp only [hxdef]
    simp
  have hmean : sampleMean m 1 x = 1 / (m : ℝ) := by
    unfold sampleMean
    rw [hsum]
    simp
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i
    rw [hxdef]
    split_ifs <;> norm_num
  have h1 := h m 1 x one_pos (by omega) hx ((m : ℝ) - 1) (by linarith)
  have htail : 1 / (m : ℝ) ≤ sampleTail m 1 x ((m : ℝ) - 1) := by
    unfold sampleTail
    rw [Nat.choose_one_right]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    rw [Nat.one_le_cast]
    refine Finset.card_pos.2 ⟨{⟨0, hm0⟩}, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, Finset.card_singleton _⟩, ?_⟩
    rw [hmean, Finset.sum_singleton, hxdef, if_pos rfl]
    have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
    have e : (1 + ((m : ℝ) - 1)) * (1 / (m : ℝ)) = 1 := by
      field_simp
      ring
    rw [e]
  have hy : Real.exp (-c * ((m : ℝ) - 1) ^ 2 * sampleMean m 1 x) < 1 / (m : ℝ) := by
    rw [hmean]
    obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = c * ((m : ℝ) - 1) ^ 2 / (m : ℝ) := ⟨_, rfl⟩
    have e : -c * ((m : ℝ) - 1) ^ 2 * (1 / (m : ℝ)) = -y := by
      rw [hydef]
      ring
    rw [e, Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos y) hmpos]
    have hy1 : c * (m : ℝ) / 4 ≤ y := by
      rw [hydef, le_div_iff₀ hmpos]
      nlinarith [mul_nonneg hc.le (by nlinarith : (0 : ℝ) ≤ 4 * ((m : ℝ) - 1) ^ 2 - (m : ℝ) ^ 2)]
    have hy0 : 0 ≤ y := le_trans (by positivity) hy1
    have hq := Real.quadratic_le_exp_of_nonneg hy0
    have hyy : (c * (m : ℝ) / 4) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy1 2
    have h3 : (m : ℝ) < (c * (m : ℝ) / 4) ^ 2 / 2 := by
      have e2 : (c * (m : ℝ) / 4) ^ 2 / 2 = (m : ℝ) * (c ^ 2 * (m : ℝ)) / 32 := by ring
      rw [e2, lt_div_iff₀ (by norm_num)]
      nlinarith [mul_lt_mul_of_pos_left hmc hmpos]
    linarith
  linarith
