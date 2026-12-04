import OMAStatements.S_mo_356892

namespace OMA.P_mo_356892

open OMA.S_mo_356892 Filter Set
open scoped Topology

theorem solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r ⟨hr0, hr1⟩
  have hfac_pos : ∀ b : Bool, 0 < factor b := fun b => by cases b <;> unfold factor <;> norm_num
  have hfac_le : ∀ b : Bool, factor b ≤ 1 / 2 := fun b => by cases b <;> unfold factor <;> norm_num
  have hnonneg : ∀ n : ℕ, 0 ≤ run choose r n := by
    intro n
    induction n with
    | zero => exact hr0
    | succ n ih => exact mul_nonneg (hfac_pos _).le ih
  have hupper : ∀ n : ℕ, run choose r n ≤ (1 / 2 : ℝ) ^ n * r := by
    intro n
    induction n with
    | zero => simp [run]
    | succ n ih =>
      simp only [run, pow_succ']
      calc factor (choose n) * run choose r n
          ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * r) :=
            mul_le_mul (hfac_le _) ih (hnonneg n) (by norm_num)
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * r := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨hnonneg n, ?_⟩
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc run choose r n ≤ (1 / 2 : ℝ) ^ n * r := hupper n
      _ ≤ 1 * 1 := mul_le_mul hpow hr1 hr0 zero_le_one
      _ = 1 := one_mul 1
  · have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * r) atTop (𝓝 (0 * r)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const r
    rw [zero_mul] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hnonneg hupper
  · intro hrpos n
    induction n with
    | zero => exact hrpos
    | succ n ih => exact mul_pos (hfac_pos _) ih

end OMA.P_mo_356892

theorem OMA.solution : type_of% @OMA.S_mo_356892.main :=
  OMA.P_mo_356892.solution
