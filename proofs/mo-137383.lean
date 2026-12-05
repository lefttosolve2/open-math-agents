import OMAStatements.S_mo_137383
import Mathlib

open OMA.S_mo_137383

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137383.main) := by
  intro H
  obtain ⟨C, X, hC, hX, h⟩ := H (1/2) (by norm_num)
  let x := max X (Real.exp (Real.exp 2))
  have hXx : X ≤ x := le_max_left ..
  have h2x : (2 : ℝ) ≤ x := hX.trans hXx
  have hex : Real.exp (Real.exp 2) ≤ x := le_max_right ..
  have hex' : Real.exp 2 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 2)]
    exact Real.log_le_log (Real.exp_pos _) hex
  have hex'' : 2 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos _) hex'
  have hk : ((1 : ℕ) : ℝ) + 1 ≤ (Real.log (Real.log x)) ^ ((1/2 : ℝ) + (1/2 : ℝ)) := by
    norm_num [Real.rpow_one]
    exact hex''
  let d : Fin (1+1) → ℤ := ![0, 1]
  have hd : StrictMono d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [d] at *
  obtain ⟨S, hS, hb⟩ := h x hXx 1 hk d hd
  have hf : localFactor d 2 = 0 := by
    have hc : (Finset.univ.image (fun i : Fin (1+1) => d i % ((2 : ℕ) : ℤ))).card = 2 := by
      dsimp only [d]
      decide
    unfold localFactor
    rw [hc]
    norm_num
  have hz : Filter.Tendsto (partialSeries d) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' (f₁ := fun _ : ℕ => (0 : ℝ)) ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    symm
    unfold partialSeries
    apply Finset.prod_eq_zero (i := 2)
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by norm_num⟩
    · exact hf
  have he : S = 0 := tendsto_nhds_unique hS hz
  have hc : 0 < primeTupleCount x d := by
    unfold primeTupleCount
    apply Finset.card_pos.mpr
    refine ⟨2, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · apply Finset.mem_Icc.mpr
      refine ⟨by norm_num [d], Int.le_floor.mpr ?_⟩
      exact_mod_cast h2x
    · intro i
      fin_cases i
      · exact ⟨by norm_num [d], Nat.prime_two⟩
      · exact ⟨by norm_num [d], Nat.prime_three⟩
  rw [he] at hb
  have hp : (0 : ℝ) < (primeTupleCount x d : ℝ) := by exact_mod_cast hc
  norm_num at hb
  linarith
