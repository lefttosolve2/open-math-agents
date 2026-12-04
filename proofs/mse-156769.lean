import OMAStatements.S_mse_156769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_156769.main := by
  intro a ha hL
  have step : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ a m < a k := by
    intro k
    have hev : ∀ᶠ m in Filter.atTop, a m < a k := hL.eventually (Iio_mem_nhds (ha k).1)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_gt_atTop k))
    exact ⟨N, (hN N le_rfl).2, (hN N le_rfl).1⟩
  choose g hg1 hg2 using step
  have hmono : StrictMono (fun n : ℕ => g^[n] 0) := by
    apply strictMono_nat_of_lt_succ
    intro n
    simp only [Function.iterate_succ_apply']
    exact hg1 _
  refine ⟨fun n => g^[n] 0, hmono, ?_, hL.comp hmono.tendsto_atTop⟩
  apply strictAnti_nat_of_succ_lt
  intro n
  simp only [Function.comp_apply, Function.iterate_succ_apply']
  exact hg2 _
