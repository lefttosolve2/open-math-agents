import OMAStatements.S_mse_481480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_481480.main := by
  have hf : (fun x : ℝ => if x ≤ 0 then 0 else Real.exp (-1 / x)) = expNegInvGlue := by
    funext x
    simp only [expNegInvGlue, neg_div, one_div]
  rw [hf]
  refine ⟨expNegInvGlue.contDiff, ?_⟩
  intro h
  have hl : ∀ᶠ z in nhdsWithin (0 : ℝ) (Set.Iio 0), expNegInvGlue z = 0 :=
    eventually_nhdsWithin_of_forall fun z hz => expNegInvGlue.zero_of_nonpos (le_of_lt hz)
  have hz : ∃ᶠ z in nhdsWithin (0 : ℝ) {0}ᶜ, expNegInvGlue z = 0 :=
    hl.frequently.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_lt hz)
  have hev := h.frequently_zero_iff_eventually_zero.1 hz
  have hr : ∀ᶠ z in nhdsWithin (0 : ℝ) (Set.Ioi 0), expNegInvGlue z = 0 := hev.filter_mono nhdsWithin_le_nhds
  obtain ⟨z, hz0, hzpos⟩ := (hr.and (self_mem_nhdsWithin : ∀ᶠ z in nhdsWithin (0 : ℝ) (Set.Ioi 0), z ∈ Set.Ioi 0)).exists
  exact (expNegInvGlue.pos_of_pos hzpos).ne' hz0
