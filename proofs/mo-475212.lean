import OMAStatements.S_mo_475212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475212.main := by
  intro R _ hfg
  have hrad : (⊥ : Ideal R).radical = nilradical R := rfl
  obtain ⟨N, hN⟩ := Ideal.exists_radical_pow_le_of_fg (⊥ : Ideal R) (by rw [hrad]; exact hfg)
  rw [hrad, le_bot_iff] at hN
  refine ⟨⟨N, hN⟩, ?_⟩
  have hzero : ∀ n, N ≤ n → (nilradical R ^ n • ⊤ : Submodule R R) = ⊥ := by
    intro n hn
    have : nilradical R ^ n ≤ nilradical R ^ N := Ideal.pow_le_pow_right hn
    rw [hN, le_bot_iff] at this
    rw [this, Submodule.bot_smul]
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have := hx N
    rw [hzero N le_rfl, SModEq.bot] at this
    exact this
  · intro f hf
    refine ⟨f N, fun n => ?_⟩
    rcases le_total n N with h | h
    · exact hf h
    · have e := hf h
      rw [hzero N le_rfl, SModEq.bot] at e
      rw [e]
