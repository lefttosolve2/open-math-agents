import OMAStatements.S_mo_232949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  constructor
  · intro D _ _ a b ha hb h
    have hmem : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      Submodule.mem_inf.mpr ⟨Ideal.mul_mem_right b _ (Ideal.mem_span_singleton_self a),
        Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self b)⟩
    rw [h] at hmem
    exact mul_ne_zero ha hb (Ideal.mem_bot.mp hmem)
  · intro R _ _
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [isMax_iff_eq_top]
        exact bot_ne_top
      · intro I J hIJ
        by_contra hcon
        push Not at hcon
        obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcon.1
        obtain ⟨b, hbJ, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcon.2
        apply h a b ha0 hb0
        rw [eq_bot_iff, ← hIJ]
        exact inf_le_inf ((Ideal.span_singleton_le_iff_mem I).mpr haI)
          ((Ideal.span_singleton_le_iff_mem J).mpr hbJ)
    · rintro ⟨_, h⟩ a b ha hb hab
      rcases h hab with h1 | h1
      · exact ha (Ideal.span_singleton_eq_bot.mp h1)
      · exact hb (Ideal.span_singleton_eq_bot.mp h1)
