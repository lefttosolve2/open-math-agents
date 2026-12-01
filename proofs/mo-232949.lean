import OMAStatements.S_mo_232949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  refine ⟨?_, ?_⟩
  · intro D _ _ a b ha hb h
    have hm : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨Ideal.mul_mem_right b _ (Ideal.mem_span_singleton_self a),
        Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self b)⟩
    rw [h, Ideal.mem_bot] at hm
    exact mul_ne_zero ha hb hm
  · intro R _ _
    constructor
    · intro H
      refine ⟨?_, ?_⟩
      · rw [isMax_iff_eq_top]
        exact bot_ne_top
      · intro I J hIJ
        by_contra hc
        push_neg at hc
        obtain ⟨hI, hJ⟩ := hc
        obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        obtain ⟨b, hbJ, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
        apply H a b ha hb
        rw [eq_bot_iff, ← hIJ]
        exact inf_le_inf ((Ideal.span_singleton_le_iff_mem I).2 haI)
          ((Ideal.span_singleton_le_iff_mem J).2 hbJ)
    · intro H a b ha hb h
      rcases H.2 h with h1 | h1
      · exact ha (Ideal.span_singleton_eq_bot.1 h1)
      · exact hb (Ideal.span_singleton_eq_bot.1 h1)
