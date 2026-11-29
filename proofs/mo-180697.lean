import OMAStatements.S_mo_180697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180697.main := by
  intro p hp hp4 A hA
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by intro h; rw [h] at hp4; norm_num at hp4
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare hchar
  have hn0 : n ≠ 0 := by intro h; apply hn; rw [h]; exact ⟨0, by ring⟩
  have hsq : ∀ a ∈ A, ∀ b ∈ A, IsSquare (a - b) := by
    intro a ha b hb
    by_cases h : a = b
    · rw [h, sub_self]; exact ⟨0, by ring⟩
    · exact hA a ha b hb h
  have hinj : Set.InjOn (fun q : ZMod p × ZMod p => q.1 + n * q.2) (A ×ˢ A : Finset _) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
    simp only at hxy
    by_cases hb : x.2 = y.2
    · have ha : x.1 = y.1 := by rw [hb] at hxy; exact add_right_cancel hxy
      exact Prod.ext ha hb
    · exfalso
      obtain ⟨s, hs⟩ := hsq x.1 hx.1 y.1 hy.1
      obtain ⟨t, ht⟩ := hsq y.2 hy.2 x.2 hx.2
      have ht0 : t ≠ 0 := by
        intro h0; rw [h0, mul_zero, sub_eq_zero] at ht; exact hb ht.symm
      have key : x.1 - y.1 = n * (y.2 - x.2) := by linear_combination hxy
      apply hn
      refine ⟨s / t, ?_⟩
      rw [hs, ht] at key
      field_simp
      linear_combination -key
  have hc := Finset.card_le_card_of_injOn (fun q : ZMod p × ZMod p => q.1 + n * q.2)
    (t := (Finset.univ : Finset (ZMod p))) (fun q _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_product, Finset.card_univ, ZMod.card] at hc
  rw [sq]; exact hc
