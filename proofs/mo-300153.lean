import OMAStatements.S_mo_300153
import Mathlib

/-!
If the fixed points formed a subspace P, then for a fixed w and a with s a ≠ a, both a • w and
s a • w equal T (a • w), so w = 0: the only fixed vector is 0. Then v + T v = 0 for all v, i.e.
T = -id, and T (a • v) = s a • T v gives a • v = s a • v for v ≠ 0, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_300153.main := by
  intro K V _ _ _ _ s hs T hT hsemi ⟨P, hP⟩
  obtain ⟨a, ha⟩ := hs
  have key : ∀ w : V, T w = w → w = 0 := by
    intro w hw
    have h1 : T (a • w) = a • w := (hP _).1 (P.smul_mem a ((hP w).2 hw))
    rw [hsemi, hw] at h1
    have h2 : (s a - a) • w = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h | h
    · exact absurd (sub_eq_zero.1 h) ha
    · exact h
  have hTT : ∀ x, T (T x) = x := hT
  have h3 : ∀ x : V, T x = -x := by
    intro x
    have h5 := key (x + T x) (by rw [map_add, hTT, add_comm])
    exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h5)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h4 := hsemi a v
  rw [h3, h3, smul_neg, neg_inj] at h4
  have h6 : (s a - a) • v = 0 := by rw [sub_smul, h4, sub_self]
  rcases smul_eq_zero.1 h6 with h | h
  · exact ha (sub_eq_zero.1 h)
  · exact hv h
