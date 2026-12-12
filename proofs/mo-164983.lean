import OMAStatements.S_mo_164983
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  refine ⟨?_, fun ⟨hc, hk⟩ => hk.not_isCyclic hc⟩
  by_cases hx : ∃ x : G, orderOf x = 4
  · obtain ⟨x, hx⟩ := hx
    exact Or.inl (isCyclic_of_orderOf_eq_card x (by rw [hx, h]))
  · push Not at hx
    right
    have h2 : ∀ x : G, x ^ 2 = 1 := by
      intro x
      have hd : orderOf x ∣ 4 := h ▸ orderOf_dvd_natCard x
      have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) hd
      have hne := hx x
      rw [← orderOf_dvd_iff_pow_eq_one]
      interval_cases hk : orderOf x <;> simp_all
    have hexp : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one h2
    have hne1 : Monoid.exponent G ≠ 1 := by
      intro he
      rw [Monoid.exp_eq_one_iff] at he
      letI : Unique G := uniqueOfSubsingleton 1
      have : Nat.card G = 1 := Nat.card_unique
      omega
    have hexp2 : Monoid.exponent G = 2 := by
      have hle : Monoid.exponent G ≤ 2 := Nat.le_of_dvd (by norm_num) hexp
      have hpos : 0 < Monoid.exponent G := Nat.pos_of_dvd_of_pos hexp (by norm_num)
      omega
    exact ⟨h, hexp2⟩
