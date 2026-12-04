import OMAStatements.S_arxiv_2101_06705
import Mathlib

open OMA.S_arxiv_2101_06705

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06705.main := by
  intro S m hm
  ext a
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hS, h1, t, f, hf, he, ha⟩
    refine ⟨hS, h1, ?_⟩
    have hprod : (t + f) * (t - f) = 2 * (2 * (m:ℤ)) := by linear_combination he
    have hev : Even (t + f) := by
      have h2 : Even ((t + f) * (t - f)) := by rw [hprod]; exact even_two_mul _
      rcases Int.even_mul.mp h2 with h | ⟨w, hw⟩
      · exact h
      · exact ⟨w + f, by omega⟩
    obtain ⟨u, hu⟩ := hev
    set v : ℤ := u - f with hv
    have ht : t = u + v := by omega
    have hfv : (f:ℤ) = u - v := by omega
    have huv : u * v = m := by
      subst ht
      rw [hfv] at he
      nlinarith
    have hmz : (0:ℤ) < m := by exact_mod_cast hm
    have htq : (t:ℚ) = u + v := by exact_mod_cast ht
    have hfq : (f:ℚ) = u - v := by exact_mod_cast hfv
    rw [htq, hfq] at ha
    rcases lt_trichotomy u 0 with hu0 | hu0 | hu0
    · have hv0 : v < 0 := by nlinarith
      obtain ⟨d1, hd1⟩ : ∃ d : ℕ, u = -(d:ℤ) := ⟨(-u).toNat, by omega⟩
      obtain ⟨d2, hd2⟩ : ∃ d : ℕ, v = -(d:ℤ) := ⟨(-v).toNat, by omega⟩
      refine ⟨d1, d2, by omega, by omega, by omega, ?_, ?_⟩
      · have : ((d1 * d2 : ℕ) : ℤ) = m := by
          push_cast; rw [hd1, hd2] at huv; linear_combination huv
        exact_mod_cast this.symm
      · have hd1q : (u:ℚ) = -(d1:ℚ) := by exact_mod_cast hd1
        have hd2q : (v:ℚ) = -(d2:ℚ) := by exact_mod_cast hd2
        have : (d2:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [ha, hd1q, hd2q, div_eq_div_iff (by intro h; apply this; linarith) this]
        ring
    · subst hu0; simp at huv; omega
    · have hv0 : 0 < v := by nlinarith
      obtain ⟨d1, hd1⟩ : ∃ d : ℕ, u = (d:ℤ) := ⟨u.toNat, by omega⟩
      obtain ⟨d2, hd2⟩ : ∃ d : ℕ, v = (d:ℤ) := ⟨v.toNat, by omega⟩
      refine ⟨d1, d2, by omega, by omega, by omega, ?_, ?_⟩
      · have : ((d1 * d2 : ℕ) : ℤ) = m := by
          push_cast; rw [hd1, hd2] at huv; linear_combination huv
        exact_mod_cast this.symm
      · have hd1q : (u:ℚ) = (d1:ℚ) := by exact_mod_cast hd1
        have hd2q : (v:ℚ) = (d2:ℚ) := by exact_mod_cast hd2
        have : (d2:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [ha, hd1q, hd2q, div_eq_div_iff (by intro h; apply this; linarith) this]
        ring
  · rintro ⟨hS, h1, d1, d2, hd1, hd2, hne, hmd, ha⟩
    refine ⟨hS, h1, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨k, rfl⟩ : ∃ k, d2 = d1 + k := ⟨d2 - d1, by omega⟩
      refine ⟨-(2 * (d1:ℤ) + k), k, by omega, ?_, ?_⟩
      · subst hmd; push_cast; ring
      · rw [ha]
        have : (d1:ℚ) + k ≠ 0 := by positivity
        have h2 : (-(2 * (d1:ℚ) + k) - k) ≠ 0 := by
          intro h; apply this; linarith
        push_cast
        rw [div_eq_div_iff (by push_cast; exact this) h2]
        ring
    · obtain ⟨k, rfl⟩ : ∃ k, d1 = d2 + k := ⟨d1 - d2, by omega⟩
      refine ⟨2 * (d2:ℤ) + k, k, by omega, ?_, ?_⟩
      · subst hmd; push_cast; ring
      · rw [ha]
        have : (d2:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2 : (2 * (d2:ℚ) + k - k) ≠ 0 := by
          intro h; apply this; linarith
        push_cast
        rw [div_eq_div_iff this h2]
        ring
