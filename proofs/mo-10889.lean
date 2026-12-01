import OMAStatements.S_mo_10889
import Mathlib

-- Problem: maximizing the lcm in the two-mass game (MathOverflow 10889)
-- Any admissible pair has c < d <= M - 1, and (M - 2, M - 1) is admissible with lcm (M-2)(M-1)
-- (consecutive, coprime). Since lcm a b <= a b and a <= M - 2, b <= M - 1, maximality forces
-- a = M - 2, b = M - 1. Recovery by (c, d) needs T < d (else (d, 0) and (0, c) collide), so
-- T < M - 1; and (M - 2, M - 1) recovers every T < M - 1: (a+1)(x+y) - x determines x+y and x.

namespace OMA.P10889

open OMA.S_mo_10889

theorem rec_consec (a T : ℕ) (hT : T < a + 1) : CanRecover a (a + 1) T := by
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
  simp only at h
  have hx1 := x1.is_lt
  have hx2 := x2.is_lt
  have hy1 := y1.is_lt
  have hy2 := y2.is_lt
  have hs : x1.val + y1.val = x2.val + y2.val := by
    rcases lt_trichotomy (x1.val + y1.val) (x2.val + y2.val) with hlt | heq | hgt
    · exfalso
      have : (a + 1) * (x1.val + y1.val) + (a + 1) ≤ (a + 1) * (x2.val + y2.val) := by
        have := Nat.mul_le_mul_left (a + 1) (Nat.succ_le_of_lt hlt)
        linarith
      nlinarith
    · exact heq
    · exfalso
      have : (a + 1) * (x2.val + y2.val) + (a + 1) ≤ (a + 1) * (x1.val + y1.val) := by
        have := Nat.mul_le_mul_left (a + 1) (Nat.succ_le_of_lt hgt)
        linarith
      nlinarith
  have hx : x1.val = x2.val := by nlinarith
  have hy : y1.val = y2.val := by omega
  exact Prod.ext (Fin.ext hx) (Fin.ext hy)

end OMA.P10889

open OMA.P10889 OMA.S_mo_10889 in
theorem OMA.solution : type_of% @OMA.S_mo_10889.main := by
  intro L M a b hab hmax c d T hcd hrec
  obtain ⟨hLa, hab', hbM⟩ := hab
  obtain ⟨hLc, hcd', hdM⟩ := hcd
  have hpair : Admissible L M (M - 2) (M - 1) := ⟨by omega, by omega, by omega⟩
  have h1 := hmax _ _ hpair
  have hcop : Nat.Coprime (M - 2) (M - 1) := by
    have : M - 1 = (M - 2) + 1 := by omega
    rw [this]; exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  rw [hcop.lcm_eq_mul] at h1
  have hlab : Nat.lcm a b ≤ a * b := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul a b)
  have ha : a = M - 2 := by
    by_contra hne
    have : a ≤ M - 3 := by omega
    have : a * b ≤ (M - 3) * (M - 1) := Nat.mul_le_mul this (by omega)
    have : (M - 3) * (M - 1) < (M - 2) * (M - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hb : b = a + 1 := by
    by_contra hne
    have : b ≤ M - 2 := by omega
    have : a * b ≤ (M - 2) * (M - 2) := Nat.mul_le_mul (by omega) this
    have : (M - 2) * (M - 2) < (M - 2) * (M - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hT : T < d := by
    by_contra hTd
    push_neg at hTd
    have := @hrec (⟨d, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨c, by omega⟩) (by simp [mul_comm])
    simp only [Prod.mk.injEq, Fin.mk.injEq] at this
    omega
  rw [hb]
  exact rec_consec a T (by omega)
