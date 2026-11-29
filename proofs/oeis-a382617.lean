import OMAStatements.S_oeis_a382617
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_oeis_a382617

theorem OMA.solution : type_of% @OMA.S_oeis_a382617.main := by
  intro m p hmp hp
  have hm_pos : 0 < m := by
    by_contra! hm
    have : m = 0 := by omega
    subst m
    have : p = 1 := by simpa using hmp
    exact hp.ne_one this
  have hsum : p ^ 2 + (m * p) ^ 2 = p ^ 3 := by
    calc
      _ = p ^ 2 * (m ^ 2 + 1) := by ring
      _ = p ^ 2 * p := by rw [← hmp]
      _ = _ := by ring
  refine ⟨Nat.mul_pos hm_pos hp.pos, ?_⟩
  intro k
  constructor
  · intro hd
    by_cases hk : k = 0
    · exact Or.inl hk
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    unfold isSolution at hd
    have hprod : p ^ 2 + k ^ 2 ∣ (p ^ 2 + k ^ 2) * p ^ 2 := dvd_mul_right _ _
    have hpow : p ^ 2 + k ^ 2 ∣ p ^ 4 := by
      have he : (p ^ 2 + k ^ 2) * p ^ 2 - p ^ 2 * k ^ 2 = p ^ 4 := by
        rw [show (p ^ 2 + k ^ 2) * p ^ 2 = p ^ 4 + p ^ 2 * k ^ 2 by ring]
        omega
      exact he ▸ Nat.dvd_sub hprod hd
    obtain ⟨e, he_le, he⟩ := (Nat.dvd_prime_pow hp).1 hpow
    have he_gt : 2 < e := (pow_lt_pow_iff_right₀ hp.one_lt).1 <| by
      rw [← he]
      exact Nat.lt_add_of_pos_right (pow_pos hk_pos _)
    have he_cases : e = 3 ∨ e = 4 := by omega
    rcases he_cases with rfl | rfl
    · right
      apply (pow_left_inj₀ (Nat.zero_le k) (Nat.zero_le (m * p)) (by decide : (2 : ℕ) ≠ 0)).1
      omega
    · exfalso
      let q := p ^ 2
      have hq : 1 < q := one_lt_pow₀ hp.one_lt (by decide)
      have heq : q + k ^ 2 = q ^ 2 := by
        simpa only [q, ← pow_mul] using he
      have hkq : k < q := (pow_lt_pow_iff_left₀ (Nat.zero_le k) (Nat.zero_le q)
          (by decide : (2 : ℕ) ≠ 0)).1 (by omega)
      have hle : k ^ 2 ≤ (q - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hdiff : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega)
      have hgap : (q - 1) ^ 2 + q < q ^ 2 := by
        have hquad : q ^ 2 = ((q - 1) + 1) ^ 2 :=
          congrArg (fun x : ℕ => x ^ 2) hdiff.symm
        rw [hquad]
        nlinarith only [hdiff, hq]
      omega
  · rintro (rfl | rfl)
    · simp [isSolution]
    · unfold isSolution
      rw [hsum]
      exact ⟨p * m ^ 2, by ring⟩
