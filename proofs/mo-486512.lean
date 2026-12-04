import OMAStatements.S_mo_486512
import Mathlib

open OMA.S_mo_486512 in
-- Brahmagupta's identity; Fermat's two-square theorem for divisors of primitive sums; 2 is not x^2+5y^2.
theorem OMA.solution : type_of% @OMA.S_mo_486512.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro d m n ⟨a, b, rfl⟩ ⟨u, v, rfl⟩
    refine ⟨((a : ℤ) * u - d * b * v).natAbs, a * v + b * u, ?_⟩
    have h : (((a ^ 2 + d * b ^ 2) * (u ^ 2 + d * v ^ 2) : ℕ) : ℤ)
        = ((((a : ℤ) * u - d * b * v).natAbs ^ 2 + d * (a * v + b * u) ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      ring
    exact_mod_cast h
  · intro m x y hsq hm hc p hp hpm
    have hs : IsSquare (-1 : ZMod m) := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
      (by rw [hm]; ring) hc
    have h3 : p % 4 ≠ 3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hp, hpm, hsq.ne_zero⟩) hs
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h3
    exact ⟨a, b, by rw [← hab]; ring⟩
  · refine ⟨by decide +kernel, by decide +kernel, 1, 1, by decide, by norm_num, 2, by norm_num, by norm_num, ?_⟩
    rintro ⟨a, b, h⟩
    have hb : b = 0 := by
      by_contra hb
      have : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hb)
      nlinarith
    subst hb
    have ha : a ≤ 1 := by nlinarith
    interval_cases a <;> simp at h
