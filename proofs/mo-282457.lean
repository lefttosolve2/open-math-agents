import OMAStatements.S_mo_282457
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

namespace OMA.P_mo_282457

theorem solution :
    ∀ (a b c r : ℤ) (p : ℕ), p.Prime → a ≠ 0 → ¬ (p : ℤ) ∣ 6 * a →
      (p : ℤ) ∣ a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c) →
        ∃ n : ℤ, (p : ℤ) ∣ a * n ^ 2 + b * n + c ∧
          (p : ℤ) ∣ a * (n + r) ^ 2 + b * (n + r) + c := by
  intro a b c r p hp ha hp6a hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  -- Since p ∤ 6a, p ∤ 2a, so (2a : ZMod p) ≠ 0 and (4a : ZMod p) ≠ 0!
  have hp2 : ¬ (p : ℤ) ∣ 2 := fun h => hp6a (dvd_mul_of_dvd_left (dvd_trans h (by decide : (2 : ℤ) ∣ 6)) a)
  have hpa : ¬ (p : ℤ) ∣ a := fun h => hp6a (dvd_mul_of_dvd_right h 6)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0; exact hp2 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0))
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0; exact hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  have h2a_ne : ((2 : ZMod p) * (a : ZMod p)) ≠ 0 := mul_ne_zero h2_ne ha_ne
  have h4a_ne : ((4 : ZMod p) * (a : ZMod p)) ≠ 0 := by
    have : (4 : ZMod p) * (a : ZMod p) = 2 * (2 * (a : ZMod p)) := by ring
    rw [this]; exact mul_ne_zero h2_ne h2a_ne
  -- Choose x ∈ ZMod p with 2 a x + b = -a r, and lift x to n : ℤ!
  let x : ZMod p := (-(a : ZMod p) * (r : ZMod p) - (b : ZMod p)) * ((2 : ZMod p) * (a : ZMod p))⁻¹
  let n : ℤ := (x.val : ℤ)
  have hn_cast : (n : ZMod p) = x := by
    dsimp only [n]
    exact_mod_cast ZMod.natCast_zmod_val x
  have hlin : (2 : ZMod p) * (a : ZMod p) * (n : ZMod p) + (b : ZMod p) = -(a : ZMod p) * (r : ZMod p) := by
    rw [hn_cast]
    dsimp only [x]
    rw [mul_comm ((2 : ZMod p) * (a : ZMod p)), mul_assoc, inv_mul_cancel₀ h2a_ne, mul_one]
    ring
  have hdisc : ((a : ZMod p) ^ 2 * (r : ZMod p) ^ 2 - ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p))) = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    simpa using h0
  refine ⟨n, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hmul : (4 : ZMod p) * (a : ZMod p) * ((a : ZMod p) * (n : ZMod p) ^ 2 + (b : ZMod p) * (n : ZMod p) + (c : ZMod p)) = 0 := by
      have hid : (4 : ZMod p) * (a : ZMod p) * ((a : ZMod p) * (n : ZMod p) ^ 2 + (b : ZMod p) * (n : ZMod p) + (c : ZMod p)) =
          ((2 : ZMod p) * (a : ZMod p) * (n : ZMod p) + (b : ZMod p)) ^ 2 -
            ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by ring
      rw [hid, hlin]
      linear_combination hdisc
    exact (mul_eq_zero.mp hmul).resolve_left h4a_ne
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hmul : (4 : ZMod p) * (a : ZMod p) * ((a : ZMod p) * ((n : ZMod p) + (r : ZMod p)) ^ 2 +
          (b : ZMod p) * ((n : ZMod p) + (r : ZMod p)) + (c : ZMod p)) = 0 := by
      have hlin2 : (2 : ZMod p) * (a : ZMod p) * ((n : ZMod p) + (r : ZMod p)) + (b : ZMod p) =
          (a : ZMod p) * (r : ZMod p) := by
        linear_combination hlin
      have hid : (4 : ZMod p) * (a : ZMod p) * ((a : ZMod p) * ((n : ZMod p) + (r : ZMod p)) ^ 2 +
            (b : ZMod p) * ((n : ZMod p) + (r : ZMod p)) + (c : ZMod p)) =
          ((2 : ZMod p) * (a : ZMod p) * ((n : ZMod p) + (r : ZMod p)) + (b : ZMod p)) ^ 2 -
            ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by ring
      rw [hid, hlin2]
      linear_combination hdisc
    exact (mul_eq_zero.mp hmul).resolve_left h4a_ne

end OMA.P_mo_282457

theorem OMA.solution : type_of% @OMA.S_mo_282457.main :=
  OMA.P_mo_282457.solution
