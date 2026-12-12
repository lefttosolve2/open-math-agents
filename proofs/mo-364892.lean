import OMAStatements.S_mo_364892
import Mathlib

open OMA.S_mo_364892

theorem OMA.solution : type_of% @OMA.S_mo_364892.main := by
  have twist_formula (n : Nat) (t : Int) :
      twistAlex n t = -(n : Int) * t * t + (2 * (n : Int) + 1) * t - (n : Int) := by
    unfold twistAlex alexPoly det2
    ring
  have twist_at_neg_one (n : Nat) : twistAlex n (-1) = -(twistP n : Int) := by
    rw [twist_formula]
    push_cast [twistP]
    ring
  have trefoil_formula (t : Int) : trefoilAlex t = t * t - t + 1 := by
    unfold trefoilAlex alexPoly det2
    ring
  refine ⟨?_, ⟨?_, ?_⟩, twist_formula, ?_, ?_, trefoil_formula, ?_, ?_⟩
  · intro n hn
    have hp : 5 ≤ twistP n := by unfold twistP; omega
    have hmod : 2 % twistP n = 2 := Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, ?_, hp, by omega, by omega⟩
    · unfold twistP
      push_cast
      ring
    · have hodd : twistP n % 2 = 1 := by unfold twistP; omega
      rw [Nat.gcd_comm (twistP n) 2, Nat.gcd_rec, hodd]
      decide
  · intro b1 b2 hb1 hb2
    omega
  · intro w bC hw hbC
    have h := Nat.mul_le_mul hw hbC
    omega
  · intro n
    refine ⟨?_, twist_at_neg_one n⟩
    rw [twist_formula]
    ring
  · intro r s hr hrs
    constructor
    · intro h
      have hr2 : r = 2 := by
        by_contra hne
        have hbound := Nat.mul_le_mul
          (show 2 ≤ r - 1 by omega) (show 3 ≤ s - 1 by omega)
        omega
      subst r
      simp at h
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, rfl⟩
      decide
  · intro n hn
    rw [trefoil_formula, twist_at_neg_one]
    have hp : 5 ≤ twistP n := by unfold twistP; omega
    omega
  · decide
