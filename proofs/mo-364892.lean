import OMAStatements.S_mo_364892
import Mathlib

-- Problem: mo-364892
-- Upstream: https://mathoverflow.net/questions/364892
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_364892

open OMA.S_mo_364892

theorem twist_eval (n : Nat) (t : Int) :
    twistAlex n t = -(n : Int) * t * t + (2 * (n : Int) + 1) * t - (n : Int) := by
  unfold twistAlex alexPoly det2
  ring

theorem twist_special_values (n : Nat) :
    twistAlex n 1 = 1 ∧ twistAlex n (-1) = -(twistP n : Int) := by
  constructor
  · rw [twist_eval]
    ring
  · rw [twist_eval]
    push_cast [twistP]
    ring

theorem trefoil_eval (t : Int) : trefoilAlex t = t * t - t + 1 := by
  unfold trefoilAlex alexPoly det2
  ring

end OMA.Aux_mo_364892

open OMA.S_mo_364892 OMA.Aux_mo_364892 in
theorem OMA.solution : type_of% @OMA.S_mo_364892.main := by
  refine ⟨?_, ⟨?_, ?_⟩, twist_eval, twist_special_values, ?_, trefoil_eval, ?_, ?_⟩
  · intro n hn
    have hp : 5 ≤ twistP n := by unfold twistP; omega
    have hmod : 2 % twistP n = 2 := Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, ?_, hp, by omega, by omega⟩
    · push_cast [twistP]
      ring
    · have hodd : twistP n % 2 = 1 := by unfold twistP; omega
      rw [Nat.gcd_comm, Nat.gcd_rec, hodd]
      decide
  · intro b1 b2 hb1 hb2
    omega
  · intro w bC hw hbC
    have hprod : 2 * 2 ≤ w * bC := Nat.mul_le_mul hw hbC
    omega
  · intro r s hr hrs
    constructor
    · intro h
      have hr' : r = 2 := by
        by_contra hne
        have hprod : 2 * 2 ≤ (r - 1) * (s - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      subst r
      simp at h
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, rfl⟩
      decide
  · intro n hn
    rw [trefoil_eval, (twist_special_values n).2]
    push_cast [twistP]
    omega
  · decide
