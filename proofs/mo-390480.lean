import OMAStatements.S_mo_390480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hg n
  have h := Nat.ModEq.pow_card_sub_one_eq_one hp ((hp.coprime_iff_not_dvd.mpr hg).symm)
  have he : g ^ (n + (p - 1)) % p = g ^ n % p := by
    change g ^ (n + (p - 1)) ≡ g ^ n [MOD p]
    simpa only [pow_add, mul_one] using h.mul_left (g ^ n)
  unfold OMA.S_mo_390480.a
  rw [he]