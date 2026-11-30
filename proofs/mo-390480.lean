import OMAStatements.S_mo_390480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hg n
  unfold OMA.S_mo_390480.a
  have hcop : Nat.Coprime g p := (hp.coprime_iff_not_dvd.mpr hg).symm
  have h1 : g ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at this
  have h2 : g ^ (n + (p - 1)) ≡ g ^ n [MOD p] := by
    rw [pow_add]
    simpa using (Nat.ModEq.refl (g ^ n)).mul h1
  have h3 : g ^ (n + (p - 1)) % p = g ^ n % p := h2
  rw [h3]
