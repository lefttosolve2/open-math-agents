import OMAStatements.S_mo_390480
import Mathlib

-- By Fermat (Euler with totient p = p - 1), g^(n + (p-1)) and g^n are congruent mod p,
-- so the inner residues agree.

open OMA.S_mo_390480 in
theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hg n
  have hcop : Nat.Coprime g p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hg).symm
  have h1 : g ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at this
  have h2 : g ^ (n + (p - 1)) ≡ g ^ n [MOD p] := by
    rw [pow_add]
    simpa using (Nat.ModEq.refl (g ^ n)).mul h1
  unfold a
  rw [show g ^ (n + (p - 1)) % p = g ^ n % p from h2]
