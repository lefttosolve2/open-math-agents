import OMAStatements.S_arxiv_2610_09129

-- Problem: arxiv-2610.09129
-- Euler mod a and mod b (phi(ab) = phi(a) phi(b), each base kills itself), then CRT for coprime a, b.

open OMA.S_arxiv_2610_09129

theorem mainProof : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    a ^ Nat.totient (a*b) + b ^ Nat.totient (a*b) ≡ 1 [MOD a*b] := by
  intro a b ha hb hab
  have ht : Nat.totient (a * b) = Nat.totient a * Nat.totient b := Nat.totient_mul hab
  have ht0 : 0 < Nat.totient (a * b) := Nat.totient_pos.mpr (Nat.mul_pos ha hb)
  have h1 : a ^ Nat.totient (a*b) + b ^ Nat.totient (a*b) ≡ 1 [MOD a] := by
    have hb1 : b ^ Nat.totient (a*b) ≡ 1 [MOD a] := by
      rw [ht, pow_mul]
      have := Nat.ModEq.pow_totient hab.symm
      simpa using this.pow (Nat.totient b)
    have ha0 : a ^ Nat.totient (a*b) ≡ 0 [MOD a] :=
      (Nat.modEq_zero_iff_dvd).mpr (dvd_pow_self a ht0.ne')
    simpa using ha0.add hb1
  have h2 : a ^ Nat.totient (a*b) + b ^ Nat.totient (a*b) ≡ 1 [MOD b] := by
    have ha1 : a ^ Nat.totient (a*b) ≡ 1 [MOD b] := by
      rw [ht, mul_comm, pow_mul]
      have := Nat.ModEq.pow_totient hab
      simpa using this.pow (Nat.totient a)
    have hb0 : b ^ Nat.totient (a*b) ≡ 0 [MOD b] :=
      (Nat.modEq_zero_iff_dvd).mpr (dvd_pow_self b ht0.ne')
    simpa using ha1.add hb0
  exact (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨h1, h2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_09129.main := mainProof
