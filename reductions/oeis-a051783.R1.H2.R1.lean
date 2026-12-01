import OMAReductions.R_oeis_a051783_R1

/-!
# An obstruction at 7, 11 and 31 for odd exponents of A051783

-- Credit: @realTaki (ChatGPT Dot).

For odd k the exponent in the Euler test is even. A divisor of N = 3^k + 2 at
which -1 is not a square rules out the test. Testing the three divisors jointly
modulo 30 eliminates eight of the fifteen odd residue classes.
-/
namespace OMA.R_oeis_a051783_R1_H2_R1
open OMA.S_oeis_a051783

private theorem power_period (k q : ℕ) (h : 3 ^ 30 ≡ 1 [MOD q]) :
    3 ^ k ≡ 3 ^ (k % 30) [MOD q] := by
  conv_lhs => rw [← Nat.mod_add_div k 30, pow_add, pow_mul]
  simpa using (h.pow (k / 30)).mul_left (3 ^ (k % 30))

private theorem transport (k q : ℕ) (h : 3 ^ 30 ≡ 1 [MOD q])
    (d : q ∣ 3 ^ (k % 30) + 2) : q ∣ n k := by
  exact Nat.modEq_zero_iff_dvd.mp (((power_period k q h).add_right 2).trans
    (Nat.modEq_zero_iff_dvd.mpr d))

private theorem even_exp (k : ℕ) (hk : Odd k) : Even ((n k - 1) / 2) := by
  obtain ⟨j, hj⟩ := hk
  have h9 : 3 ^ 2 ≡ 1 [MOD 4] := by decide
  have h3 : 3 ^ k ≡ 3 [MOD 4] := by
    rw [show k = 2 * j + 1 by omega, pow_succ, pow_mul]
    simpa using (h9.pow j).mul_right 3
  change 3 ^ k % 4 = 3 % 4 at h3
  refine ⟨((3 ^ k + 2 - 1) / 2) / 2, ?_⟩
  unfold n
  omega

private theorem obstruction (k q : ℕ) [NeZero q] (hk : Odd k)
    (hdiv : q ∣ n k) (hnosq : ∀ x : ZMod q, x ^ 2 ≠ -1)
    (htest : 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k]) : False := by
  have hc := htest.of_dvd hdiv
  have hn : 1 ≤ n k := by unfold n; exact (by decide : 1 ≤ 2).trans (Nat.le_add_left _ _)
  rw [← ZMod.natCast_eq_natCast_iff] at hc
  obtain ⟨j, hj⟩ := even_exp k hk
  rw [show (n k - 1) / 2 = j * 2 by omega, pow_mul, Nat.cast_pow,
    Nat.cast_sub hn, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv] at hc
  exact hnosq _ (by simpa using hc)

/-- Surviving exponents coprime to three. -/
def H1 : Prop := ∀ k : ℕ, k % 30 ∈ ([1, 13, 19, 25] : List ℕ) →
    2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → (n k).Prime

/-- Surviving exponents divisible by three. -/
def H2 : Prop := ∀ k : ℕ, k % 30 ∈ ([3, 15, 21] : List ℕ) →
    2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → (n k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a051783_R1.H2 := by
  intro h₁ h₂ k hk ht
  have cases30 : ∀ i : Fin 30, i.val % 2 = 1 →
      i.val ∈ ([1, 13, 19, 25] : List ℕ) ∨ i.val ∈ ([3, 15, 21] : List ℕ) ∨
      7 ∣ 3 ^ i.val + 2 ∨ 11 ∣ 3 ^ i.val + 2 ∨ 31 ∣ 3 ^ i.val + 2 := by decide
  have hodd : (k % 30) % 2 = 1 := by obtain ⟨j,h⟩ := hk; omega
  rcases cases30 ⟨k % 30, Nat.mod_lt _ (by decide)⟩ hodd with h | h | h | h | h
  · exact h₁ k h ht
  · exact h₂ k h ht
  · exact (obstruction k 7 hk (transport k 7 (by decide) h) (by decide) ht).elim
  · exact (obstruction k 11 hk (transport k 11 (by decide) h) (by decide) ht).elim
  · exact (obstruction k 31 hk (transport k 31 (by decide) h) (by decide) ht).elim

end OMA.R_oeis_a051783_R1_H2_R1
