import OMAReductions.R_oeis_a144247_R1_H2_R1
import Mathlib.Data.Nat.ModEq

/-!
Check the applicable exponents through 360 by comparing the decimal digits and their reverse.
In the remaining range, four residue classes force a proper prime factor
of (11^k+10).
-/

namespace OMA.R_oeis_a144247_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 40 < k → k ≤ 360 → (k % 6 = 0 ∨ k % 6 = 2) →
    (Nat.digits 10 (11 ^ k + 10)).reverse ≠ Nat.digits 10 (11 ^ k + 10)

def H2 : Prop :=
  ∀ k : ℕ, 360 < k → (k % 6 = 0 ∨ k % 6 = 2) → (11 ^ k + 10).Prime →
    Odd (Nat.digits 10 (11 ^ k + 10)).length →
    k % 22 ≠ 4 → k % 40 ≠ 36 → k % 46 ≠ 6 → k % 58 ≠ 20 →
    (Nat.digits 10 (11 ^ k + 10)).reverse ≠ Nat.digits 10 (11 ^ k + 10)

private theorem power_residue (d t r k : ℕ) (hd : 1 < d)
    (ht : (11 : ℕ) ^ t % d = 1) (hr : k % t = r) :
    (11 : ℕ) ^ k % d = 11 ^ r % d := by
  have he : k = t * (k / t) + r := by
    rw [← hr]
    exact (Nat.div_add_mod k t).symm
  have hp : ((11 : ℕ) ^ t) ^ (k / t) % d = 1 := by
    rw [Nat.pow_mod, ht, one_pow, Nat.mod_eq_of_lt hd]
  calc
    _ = (11 : ℕ) ^ (t * (k / t) + r) % d :=
      congrArg (fun n : ℕ => 11 ^ n % d) he
    _ = _ := by rw [pow_add, pow_mul, Nat.mul_mod, hp, one_mul, Nat.mod_mod]

private theorem no_residue (d t r k : ℕ) (hd : 1 < d) (hd' : d ≤ 100)
    (ht : (11 : ℕ) ^ t % d = 1) (hr : (11 : ℕ) ^ r % d + 10 = d)
    (hk : 40 < k) (hp : (11 ^ k + 10).Prime) : k % t ≠ r := by
  intro hkmod
  have hrem := congrArg (· + 10) (power_residue d t r k hd ht hkmod)
  rw [hr] at hrem
  have hdecomp := Nat.div_add_mod ((11 : ℕ) ^ k) d
  have hdiv : d ∣ 11 ^ k + 10 := ⟨11 ^ k / d + 1, by
    rw [Nat.mul_add, Nat.mul_one]
    omega⟩
  have hbig : 121 ≤ 11 ^ k := by
    calc
      121 = (11 : ℕ) ^ 2 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a144247_R1_H2_R1.H2 := by
  intro hlow htail k hk ho hp hlen
  by_cases hb : k ≤ 360
  · exact hlow k hk hb ho
  · exact htail k (by omega) ho hp hlen
      (no_residue 23 22 4 k (by decide) (by decide) (by decide) (by decide) hk hp)
      (no_residue 41 40 36 k (by decide) (by decide) (by decide) (by decide) hk hp)
      (no_residue 47 46 6 k (by decide) (by decide) (by decide) (by decide) hk hp)
      (no_residue 59 58 20 k (by decide) (by decide) (by decide) (by decide) hk hp)

end OMA.R_oeis_a144247_R1_H2_R1_H2_R1
