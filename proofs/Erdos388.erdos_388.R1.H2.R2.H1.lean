import OMAReductions.R_Erdos388_erdos_388_R1_H2_R2
import Mathlib

/-! Dyadic bound for equal blocks of consecutive integers. Writing both blocks
as a factorial times a binomial coefficient, the 2-adic valuation of `k!`
exceeds that of `l!` by at least `(k-l)/2`, and the excess must be absorbed by
the binomial coefficient `(x+l).choose l`, whose 2-adic valuation is at most
`Nat.log 2 (x+l)`. -/

namespace Erdos388R1H2R2H1

lemma two_pow_half_dvd_factorial (n : ℕ) : 2 ^ (n / 2) ∣ n.factorial := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have h := ih n (by omega)
      have e : (n + 2) / 2 = n / 2 + 1 := by omega
      rw [e, pow_succ, Nat.factorial_succ, Nat.factorial_succ]
      have h2 : 2 ∣ (n + 1 + 1) * (n + 1) := by
        rcases Nat.even_or_odd n with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact Dvd.dvd.mul_right ⟨a + 1, by omega⟩ _
        · exact Dvd.dvd.mul_left ⟨a + 1, by omega⟩ _
      have := Nat.mul_dvd_mul h h2
      rw [show (n + 1 + 1) * ((n + 1) * n.factorial) = n.factorial * ((n + 1 + 1) * (n + 1)) by ring]
      exact this

lemma half_le_factorization_factorial (n : ℕ) : n / 2 ≤ (n.factorial).factorization 2 :=
  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.factorial_ne_zero n)).mp
    (two_pow_half_dvd_factorial n)

end Erdos388R1H2R2H1

open Erdos388R1H2R2H1 in
theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H2_R2.H1 := by
  intro m k x l hl hlk eqn
  rw [EqualBlocks.block_eq_choose, EqualBlocks.block_eq_choose] at eqn
  have hck : (m + k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hcl : (x + l).choose l ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hkl : k.choose l ≠ 0 := (Nat.choose_pos hlk).ne'
  have f := congrArg (fun n => n.factorization 2) eqn
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) hck,
    Nat.factorization_mul (Nat.factorial_ne_zero _) hcl, Finsupp.add_apply] at f
  have g := congrArg (fun n => n.factorization 2) (Nat.choose_mul_factorial_mul_factorial hlk)
  simp only [Nat.factorization_mul (mul_ne_zero hkl (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul hkl (Nat.factorial_ne_zero _), Finsupp.add_apply] at g
  have h1 := half_le_factorization_factorial (k - l)
  have h2 : ((x + l).choose l).factorization 2 ≤ Nat.log 2 (x + l) :=
    Nat.factorization_choose_le_log
  have he : (k - l) / 2 ≤ Nat.log 2 (x + l) := by omega
  calc 2 ^ ((k - l) / 2) ≤ 2 ^ Nat.log 2 (x + l) := Nat.pow_le_pow_right (by norm_num) he
    _ ≤ x + l := Nat.pow_log_le_self 2 (by omega)
