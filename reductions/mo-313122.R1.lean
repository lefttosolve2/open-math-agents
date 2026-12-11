import OMAStatements.S_mo_313122

/-!
# Prime zeta via logarithmic zeta and composite prime powers

The von Mangoldt expansion for log ζ(k) separates into the prime zeta
value and a convergent correction supported on the higher prime powers.
For even k, Euler's evaluation replaces ζ(k) by a Bernoulli number times
a power of π. The hypotheses isolate the rational separation questions
for the corrections at even and odd exponents.
-/

namespace OMA.R_mo_313122_R1

open ArithmeticFunction

def H1 : Prop := ∀ m : ℕ, 0 < m → ∀ q : ℚ,
  (∑' n : {n : ℕ // ¬ n.Prime}, vonMangoldt n.val /
    ((n.val : ℝ) ^ (2 * m) * Real.log (n.val : ℝ))) + (q : ℝ) ≠
    Real.log ((-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ))

def H2 : Prop := ∀ k : ℕ, 2 ≤ k → Odd k → ∀ q : ℚ,
  (∑' n : {n : ℕ // ¬ n.Prime}, vonMangoldt n.val /
    ((n.val : ℝ) ^ k * Real.log (n.val : ℝ))) + (q : ℝ) ≠
    Real.log (riemannZeta (k : ℂ)).re

private theorem log_zeta_split (k : ℕ) (hk : 2 ≤ k) :
    OMA.S_mo_313122.primeZeta k +
      (∑' n : {n : ℕ // ¬ n.Prime}, vonMangoldt n.val /
        ((n.val : ℝ) ^ k * Real.log (n.val : ℝ))) =
      Real.log (riemannZeta (k : ℂ)).re := by
  let w (n : ℕ) : ℝ := vonMangoldt n / ((n : ℝ) ^ k * Real.log (n : ℝ))
  have hw : Summable w := by
    apply Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg
      (mul_nonneg (by positivity) (Real.log_natCast_nonneg n))) _
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k))
    intro n
    by_cases hn : 1 < n
    · have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      have hle : vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
        (div_le_iff₀ hl).mpr (by simpa using (vonMangoldt_le_log (n := n)))
      change vonMangoldt n / ((n : ℝ) ^ k * Real.log (n : ℝ)) ≤ 1 / (n : ℝ) ^ k
      rw [mul_comm ((n : ℝ) ^ k), ← div_div]
      exact div_le_div_of_nonneg_right hle (by positivity)
    · interval_cases n <;> simp
  have hp : (∑' n : Nat.Primes, w n.val) = OMA.S_mo_313122.primeZeta k := by
    refine tsum_congr fun n => ?_
    have hn : 0 < Real.log (n.val : ℝ) := Real.log_pos (by exact_mod_cast n.prop.one_lt)
    simp only [w, vonMangoldt_apply_prime n.prop]
    field_simp
  have hsplit := hw.tsum_subtype_add_tsum_subtype_compl {n : ℕ | n.Prime}
  change (∑' n : Nat.Primes, w n.val) + (∑' n : {n : ℕ // ¬ n.Prime}, w n.val) =
    ∑' n, w n at hsplit
  rw [hp] at hsplit
  have hlog := log_riemannZeta_eq (s := (k : ℝ)) (by exact_mod_cast (show 1 < k by omega))
  refine hsplit.trans ?_
  simpa only [w, Real.rpow_natCast, Complex.ofReal_natCast] using hlog.symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_313122.main := by
  intro he ho k hk
  rintro ⟨q, hq⟩
  have hs := log_zeta_split k hk
  rw [← hq, add_comm] at hs
  by_cases h : k % 2 = 0
  · let m := k / 2
    have hm : 0 < m := by dsimp [m]; omega
    have hk' : k = 2 * m := by dsimp [m]; omega
    rw [hk'] at hs
    have hr : (riemannZeta ((2 * m : ℕ) : ℂ)).re =
        (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
          (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) := by
      have hz' : riemannZeta ((2 * m : ℕ) : ℂ) =
          (((-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
            (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) : ℝ) : ℂ) := by
        push_cast
        exact riemannZeta_two_mul_nat (Nat.ne_of_gt hm)
      exact (congrArg Complex.re hz').trans (Complex.ofReal_re _)
    rw [hr] at hs
    exact he m hm q hs
  · exact ho k hk (Nat.odd_iff.mpr (by omega)) q hs

end OMA.R_mo_313122_R1
