import OMAStatements.S_oeis_a087659
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a087659

open OMA.S_oeis_a087659

private lemma floor_ineq (q a k : ℕ) (hq : 2 ≤ q) :
    a / q + k / q + (k + 1) / q + (k + 2) / q + (a + k + 3) / q ≤
      (a + 3 * k + 3) / q + (a + k) / q + if q = 2 then 1 else 0 := by
  have hq0 : 0 < q := by omega
  set qa := a / q; set ra := a % q; set qk := k / q; set rk := k % q
  have ha : a = q * qa + ra := (Nat.div_add_mod a q).symm
  have hk : k = q * qk + rk := (Nat.div_add_mod k q).symm
  have hra : ra < q := Nat.mod_lt a hq0
  have hrk : rk < q := Nat.mod_lt k hq0
  have hd : ∀ c r, (q * c + r) / q = c + r / q := Nat.mul_add_div hq0
  rw [show k + 1 = q * qk + (rk + 1) by linarith, hd,
      show k + 2 = q * qk + (rk + 2) by linarith, hd,
      show a + k + 3 = q * (qa + qk) + (ra + rk + 3) by linarith, hd,
      show a + 3 * k + 3 = q * (qa + 3 * qk) + (ra + 3 * rk + 3) by linarith, hd,
      show a + k = q * (qa + qk) + (ra + rk) by linarith, hd]
  suffices (rk + 1) / q + (rk + 2) / q + (ra + rk + 3) / q ≤
      (ra + 3 * rk + 3) / q + (ra + rk) / q + if q = 2 then 1 else 0 by omega
  by_cases hq2 : q = 2
  · subst hq2; simp only [ite_true]; omega
  · simp only [if_neg hq2, add_zero]
    have hstep : (ra + rk + 3) / q ≤ (ra + rk) / q + 1 := by
      have := Nat.div_le_div_right (c := q) (show ra + rk + 3 ≤ ra + rk + q by omega)
      rwa [Nat.add_div_right _ hq0] at this
    by_cases h1 : rk + 2 < q
    · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt h1, zero_add, zero_add]
      exact (Nat.div_le_div_right (by omega)).trans (Nat.le_add_right _ _)
    · by_cases h2 : rk + 1 < q
      · rw [Nat.div_eq_of_lt h2, show rk + 2 = q by omega, Nat.div_self hq0]
        have : 2 ≤ (ra + 3 * rk + 3) / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
        omega
      · rw [show rk + 1 = q by omega, Nat.div_self hq0]
        have : (rk + 2) / q ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq0).mpr (by omega))
        have : 3 ≤ (ra + 3 * rk + 3) / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
        omega

private lemma prove_main :
    ∀ n i : ℕ, i ≤ n →
      ((i + 1).factorial * (i + 2).factorial * (n + 3).factorial) ∣
        (2 * Nat.choose n i * (n + 2 * i + 3).factorial) := by
  intro n i hin
  set a := n - i
  suffices h : (a.factorial * i.factorial * (i + 1).factorial * (i + 2).factorial * (a + i + 3).factorial) ∣
      (2 * (a + i).factorial * (a + 3 * i + 3).factorial) by
    rw [show a + i = n by omega, show a + 3 * i + 3 = n + 2 * i + 3 by omega] at h
    apply (mul_dvd_mul_iff_left (by positivity : i.factorial * a.factorial ≠ 0)).mp
    rw [show i.factorial * a.factorial * (2 * n.choose i * (n + 2 * i + 3).factorial) =
        2 * (n.choose i * i.factorial * a.factorial) * (n + 2 * i + 3).factorial by ring,
      Nat.choose_mul_factorial_mul_factorial hin]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    repeat rw [padicValNat.mul (by positivity) (by positivity)]
    set b := a + 3 * i + 4
    have hleg : ∀ m < b, padicValNat p m.factorial = ∑ j ∈ Finset.Ico 1 b, m / p ^ j := fun m hm =>
      padicValNat_factorial <| if h0 : m = 0 then by simp [h0]; omega
        else Nat.log_lt_of_lt_pow h0 (hm.trans_le (Nat.lt_pow_self hp.one_lt).le)
    rw [hleg a (by omega), hleg i (by omega), hleg (i + 1) (by omega),
        hleg (i + 2) (by omega), hleg (a + i + 3) (by omega),
        hleg (a + i) (by omega), hleg (a + 3 * i + 3) (by omega)]
    have htwo : ∑ j ∈ Finset.Ico 1 b, (if p ^ j = 2 then 1 else 0) ≤ padicValNat p 2 := by
      rw [← Nat.factorization_def 2 hp]
      by_cases hp2 : p = 2
      · subst hp2
        rw [Nat.Prime.factorization_self Nat.prime_two, Finset.sum_eq_single 1]
        · simp
        · intro j hj h1
          have : 2 < 2 ^ j := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (show 2 ≤ j by simp at hj; omega))
          exact if_neg (by omega)
        · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) h
      · rw [Finset.sum_eq_zero fun j hj => by
          have : 2 < p ^ j := lt_of_lt_of_le (by have := hp.two_le; omega) (Nat.le_self_pow (by simp at hj; omega) p)
          exact if_neg (by omega)]
        exact Nat.zero_le _
    calc _ = ∑ j ∈ Finset.Ico 1 b, (a / p ^ j + i / p ^ j + (i + 1) / p ^ j + (i + 2) / p ^ j + (a + i + 3) / p ^ j) := by
            simp only [Finset.sum_add_distrib]
      _ ≤ ∑ j ∈ Finset.Ico 1 b, ((a + 3 * i + 3) / p ^ j + (a + i) / p ^ j + if p ^ j = 2 then 1 else 0) :=
            Finset.sum_le_sum fun j hj => floor_ineq (p ^ j) a i <|
              hp.two_le.trans (Nat.le_self_pow (by simp at hj; omega) p)
      _ ≤ _ := by simp only [Finset.sum_add_distrib]; omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.P_oeis_a087659

theorem OMA.solution : type_of% @OMA.S_oeis_a087659.main :=
  OMA.P_oeis_a087659.prove_main
