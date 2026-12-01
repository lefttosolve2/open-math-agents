import OMAStatements.S_mo_484064
import Mathlib

theorem OMA.L484064_pow (a : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, a ≤ x) → a ^ l.length ≤ l.prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons y l ih =>
    intro h
    rw [List.length_cons, pow_succ, List.prod_cons, mul_comm]
    exact Nat.mul_le_mul (h y (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- Prime divisors of `2 ^ p - 1` for an odd prime `p` are at least `2 p + 1`. -/
theorem OMA.L484064_div (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hdvd : q ∣ 2 ^ p - 1) : 2 * p + 1 ≤ q := by
  have := Fact.mk hq
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ^ p = 2 * 2 ^ (p - 1) := by
      rw [← pow_succ']
      congr 1
      have := hp.one_lt
      omega
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have h1 : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hpos] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by exact_mod_cast h
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at h1
    exact zero_ne_one h1
  have hord : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hne1
    · exact h
  have hpd : p ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hne0
  have h2d : 2 ∣ q - 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2d hpd)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [le_div_iff₀ hlogp]
  by_cases hp2 : p = 2
  · subst hp2
    norm_num [ArithmeticFunction.cardFactors_apply_prime Nat.prime_three]
    have := Real.log_two_lt_d9
    linarith
  · set n := 2 ^ p - 1 with hn
    have hn0 : n ≠ 0 := by
      have : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne_zero 2
      omega
    set k := ArithmeticFunction.cardFactors n with hk
    have hk' : k = n.primeFactorsList.length := ArithmeticFunction.cardFactors_apply
    have hbound : (2 * p + 1) ^ k ≤ n := by
      rw [hk']
      calc (2 * p + 1) ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod :=
            OMA.L484064_pow _ _ fun x hx =>
              OMA.L484064_div p x hp hp2 (Nat.prime_of_mem_primeFactorsList hx)
                (Nat.dvd_of_mem_primeFactorsList hx)
        _ = n := Nat.prod_primeFactorsList hn0
    have hlt : (2 * p + 1) ^ k < 2 ^ p := by
      have : n < 2 ^ p := by omega
      omega
    have hreal : ((2 * p + 1 : ℕ) : ℝ) ^ k < (2 : ℝ) ^ p := by exact_mod_cast hlt
    have hlog := Real.log_lt_log (by positivity) hreal
    rw [Real.log_pow, Real.log_pow] at hlog
    have h1 : Real.log p ≤ Real.log ((2 * p + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp.pos) (by push_cast; linarith)
    have h2 := Real.log_two_lt_d9
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    nlinarith
