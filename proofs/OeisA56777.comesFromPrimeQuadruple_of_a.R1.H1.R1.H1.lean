import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# Residual `4 ∣ n` case of OeisA56777.R1.H1: the three surviving families are empty

Step `H1` of the merged reduction `reductions/OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.lean`
(credit: @galkatz373, whose `main` states `H1 → H2 → H3 → H4 → R1.H1`): for an `A`-term `n` and odd
`e ≥ 3`, none of `n = 4·7^e`, `n + 12 = 4·7^e`, `n = 4·11^e` can hold.

The only ingredient is `σ(m) + φ(m) ≥ 2m`. Each shape forces the exact values of `φ(u)`, `σ(u)` for an
explicit odd cofactor `u`, and `σ(u) + φ(u) ≥ 2u` then becomes a linear inequality in `P = 7^(e-1)`
(resp. `Q = 11^(e-1)`) that fails:

* `n = 4·7^e`: `2u = 7P+3`, `4φ(u) = 12P+12`, `90σ(u) = 343P+65`, so `σ+φ ≥ 2u` needs `34P ≤ 130`.
* `n = 4·11^e`: `2u = 11Q+3`, `4φ(u) = 20Q+12`, `150σ(u) = 847Q+113`, so `σ+φ ≥ 2u` needs `106Q ≤ 226`.
* `n + 12 = 4·7^e`: `4u = 7P-3`, `2φ(u) = 3P-3`, `186σ(u) = 343P-79`, so `σ+φ ≥ 2u` needs `58P+158 ≤ 0`.

Since `e ≥ 3` gives `P ≥ 49` and `Q ≥ 121`, all three fail. No primality of `7^e`/`11^e` is used.
-/

namespace OMA

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- `φ n ≤ σ 1 n` for `n > 0`. -/
theorem totient_le_sigma_one (n : ℕ) (hn : 0 < n) : n.totient ≤ σ 1 n := by
  have h1 : n.totient ≤ n := Nat.totient_le n
  have h2 : n ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun k => k) (fun k _ => Nat.zero_le _)
      (Nat.mem_divisors_self n hn.ne')
  omega

/-- Prime power case of `σ + φ ≥ 2·`. -/
theorem two_mul_le_sigma_add_totient_prime_pow (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    2 * p ^ n ≤ σ 1 (p ^ n) + (p ^ n).totient := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp m, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ]
  have hsub : p ^ m * (p - 1) = p ^ (m + 1) - p ^ m := by
    rw [pow_succ, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hsub]
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hle : p ^ m ≤ ∑ k ∈ Finset.range (m + 1), p ^ k :=
    Finset.single_le_sum (fun k _ => Nat.zero_le _) hmem
  omega

/-- `σ(m) + φ(m) ≥ 2*m` for every `m`. -/
theorem sigma_add_totient_ge (n : ℕ) : 2 * n ≤ σ 1 n + n.totient := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p a hp ha => exact two_mul_le_sigma_add_totient_prime_pow p a hp ha
  | coprime a b ha hb hab ha' hb' =>
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, Nat.totient_mul hab]
    nlinarith [ha', hb', totient_le_sigma_one a (by omega), totient_le_sigma_one b (by omega)]

/-- `(p-1) * ∑_{k<m} p^k + 1 = p^m`. -/
theorem geom_sum_mul_pred (p : ℕ) (hp : 2 ≤ p) :
    ∀ m : ℕ, (p - 1) * ∑ k ∈ Finset.range m, p ^ k + 1 = p ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, pow_succ]
    have hp1 : 1 ≤ p := by omega
    have hx : p - 1 + 1 = p := Nat.sub_add_cancel hp1
    have hP : 1 ≤ p ^ j := Nat.one_le_pow j p hp1
    nlinarith [ih, hx, hP]

/-- `7^e % 8 = 7` for odd `e`. -/
theorem seven_pow_mod_eight {e : ℕ} (he : Odd e) : 7 ^ e % 8 = 7 := by
  obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by obtain ⟨j, hj⟩ := he; omega⟩
  subst hk
  have h1 : (49 : ℕ) ^ k % 8 = 1 := by
    have h := (show (49 : ℕ) ≡ 1 [MOD 8] by decide).pow k
    rw [Nat.ModEq] at h
    simpa using h
  have h2 : 7 ^ (2 * k + 1) = 49 ^ k * 7 := by rw [pow_add, pow_mul]; ring
  rw [h2, Nat.mul_mod, h1, Nat.one_mul]


/-- `11^e % 4 = 3` for odd `e`. -/
theorem eleven_pow_mod_four {e : ℕ} (he : Odd e) : 11 ^ e % 4 = 3 := by
  obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by obtain ⟨j, hj⟩ := he; omega⟩
  subst hk
  have h1 : (121 : ℕ) ^ k % 4 = 1 := by
    have h := (show (121 : ℕ) ≡ 1 [MOD 4] by decide).pow k
    rw [Nat.ModEq] at h
    simpa using h
  have h2 : 11 ^ (2 * k + 1) = 121 ^ k * 11 := by rw [pow_add, pow_mul]; ring
  rw [h2, Nat.mul_mod, h1, Nat.one_mul]

/-- Small arithmetic-function values used below. -/
theorem totient_four : (4 : ℕ).totient = 2 := by decide

theorem totient_eight : (8 : ℕ).totient = 4 := by decide

theorem totient_sixteen : (16 : ℕ).totient = 8 := by decide

theorem sigma_four : σ 1 (4 : ℕ) = 7 := by
  rw [ArithmeticFunction.sigma_one_apply]; decide

theorem sigma_eight : σ 1 (8 : ℕ) = 15 := by
  rw [ArithmeticFunction.sigma_one_apply]; decide

theorem sigma_sixteen : σ 1 (16 : ℕ) = 31 := by
  rw [ArithmeticFunction.sigma_one_apply]; decide

set_option maxHeartbeats 2000000 in
/-- For every `A`-term `n` and odd `e ≥ 3`, none of `n = 4·7^e`, `n + 12 = 4·7^e`,
`n = 4·11^e` can hold. -/
theorem H1_main : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1.H1 := by
  intro n e hA he h3 hcase
  obtain ⟨hnp, hn1, hphiA, hsigA⟩ := hA
  rcases hcase with h1 | h1 | h1
  · -- ## `n = 4 * 7 ^ e`
    rw [h1] at hphiA hsigA
    have h7mod : 7 ^ e % 8 = 7 := OMA.seven_pow_mod_eight he
    have h7eq : 7 ^ e = 8 * (7 ^ e / 8) + 7 := by
      have := Nat.div_add_mod (7 ^ e) 8
      omega
    have hdvd : 2 ∣ 7 ^ e + 3 := ⟨4 * (7 ^ e / 8) + 5, by omega⟩
    set u := (7 ^ e + 3) / 2 with hu
    have h2u : 2 * u = 7 ^ e + 3 := Nat.mul_div_cancel' hdvd
    have huodd : Odd u := by
      refine ⟨2 * (7 ^ e / 8) + 2, ?_⟩
      have h : 2 * u = 2 * (2 * (2 * (7 ^ e / 8) + 2) + 1) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
    have hcop8 : Nat.Coprime 8 u := by
      have h2 : Nat.Coprime 2 u := Nat.coprime_two_left.mpr huodd
      simpa using h2.pow_left 3
    have hcop47 : Nat.Coprime 4 (7 ^ e) := by
      rw [Nat.coprime_pow_right_iff (show 0 < e by omega)]
      decide
    clear h7mod h7eq hdvd hu huodd
    have hphin : (4 * 7 ^ e).totient = 12 * 7 ^ (e - 1) := by
      rw [Nat.totient_mul hcop47, Nat.totient_prime_pow (by norm_num) (show 0 < e by omega),
        OMA.totient_four]
      ring
    have hsig7 : 6 * σ 1 (7 ^ e) + 1 = 7 ^ (e + 1) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
      exact OMA.geom_sum_mul_pred 7 (by norm_num) (e + 1)
    have hsig4n : σ 1 (4 * 7 ^ e) = 7 * σ 1 (7 ^ e) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop47, OMA.sigma_four]
    have hn12 : 4 * 7 ^ e + 12 = 8 * u := by omega
    have hphiu : 4 * u.totient = 12 * 7 ^ (e - 1) + 12 := by
      have h8 : (8 * u).totient = 4 * u.totient := by
        rw [Nat.totient_mul hcop8, OMA.totient_eight]
      have h1' : (8 * u).totient = (4 * 7 ^ e).totient + 12 := by
        rw [← hn12]; exact hphiA
      omega
    have hsigu : 90 * σ 1 u = 343 * 7 ^ (e - 1) + 65 := by
      have h8 : σ 1 (8 * u) = 15 * σ 1 u := by
        rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop8, OMA.sigma_eight]
      have h1' : σ 1 (8 * u) = σ 1 (4 * 7 ^ e) + 12 := by
        rw [← hn12]; exact hsigA
      have he1 : 7 ^ (e + 1) = 7 * 7 ^ e := pow_succ' 7 e
      have he2 : 7 ^ e = 7 * 7 ^ (e - 1) := by
        rw [← pow_succ' 7 (e - 1), show e - 1 + 1 = e by omega]
      omega
    have he2' : 7 ^ e = 7 * 7 ^ (e - 1) := by
      rw [← pow_succ' 7 (e - 1), show e - 1 + 1 = e by omega]
    have hPge : 49 ≤ 7 ^ (e - 1) := by
      calc 49 = 7 ^ 2 := by norm_num
        _ ≤ 7 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2u' : 2 * u = 7 * 7 ^ (e - 1) + 3 := by omega
    have hkey := OMA.sigma_add_totient_ge u
    omega
  · -- ## `n + 12 = 4 * 7 ^ e`
    have h7mod : 7 ^ e % 8 = 7 := OMA.seven_pow_mod_eight he
    have h7eq : 7 ^ e = 8 * (7 ^ e / 8) + 7 := by
      have := Nat.div_add_mod (7 ^ e) 8
      omega
    have hdvd : 4 ∣ 7 ^ e - 3 := ⟨2 * (7 ^ e / 8) + 1, by omega⟩
    set u := (7 ^ e - 3) / 4 with hu
    have h4u : 4 * u = 7 ^ e - 3 := Nat.mul_div_cancel' hdvd
    have huodd : Odd u := by
      refine ⟨7 ^ e / 8, ?_⟩
      have h : 4 * u = 4 * (2 * (7 ^ e / 8) + 1) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
    have hcop16 : Nat.Coprime 16 u := by
      have h2 : Nat.Coprime 2 u := Nat.coprime_two_left.mpr huodd
      simpa using h2.pow_left 4
    have hcop47 : Nat.Coprime 4 (7 ^ e) := by
      rw [Nat.coprime_pow_right_iff (show 0 < e by omega)]
      decide
    clear h7mod h7eq hdvd hu huodd
    have hphin : (4 * 7 ^ e).totient = 12 * 7 ^ (e - 1) := by
      rw [Nat.totient_mul hcop47, Nat.totient_prime_pow (by norm_num) (show 0 < e by omega),
        OMA.totient_four]
      ring
    have hsig7 : 6 * σ 1 (7 ^ e) + 1 = 7 ^ (e + 1) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
      exact OMA.geom_sum_mul_pred 7 (by norm_num) (e + 1)
    have hsig4n : σ 1 (4 * 7 ^ e) = 7 * σ 1 (7 ^ e) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop47, OMA.sigma_four]
    have hn16 : n = 16 * u := by omega
    have hphiu : 2 * u.totient = 3 * 7 ^ (e - 1) - 3 := by
      have h16 : (16 * u).totient = 8 * u.totient := by
        rw [Nat.totient_mul hcop16, OMA.totient_sixteen]
      have h1' : (4 * 7 ^ e).totient = (16 * u).totient + 12 := by
        rw [← hn16, ← h1]; exact hphiA
      omega
    have hsigu : 186 * σ 1 u = 343 * 7 ^ (e - 1) - 79 := by
      have h16 : σ 1 (16 * u) = 31 * σ 1 u := by
        rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop16, OMA.sigma_sixteen]
      have h1' : σ 1 (4 * 7 ^ e) = σ 1 (16 * u) + 12 := by
        rw [← hn16, ← h1]; exact hsigA
      have he2 : 7 ^ e = 7 * 7 ^ (e - 1) := by
        rw [← pow_succ' 7 (e - 1), show e - 1 + 1 = e by omega]
      omega
    have he2' : 7 ^ e = 7 * 7 ^ (e - 1) := by
      rw [← pow_succ' 7 (e - 1), show e - 1 + 1 = e by omega]
    have hPge : 49 ≤ 7 ^ (e - 1) := by
      calc 49 = 7 ^ 2 := by norm_num
        _ ≤ 7 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4u' : 4 * u = 7 * 7 ^ (e - 1) - 3 := by omega
    have hkey := OMA.sigma_add_totient_ge u
    omega
  · -- ## `n = 4 * 11 ^ e`
    rw [h1] at hphiA hsigA
    have h11mod : 11 ^ e % 4 = 3 := OMA.eleven_pow_mod_four he
    have h11eq : 11 ^ e = 4 * (11 ^ e / 4) + 3 := by
      have := Nat.div_add_mod (11 ^ e) 4
      omega
    have hdvd : 2 ∣ 11 ^ e + 3 := ⟨2 * (11 ^ e / 4) + 3, by omega⟩
    set u := (11 ^ e + 3) / 2 with hu
    have h2u : 2 * u = 11 ^ e + 3 := Nat.mul_div_cancel' hdvd
    have huodd : Odd u := by
      refine ⟨(11 ^ e / 4) + 1, ?_⟩
      have h : 2 * u = 2 * (2 * ((11 ^ e / 4) + 1) + 1) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
    have hcop8 : Nat.Coprime 8 u := by
      have h2 : Nat.Coprime 2 u := Nat.coprime_two_left.mpr huodd
      simpa using h2.pow_left 3
    have hcop411 : Nat.Coprime 4 (11 ^ e) := by
      rw [Nat.coprime_pow_right_iff (show 0 < e by omega)]
      decide
    clear h11mod h11eq hdvd hu huodd
    have hphin : (4 * 11 ^ e).totient = 20 * 11 ^ (e - 1) := by
      rw [Nat.totient_mul hcop411, Nat.totient_prime_pow (by norm_num) (show 0 < e by omega),
        OMA.totient_four]
      ring
    have hsig11 : 10 * σ 1 (11 ^ e) + 1 = 11 ^ (e + 1) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
      exact OMA.geom_sum_mul_pred 11 (by norm_num) (e + 1)
    have hsig4n : σ 1 (4 * 11 ^ e) = 7 * σ 1 (11 ^ e) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop411, OMA.sigma_four]
    have hn12 : 4 * 11 ^ e + 12 = 8 * u := by omega
    have hphiu : 4 * u.totient = 20 * 11 ^ (e - 1) + 12 := by
      have h8 : (8 * u).totient = 4 * u.totient := by
        rw [Nat.totient_mul hcop8, OMA.totient_eight]
      have h1' : (8 * u).totient = (4 * 11 ^ e).totient + 12 := by
        rw [← hn12]; exact hphiA
      omega
    have hsigu : 150 * σ 1 u = 847 * 11 ^ (e - 1) + 113 := by
      have h8 : σ 1 (8 * u) = 15 * σ 1 u := by
        rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop8, OMA.sigma_eight]
      have h1' : σ 1 (8 * u) = σ 1 (4 * 11 ^ e) + 12 := by
        rw [← hn12]; exact hsigA
      have he1' : 11 ^ (e + 1) = 11 * 11 ^ e := pow_succ' 11 e
      have he2 : 11 ^ e = 11 * 11 ^ (e - 1) := by
        rw [← pow_succ' 11 (e - 1), show e - 1 + 1 = e by omega]
      omega
    have he2' : 11 ^ e = 11 * 11 ^ (e - 1) := by
      rw [← pow_succ' 11 (e - 1), show e - 1 + 1 = e by omega]
    have hPge : 121 ≤ 11 ^ (e - 1) := by
      calc 121 = 11 ^ 2 := by norm_num
        _ ≤ 11 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2u' : 2 * u = 11 * 11 ^ (e - 1) + 3 := by omega
    have hkey := OMA.sigma_add_totient_ge u
    omega

end OMA

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1.H1 :=
  OMA.H1_main
