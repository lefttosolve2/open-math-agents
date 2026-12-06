import OMAStatements.S_oeis_a120069
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

open OMA.S_oeis_a120069

theorem OMA.solution : type_of% @OMA.S_oeis_a120069.main := fun n hn => by
  have rat (m : ℕ) : (m + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
    have h := Nat.succ_mul_centralBinom_succ m
    rw [← succ_mul_catalan_eq_centralBinom (n := m + 1), ← succ_mul_catalan_eq_centralBinom (n := m)] at h
    exact mul_left_cancel₀ (a := m + 1) (by positivity) (by nlinarith only [h])
  have cne (m : ℕ) : catalan m ≠ 0 := fun hz => by
    have h := succ_mul_catalan_eq_centralBinom m; have := Nat.centralBinom_pos m; simp [hz] at h; omega
  have val (m : ℕ) : padicValNat 2 (catalan m) + padicValNat 2 (m + 1).factorial = m := by
    induction m with
    | zero => simp [catalan_zero]
    | succ m ih =>
      have hr := congrArg (padicValNat 2) (rat m)
      have hodd : ¬ 2 ∣ 2 * m + 1 := by omega
      have hm2 : m + 2 ≠ 0 := by omega
      have h2m1 : 2 * m + 1 ≠ 0 := by omega
      rw [padicValNat.mul hm2 (cne _), padicValNat.mul (by positivity) (cne _),
        padicValNat.mul (by decide) h2m1, padicValNat.eq_zero_of_not_dvd hodd, padicValNat.self (by decide)] at hr
      rw [Nat.factorial_succ (m + 1), padicValNat.mul hm2 (Nat.factorial_ne_zero _)]
      change padicValNat 2 (catalan (m + 1)) + (padicValNat 2 (m + 2) + padicValNat 2 (m + 1).factorial) = m + 1; omega
  have stp (m : ℕ) (hm : 1 ≤ m) : 2 * ((m : ℚ) + 2) * term (m + 1) = (2 * (m : ℚ) + 1) * term m := by
    have h : (((m + 2) * catalan (m + 1) : ℕ) : ℚ) = ((2 * (2 * m + 1) * catalan m : ℕ) : ℚ) := congrArg Nat.cast (rat m)
    push_cast at h; simp only [term, Nat.add_sub_cancel]
    rw [show (4 : ℚ) ^ m = 4 ^ (m - 1) * 4 by rw [← pow_succ]; congr 1; omega]; field_simp; linear_combination 2 * h
  have tel : partialSum n = 4 - (2 * (n : ℚ) + 1) * term n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [partialSum, term, catalan_one]
    | succ m hm ih =>
      rw [partialSum, Finset.sum_range_succ]; change partialSum m + term (m + 1) = _; rw [ih]; push_cast; linear_combination stp m hm
  have denf (m e : ℕ) (hm : Odd m) : ((m : ℚ) / 2 ^ e).den = 2 ^ e :=
    Int.ofNat_inj.mp <| by simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat] using
      Rat.den_div_eq_of_coprime (a := (m : ℤ)) (b := ((2 ^ e : ℕ) : ℤ)) (by positivity) (by simpa using hm.coprime_two_right.pow_right e)
  obtain ⟨k, m, hm, hc⟩ := Nat.exists_eq_two_pow_mul_odd (cne n)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hv := val n
  rw [hc, padicValNat.mul (by positivity) hm0, padicValNat.pow, padicValNat.self (by decide),
    padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ m by obtain ⟨t, h⟩ := hm; omega), mul_one, add_zero] at hv
  let e := 2 * (n - 1) - k
  have hbd : k ≤ 2 * (n - 1) := by
    by_cases h : n = 1
    · subst n; norm_num [Nat.factorial, padicValNat.self] at hv; omega
    · omega
  have ht : term n = (m : ℚ) / 2 ^ e := by
    unfold term; rw [hc]; push_cast
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (n - 1) = k + e by dsimp [e]; omega, pow_add]; field_simp
  have hp : (partialSum n).den = 2 ^ e := by
    rw [tel, ht, show (4 : ℚ) = ((4 : ℕ) : ℚ) from rfl, Rat.natCast_sub_den,
      show (2 * (n : ℚ) + 1) * ((m : ℚ) / 2 ^ e) = (((2 * n + 1) * m : ℕ) : ℚ) / 2 ^ e by push_cast; ring]
    exact denf _ _ ((show Odd (2 * n + 1) from ⟨n, rfl⟩).mul hm)
  exact ⟨by rw [hp, ht, denf m e hm], by
    rw [hp, show a283208 n = n + padicValNat 2 (n + 1).factorial by unfold a283208; rw [padicValNat_factorial (b := Nat.log 2 (n + 1) + 1) (by omega)]]
    congr 1; dsimp [e]; omega⟩
