import OMAStatements.S_mo_321862
import Mathlib

/-!
# Proof of MO 321862: Euler's quadratic progression `n^2 - n + 41` (`1 ≤ n ≤ 40`)

Primality of all forty values `≤ 1601` is certified via a bounded trial-division predicate
(`List.range 41`) proved sound by `Nat.minFac_sq_le_self`, evaluated by kernel `decide`.
Injectivity on `[1, 40]` follows from `(a - b) * (a + b - 1) = 0` and `a, b ≥ 1`.
-/

private def isPrime41 (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range 41).all (fun k => decide (k < 2 ∨ m < k * k ∨ m % k ≠ 0))

private lemma isPrime41_sound {m : ℕ} (hm : m ≤ 1680) (h : isPrime41 m = true) : Nat.Prime m := by
  simp only [isPrime41, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨hm2, hdiv⟩ := h
  by_contra hnp
  have hm_ne1 : m ≠ 1 := by omega
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hmin_lt41 : m.minFac < 41 := by
    by_contra hge
    have h41 : 41 ≤ m.minFac := by omega
    have h1681 : 41 * 41 ≤ m.minFac ^ 2 := by nlinarith
    omega
  have hp_min : m.minFac.Prime := Nat.minFac_prime hm_ne1
  have h2_min : 2 ≤ m.minFac := hp_min.two_le
  have hdvd : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)
  rcases hdiv m.minFac hmin_lt41 with hlt2 | hgt | hnz
  · omega
  · have : m.minFac ^ 2 = m.minFac * m.minFac := sq _
    omega
  · exact hnz hdvd

private lemma forty_primes_ok :
    (List.range 41).all
        (fun n => decide (n = 0) || (isPrime41 (n ^ 2 - n + 41) && decide (n ^ 2 - n + 41 ≤ 1680))) =
      true := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn40⟩
    have hall := forty_primes_ok
    rw [List.all_eq_true] at hall
    have hbn := hall n (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbn
    rcases hbn with rfl | ⟨hp, hle⟩
    · omega
    · exact isPrime41_sound hle hp
  · intro a ha b hb hab
    have ha1 : 1 ≤ a := ha.1
    have hb1 : 1 ≤ b := hb.1
    have ha_sq : a ≤ a ^ 2 := by nlinarith
    have hb_sq : b ≤ b ^ 2 := by nlinarith
    have h1n : a ^ 2 - a + 41 + a = a ^ 2 + 41 := by omega
    have h2n : b ^ 2 - b + 41 + b = b ^ 2 + 41 := by omega
    have h1z : ((a ^ 2 - a + 41 : ℕ) : ℤ) + a = (a : ℤ) ^ 2 + 41 := by exact_mod_cast h1n
    have h2z : ((b ^ 2 - b + 41 : ℕ) : ℤ) + b = (b : ℤ) ^ 2 + 41 := by exact_mod_cast h2n
    have h3z : ((a ^ 2 - a + 41 : ℕ) : ℤ) = ((b ^ 2 - b + 41 : ℕ) : ℤ) := congrArg Nat.cast hab
    have hfac : ((a : ℤ) - b) * ((a : ℤ) + b - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with hsub | hsum
    · omega
    · omega
