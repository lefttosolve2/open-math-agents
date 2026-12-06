import OMAStatements.S_oeis_a007223
import Mathlib.Tactic

namespace OMA.P_oeis_a007223
open OMA.S_oeis_a007223

private lemma sci (n : ℕ) (hn : 1 ≤ n) : ∑ k ∈ Finset.Icc 1 (n - 1), catalan k * catalan (n - k) + 2 * catalan n = catalan (n + 1) := by
  have hs := catalan_succ n
  rw [Fin.sum_univ_eq_sum_range (fun k => catalan k * catalan (n - k)) (n + 1)] at hs
  have hp : ∑ k ∈ Finset.range (n + 1), catalan k * catalan (n - k) = (∑ k ∈ Finset.Icc 1 (n - 1), catalan k * catalan (n - k)) + 2 * catalan n := by
    rw [Finset.sum_range_succ, Nat.sub_self, catalan_zero, mul_one]
    cases n with
    | zero => omega
    | succ m =>
      rw [Finset.sum_range_succ', Nat.sub_zero, catalan_zero, one_mul]
      have hsub : ∑ k ∈ Finset.range m, catalan (k + 1) * catalan (m + 1 - (k + 1)) = ∑ k ∈ Finset.Icc 1 m, catalan k * catalan (m + 1 - k) := by
        apply Finset.sum_bij (fun k _ => k + 1)
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro _ _ _ _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [show m + 1 - 1 = m by omega, hsub]; ring
  omega

private lemma ctm (n : ℕ) (hn : 1 ≤ n) : 2 * (Nat.choose (2 * n) (n + 2) : ℚ) = (n : ℚ) * ((catalan (n + 1) : ℚ) - 2 * (catalan n : ℚ)) := by
  have hc1 : ((n + 1 : ℕ) : ℚ) * (catalan n : ℚ) = (Nat.choose (2 * n) n : ℚ) := by
    exact_mod_cast (show (n + 1) * catalan n = Nat.choose (2 * n) n by
      rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n), Nat.centralBinom_eq_two_mul_choose])
  have hc2 : ((n + 2 : ℕ) : ℚ) * (catalan (n + 1) : ℚ) = (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) := by
    exact_mod_cast (show (n + 2) * catalan (n + 1) = Nat.choose (2 * (n + 1)) (n + 1) by
      rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom (n + 1)), Nat.centralBinom_eq_two_mul_choose])
  have hr1 : ((n + 1 : ℕ) : ℚ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) = 2 * ((2 * n + 1 : ℕ) : ℚ) * (Nat.choose (2 * n) n : ℚ) := by
    have hnat : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
      have hcb := Nat.succ_mul_centralBinom_succ n
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hcb; linarith
    exact_mod_cast hnat
  have hr2 : ((n + 2 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) * (Nat.choose (2 * n) (n + 2) : ℚ) = (n : ℚ) * ((n - 1 : ℕ) : ℚ) * (Nat.choose (2 * n) n : ℚ) := by
    have hnat : (n + 2) * (n + 1) * Nat.choose (2 * n) (n + 2) = n * (n - 1) * Nat.choose (2 * n) n := by
      have h1 := Nat.choose_succ_right_eq (2 * n) n; have h2 := Nat.choose_succ_right_eq (2 * n) (n + 1)
      rw [show 2 * n - n = n by omega] at h1; rw [show 2 * n - (n + 1) = n - 1 by omega] at h2; nlinarith
    exact_mod_cast hnat
  have hnz1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnz2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 by rw [Nat.cast_sub hn]; simp] at hr2
  push_cast at hc1 hc2 hr1 hr2 hnz1 hnz2 ⊢
  have hcat1 : (catalan n : ℚ) = (Nat.choose (2 * n) n : ℚ) / ((n : ℚ) + 1) := by field_simp; linarith
  have hcat2 : (catalan (n + 1) : ℚ) = 2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ) / (((n : ℚ) + 2) * ((n : ℚ) + 1)) := by
    have hp : (catalan (n + 1) : ℚ) * (((n : ℚ) + 2) * ((n : ℚ) + 1)) = 2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ) := by
      calc (catalan (n + 1) : ℚ) * (((n : ℚ) + 2) * ((n : ℚ) + 1)) = ((n : ℚ) + 1) * (((n : ℚ) + 2) * (catalan (n + 1) : ℚ)) := by ring
        _ = ((n : ℚ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) := by rw [hc2]
        _ = _ := hr1
    field_simp; linarith
  have hch : (Nat.choose (2 * n) (n + 2) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * (Nat.choose (2 * n) n : ℚ) / (((n : ℚ) + 2) * ((n : ℚ) + 1)) := by field_simp; linarith
  rw [hcat1, hcat2, hch]; field_simp; ring

private lemma ceh (m : ℕ) (hm : 1 ≤ m) : (Nat.choose (2 * m) (m + 1) : ℚ) = (m : ℚ) * (catalan m : ℚ) := by
  have hc : (m + 1) * catalan m = Nat.choose (2 * m) m := by
    rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom m), Nat.centralBinom_eq_two_mul_choose]
  have h1 := Nat.choose_succ_right_eq (2 * m) m; rw [show 2 * m - m = m by omega] at h1
  exact_mod_cast Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 1) (by nlinarith : Nat.choose (2 * m) (m + 1) * (m + 1) = (m * catalan m) * (m + 1))

private lemma gat (n : ℕ) : Nat.gcd (n + 2) n = if 2 ∣ n then 2 else 1 := by
  rw [show Nat.gcd (n + 2) n = Nat.gcd 2 n by rw [Nat.gcd_comm, add_comm, Nat.gcd_add_self_right, Nat.gcd_comm]]
  by_cases h2 : 2 ∣ n; · rw [if_pos h2, Nat.gcd_eq_left h2]
  · rw [if_neg h2]; exact Nat.prime_two.coprime_iff_not_dvd.mpr h2

private lemma sol : type_of% @main := fun n hn => by
  unfold a007223 catalanConj; rw [gat]
  have hsc : ∑ k ∈ Finset.Icc 1 (n - 1), (catalan k : ℚ) * (catalan (n - k) : ℚ) = (catalan (n + 1) : ℚ) - 2 * (catalan n : ℚ) := by
    have hnat : ((∑ k ∈ Finset.Icc 1 (n - 1), catalan k * catalan (n - k) + 2 * catalan n : ℕ) : ℚ) = (catalan (n + 1) : ℚ) := by exact_mod_cast sci n hn
    push_cast at hnat; linarith
  rw [hsc]; have hnz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hch := ctm n hn
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, if_pos h2, show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [Nat.totient_one, Nat.totient_two, Nat.div_one, Nat.cast_one, one_mul]
    rcases h2 with ⟨m, rfl⟩; have hm : 1 ≤ m := by omega
    rw [show 2 * (2 * m) / 2 = 2 * m by omega, show (2 * m + 2) / 2 = m + 1 by omega, show 2 * m / 2 = m by omega, ceh m hm]
    have hnz2 : (2 * m : ℚ) ≠ 0 := by exact_mod_cast (show 2 * m ≠ 0 by omega)
    field_simp at hch ⊢; push_cast at hch ⊢; linarith
  · rw [if_neg h2, if_neg h2, add_zero, show (1 : ℕ).divisors = {1} by decide, Finset.sum_singleton]
    simp only [Nat.totient_one, Nat.div_one, Nat.cast_one, one_mul]; field_simp; linarith

end OMA.P_oeis_a007223

theorem OMA.solution : type_of% @OMA.S_oeis_a007223.main := OMA.P_oeis_a007223.sol
