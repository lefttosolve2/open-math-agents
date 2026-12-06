import OMAReductions.R_oeis_a303934_R1

namespace OMA.P_oeis_a303934_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrime600 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 24) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma isPrime600_sound {v : ℕ} (hv : v ≤ 600) (h : isPrime600 v = true) : v.Prime := by
  simp only [isPrime600, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 24 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def isSqFree600 (v : ℕ) : Bool :=
  decide (1 ≤ v) && smallPrimes.all (fun p => decide (v % (p * p) ≠ 0))

private lemma isSqFree600_sound {v : ℕ} (hv : v ≤ 600) (h : isSqFree600 v = true) : Squarefree v := by
  simp only [isSqFree600, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hv1, hall⟩ := h
  intro x hx
  by_contra hnu
  have hx0 : x ≠ 0 := by
    rintro rfl
    rcases hx with ⟨c, hc⟩
    omega
  have hx1 : x ≠ 1 := fun h1 => hnu (by rw [h1]; exact isUnit_one)
  have hd_prime : x.minFac.Prime := Nat.minFac_prime hx1
  have hd_dvd_x : x.minFac ∣ x := Nat.minFac_dvd x
  have hd_sq_dvd : x.minFac * x.minFac ∣ v := dvd_trans (mul_dvd_mul hd_dvd_x hd_dvd_x) hx
  have hd_sq_le : x.minFac * x.minFac ≤ v := Nat.le_of_dvd (by omega) hd_sq_dvd
  have hd_le : x.minFac ≤ 24 := by nlinarith
  have hd_mem : x.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  exact hall x.minFac hd_mem (Nat.mod_eq_zero_of_dvd hd_sq_dvd)

private def checkAll : Bool :=
  (List.range 301).all fun n =>
    decide (n ≤ 1) ||
      (List.range 10).any fun k =>
        (List.range 5).any fun m =>
          let s := 2 ^ k + 5 ^ m
          decide (s + 2 ≤ 2 * n) && isSqFree600 s && isPrime600 (2 * n - s)

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a303934_R1_H1

theorem OMA.solution : OMA.R_oeis_a303934_R1.H1 := by
  intro n hle h1
  have hchk := OMA.P_oeis_a303934_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a303934_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with hle1 | ⟨k, _, m, _, ⟨hs_le, hsf_b⟩, hp_b⟩
  · omega
  · set s := 2 ^ k + 5 ^ m
    refine ⟨2 * n - s, k, m,
      OMA.P_oeis_a303934_R1_H1.isPrime600_sound (le_trans (Nat.sub_le _ _) (by omega)) hp_b,
      OMA.P_oeis_a303934_R1_H1.isSqFree600_sound (by dsimp [s] at hs_le ⊢; omega) hsf_b,
      by dsimp [s] at hs_le ⊢; omega⟩
