import OMAReductions.R_oeis_a343564_R1

namespace OMA.P_oeis_a343564_R1_H1

open OMA.S_oeis_a343564

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13]

private def isPrime240 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 15) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma mem_smallPrimes_prime {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

private lemma isPrime240_iff {v : ℕ} (hv : v ≤ 240) : isPrime240 v = true ↔ v.Prime := by
  constructor
  · intro h
    simp only [isPrime240, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true] at h
    obtain ⟨hv2, hall⟩ := h
    by_contra hnp
    have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
    have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
      rw [heq] at hd_prime; exact hnp hd_prime)
    have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
    have hd_le : v.minFac ≤ 15 := by nlinarith
    have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
    rcases hall v.minFac hd_mem with heq | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)
  · intro hv_p
    simp only [isPrime240, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true]
    refine ⟨hv_p.two_le, fun p hp => ?_⟩
    by_cases hmod : v % p = 0
    · left
      have hdvd : p ∣ v := Nat.dvd_of_mod_eq_zero hmod
      rcases hv_p.eq_one_or_self_of_dvd p hdvd with h1 | hself
      · have := (mem_smallPrimes_prime hp).two_le; omega
      · exact hself
    · right; exact hmod

private def aFast (n : ℕ) : ℕ :=
  (((List.range (2 * n)).filter (fun p => isPrime240 p && isPrime240 (2 * n - p))).map
    (fun p => (2 * n) % p)).sum

private lemma a_eq_aFast {n : ℕ} (hn : n ≤ 120) : a n = aFast n := by
  unfold a aFast
  have hnodup : ((List.range (2 * n)).filter
      (fun p => isPrime240 p && isPrime240 (2 * n - p))).Nodup :=
    (List.nodup_range).filter _
  have hset : ((List.range (2 * n)).filter
      (fun p => isPrime240 p && isPrime240 (2 * n - p))).toFinset =
      (Finset.range (2 * n)).filter (fun p => p.Prime ∧ (2 * n - p).Prime) := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp1, hp2⟩
      exact ⟨hlt, (isPrime240_iff (by omega)).mp hp1, (isPrime240_iff (by omega)).mp hp2⟩
    · rintro ⟨hlt, hp1, hp2⟩
      exact ⟨hlt, (isPrime240_iff (by omega)).mpr hp1, (isPrime240_iff (by omega)).mpr hp2⟩
  rw [← hset, List.sum_toFinset _ hnodup]

private def excList : List ℕ := [1, 2, 3, 5, 7, 11, 19, 31]

private def checkAll : Bool :=
  (List.range 121).all fun n =>
    decide (n = 0) || decide (decide (aFast n ≤ n) = excList.contains n)

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a343564_R1_H1

theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  intro n hle h1
  have hchk := OMA.P_oeis_a343564_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a343564_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h0 | heq
  · omega
  · rw [OMA.P_oeis_a343564_R1_H1.a_eq_aFast hle]
    have hiff : OMA.P_oeis_a343564_R1_H1.aFast n ≤ n ↔ n ∈ OMA.P_oeis_a343564_R1_H1.excList := by
      rw [← decide_eq_true_eq (p := OMA.P_oeis_a343564_R1_H1.aFast n ≤ n), heq, List.contains_eq_mem, decide_eq_true_eq]
    rw [hiff]
    simp [OMA.P_oeis_a343564_R1_H1.excList]
