import OMAReductions.R_oeis_a220091_R1

namespace OMA.P_oeis_a220091_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private def tinyPrimes : List ℕ := [2, 3, 5, 7]

private def isPrimeSmall (v : ℕ) : Bool :=
  decide (2 ≤ v) && tinyPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

set_option maxRecDepth 16000 in
private lemma mem_tiny_prime {p : ℕ} (hp : p ∈ tinyPrimes) : p.Prime := by
  simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrimeSmall_of_prime {d : ℕ} (hd : d.Prime) : isPrimeSmall d = true := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hd.two_le, fun p hp => ?_⟩
  by_cases hmod : d % p = 0
  · left
    rcases hd.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · have := (mem_tiny_prime hp).two_le; omega
    · exact hself
  · right; exact hmod

private def checkSmallPrimes : Bool :=
  (List.range 101).all fun d => !isPrimeSmall d || smallPrimes.contains d

set_option maxRecDepth 4000 in
private lemma checkSmallPrimes_eq : checkSmallPrimes = true := by rfl

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 100) : d ∈ smallPrimes := by
  have hchk := checkSmallPrimes_eq
  unfold checkSmallPrimes at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hf | hmem
  · rw [isPrimeSmall_of_prime hd] at hf; exact absurd hf (by decide)
  · exact hmem

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

set_option maxRecDepth 16000 in
private lemma isPrimeB_sound {v : ℕ} (hv : v ≤ 10000) (h : isPrimeB v = true) : v.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 100 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def goodQ : List ℕ := [3, 5, 7, 17, 23, 47, 103, 107, 137, 283, 313, 373, 397, 577, 593, 907]

private lemma goodQ_spec {q : ℕ} (hq : q ∈ goodQ) :
    q.Prime ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime := by
  simp only [goodQ, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨isPrimeB_sound (by omega) (by rfl), isPrimeB_sound (by omega) (by rfl), isPrimeB_sound (by omega) (by rfl)⟩

private def wits : List ℕ := [17, 3, 5, 7, 397, 593, 23, 3, 5, 7, 3, 3, 5, 3, 5, 7, 313, 3, 5, 7, 17, 23, 3, 5, 7, 3, 5, 7, 3, 5, 7, 373, 17, 47, 397, 17, 103, 907, 23, 47, 3, 5, 7, 103, 47, 107, 103, 3, 5, 7, 3, 5, 3, 5, 7, 313, 3, 5, 7, 17, 23, 103, 3, 5, 7, 107, 23, 103, 137, 17, 283, 3, 5, 7, 47, 103, 3, 3, 5, 7, 107, 23, 3, 3, 5, 3, 5, 7, 3, 5, 7, 373, 17, 23, 577, 17, 313, 103, 3, 5, 7]

private def checkAll : Bool :=
  (List.range 101).all fun k =>
    let n := 8070 + 2 * k
    let q := wits.getD k 0
    goodQ.contains q && decide (q < n - q) && isPrimeB (n - q)

set_option maxRecDepth 8000 in
private lemma chkAll : checkAll = true := by rfl

end OMA.P_oeis_a220091_R1_H1

theorem OMA.solution : OMA.R_oeis_a220091_R1.H1 := by
  intro n hle hcond
  rcases hcond with ⟨⟨m, rfl⟩, h8070⟩ | ⟨_, h18680⟩
  · have hchk := OMA.P_oeis_a220091_R1_H1.chkAll
    unfold OMA.P_oeis_a220091_R1_H1.checkAll at hchk
    rw [List.all_eq_true] at hchk
    have hk : m - 4035 < 101 := by omega
    have h := hchk (m - 4035) (List.mem_range.mpr hk)
    have hn : 8070 + 2 * (m - 4035) = m + m := by omega
    simp only [hn, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    obtain ⟨⟨hqg, hlt⟩, hpp⟩ := h
    set q := OMA.P_oeis_a220091_R1_H1.wits.getD (m - 4035) 0
    obtain ⟨hqp, hqm, hqpl⟩ := OMA.P_oeis_a220091_R1_H1.goodQ_spec hqg
    refine ⟨m + m - q, q, OMA.P_oeis_a220091_R1_H1.isPrimeB_sound (by omega) hpp, hqp, hlt, hqm, hqpl, ?_⟩
    have hmod : (m + m) % 2 = 0 := by omega
    rw [hmod]
    omega
  · omega
