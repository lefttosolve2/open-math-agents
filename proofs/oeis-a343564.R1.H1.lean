import OMAReductions.R_oeis_a343564_R1

-- Step oeis-a343564.R1.H1: hypothesis H1 of reduction oeis-a343564.R1
-- Credit: @green-notes

open OMA.S_oeis_a343564

private def isPrimeSmall (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 15).all fun i => decide (p ≤ i + 2 ∨ ¬ (i + 2 ∣ p))

private lemma prime_iff_isPrimeSmall {p : ℕ} (hp : p < 256) :
    p.Prime ↔ isPrimeSmall p = true := by
  unfold isPrimeSmall
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro hprime
    refine ⟨hprime.two_le, fun i _ => ?_⟩
    by_cases hle : p ≤ i + 2
    · exact Or.inl hle
    · right
      intro hdvd
      rcases hprime.eq_one_or_self_of_dvd (i + 2) hdvd with h1 | heq
      · omega
      · omega
  · rintro ⟨h2, hall⟩
    rw [Nat.prime_def_lt']
    refine ⟨h2, fun d hd2 hdlt hdvd => ?_⟩
    by_cases hd16 : d ≤ 16
    · have hmem : d - 2 ∈ List.range 15 := by rw [List.mem_range]; omega
      have hc := hall (d - 2) hmem
      have hdeq : d - 2 + 2 = d := by omega
      rw [hdeq] at hc
      rcases hc with hle | hnd
      · omega
      · exact hnd hdvd
    · obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by nlinarith
      have hk16 : k ≤ 16 := by nlinarith
      have hklt : k < p := by nlinarith
      have hkdvd : k ∣ p := ⟨d, by rw [hk, mul_comm]⟩
      have hmem : k - 2 ∈ List.range 15 := by rw [List.mem_range]; omega
      have hc := hall (k - 2) hmem
      have hkeq : k - 2 + 2 = k := by omega
      rw [hkeq] at hc
      rcases hc with hle | hnd
      · omega
      · exact hnd hkdvd

private def aFast (n : ℕ) : ℕ :=
  (((List.range (2 * n)).filter fun p => isPrimeSmall p && isPrimeSmall (2 * n - p)).map
    (fun p => (2 * n) % p)).sum

private lemma a_eq_aFast {n : ℕ} (hn : n ≤ 120) : a n = aFast n := by
  unfold a aFast
  have hnodup : ((List.range (2 * n)).filter fun p => isPrimeSmall p && isPrimeSmall (2 * n - p)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hset : (Finset.range (2 * n)).filter (fun p => p.Prime ∧ (2 * n - p).Prime) =
      ((List.range (2 * n)).filter fun p => isPrimeSmall p && isPrimeSmall (2 * n - p)).toFinset := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
      List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨hlt, hp, hq⟩
      refine ⟨hlt, (prime_iff_isPrimeSmall (by omega)).mp hp,
        (prime_iff_isPrimeSmall (by omega)).mp hq⟩
    · rintro ⟨hlt, hp, hq⟩
      refine ⟨hlt, (prime_iff_isPrimeSmall (by omega)).mpr hp,
        (prime_iff_isPrimeSmall (by omega)).mpr hq⟩
  rw [hset, List.sum_toFinset _ hnodup]

private def excList : List ℕ := [1, 2, 3, 5, 7, 11, 19, 31]

private def okN (n : ℕ) : Bool :=
  decide (aFast n ≤ n) == decide (n ∈ excList)

private lemma okN_1 : (List.range 60).all (fun i => okN (i + 1)) = true := by decide
private lemma okN_2 : (List.range 60).all (fun i => okN (i + 61)) = true := by decide

theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  intro n hle h1
  have hok : okN n = true := by
    by_cases hmid : n < 61
    · have h := okN_1
      rw [List.all_eq_true] at h
      have hmem : n - 1 ∈ List.range 60 := by rw [List.mem_range]; omega
      simpa [show n - 1 + 1 = n by omega] using h (n - 1) hmem
    · have h := okN_2
      rw [List.all_eq_true] at h
      have hmem : n - 61 ∈ List.range 60 := by rw [List.mem_range]; omega
      simpa [show n - 61 + 61 = n by omega] using h (n - 61) hmem
  rw [a_eq_aFast hle]
  simp only [okN, beq_iff_eq, decide_eq_decide] at hok
  rw [hok]
  simp [excList]
