import OMAReductions.R_oeis_a069482_R1

-- Step oeis-a069482.R1.H1: hypothesis H1 of reduction oeis-a069482.R1
-- Credit: @walterreade

open OMA.S_oeis_a069482

namespace OeisA069482H1

private def primes206 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrime1280 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 37, q.Prime → q ∈ smallPrimes := by decide +kernel

private lemma isPrime1280_iff (n : ℕ) (hn : n ≤ 1280) : n.Prime ↔ isPrime1280 n = true := by
  constructor
  · intro hp
    simp only [isPrime1280, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hle : n ≤ d
    · left; exact hle
    · right; intro hmod
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
      · simp [smallPrimes] at hd
      · omega
  · intro h
    simp only [isPrime1280, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with ⟨h2, hall⟩
    by_contra hnp
    have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
    have hq_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hq_lt37 : n.minFac < 37 := by nlinarith
    rcases hall n.minFac (smallPrimes_cover _ hq_lt37 hq_prime) with hle | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)

private def countP : ℕ → ℕ
  | 0 => 0
  | n + 1 => countP n + if isPrime1280 n then 1 else 0

private lemma countP_eq (n : ℕ) (hn : n ≤ 1280) : Nat.count Nat.Prime n = countP n := by
  induction n with
  | zero => simp [countP]
  | succ k ih =>
    rw [Nat.count_succ, countP, ih (by omega)]
    have hiff := isPrime1280_iff k (by omega)
    by_cases hp : k.Prime
    · simp [hp, hiff.mp hp]
    · have hf : isPrime1280 k = false := Bool.eq_false_iff.mpr (fun ht => hp (hiff.mpr ht))
      simp [hp, hf]

private def checkSeq : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, m, c, p :: ps =>
    if m == p then isPrime1280 m && checkSeq fuel (m + 1) (c + 1) ps
    else !isPrime1280 m && checkSeq fuel (m + 1) c (p :: ps)

private lemma checkSeq_sound (fuel m c : ℕ) (ps : List ℕ)
    (hcheck : checkSeq fuel m c ps = true) (hm : countP m = c) :
    ∀ k < ps.length,
      let p := ps.getD k 0
      p < m + fuel ∧ isPrime1280 p = true ∧ countP p = c + k := by
  induction fuel generalizing m c ps with
  | zero =>
    cases ps with
    | nil => intro k hk; simp at hk
    | cons _ _ => simp [checkSeq] at hcheck
  | succ fuel ih =>
    cases ps with
    | nil => intro k hk; simp at hk
    | cons p ps =>
      simp only [checkSeq] at hcheck
      by_cases hmp : m = p
      · subst hmp
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hp, hrest⟩
        have hm' : countP (m + 1) = c + 1 := by simp [countP, hm, hp]
        intro k hk
        cases k with
        | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero]
          exact ⟨by omega, hp, hm⟩
        | succ k' =>
          simp only [List.getD_cons_succ]
          have h := ih (m + 1) (c + 1) ps hrest hm' k' (by simpa using Nat.lt_of_succ_lt_succ hk)
          exact ⟨by omega, h.2.1, by omega⟩
      · have hbeq : (m == p) = false := beq_false_of_ne hmp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
        rcases hcheck with ⟨hnp, hrest⟩
        have hm' : countP (m + 1) = c := by simp [countP, hm, hnp]
        intro k hk
        have h := ih (m + 1) c (p :: ps) hrest hm' k hk
        exact ⟨by omega, h.2.1, h.2.2⟩

private lemma checkSeq_primes206 : checkSeq 1278 0 0 primes206 = true := by decide +kernel

private lemma nth_prime_eq (k : ℕ) (hk : k < 206) :
    Nat.nth Nat.Prime k = primes206.getD k 0 := by
  have hlen : primes206.length = 206 := by decide +kernel
  have h := checkSeq_sound 1278 0 0 primes206 checkSeq_primes206 rfl k (by omega)
  rcases h with ⟨hlt, hisp, hcnt⟩
  have hprime : (primes206.getD k 0).Prime := (isPrime1280_iff _ (by omega)).mpr hisp
  have hcount : Nat.count Nat.Prime (primes206.getD k 0) = k := by
    rw [countP_eq _ (by omega), hcnt, Nat.zero_add]
  calc Nat.nth Nat.Prime k = Nat.nth Nat.Prime (Nat.count Nat.Prime (primes206.getD k 0)) := by rw [hcount]
    _ = primes206.getD k 0 := Nat.nth_count hprime

private def witnesses : List (ℕ × List ℕ) :=
  [(0, []), (0, []), (0, []), (0, []), (0, []), (1, [5]), (0, []), (0, []), (2, [2, 2, 2, 2]), (3, [2, 2, 2, 3]), (0, []), (5, [2, 2, 2, 2, 3]), (4, [2, 2, 2, 3, 3]), (0, []), (6, [2, 2, 2, 3, 5]), (0, []), (8, [2, 2, 2, 3, 7]), (14, [2, 2, 2, 3, 3, 5]), (22, [2, 2, 2, 3, 3, 3, 3]), (15, [2, 2, 2, 3, 5, 5]), (16, [2, 2, 2, 2, 2, 3, 7]), (27, [2, 2, 2, 3, 5, 7]), (9, [2, 2, 2, 3, 13]), (25, [2, 2, 2, 3, 3, 11]), (65, [2, 2, 2, 3, 3, 5, 7]), (30, [2, 2, 2, 2, 2, 3, 5, 7]), (11, [2, 2, 2, 3, 17]), (36, [2, 2, 2, 3, 7, 11]), (62, [2, 2, 2, 2, 3, 5, 5, 7]), (55, [2, 2, 2, 2, 3, 5, 13]), (21, [2, 2, 2, 2, 3, 19]), (39, [2, 2, 2, 3, 5, 17]), (19, [2, 2, 2, 3, 23]), (72, [2, 2, 2, 2, 3, 11, 11]), (100, [2, 2, 2, 2, 2, 2, 2, 3, 17]), (56, [2, 2, 2, 3, 7, 19]), (68, [2, 2, 2, 3, 3, 5, 19]), (141, [2, 2, 2, 2, 2, 2, 3, 5, 17]), (127, [2, 2, 2, 3, 5, 7, 17]), (172, [2, 2, 2, 3, 3, 3, 5, 19]), (69, [2, 2, 2, 2, 3, 29]), (92, [2, 2, 2, 2, 3, 7, 23]), (24, [2, 2, 2, 2, 3, 31]), (59, [2, 2, 2, 3, 3, 31]), (204, [2, 2, 2, 3, 5, 11, 19]), (42, [2, 2, 2, 3, 5, 31])]

private def excludedList : List ℕ := [2, 3, 4, 6, 7, 10, 13, 15]

private def checkAll : Bool :=
  (List.range 44).all (fun i =>
    let m := i + 2
    if excludedList.contains m then true
    else
      let w := witnesses.getD m (0, [])
      let n := w.1
      let fs := w.2
      1 ≤ n && n < 206 &&
      fs.all (fun p => p ≤ 1280 && isPrime1280 p) &&
      fs.prod == primes206.getD n 0 ^ 2 - primes206.getD (n - 1) 0 ^ 2 &&
      fs.sum == m)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA069482H1

theorem OMA.solution : OMA.R_oeis_a069482_R1.H1 := by
  intro m hm2 hm45 hex
  have hall := OeisA069482H1.checkAll_ok
  unfold OeisA069482H1.checkAll at hall
  rw [List.all_eq_true] at hall
  have h := hall (m - 2) (List.mem_range.mpr (by omega))
  have hm_eq : m - 2 + 2 = m := by omega
  dsimp only at h
  rw [hm_eq] at h
  have hnotex : OeisA069482H1.excludedList.contains m = false := by
    rw [Bool.eq_false_iff]
    intro hmem
    rw [List.contains_eq_mem] at hmem
    apply hex
    simp only [OeisA069482H1.excludedList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [excluded, Finset.mem_insert, Finset.mem_singleton]
    exact of_decide_eq_true hmem
  rw [hnotex] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hn1, hn206⟩, hfs_p⟩, hprod⟩, hsum⟩
  set w := OeisA069482H1.witnesses.getD m (0, [])
  refine ⟨w.1, hn1, ?_⟩
  unfold sopfr a prime
  have h1 : Nat.nth Nat.Prime (w.1 + 1 - 1) = OeisA069482H1.primes206.getD w.1 0 := by
    simp only [Nat.add_sub_cancel]
    exact OeisA069482H1.nth_prime_eq w.1 hn206
  have h2 : Nat.nth Nat.Prime (w.1 - 1) = OeisA069482H1.primes206.getD (w.1 - 1) 0 :=
    OeisA069482H1.nth_prime_eq (w.1 - 1) (by omega)
  rw [h1, h2, ← hprod]
  have hperm : w.2.Perm (w.2.prod).primeFactorsList :=
    Nat.primeFactorsList_unique rfl (fun p hp => (OeisA069482H1.isPrime1280_iff p (hfs_p p hp).1).mpr (hfs_p p hp).2)
  rw [← hperm.sum_eq]
  exact hsum
