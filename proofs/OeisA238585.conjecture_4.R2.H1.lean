import OMAReductions.R_OeisA238585_conjecture_4_R2

-- Step OeisA238585.conjecture_4.R2.H1: hypothesis H1 of reduction OeisA238585.conjecture_4.R2
-- Credit: @walterreade

namespace OeisA238585C4H1

private def primes100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

private def isPrime541 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13, 17, 19, 23].all (fun d => n ≤ d || n % d != 0)

private lemma isPrime541_iff (n : ℕ) (hn : n ≤ 541) : n.Prime ↔ isPrime541 n = true := by
  constructor
  · intro hp
    simp only [isPrime541, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_false_iff_not]
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hle : n ≤ d
    · left; exact hle
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · simp at hd
      · omega
  · intro h
    simp only [isPrime541, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_false_iff_not] at h
    rcases h with ⟨h2, hall⟩
    by_contra hnp
    have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
    have hq_sq : n.minFac * n.minFac ≤ n := by
      have h1 := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using h1
    have hq_le : n.minFac ≤ 23 := by nlinarith
    have hq_mem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by
      have hq2 := hq_prime.two_le
      interval_cases hq : n.minFac <;> first | decide | exact absurd hq_prime (by decide)
    rcases hall n.minFac hq_mem with hle | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)

private def countP : ℕ → ℕ
  | 0 => 0
  | n + 1 => countP n + if isPrime541 n then 1 else 0

private lemma countP_eq (n : ℕ) (hn : n ≤ 542) : Nat.count Nat.Prime n = countP n := by
  induction n with
  | zero => simp [countP]
  | succ k ih =>
    rw [Nat.count_succ, countP, ih (by omega)]
    have hiff := isPrime541_iff k (by omega)
    by_cases hp : k.Prime
    · simp [hp, hiff.mp hp]
    · have hf : isPrime541 k = false := Bool.eq_false_iff.mpr (fun ht => hp (hiff.mpr ht))
      simp [hp, hf]

private def checkSeq : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, m, c, p :: ps =>
    if m == p then isPrime541 m && checkSeq fuel (m + 1) (c + 1) ps
    else !isPrime541 m && checkSeq fuel (m + 1) c (p :: ps)

private lemma checkSeq_sound (fuel m c : ℕ) (ps : List ℕ)
    (hcheck : checkSeq fuel m c ps = true)
    (hm : countP m = c) :
    ∀ k < ps.length,
      let p := ps.getD k 0
      p < m + fuel ∧ isPrime541 p = true ∧ countP p = c + k := by
  induction fuel generalizing m c ps with
  | zero =>
    cases ps with
    | nil => intro k hk; simp at hk
    | cons p ps => simp [checkSeq] at hcheck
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
          rcases h with ⟨h1, h2, h3⟩
          exact ⟨by omega, h2, by omega⟩
      · have hbeq : (m == p) = false := beq_false_of_ne hmp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
        rcases hcheck with ⟨hnp, hrest⟩
        have hm' : countP (m + 1) = c := by simp [countP, hm, hnp]
        intro k hk
        have h := ih (m + 1) c (p :: ps) hrest hm' k hk
        rcases h with ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, h3⟩

private lemma checkSeq_primes100 : checkSeq 542 0 0 primes100 = true := by decide +kernel

private lemma nth_prime_eq (k : ℕ) (hk : k < 100) :
    Nat.nth Nat.Prime k = primes100.getD k 0 := by
  have hlen : primes100.length = 100 := by decide
  have h := checkSeq_sound 542 0 0 primes100 checkSeq_primes100 rfl k (by omega)
  rcases h with ⟨hlt, hisp, hcnt⟩
  have hprime : (primes100.getD k 0).Prime := (isPrime541_iff _ (by omega)).mpr hisp
  have hcount : Nat.count Nat.Prime (primes100.getD k 0) = k := by
    rw [countP_eq _ (by omega), hcnt, Nat.zero_add]
  calc Nat.nth Nat.Prime k = Nat.nth Nat.Prime (Nat.count Nat.Prime (primes100.getD k 0)) := by rw [hcount]
    _ = primes100.getD k 0 := Nat.nth_count hprime


private def witnesses : List ℕ :=
  [2, 3, 2, 3, 2, 3, 5, 3, 2, 3, 2, 3, 3, 5, 3, 2, 5, 3, 2, 3, 5, 2, 3, 2, 3, 2, 7, 2, 3, 5, 5, 7, 3, 3, 2, 3, 3, 5, 5, 3, 2, 11, 5, 5, 2, 3, 2, 3, 5, 13, 3, 3, 3, 5, 3, 2, 5, 23, 7, 2, 3, 2, 11, 3, 5, 3, 2, 3, 13, 3, 3, 2, 3, 5, 2, 7, 5, 5, 5, 5, 3, 2, 3, 5, 2, 3, 2, 5, 5, 2, 5, 2, 3, 5, 13, 7, 3]

private def isPrime600 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13, 17, 19, 23].all (fun d => n ≤ d || n % d != 0)

private lemma isPrime600_sound (n : ℕ) (hn : n ≤ 575) (h : isPrime600 n = true) : n.Prime := by
  simp only [isPrime600, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_false_iff_not] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    have h1 := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using h1
  have hq_le : n.minFac ≤ 23 := by nlinarith
  have hq_mem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by
    have hq2 := hq_prime.two_le
    interval_cases hq : n.minFac <;> first | decide | exact absurd hq_prime (by decide)
  rcases hall n.minFac hq_mem with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)

private def checkAll : Bool :=
  (List.range 97).all (fun i =>
    let n := i + 4
    let p := witnesses.getD i 0
    let v := primes100.getD (p - 1) 0 + primes100.getD (n - 1) 0 + 1
    p < n && p ≤ 541 && isPrime541 p && v ≤ 575 && isPrime600 v)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA238585C4H1

theorem OMA.solution : OMA.R_OeisA238585_conjecture_4_R2.H1 := by
  intro n h4 h100
  have hall := OeisA238585C4H1.checkAll_ok
  unfold OeisA238585C4H1.checkAll at hall
  rw [List.all_eq_true] at hall
  have hmem : n - 4 ∈ List.range 97 := List.mem_range.mpr (by omega)
  have h := hall (n - 4) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hpn, hp541⟩, hp_isp⟩, hv575⟩, hv_isp⟩
  have hn_eq : n - 4 + 4 = n := by omega
  rw [hn_eq] at hpn hv575 hv_isp
  refine ⟨OeisA238585C4H1.witnesses.getD (n - 4) 0, hpn, ?_, ?_⟩
  · exact (OeisA238585C4H1.isPrime541_iff _ hp541).mpr hp_isp
  · rw [OeisA238585C4H1.nth_prime_eq _ (by omega), OeisA238585C4H1.nth_prime_eq _ (by omega)]
    exact OeisA238585C4H1.isPrime600_sound _ hv575 hv_isp
