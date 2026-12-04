import OMAReductions.R_oeis_a202996_R1

-- Step oeis-a202996.R1.H1: hypothesis H1 of reduction oeis-a202996.R1
-- Credit: @walterreade

namespace OeisA202996H1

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
  [7, 7, 17, 23, 19, 7, 19, 19, 11, 11, 11, 7, 19, 37, 7, 19, 23, 19, 13, 31, 29, 17, 7, 23, 29, 23, 59, 113, 19, 23, 31, 151, 19, 7, 23, 37, 73, 7, 19, 19, 41, 19, 7, 31, 53, 41, 17, 43, 11, 17, 59, 73, 19, 173, 23, 47, 19, 53, 11, 31, 19, 23, 19, 13, 19, 7, 17, 59, 23, 13, 19, 7, 7, 151, 13, 23, 89, 19, 23, 149, 43, 37, 37, 19, 23, 23, 17, 37, 19, 83, 37, 37, 23, 47]

private def certPrimes : List ℕ :=
  [239, 241, 311, 313, 599, 601, 1319, 1321, 1487, 1489, 2087, 2089, 2687, 2689, 3359, 3361, 3671, 3673, 3767, 3769, 4127, 4129, 5279, 5281, 5879, 5881, 6359, 6361, 6551, 6553, 7559, 7561, 9239, 9241, 9767, 9769, 11159, 11161, 11831, 11833, 12239, 12241, 15287, 15289, 16631, 16633, 21839, 21841, 22271, 22273, 23687, 23689, 27527, 27529, 29879, 29881, 31151, 31153, 31391, 31393, 31511, 31513, 37199, 37201, 38447, 38449, 39239, 39241, 42839, 42841, 49031, 49033, 49367, 49369, 51479, 51481, 55439, 55441, 57791, 57793, 61151, 61153, 65927, 65929, 68111, 68113, 68879, 68881, 76367, 76369, 79559, 79561, 83639, 83641, 93887, 93889, 93911, 93913, 97847, 97849, 99527, 99529, 109199, 109201, 113039, 113041, 120047, 120049, 121631, 121633, 124247, 124249, 128831, 128833, 134399, 134401, 135647, 135649, 143111, 143113, 144479, 144481, 146519, 146521, 150959, 150961, 157559, 157561, 160751, 160753, 174047, 174049, 175391, 175393, 176711, 176713, 177839, 177841, 187127, 187129, 192191, 192193, 199751, 199753, 207479, 207481, 211151, 211153, 214007, 214009, 217559, 217561, 228911, 228913, 236879, 236881, 239711, 239713, 246119, 246121, 248639, 248641, 257711, 257713, 270071, 270073, 272999, 273001, 290471, 290473]

private lemma all_prime_cons {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hps : ∀ x ∈ ps, x.Prime) :
    ∀ x ∈ p :: ps, x.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hp
  · exact hps x hx

private lemma certPrimes_prime : ∀ x ∈ certPrimes, x.Prime := by
  unfold certPrimes
  repeat refine all_prime_cons (by norm_num) ?_
  intro x hx
  cases hx

private def checkAll : Bool :=
  (List.range 94).all (fun i =>
    let n := i + 7
    let q := witnesses.getD i 0
    let p := primes100.getD (n - 1) 0
    let v1 := p ^ 2 - q ^ 2 - 1
    let v2 := p ^ 2 - q ^ 2 + 1
    q ≤ 541 && isPrime541 q && certPrimes.contains v1 && certPrimes.contains v2)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA202996H1

theorem OMA.solution : OMA.R_oeis_a202996_R1.H1 := by
  intro n h6 h100
  have hall := OeisA202996H1.checkAll_ok
  unfold OeisA202996H1.checkAll at hall
  rw [List.all_eq_true] at hall
  have hmem : n - 7 ∈ List.range 94 := List.mem_range.mpr (by omega)
  have h := hall (n - 7) hmem
  have hn_eq : n - 7 + 7 = n := by omega
  simp only [hn_eq, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h
  rcases h with ⟨⟨⟨hq541, hq_isp⟩, hv1⟩, hv2⟩
  refine ⟨OeisA202996H1.witnesses.getD (n - 7) 0, ?_, ?_, ?_⟩
  · exact (OeisA202996H1.isPrime541_iff _ hq541).mpr hq_isp
  · rw [OeisA202996H1.nth_prime_eq _ (by omega)]
    exact OeisA202996H1.certPrimes_prime _ hv1
  · rw [OeisA202996H1.nth_prime_eq _ (by omega)]
    exact OeisA202996H1.certPrimes_prime _ hv2
