import OMAReductions.R_oeis_a027697_R2

-- Step oeis-a027697.R2.H1: hypothesis H1 of reduction oeis-a027697.R2
-- Credit: @walterreade

open OMA.S_oeis_a027697

namespace OeisA027697H1

private def odiousList : List ℕ :=
  [2, 7, 11, 13, 19, 31, 37, 41, 47, 59, 61, 67, 73, 79, 97, 103, 107, 109, 127, 131, 137, 151, 157, 167, 173, 179, 181, 191, 193, 199]

private def evilList : List ℕ :=
  [3, 5, 17, 23, 29, 43, 53, 71, 83, 89, 101, 113, 139, 149, 163, 197, 257, 263, 269, 277, 281, 293, 311, 317, 337, 347, 349, 353, 359, 373]

private def isPrime541 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13, 17, 19, 23].all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 24, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel

private lemma isPrime541_iff (n : ℕ) (hn : n ≤ 541) : n.Prime ↔ isPrime541 n = true := by
  constructor
  · intro hp
    simp only [isPrime541, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hle : n ≤ d
    · left; exact hle
    · right; intro hmod
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
      · simp at hd
      · omega
  · intro h
    simp only [isPrime541, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with ⟨h2, hall⟩
    by_contra hnp
    have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
    have hq_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hq_lt24 : n.minFac < 24 := by nlinarith
    rcases hall n.minFac (smallPrimes_cover _ hq_lt24 hq_prime) with hle | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)

private def isOdB (n : ℕ) : Bool := isPrime541 n && (s2 n % 2 == 1)
private def isEvB (n : ℕ) : Bool := isPrime541 n && (s2 n % 2 == 0)

private lemma isOdB_iff (n : ℕ) (hn : n ≤ 541) : (n.Prime ∧ Odd (s2 n)) ↔ isOdB n = true := by
  simp only [isOdB, Bool.and_eq_true, beq_iff_eq, Nat.odd_iff, ← isPrime541_iff n hn]

private lemma isEvB_iff (n : ℕ) (hn : n ≤ 541) : (n.Prime ∧ Even (s2 n)) ↔ isEvB n = true := by
  simp only [isEvB, Bool.and_eq_true, beq_iff_eq, Nat.even_iff, ← isPrime541_iff n hn]

private def countB (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countB f n + if f n then 1 else 0

private lemma count_eq_countB (P : ℕ → Prop) [DecidablePred P] (f : ℕ → Bool)
    (hiff : ∀ k ≤ 541, P k ↔ f k = true) (n : ℕ) (hn : n ≤ 542) :
    Nat.count P n = countB f n := by
  induction n with
  | zero => simp [countB]
  | succ k ih =>
    rw [Nat.count_succ, countB, ih (by omega)]
    by_cases hp : P k
    · simp [hp, (hiff k (by omega)).mp hp]
    · have hf : f k = false := Bool.eq_false_iff.mpr (fun ht => hp ((hiff k (by omega)).mpr ht))
      simp [hp, hf]

private def checkSeq (f : ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, m, c, p :: ps =>
    if m == p then f m && checkSeq f fuel (m + 1) (c + 1) ps
    else !f m && checkSeq f fuel (m + 1) c (p :: ps)

private lemma checkSeq_sound (f : ℕ → Bool) (fuel m c : ℕ) (ps : List ℕ)
    (hcheck : checkSeq f fuel m c ps = true) (hm : countB f m = c) :
    ∀ k < ps.length,
      let p := ps.getD k 0
      p < m + fuel ∧ f p = true ∧ countB f p = c + k := by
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
        have hm' : countB f (m + 1) = c + 1 := by simp [countB, hm, hp]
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
        have hm' : countB f (m + 1) = c := by simp [countB, hm, hnp]
        intro k hk
        have h := ih (m + 1) c (p :: ps) hrest hm' k hk
        exact ⟨by omega, h.2.1, h.2.2⟩

private lemma check_od : checkSeq isOdB 542 0 0 odiousList = true := by decide +kernel
private lemma check_ev : checkSeq isEvB 542 0 0 evilList = true := by decide +kernel

private lemma odious_eq (n : ℕ) (h1 : 1 ≤ n) (h30 : n ≤ 30) :
    odious n = odiousList.getD (n - 1) 0 := by
  unfold odious
  have hlen : odiousList.length = 30 := by decide
  have h := checkSeq_sound isOdB 542 0 0 odiousList check_od rfl (n - 1) (by omega)
  rcases h with ⟨hlt, hok, hcnt⟩
  have hp : (odiousList.getD (n - 1) 0).Prime ∧ Odd (s2 (odiousList.getD (n - 1) 0)) :=
    (isOdB_iff _ (by omega)).mpr hok
  have hc : Nat.count (fun p => p.Prime ∧ Odd (s2 p)) (odiousList.getD (n - 1) 0) = n - 1 := by
    rw [count_eq_countB _ isOdB isOdB_iff _ (by omega), hcnt, Nat.zero_add]
  calc Nat.nth (fun p => p.Prime ∧ Odd (s2 p)) (n - 1)
      = Nat.nth (fun p => p.Prime ∧ Odd (s2 p)) (Nat.count (fun p => p.Prime ∧ Odd (s2 p)) (odiousList.getD (n - 1) 0)) := by rw [hc]
    _ = odiousList.getD (n - 1) 0 := Nat.nth_count hp

private lemma evil_eq (n : ℕ) (h1 : 1 ≤ n) (h30 : n ≤ 30) :
    evil n = evilList.getD (n - 1) 0 := by
  unfold evil
  have hlen : evilList.length = 30 := by decide
  have h := checkSeq_sound isEvB 542 0 0 evilList check_ev rfl (n - 1) (by omega)
  rcases h with ⟨hlt, hok, hcnt⟩
  have hp : (evilList.getD (n - 1) 0).Prime ∧ Even (s2 (evilList.getD (n - 1) 0)) :=
    (isEvB_iff _ (by omega)).mpr hok
  have hc : Nat.count (fun p => p.Prime ∧ Even (s2 p)) (evilList.getD (n - 1) 0) = n - 1 := by
    rw [count_eq_countB _ isEvB isEvB_iff _ (by omega), hcnt, Nat.zero_add]
  calc Nat.nth (fun p => p.Prime ∧ Even (s2 p)) (n - 1)
      = Nat.nth (fun p => p.Prime ∧ Even (s2 p)) (Nat.count (fun p => p.Prime ∧ Even (s2 p)) (evilList.getD (n - 1) 0)) := by rw [hc]
    _ = evilList.getD (n - 1) 0 := Nat.nth_count hp

private lemma cmp_ok :
    (List.range 30).all (fun i => i == 1 || odiousList.getD i 0 < evilList.getD i 0) = true := by decide +kernel

end OeisA027697H1

theorem OMA.solution : OMA.R_oeis_a027697_R2.H1 := by
  intro n hle h1 hne2
  rw [OeisA027697H1.odious_eq n h1 hle, OeisA027697H1.evil_eq n h1 hle]
  have h := List.all_eq_true.mp OeisA027697H1.cmp_ok (n - 1) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h1' | hlt
  · omega
  · exact hlt
