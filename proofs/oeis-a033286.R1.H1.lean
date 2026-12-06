import OMAReductions.R_oeis_a033286_R1
import Mathlib

/-!
# Proof of oeis-a033286.R1.H1

Verifies for every `3070 ≤ n ≤ 3300` an explicit representation
`n = π(p)*p + π(q)*q + π(r)*r + π(s)*s` with primes `p, q, r, s < 115` via kernel-`rfl`
prime counting table and witness blocks (zero `native_decide`).
-/

namespace OEIS_A033286_H1

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else if n < (d + 2) * (d + 2) then true
    else if n % (d + 2) = 0 then false
    else noDiv6 n (d + 6) fuel

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt1 hdvd1 hlt2 hdvd2
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro k hdk hk6 hk2 hdkn
      rcases eq_or_lt_of_le hdk with rfl | hkgt
      · exact hdvd1 (Nat.mod_eq_zero_of_dvd hdkn)
      · have hkge : d + 2 ≤ k := by omega
        have hkge' : (d + 2) * (d + 2) ≤ k * k := Nat.mul_le_mul hkge hkge
        omega
    · intro k hdk hk6 hk2 hdkn
      rcases eq_or_lt_of_le hdk with rfl | hkgt
      · exact hdvd1 (Nat.mod_eq_zero_of_dvd hdkn)
      · have hkge : d + 2 ≤ k := by omega
        rcases eq_or_lt_of_le hkge with heq | hkgt2
        · rw [← heq] at hdkn
          exact hdvd2 (Nat.mod_eq_zero_of_dvd hdkn)
        · have hkge6 : d + 6 ≤ k := by omega
          exact ih (d + 6) (by omega) (by omega) h k hkge6 hk6 hk2 hdkn

private theorem noDiv6_complete_aux (n d fuel : ℕ) (hp : n.Prime) (hn5 : 5 ≤ n)
    (hd : 5 ≤ d) (hd6 : d % 6 = 5) (hdn : d ≤ n) (hfuel : n < d + 6 * fuel) :
    noDiv6 n d fuel = true := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    unfold noDiv6
    split_ifs with hlt1 hdvd1 hlt2 hdvd2
    · rfl
    · exfalso
      have hdvdn : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd1
      rcases hp.eq_one_or_self_of_dvd d hdvdn with hd1 | hdn_eq
      · omega
      · rw [hdn_eq] at hlt1; nlinarith
    · rfl
    · exfalso
      have hdvdn : (d + 2) ∣ n := Nat.dvd_of_mod_eq_zero hdvd2
      rcases hp.eq_one_or_self_of_dvd (d + 2) hdvdn with hd1 | hdn_eq
      · omega
      · rw [hdn_eq] at hlt2; nlinarith
    · have hdsq2 : (d + 2) * (d + 2) ≤ n := by omega
      have hdn' : d + 6 ≤ n := by nlinarith
      exact ih (d + 6) (by omega) (by omega) hdn' (by omega)

private def isPrimeSmall (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 n)

private theorem isPrimeSmall_iff (n : ℕ) : isPrimeSmall n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeSmall, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
    · exact Nat.prime_two
    · exact Nat.prime_three
    · by_contra hnp
      have hm := Nat.minFac_prime (by omega : n ≠ 1)
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hm_n2 : n.minFac % 2 ≠ 0 := by
        intro h; have := Nat.dvd_of_mod_eq_zero h
        rcases hm.eq_one_or_self_of_dvd 2 this with h1 | h2; omega
        have := h2 ▸ hm_dvd; omega
      have hm_n3 : n.minFac % 3 ≠ 0 := by
        intro h; have := Nat.dvd_of_mod_eq_zero h
        rcases hm.eq_one_or_self_of_dvd 3 this with h1 | h3; omega
        have := h3 ▸ hm_dvd; omega
      have hm5 : 5 ≤ n.minFac := by have := hm.two_le; omega
      have hm6 : n.minFac % 6 = 1 ∨ n.minFac % 6 = 5 := by omega
      exact noDiv6_sound n 5 n (by omega) (by omega) hnd n.minFac hm5 hm6 (by nlinarith) hm_dvd
  · intro hp
    simp only [isPrimeSmall, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    rcases eq_or_ne n 2 with rfl | hn2
    · left; left; rfl
    · rcases eq_or_ne n 3 with rfl | hn3
      · left; right; rfl
      · right
        have hnd2 : ¬ 2 ∣ n := fun h => by rcases hp.eq_one_or_self_of_dvd 2 h with _ | _ <;> omega
        have hnd3 : ¬ 3 ∣ n := fun h => by rcases hp.eq_one_or_self_of_dvd 3 h with _ | _ <;> omega
        have hn_m2 : n % 2 = 1 := by have h := mt Nat.dvd_of_mod_eq_zero hnd2; omega
        have hn_m3 : n % 3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnd3
        have hn5 : 5 ≤ n := by have := hp.two_le; omega
        exact ⟨⟨⟨hn5, hn_m2⟩, hn_m3⟩, noDiv6_complete_aux n 5 n hp hn5 (by omega) (by omega) hn5 (by omega)⟩

private def piTbl : List ℕ := [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30]

private def checkPi : Bool :=
  (List.range 115).all fun i =>
    if i = 0 then decide (piTbl.getD 0 0 = 0)
    else decide (piTbl.getD i 0 = piTbl.getD (i - 1) 0 + if isPrimeSmall i then 1 else 0)

private theorem checkPi_ok : checkPi = true := by rfl

private theorem getPi_eq : ∀ n < 115, piTbl.getD n 0 = Nat.primeCounting n := by
  intro n hn
  have hok := checkPi_ok
  simp only [checkPi, List.all_eq_true, List.mem_range] at hok
  induction n with
  | zero =>
    have h0 := hok 0 (by omega)
    rw [if_pos rfl, decide_eq_true_eq] at h0
    rw [h0, Nat.primeCounting_zero]
  | succ k ih =>
    have ihk := ih (by omega)
    have hi := hok (k + 1) hn
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, decide_eq_true_eq] at hi
    rw [hi, ihk]
    unfold Nat.primeCounting Nat.primeCounting'
    conv_rhs => rw [Nat.count_succ]
    by_cases hp : (k + 1).Prime
    · rw [if_pos ((isPrimeSmall_iff (k + 1)).mpr hp), if_pos hp]
    · rw [if_neg (fun h => hp ((isPrimeSmall_iff (k + 1)).mp h)), if_neg hp]

private def checkWit (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let p := w.1; let q := w.2.1; let r := w.2.2.1; let s := w.2.2.2
  decide (p < 115) && decide (q < 115) && decide (r < 115) && decide (s < 115) &&
  isPrimeSmall p && isPrimeSmall q && isPrimeSmall r && isPrimeSmall s &&
  decide (n = piTbl.getD p 0 * p + piTbl.getD q 0 * q + piTbl.getD r 0 * r + piTbl.getD s 0 * s)

private def checkBlk (start : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | w :: ws => checkWit start w && checkBlk (start + 1) ws

private theorem checkBlk_sound (start : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ)) (h : checkBlk start ws = true) :
    ∀ i (hi : i < ws.length), checkWit (start + i) ws[i] = true := by
  induction ws generalizing start with
  | nil => intro i hi; simp at hi
  | cons w rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (h : checkWit n w = true) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      n = Nat.primeCounting p * p + Nat.primeCounting q * q +
        Nat.primeCounting r * r + Nat.primeCounting s * s := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp1, hq1⟩, hr1⟩, hs1⟩, hp2⟩, hq2⟩, hr2⟩, hs2⟩, heq⟩ := h
  rw [getPi_eq w.1 hp1, getPi_eq w.2.1 hq1, getPi_eq w.2.2.1 hr1, getPi_eq w.2.2.2 hs1] at heq
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2, (isPrimeSmall_iff _).mp hp2, (isPrimeSmall_iff _).mp hq2,
    (isPrimeSmall_iff _).mp hr2, (isPrimeSmall_iff _).mp hs2, heq⟩

private def wC_0 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 2, 73, 73), (2, 41, 59, 73), (3, 5, 11, 107), (5, 37, 47, 83), (2, 2, 37, 101), (2, 2, 29, 103), (7, 23, 47, 89), (2, 37, 61, 73), (2, 2, 13, 107), (2, 3, 29, 103), (7, 7, 7, 107), (2, 7, 11, 107), (2, 3, 13, 107), (2, 5, 73, 73), (2, 11, 43, 97), (3, 7, 11, 107)]
private theorem checkC_0 : checkBlk 3070 wC_0 = true := by rfl
private def wC_1 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 3, 13, 107), (2, 5, 37, 101), (2, 5, 29, 103), (11, 31, 67, 71), (5, 37, 61, 73), (2, 5, 13, 107), (3, 5, 29, 103), (23, 37, 41, 83), (5, 7, 11, 107), (3, 5, 13, 107), (2, 7, 73, 73), (5, 11, 43, 97), (2, 29, 67, 73), (11, 41, 43, 83), (2, 7, 37, 101), (2, 7, 29, 103)]
private theorem checkC_1 : checkBlk 3086 wC_1 = true := by rfl
private def wC_2 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 29, 67, 73), (7, 37, 61, 73), (2, 7, 13, 107), (2, 17, 53, 89), (2, 59, 59, 61), (2, 13, 43, 97), (2, 11, 11, 107), (2, 17, 23, 103), (3, 59, 59, 61), (3, 13, 43, 97), (2, 19, 41, 97), (3, 17, 23, 103), (5, 7, 29, 103), (2, 37, 41, 89), (3, 19, 41, 97), (5, 7, 13, 107)]
private theorem checkC_2 : checkBlk 3102 wC_2 = true := by rfl
private def wC_3 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 53, 53, 71), (2, 2, 17, 107), (5, 13, 43, 97), (2, 19, 31, 101), (2, 43, 61, 71), (2, 3, 17, 107), (7, 29, 67, 73), (2, 23, 29, 101), (2, 2, 31, 103), (2, 11, 37, 101), (2, 11, 29, 103), (3, 23, 29, 101), (2, 3, 31, 103), (2, 11, 13, 107), (2, 5, 17, 107), (2, 29, 47, 89)]
private theorem checkC_3 : checkBlk 3118 wC_3 = true := by rfl
private def wC_4 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 2, 47, 97), (3, 11, 13, 107), (3, 5, 17, 107), (3, 29, 47, 89), (2, 3, 47, 97), (2, 5, 31, 103), (2, 43, 59, 73), (5, 11, 29, 103), (2, 19, 23, 103), (2, 2, 59, 89), (3, 43, 59, 73), (2, 7, 17, 107), (2, 13, 73, 73), (2, 3, 59, 89), (2, 17, 43, 97), (2, 31, 67, 73)]
private theorem checkC_4 : checkBlk 3134 wC_4 = true := by rfl
private def wC_5 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 13, 37, 101), (2, 13, 29, 103), (2, 2, 19, 107), (3, 31, 67, 73), (2, 13, 13, 107), (3, 13, 29, 103), (2, 3, 19, 107), (7, 11, 13, 107), (3, 13, 13, 107), (5, 13, 73, 73), (2, 7, 47, 97), (2, 19, 61, 83), (2, 2, 71, 79), (2, 2, 41, 101), (3, 7, 47, 97), (2, 5, 19, 107)]
private theorem checkC_5 : checkBlk 3150 wC_5 = true := by rfl
private def wC_6 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 3, 71, 79), (2, 2, 2, 109), (7, 19, 23, 103), (2, 7, 59, 89), (3, 3, 71, 79), (2, 2, 3, 109), (2, 11, 17, 107), (3, 7, 59, 89), (5, 19, 61, 83), (2, 3, 3, 109), (2, 5, 41, 101), (7, 13, 29, 103), (2, 7, 19, 107), (2, 11, 31, 103), (2, 2, 5, 109), (2, 19, 43, 97)]
private theorem checkC_6 : checkBlk 3166 wC_6 = true := by rfl
private def wC_7 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 7, 19, 107), (2, 31, 71, 71), (2, 3, 5, 109), (3, 19, 43, 97), (2, 2, 67, 83), (2, 11, 47, 97), (2, 7, 71, 79), (2, 7, 41, 101), (2, 3, 67, 83), (2, 17, 37, 101), (2, 17, 29, 103), (2, 2, 7, 109), (3, 3, 67, 83), (2, 13, 17, 107), (2, 11, 59, 89), (2, 3, 7, 109)]
private theorem checkC_7 : checkBlk 3182 wC_7 = true := by rfl
private def wC_8 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 11, 17, 107), (2, 5, 67, 83), (3, 11, 59, 89), (2, 59, 61, 61), (2, 13, 31, 103), (2, 37, 53, 83), (2, 29, 59, 83), (2, 11, 19, 107), (2, 5, 7, 109), (2, 2, 23, 107), (2, 29, 29, 101), (3, 11, 19, 107), (2, 13, 47, 97), (2, 3, 23, 107), (2, 7, 67, 83), (7, 11, 47, 97)]
private theorem checkC_8 : checkBlk 3198 wC_8 = true := by rfl
private def wC_9 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 13, 47, 97), (2, 11, 71, 79), (2, 11, 41, 101), (5, 29, 59, 83), (2, 43, 47, 83), (2, 7, 7, 109), (2, 2, 11, 109), (2, 53, 61, 67), (3, 43, 47, 83), (3, 7, 7, 109), (2, 3, 11, 109), (2, 19, 29, 103), (13, 13, 37, 101), (7, 59, 61, 61), (2, 13, 19, 107), (2, 2, 37, 103)]
private theorem checkC_9 : checkBlk 3214 wC_9 = true := by rfl
private def wC_10 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 29, 59, 83), (2, 53, 53, 73), (2, 2, 43, 101), (2, 3, 37, 103), (5, 53, 61, 67), (2, 43, 61, 73), (2, 3, 43, 101), (3, 3, 37, 103), (2, 2, 61, 89), (2, 11, 67, 83), (3, 3, 43, 101), (5, 13, 19, 107), (2, 3, 61, 89), (2, 2, 13, 109), (5, 53, 53, 73), (2, 5, 43, 101)]
private theorem checkC_10 : checkBlk 3230 wC_10 = true := by rfl
private def wC_11 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 7, 11, 109), (2, 3, 13, 109), (5, 43, 61, 73), (3, 5, 43, 101), (2, 29, 41, 97), (2, 5, 61, 89), (2, 37, 67, 73), (2, 47, 67, 67), (3, 29, 41, 97), (2, 7, 37, 103), (2, 5, 13, 109), (3, 47, 67, 67), (2, 7, 43, 101), (2, 29, 31, 101), (2, 11, 23, 107), (7, 43, 61, 73)]
private theorem checkC_11 : checkBlk 3246 wC_11 = true := by rfl
private def wC_12 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 13, 67, 83), (3, 29, 31, 101), (2, 7, 61, 89), (5, 37, 67, 73), (3, 13, 67, 83), (13, 17, 37, 101), (3, 7, 61, 89), (2, 7, 13, 109), (29, 37, 59, 73), (5, 7, 43, 101), (5, 29, 31, 101), (2, 11, 11, 109), (11, 53, 61, 67), (2, 2, 73, 79), (2, 19, 31, 103), (2, 2, 53, 97)]
private theorem checkC_12 : checkBlk 3262 wC_12 = true := by rfl
private def wC_13 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 37, 67, 73), (2, 3, 73, 79), (2, 17, 41, 101), (2, 3, 53, 97), (2, 11, 37, 103), (2, 13, 23, 107), (2, 2, 17, 109), (2, 11, 43, 101), (2, 37, 71, 71), (2, 37, 47, 89), (2, 3, 17, 109), (3, 11, 43, 101), (2, 2, 29, 107), (2, 11, 61, 89), (2, 41, 53, 83), (2, 19, 59, 89)]
private theorem checkC_13 : checkBlk 3278 wC_13 = true := by rfl
private def wC_14 : List (ℕ × ℕ × ℕ × ℕ) := [(2, 3, 29, 107), (3, 11, 61, 89), (2, 11, 13, 109), (2, 5, 17, 109), (3, 3, 29, 107), (2, 29, 61, 83), (3, 11, 13, 109)]
private theorem checkC_14 : checkBlk 3294 wC_14 = true := by rfl

end OEIS_A033286_H1

theorem OMA.solution : OMA.R_oeis_a033286_R1.H1 := by
  intro n hn2 hn1
  by_cases h_0_14 : n ≤ 3197
  · by_cases h_0_7 : n ≤ 3133
    · by_cases h_0_3 : n ≤ 3101
      · by_cases h_0_1 : n ≤ 3085
        · have hlen : n - 3070 < OEIS_A033286_H1.wC_0.length := by
            change n - 3070 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3070 _ OEIS_A033286_H1.checkC_0 (n - 3070) hlen
          rw [show 3070 + (n - 3070) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
        · have hlen : n - 3086 < OEIS_A033286_H1.wC_1.length := by
            change n - 3086 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3086 _ OEIS_A033286_H1.checkC_1 (n - 3086) hlen
          rw [show 3086 + (n - 3086) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
      · by_cases h_2_3 : n ≤ 3117
        · have hlen : n - 3102 < OEIS_A033286_H1.wC_2.length := by
            change n - 3102 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3102 _ OEIS_A033286_H1.checkC_2 (n - 3102) hlen
          rw [show 3102 + (n - 3102) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
        · have hlen : n - 3118 < OEIS_A033286_H1.wC_3.length := by
            change n - 3118 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3118 _ OEIS_A033286_H1.checkC_3 (n - 3118) hlen
          rw [show 3118 + (n - 3118) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
    · by_cases h_4_7 : n ≤ 3165
      · by_cases h_4_5 : n ≤ 3149
        · have hlen : n - 3134 < OEIS_A033286_H1.wC_4.length := by
            change n - 3134 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3134 _ OEIS_A033286_H1.checkC_4 (n - 3134) hlen
          rw [show 3134 + (n - 3134) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
        · have hlen : n - 3150 < OEIS_A033286_H1.wC_5.length := by
            change n - 3150 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3150 _ OEIS_A033286_H1.checkC_5 (n - 3150) hlen
          rw [show 3150 + (n - 3150) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
      · by_cases h_6_7 : n ≤ 3181
        · have hlen : n - 3166 < OEIS_A033286_H1.wC_6.length := by
            change n - 3166 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3166 _ OEIS_A033286_H1.checkC_6 (n - 3166) hlen
          rw [show 3166 + (n - 3166) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
        · have hlen : n - 3182 < OEIS_A033286_H1.wC_7.length := by
            change n - 3182 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3182 _ OEIS_A033286_H1.checkC_7 (n - 3182) hlen
          rw [show 3182 + (n - 3182) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
  · by_cases h_8_14 : n ≤ 3261
    · by_cases h_8_11 : n ≤ 3229
      · by_cases h_8_9 : n ≤ 3213
        · have hlen : n - 3198 < OEIS_A033286_H1.wC_8.length := by
            change n - 3198 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3198 _ OEIS_A033286_H1.checkC_8 (n - 3198) hlen
          rw [show 3198 + (n - 3198) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
        · have hlen : n - 3214 < OEIS_A033286_H1.wC_9.length := by
            change n - 3214 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3214 _ OEIS_A033286_H1.checkC_9 (n - 3214) hlen
          rw [show 3214 + (n - 3214) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
      · by_cases h_10_11 : n ≤ 3245
        · have hlen : n - 3230 < OEIS_A033286_H1.wC_10.length := by
            change n - 3230 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3230 _ OEIS_A033286_H1.checkC_10 (n - 3230) hlen
          rw [show 3230 + (n - 3230) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
        · have hlen : n - 3246 < OEIS_A033286_H1.wC_11.length := by
            change n - 3246 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3246 _ OEIS_A033286_H1.checkC_11 (n - 3246) hlen
          rw [show 3246 + (n - 3246) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
    · by_cases h_12_14 : n ≤ 3293
      · by_cases h_12_13 : n ≤ 3277
        · have hlen : n - 3262 < OEIS_A033286_H1.wC_12.length := by
            change n - 3262 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3262 _ OEIS_A033286_H1.checkC_12 (n - 3262) hlen
          rw [show 3262 + (n - 3262) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
        · have hlen : n - 3278 < OEIS_A033286_H1.wC_13.length := by
            change n - 3278 < 16; omega
          have hchk := OEIS_A033286_H1.checkBlk_sound 3278 _ OEIS_A033286_H1.checkC_13 (n - 3278) hlen
          rw [show 3278 + (n - 3278) = n by omega] at hchk
          exact OEIS_A033286_H1.checkWit_sound hchk
      · have hlen : n - 3294 < OEIS_A033286_H1.wC_14.length := by
          change n - 3294 < 7; omega
        have hchk := OEIS_A033286_H1.checkBlk_sound 3294 _ OEIS_A033286_H1.checkC_14 (n - 3294) hlen
        rw [show 3294 + (n - 3294) = n by omega] at hchk
        exact OEIS_A033286_H1.checkWit_sound hchk
