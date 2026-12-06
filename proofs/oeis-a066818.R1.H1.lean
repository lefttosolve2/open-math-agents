import OMAReductions.R_oeis_a066818_R1
import Mathlib

/-!
# Proof of oeis-a066818.R1.H1

Verifies for every `0 < n ≤ 2000` an explicit `0 < k ≤ 51` such that
`n + ∑ i ∈ Finset.range k, sg i` is prime, using a kernel-`rfl` Sophie Germain prime
and partial-sum table (`Nat.nth_count`, zero `native_decide`) and `6k±1` trial division.
-/

namespace OEIS_A066818_H1

open OMA.S_oeis_a066818

private def noDiv6Fast (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else
      decide (n % d ≠ 0) &&
      (decide (n % (d + 2) ≠ 0) &&
      (decide (n % (d + 6) ≠ 0) &&
      (decide (n % (d + 8) ≠ 0) &&
      (decide (n % (d + 12) ≠ 0) &&
      (decide (n % (d + 14) ≠ 0) &&
      noDiv6Fast n (d + 18) fuel)))))

private theorem noDiv6Fast_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6Fast n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6Fast] at h
  | succ f ih =>
    unfold noDiv6Fast at h
    split_ifs at h with hlt
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, h2, h6, h8, h12, h14, hrec⟩
      intro k hdk hk6 hk2 hdkn
      by_cases h18 : d + 18 ≤ k
      · exact ih (d + 18) (by omega) (by omega) hrec k h18 hk6 hk2 hdkn
      · have hmod := Nat.mod_eq_zero_of_dvd hdkn
        have hcases : k = d ∨ k = d + 2 ∨ k = d + 6 ∨ k = d + 8 ∨ k = d + 12 ∨ k = d + 14 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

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

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6Fast n 5 15)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6Fast_sound n 5 15 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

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

private def isSgBool (p : ℕ) : Bool := isPrimeSmall p && isPrimeSmall (2 * p + 1)

private theorem isSgBool_iff (p : ℕ) : isSgBool p = true ↔ p.Prime ∧ (2 * p + 1).Prime := by
  simp only [isSgBool, Bool.and_eq_true, isPrimeSmall_iff]

private theorem count_eq_of_no_sg (lo hi : ℕ) (hle : lo ≤ hi)
    (hno : ∀ x, lo ≤ x → x < hi → ¬ (x.Prime ∧ (2 * x + 1).Prime)) :
    Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) hi =
      Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) lo := by
  induction hi, hle using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [Nat.count_succ, if_neg (hno k hk (Nat.lt_succ_self k)), Nat.add_zero]
    exact ih (fun x h1 h2 => hno x h1 (Nat.lt_succ_of_lt h2))

private def sgTbl : List ℕ := [2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491, 509, 593, 641, 653, 659, 683, 719, 743, 761, 809, 911, 953, 1013, 1019, 1031, 1049, 1103, 1223, 1229, 1289, 1409, 1439, 1451, 1481, 1499, 1511]
private def prefTbl : List ℕ := [0, 2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946]

private def checkSgItem (i : ℕ) : Bool :=
  let lo := if i = 0 then 0 else sgTbl.getD (i - 1) 0 + 1
  let p := sgTbl.getD i 0
  decide (lo ≤ p) && ((List.range (p - lo)).all fun j => !(isSgBool (lo + j))) && isSgBool p &&
    decide (prefTbl.getD (i + 1) 0 = prefTbl.getD i 0 + p)

private def checkSgBlk (lo len : ℕ) : Bool := (List.range len).all fun off => checkSgItem (lo + off)

private theorem checkSg_0 : checkSgBlk 0 10 = true := by decide +kernel
private theorem checkSg_1 : checkSgBlk 10 10 = true := by decide +kernel
private theorem checkSg_2 : checkSgBlk 20 10 = true := by decide +kernel
private theorem checkSg_3 : checkSgBlk 30 10 = true := by decide +kernel
private theorem checkSg_4 : checkSgBlk 40 10 = true := by decide +kernel
private theorem checkSg_5 : checkSgBlk 50 1 = true := by decide +kernel

private theorem checkPref0 : prefTbl.getD 0 0 = 0 := by rfl

private theorem checkSgItem_ok : ∀ i < 51, checkSgItem i = true := by
  intro i hi
  have hdisj : i < 10 ∨ (10 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 30) ∨ (30 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 50) ∨ 50 ≤ i := by omega
  rcases hdisj with h0 | ⟨hlo1, hhi1⟩ | ⟨hlo2, hhi2⟩ | ⟨hlo3, hhi3⟩ | ⟨hlo4, hhi4⟩ | h5
  · have hc := checkSg_0
    simp only [checkSgBlk, List.all_eq_true, List.mem_range] at hc
    simpa [show 0 + (i - 0) = i by omega] using hc (i - 0) (by omega)
  · have hc := checkSg_1
    simp only [checkSgBlk, List.all_eq_true, List.mem_range] at hc
    simpa [show 10 + (i - 10) = i by omega] using hc (i - 10) (by omega)
  · have hc := checkSg_2
    simp only [checkSgBlk, List.all_eq_true, List.mem_range] at hc
    simpa [show 20 + (i - 20) = i by omega] using hc (i - 20) (by omega)
  · have hc := checkSg_3
    simp only [checkSgBlk, List.all_eq_true, List.mem_range] at hc
    simpa [show 30 + (i - 30) = i by omega] using hc (i - 30) (by omega)
  · have hc := checkSg_4
    simp only [checkSgBlk, List.all_eq_true, List.mem_range] at hc
    simpa [show 40 + (i - 40) = i by omega] using hc (i - 40) (by omega)
  · have hc := checkSg_5
    simp only [checkSgBlk, List.all_eq_true, List.mem_range] at hc
    simpa [show 50 + (i - 50) = i by omega] using hc (i - 50) (by omega)

private theorem checkSg_spec :
    ∀ k < 51, sgTbl.getD k 0 = sg k ∧ Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) (sgTbl.getD k 0 + 1) = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    have hitem := checkSgItem_ok 0 (by omega)
    unfold checkSgItem at hitem
    rw [if_pos rfl] at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hitem
    rcases hitem with ⟨⟨⟨hle, hcomp⟩, hsg⟩, _⟩
    have hp : (sgTbl.getD 0 0).Prime ∧ (2 * sgTbl.getD 0 0 + 1).Prime := (isSgBool_iff _).mp hsg
    have hno : ∀ x, 0 ≤ x → x < sgTbl.getD 0 0 → ¬ (x.Prime ∧ (2 * x + 1).Prime) := by
      intro x hx1 hx2 hxp
      have hx := hcomp (x - 0) (by omega)
      simp only [Nat.zero_add, Nat.sub_zero] at hx
      rw [(isSgBool_iff x).mpr hxp] at hx; cases hx
    have hcnt : Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) (sgTbl.getD 0 0) = 0 := by
      rw [count_eq_of_no_sg 0 _ hle hno]; exact @Nat.count_zero _ _
    have hnth : sg 0 = sgTbl.getD 0 0 := by
      have h1 : Nat.nth (fun p => p.Prime ∧ (2 * p + 1).Prime)
          (Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) (sgTbl.getD 0 0)) = sgTbl.getD 0 0 := Nat.nth_count hp
      rw [hcnt] at h1
      exact h1
    refine ⟨hnth.symm, ?_⟩
    rw [Nat.count_succ, if_pos hp, hcnt]
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    have hitem := checkSgItem_ok (k + 1) hk
    unfold checkSgItem at hitem
    rw [if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel] at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hitem
    rcases hitem with ⟨⟨⟨hle, hcomp⟩, hsg⟩, _⟩
    have hp : (sgTbl.getD (k + 1) 0).Prime ∧ (2 * sgTbl.getD (k + 1) 0 + 1).Prime := (isSgBool_iff _).mp hsg
    have hno : ∀ x, sgTbl.getD k 0 + 1 ≤ x → x < sgTbl.getD (k + 1) 0 → ¬ (x.Prime ∧ (2 * x + 1).Prime) := by
      intro x hx1 hx2 hxp
      have hx := hcomp (x - (sgTbl.getD k 0 + 1)) (by omega)
      rw [show sgTbl.getD k 0 + 1 + (x - (sgTbl.getD k 0 + 1)) = x by omega] at hx
      rw [(isSgBool_iff x).mpr hxp] at hx; cases hx
    have hcnt : Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) (sgTbl.getD (k + 1) 0) = k + 1 := by
      rw [count_eq_of_no_sg (sgTbl.getD k 0 + 1) _ hle hno, ihk.2]
    have hnth : sg (k + 1) = sgTbl.getD (k + 1) 0 := by
      have h1 : Nat.nth (fun p => p.Prime ∧ (2 * p + 1).Prime)
          (Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) (sgTbl.getD (k + 1) 0)) = sgTbl.getD (k + 1) 0 := Nat.nth_count hp
      rw [hcnt] at h1
      exact h1
    refine ⟨hnth.symm, ?_⟩
    rw [Nat.count_succ, if_pos hp, hcnt]

private theorem pref_eq : ∀ k ≤ 51, prefTbl.getD k 0 = ∑ i ∈ Finset.range k, sg i := by
  intro k hk
  induction k with
  | zero => exact checkPref0
  | succ k ih =>
    have ihk := ih (by omega)
    have hitem := checkSgItem_ok k (by omega)
    unfold checkSgItem at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    rw [Finset.sum_range_succ, ← ihk, ← (checkSg_spec k (by omega)).1, hitem.2]

private def checkWit (n k : ℕ) : Bool :=
  decide (0 < k) && decide (k ≤ 51) && isPrimeBool (n + prefTbl.getD k 0)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => checkWit start k && checkBlk (start + 1) ks

private theorem checkBlk_sound (start : ℕ) (ks : List ℕ) (h : checkBlk start ks = true) :
    ∀ i (hi : i < ks.length), checkWit (start + i) ks[i] = true := by
  induction ks generalizing start with
  | nil => intro i hi; simp at hi
  | cons k rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n k : ℕ} (h : checkWit n k = true) :
    ∃ m : ℕ, 0 < m ∧ (n + ∑ i ∈ Finset.range m, sg i).Prime := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨k, h.1.1, ?_⟩
  rw [← pref_eq k h.1.2]
  exact isPrimeBool_sound h.2

private def kC_0 : List ℕ := [1, 2, 1, 12, 1, 2, 3, 2, 1, 4, 1, 2, 3, 2, 1, 4]
private theorem checkC_0 : checkBlk 1 kC_0 = true := by decide +kernel
private def kC_1 : List ℕ := [1, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 6, 1, 6, 3, 2]
private theorem checkC_1 : checkBlk 17 kC_1 = true := by decide +kernel
private def kC_2 : List ℕ := [3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 4, 11, 2]
private theorem checkC_2 : checkBlk 33 kC_2 = true := by decide +kernel
private def kC_3 : List ℕ := [3, 4, 1, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 2, 3, 6]
private theorem checkC_3 : checkBlk 49 kC_3 = true := by decide +kernel
private def kC_4 : List ℕ := [1, 2, 7, 2, 1, 10, 1, 8, 3, 2, 15, 4, 1, 2, 3, 4]
private theorem checkC_4 : checkBlk 65 kC_4 = true := by decide +kernel
private def kC_5 : List ℕ := [1, 4, 5, 2, 7, 4, 1, 4, 11, 6, 3, 2, 3, 6, 1, 2]
private theorem checkC_5 : checkBlk 81 kC_5 = true := by decide +kernel
private def kC_6 : List ℕ := [3, 2, 1, 6, 1, 2, 3, 2, 1, 4, 1, 2, 7, 4, 1, 16]
private theorem checkC_6 : checkBlk 97 kC_6 = true := by decide +kernel
private def kC_7 : List ℕ := [5, 8, 7, 4, 3, 4, 5, 6, 3, 2, 5, 6, 1, 2, 3, 4]
private theorem checkC_7 : checkBlk 113 kC_7 = true := by decide +kernel
private def kC_8 : List ℕ := [1, 4, 13, 2, 9, 2, 1, 4, 1, 6, 3, 8, 3, 4, 7, 2]
private theorem checkC_8 : checkBlk 129 kC_8 = true := by decide +kernel
private def kC_9 : List ℕ := [21, 2, 1, 10, 1, 6, 9, 2, 3, 6, 1, 6, 3, 2, 9, 4]
private theorem checkC_9 : checkBlk 145 kC_9 = true := by decide +kernel
private def kC_10 : List ℕ := [1, 2, 3, 8, 1, 6, 5, 2, 3, 4, 1, 4, 13, 2, 15, 2]
private theorem checkC_10 : checkBlk 161 kC_10 = true := by decide +kernel
private def kC_11 : List ℕ := [1, 4, 1, 8, 3, 8, 3, 6, 5, 2, 3, 2, 1, 4, 1, 2]
private theorem checkC_11 : checkBlk 177 kC_11 = true := by decide +kernel
private def kC_12 : List ℕ := [7, 2, 1, 6, 1, 6, 7, 8, 3, 4, 7, 6, 43, 2, 5, 4]
private theorem checkC_12 : checkBlk 193 kC_12 = true := by decide +kernel
private def kC_13 : List ℕ := [1, 6, 9, 4, 3, 12, 13, 8, 3, 2, 3, 4, 1, 2, 3, 2]
private theorem checkC_13 : checkBlk 209 kC_13 = true := by decide +kernel
private def kC_14 : List ℕ := [1, 12, 1, 2, 3, 4, 1, 10, 5, 2, 7, 2, 1, 6, 1, 6]
private theorem checkC_14 : checkBlk 225 kC_14 = true := by decide +kernel
private def kC_15 : List ℕ := [3, 4, 33, 6, 7, 2, 3, 4, 1, 4, 19, 2, 3, 8, 1, 4]
private theorem checkC_15 : checkBlk 241 kC_15 = true := by decide +kernel
private def kC_16 : List ℕ := [11, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 10, 1, 12, 3, 2]
private theorem checkC_16 : checkBlk 257 kC_16 = true := by decide +kernel
private def kC_17 : List ℕ := [3, 6, 1, 2, 13, 2, 1, 6, 1, 8, 3, 20, 21, 4, 5, 2]
private theorem checkC_17 : checkBlk 273 kC_17 = true := by decide +kernel
private def kC_18 : List ℕ := [43, 4, 1, 4, 5, 6, 7, 4, 3, 12, 11, 6, 3, 2, 3, 10]
private theorem checkC_18 : checkBlk 289 kC_18 = true := by decide +kernel
private def kC_19 : List ℕ := [1, 2, 3, 2, 1, 4, 1, 2, 9, 10, 1, 4, 7, 20, 7, 8]
private theorem checkC_19 : checkBlk 305 kC_19 = true := by decide +kernel
private def kC_20 : List ℕ := [3, 10, 5, 6, 7, 2, 3, 4, 1, 18, 13, 2, 15, 10, 1, 6]
private theorem checkC_20 : checkBlk 321 kC_20 = true := by decide +kernel
private def kC_21 : List ℕ := [3, 4, 3, 16, 13, 2, 3, 2, 1, 4, 1, 2, 3, 16, 1, 4]
private theorem checkC_21 : checkBlk 337 kC_21 = true := by decide +kernel
private def kC_22 : List ℕ := [5, 2, 15, 8, 1, 4, 11, 6, 13, 2, 3, 12, 1, 6, 9, 2]
private theorem checkC_22 : checkBlk 353 kC_22 = true := by decide +kernel
private def kC_23 : List ℕ := [3, 6, 1, 14, 3, 2, 5, 4, 1, 2, 3, 4, 1, 16, 35, 2]
private theorem checkC_23 : checkBlk 369 kC_23 = true := by decide +kernel
private def kC_24 : List ℕ := [7, 14, 1, 4, 5, 6, 3, 2, 9, 6, 1, 2, 9, 4, 1, 4]
private theorem checkC_24 : checkBlk 385 kC_24 = true := by decide +kernel
private def kC_25 : List ℕ := [11, 8, 9, 2, 5, 6, 1, 12, 3, 4, 3, 4, 5, 2, 13, 2]
private theorem checkC_25 : checkBlk 401 kC_25 = true := by decide +kernel
private def kC_26 : List ℕ := [1, 4, 1, 8, 3, 4, 3, 16, 11, 2, 7, 2, 1, 6, 1, 8]
private theorem checkC_26 : checkBlk 417 kC_26 = true := by decide +kernel
private def kC_27 : List ℕ := [3, 2, 5, 4, 1, 2, 3, 4, 1, 4, 5, 2, 13, 4, 1, 6]
private theorem checkC_27 : checkBlk 433 kC_27 = true := by decide +kernel
private def kC_28 : List ℕ := [7, 6, 3, 2, 3, 28, 1, 2, 3, 2, 1, 18, 1, 2, 7, 8]
private theorem checkC_28 : checkBlk 449 kC_28 = true := by decide +kernel
private def kC_29 : List ℕ := [1, 4, 11, 6, 3, 4, 15, 10, 7, 2, 13, 8, 1, 4, 5, 8]
private theorem checkC_29 : checkBlk 465 kC_29 = true := by decide +kernel
private def kC_30 : List ℕ := [3, 2, 9, 6, 1, 2, 7, 4, 1, 6, 17, 8, 3, 2, 11, 6]
private theorem checkC_30 : checkBlk 481 kC_30 = true := by decide +kernel
private def kC_31 : List ℕ := [1, 2, 3, 4, 1, 4, 5, 2, 7, 8, 1, 12, 37, 8, 3, 14]
private theorem checkC_31 : checkBlk 497 kC_31 = true := by decide +kernel
private def kC_32 : List ℕ := [3, 6, 11, 2, 7, 2, 1, 4, 1, 18, 9, 8, 5, 4, 5, 6]
private theorem checkC_32 : checkBlk 513 kC_32 = true := by decide +kernel
private def kC_33 : List ℕ := [7, 16, 3, 18, 5, 6, 13, 2, 3, 10, 1, 6, 13, 2, 5, 6]
private theorem checkC_33 : checkBlk 529 kC_33 = true := by decide +kernel
private def kC_34 : List ℕ := [1, 6, 3, 4, 5, 4, 13, 2, 3, 14, 1, 4, 5, 2, 3, 8]
private theorem checkC_34 : checkBlk 545 kC_34 = true := by decide +kernel
private def kC_35 : List ℕ := [1, 18, 5, 2, 13, 2, 1, 6, 1, 6, 9, 2, 5, 6, 1, 8]
private theorem checkC_35 : checkBlk 561 kC_35 = true := by decide +kernel
private def kC_36 : List ℕ := [3, 4, 9, 4, 11, 2, 3, 8, 1, 4, 5, 2, 3, 8, 1, 4]
private theorem checkC_36 : checkBlk 577 kC_36 = true := by decide +kernel
private def kC_37 : List ℕ := [43, 2, 7, 2, 1, 4, 1, 6, 19, 2, 3, 6, 1, 8, 3, 2]
private theorem checkC_37 : checkBlk 593 kC_37 = true := by decide +kernel
private def kC_38 : List ℕ := [3, 4, 1, 2, 7, 2, 1, 24, 1, 6, 7, 4, 3, 4, 17, 14]
private theorem checkC_38 : checkBlk 609 kC_38 = true := by decide +kernel
private def kC_39 : List ℕ := [7, 2, 9, 6, 1, 8, 3, 4, 3, 12, 11, 2, 3, 2, 1, 4]
private theorem checkC_39 : checkBlk 625 kC_39 = true := by decide +kernel
private def kC_40 : List ℕ := [1, 2, 3, 8, 1, 6, 5, 2, 3, 22, 1, 4, 13, 2, 7, 2]
private theorem checkC_40 : checkBlk 641 kC_40 = true := by decide +kernel
private def kC_41 : List ℕ := [1, 10, 1, 6, 9, 4, 3, 36, 5, 6, 3, 2, 9, 4, 1, 2]
private theorem checkC_41 : checkBlk 657 kC_41 = true := by decide +kernel
private def kC_42 : List ℕ := [3, 10, 1, 12, 11, 2, 9, 4, 1, 10, 5, 6, 15, 2, 9, 4]
private theorem checkC_42 : checkBlk 673 kC_42 = true := by decide +kernel
private def kC_43 : List ℕ := [1, 8, 3, 8, 27, 10, 5, 2, 7, 4, 1, 6, 11, 14, 9, 2]
private theorem checkC_43 : checkBlk 689 kC_43 = true := by decide +kernel
private def kC_44 : List ℕ := [15, 4, 1, 12, 3, 8, 11, 4, 5, 2, 7, 8, 1, 4, 11, 8]
private theorem checkC_44 : checkBlk 705 kC_44 = true := by decide +kernel
private def kC_45 : List ℕ := [9, 2, 3, 6, 1, 24, 9, 2, 3, 4, 1, 14, 3, 2, 11, 4]
private theorem checkC_45 : checkBlk 721 kC_45 = true := by decide +kernel
private def kC_46 : List ℕ := [1, 2, 7, 4, 1, 18, 5, 8, 7, 2, 3, 4, 1, 6, 3, 2]
private theorem checkC_46 : checkBlk 737 kC_46 = true := by decide +kernel
private def kC_47 : List ℕ := [5, 6, 1, 2, 19, 10, 1, 18, 11, 8, 3, 2, 5, 4, 1, 2]
private theorem checkC_47 : checkBlk 753 kC_47 = true := by decide +kernel
private def kC_48 : List ℕ := [7, 8, 1, 16, 7, 8, 13, 4, 3, 10, 5, 6, 9, 2, 5, 6]
private theorem checkC_48 : checkBlk 769 kC_48 = true := by decide +kernel
private def kC_49 : List ℕ := [1, 6, 3, 4, 9, 4, 17, 2, 7, 16, 1, 24, 7, 12, 3, 4]
private theorem checkC_49 : checkBlk 785 kC_49 = true := by decide +kernel
private def kC_50 : List ℕ := [3, 4, 13, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6, 5, 2]
private theorem checkC_50 : checkBlk 801 kC_50 = true := by decide +kernel
private def kC_51 : List ℕ := [3, 2, 1, 16, 1, 2, 7, 2, 1, 12, 1, 18, 3, 8, 11, 4]
private theorem checkC_51 : checkBlk 817 kC_51 = true := by decide +kernel
private def kC_52 : List ℕ := [5, 2, 21, 4, 1, 4, 5, 12, 9, 4, 3, 12, 11, 6, 3, 2]
private theorem checkC_52 : checkBlk 833 kC_52 = true := by decide +kernel
private def kC_53 : List ℕ := [3, 12, 1, 2, 3, 2, 1, 4, 1, 2, 9, 4, 1, 4, 5, 6]
private theorem checkC_53 : checkBlk 849 kC_53 = true := by decide +kernel
private def kC_54 : List ℕ := [13, 4, 3, 6, 7, 12, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6]
private theorem checkC_54 : checkBlk 865 kC_54 = true := by decide +kernel
private def kC_55 : List ℕ := [1, 2, 7, 8, 1, 4, 23, 12, 19, 4, 15, 10, 5, 6, 7, 8]
private theorem checkC_55 : checkBlk 881 kC_55 = true := by decide +kernel
private def kC_56 : List ℕ := [3, 4, 7, 12, 3, 2, 5, 6, 1, 2, 7, 4, 1, 6, 13, 14]
private theorem checkC_56 : checkBlk 897 kC_56 = true := by decide +kernel
private def kC_57 : List ℕ := [9, 2, 11, 4, 1, 6, 3, 4, 9, 16, 5, 2, 7, 4, 1, 12]
private theorem checkC_57 : checkBlk 913 kC_57 = true := by decide +kernel
private def kC_58 : List ℕ := [11, 8, 3, 2, 5, 16, 1, 2, 3, 10, 1, 6, 13, 2, 3, 10]
private theorem checkC_58 : checkBlk 929 kC_58 = true := by decide +kernel
private def kC_59 : List ℕ := [1, 4, 5, 2, 7, 4, 1, 10, 5, 14, 7, 4, 3, 6, 17, 6]
private theorem checkC_59 : checkBlk 945 kC_59 = true := by decide +kernel
private def kC_60 : List ℕ := [3, 2, 9, 10, 1, 2, 3, 10, 1, 4, 11, 2, 3, 16, 1, 4]
private theorem checkC_60 : checkBlk 961 kC_60 = true := by decide +kernel
private def kC_61 : List ℕ := [5, 2, 7, 10, 1, 10, 7, 8, 13, 2, 3, 4, 1, 6, 13, 2]
private theorem checkC_61 : checkBlk 977 kC_61 = true := by decide +kernel
private def kC_62 : List ℕ := [17, 18, 1, 6, 13, 4, 3, 4, 11, 18, 3, 2, 5, 24, 1, 2]
private theorem checkC_62 : checkBlk 993 kC_62 = true := by decide +kernel
private def kC_63 : List ℕ := [3, 4, 1, 4, 47, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6]
private theorem checkC_63 : checkBlk 1009 kC_63 = true := by decide +kernel
private def kC_64 : List ℕ := [5, 2, 9, 2, 1, 4, 1, 24, 9, 2, 11, 6, 1, 12, 3, 4]
private theorem checkC_64 : checkBlk 1025 kC_64 = true := by decide +kernel
private def kC_65 : List ℕ := [3, 4, 5, 2, 13, 2, 1, 4, 1, 6, 3, 14, 3, 12, 13, 2]
private theorem checkC_65 : checkBlk 1041 kC_65 = true := by decide +kernel
private def kC_66 : List ℕ := [7, 2, 1, 10, 1, 8, 51, 2, 5, 4, 1, 14, 9, 4, 9, 4]
private theorem checkC_66 : checkBlk 1057 kC_66 = true := by decide +kernel
private def kC_67 : List ℕ := [5, 12, 13, 4, 3, 6, 5, 6, 3, 2, 3, 10, 1, 2, 3, 2]
private theorem checkC_67 : checkBlk 1073 kC_67 = true := by decide +kernel
private def kC_68 : List ℕ := [1, 6, 1, 2, 3, 10, 1, 4, 11, 2, 3, 10, 1, 4, 7, 2]
private theorem checkC_68 : checkBlk 1089 kC_68 = true := by decide +kernel
private def kC_69 : List ℕ := [13, 20, 1, 4, 5, 8, 9, 2, 3, 6, 1, 8, 7, 2, 3, 6]
private theorem checkC_69 : checkBlk 1105 kC_69 = true := by decide +kernel
private def kC_70 : List ℕ := [1, 8, 7, 2, 15, 12, 1, 6, 19, 4, 9, 4, 13, 8, 7, 8]
private theorem checkC_70 : checkBlk 1121 kC_70 = true := by decide +kernel
private def kC_71 : List ℕ := [5, 12, 29, 6, 3, 4, 3, 6, 7, 2, 15, 2, 1, 4, 1, 8]
private theorem checkC_71 : checkBlk 1137 kC_71 = true := by decide +kernel
private def kC_72 : List ℕ := [3, 8, 11, 6, 5, 2, 9, 4, 1, 16, 7, 6, 7, 2, 11, 28]
private theorem checkC_72 : checkBlk 1153 kC_72 = true := by decide +kernel
private def kC_73 : List ℕ := [1, 12, 3, 4, 5, 18, 7, 2, 3, 14, 1, 4, 23, 2, 3, 10]
private theorem checkC_73 : checkBlk 1169 kC_73 = true := by decide +kernel
private def kC_74 : List ℕ := [1, 6, 5, 2, 7, 16, 1, 4, 5, 8, 13, 2, 9, 16, 1, 8]
private theorem checkC_74 : checkBlk 1185 kC_74 = true := by decide +kernel
private def kC_75 : List ℕ := [9, 4, 3, 6, 5, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 4]
private theorem checkC_75 : checkBlk 1201 kC_75 = true := by decide +kernel
private def kC_76 : List ℕ := [11, 2, 3, 10, 1, 22, 13, 2, 15, 2, 1, 4, 1, 6, 9, 2]
private theorem checkC_76 : checkBlk 1217 kC_76 = true := by decide +kernel
private def kC_77 : List ℕ := [5, 6, 1, 20, 9, 4, 3, 10, 11, 8, 9, 2, 5, 6, 1, 6]
private theorem checkC_77 : checkBlk 1233 kC_77 = true := by decide +kernel
private def kC_78 : List ℕ := [3, 16, 15, 28, 5, 2, 13, 4, 1, 4, 5, 8, 9, 4, 5, 12]
private theorem checkC_78 : checkBlk 1249 kC_78 = true := by decide +kernel
private def kC_79 : List ℕ := [35, 8, 3, 4, 3, 4, 11, 2, 3, 2, 1, 4, 1, 2, 3, 4]
private theorem checkC_79 : checkBlk 1265 kC_79 = true := by decide +kernel
private def kC_80 : List ℕ := [1, 4, 5, 2, 7, 2, 1, 6, 1, 12, 3, 2, 3, 6, 1, 2]
private theorem checkC_80 : checkBlk 1281 kC_80 = true := by decide +kernel
private def kC_81 : List ℕ := [3, 2, 1, 4, 1, 2, 9, 8, 1, 4, 11, 6, 3, 20, 3, 16]
private theorem checkC_81 : checkBlk 1297 kC_81 = true := by decide +kernel
private def kC_82 : List ℕ := [7, 2, 7, 2, 1, 10, 1, 8, 9, 2, 5, 10, 1, 6, 13, 10]
private theorem checkC_82 : checkBlk 1313 kC_82 = true := by decide +kernel
private def kC_83 : List ℕ := [5, 10, 11, 8, 7, 14, 11, 6, 5, 14, 7, 4, 15, 18, 13, 8]
private theorem checkC_83 : checkBlk 1329 kC_83 = true := by decide +kernel
private def kC_84 : List ℕ := [7, 4, 9, 12, 11, 6, 3, 4, 33, 6, 5, 2, 3, 10, 1, 4]
private theorem checkC_84 : checkBlk 1345 kC_84 = true := by decide +kernel
private def kC_85 : List ℕ := [19, 2, 3, 8, 1, 6, 7, 2, 7, 10, 1, 16, 7, 6, 7, 2]
private theorem checkC_85 : checkBlk 1361 kC_85 = true := by decide +kernel
private def kC_86 : List ℕ := [9, 4, 1, 6, 13, 8, 5, 10, 5, 6, 9, 4, 3, 12, 23, 8]
private theorem checkC_86 : checkBlk 1377 kC_86 = true := by decide +kernel
private def kC_87 : List ℕ := [31, 2, 5, 12, 1, 6, 3, 8, 17, 4, 5, 2, 13, 4, 1, 4]
private theorem checkC_87 : checkBlk 1393 kC_87 = true := by decide +kernel
private def kC_88 : List ℕ := [5, 6, 19, 4, 3, 6, 5, 6, 3, 2, 3, 6, 1, 2, 3, 2]
private theorem checkC_88 : checkBlk 1409 kC_88 = true := by decide +kernel
private def kC_89 : List ℕ := [1, 4, 1, 2, 3, 4, 1, 4, 37, 2, 7, 14, 1, 4, 5, 8]
private theorem checkC_89 : checkBlk 1425 kC_89 = true := by decide +kernel
private def kC_90 : List ℕ := [3, 2, 3, 10, 1, 2, 9, 2, 1, 4, 1, 8, 7, 2, 5, 12]
private theorem checkC_90 : checkBlk 1441 kC_90 = true := by decide +kernel
private def kC_91 : List ℕ := [1, 6, 9, 4, 3, 4, 17, 14, 7, 2, 5, 4, 1, 6, 3, 4]
private theorem checkC_91 : checkBlk 1457 kC_91 = true := by decide +kernel
private def kC_92 : List ℕ := [3, 16, 23, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 6, 1, 2]
private theorem checkC_92 : checkBlk 1473 kC_92 = true := by decide +kernel
private def kC_93 : List ℕ := [3, 4, 1, 10, 7, 2, 7, 8, 1, 6, 5, 8, 3, 4, 9, 12]
private theorem checkC_93 : checkBlk 1489 kC_93 = true := by decide +kernel
private def kC_94 : List ℕ := [5, 2, 7, 10, 1, 4, 13, 14, 3, 28, 5, 12, 13, 2, 27, 16]
private theorem checkC_94 : checkBlk 1505 kC_94 = true := by decide +kernel
private def kC_95 : List ℕ := [1, 4, 5, 6, 13, 2, 5, 4, 1, 8, 13, 4, 3, 6, 5, 6]
private theorem checkC_95 : checkBlk 1521 kC_95 = true := by decide +kernel
private def kC_96 : List ℕ := [9, 2, 3, 6, 1, 8, 3, 2, 11, 4, 1, 2, 3, 4, 1, 30]
private theorem checkC_96 : checkBlk 1537 kC_96 = true := by decide +kernel
private def kC_97 : List ℕ := [5, 2, 7, 8, 1, 4, 11, 12, 3, 2, 5, 6, 1, 2, 15, 10]
private theorem checkC_97 : checkBlk 1553 kC_97 = true := by decide +kernel
private def kC_98 : List ℕ := [1, 12, 17, 24, 3, 2, 5, 4, 1, 2, 7, 4, 1, 22, 5, 6]
private theorem checkC_98 : checkBlk 1569 kC_98 = true := by decide +kernel
private def kC_99 : List ℕ := [7, 4, 3, 4, 17, 6, 3, 2, 5, 6, 1, 2, 3, 4, 1, 4]
private theorem checkC_99 : checkBlk 1585 kC_99 = true := by decide +kernel
private def kC_100 : List ℕ := [11, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 10, 5, 2, 13, 2]
private theorem checkC_100 : checkBlk 1601 kC_100 = true := by decide +kernel
private def kC_101 : List ℕ := [1, 18, 1, 6, 9, 2, 5, 6, 1, 6, 3, 20, 9, 12, 11, 2]
private theorem checkC_101 : checkBlk 1617 kC_101 = true := by decide +kernel
private def kC_102 : List ℕ := [7, 8, 1, 4, 11, 12, 7, 10, 15, 4, 13, 8, 7, 4, 3, 4]
private theorem checkC_102 : checkBlk 1633 kC_102 = true := by decide +kernel
private def kC_103 : List ℕ := [5, 6, 9, 2, 3, 10, 1, 8, 3, 2, 3, 6, 1, 2, 7, 2]
private theorem checkC_103 : checkBlk 1649 kC_103 = true := by decide +kernel
private def kC_104 : List ℕ := [1, 24, 1, 6, 7, 20, 15, 4, 7, 6, 7, 4, 5, 4, 5, 6]
private theorem checkC_104 : checkBlk 1665 kC_104 = true := by decide +kernel
private def kC_105 : List ℕ := [9, 14, 3, 12, 11, 6, 3, 2, 3, 10, 1, 2, 15, 2, 1, 40]
private theorem checkC_105 : checkBlk 1681 kC_105 = true := by decide +kernel
private def kC_106 : List ℕ := [1, 12, 3, 4, 9, 4, 5, 2, 25, 8, 1, 16, 5, 6, 3, 4]
private theorem checkC_106 : checkBlk 1697 kC_106 = true := by decide +kernel
private def kC_107 : List ℕ := [3, 6, 5, 2, 7, 2, 1, 4, 1, 8, 3, 10, 15, 4, 11, 2]
private theorem checkC_107 : checkBlk 1713 kC_107 = true := by decide +kernel
private def kC_108 : List ℕ := [9, 10, 1, 4, 5, 8, 15, 2, 3, 4, 1, 8, 21, 2, 3, 10]
private theorem checkC_108 : checkBlk 1729 kC_108 = true := by decide +kernel
private def kC_109 : List ℕ := [1, 8, 7, 2, 3, 6, 1, 14, 7, 2, 11, 4, 1, 6, 7, 10]
private theorem checkC_109 : checkBlk 1745 kC_109 = true := by decide +kernel
private def kC_110 : List ℕ := [9, 4, 7, 8, 7, 4, 3, 4, 11, 30, 15, 2, 3, 6, 1, 14]
private theorem checkC_110 : checkBlk 1761 kC_110 = true := by decide +kernel
private def kC_111 : List ℕ := [3, 2, 3, 4, 1, 2, 13, 2, 1, 22, 1, 6, 9, 4, 3, 10]
private theorem checkC_111 : checkBlk 1777 kC_111 = true := by decide +kernel
private def kC_112 : List ℕ := [7, 6, 13, 2, 39, 6, 1, 6, 3, 4, 5, 6, 23, 2, 25, 16]
private theorem checkC_112 : checkBlk 1793 kC_112 = true := by decide +kernel
private def kC_113 : List ℕ := [1, 4, 23, 8, 3, 10, 11, 6, 5, 2, 7, 8, 1, 10, 5, 18]
private theorem checkC_113 : checkBlk 1809 kC_113 = true := by decide +kernel
private def kC_114 : List ℕ := [45, 2, 5, 6, 1, 8, 9, 8, 5, 6, 5, 8, 3, 20, 9, 4]
private theorem checkC_114 : checkBlk 1825 kC_114 = true := by decide +kernel
private def kC_115 : List ℕ := [11, 2, 15, 8, 1, 4, 23, 18, 9, 4, 3, 4, 13, 12, 21, 2]
private theorem checkC_115 : checkBlk 1841 kC_115 = true := by decide +kernel
private def kC_116 : List ℕ := [3, 4, 1, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 16, 1, 2]
private theorem checkC_116 : checkBlk 1857 kC_116 = true := by decide +kernel
private def kC_117 : List ℕ := [7, 2, 1, 6, 1, 6, 3, 4, 9, 10, 7, 2, 7, 4, 1, 46]
private theorem checkC_117 : checkBlk 1873 kC_117 = true := by decide +kernel
private def kC_118 : List ℕ := [5, 12, 3, 4, 9, 12, 11, 2, 3, 10, 1, 6, 13, 2, 3, 10]
private theorem checkC_118 : checkBlk 1889 kC_118 = true := by decide +kernel
private def kC_119 : List ℕ := [1, 6, 5, 2, 21, 4, 1, 4, 7, 6, 7, 8, 47, 18, 11, 6]
private theorem checkC_119 : checkBlk 1905 kC_119 = true := by decide +kernel
private def kC_120 : List ℕ := [3, 8, 3, 6, 7, 2, 13, 2, 1, 4, 1, 8, 13, 10, 5, 24]
private theorem checkC_120 : checkBlk 1921 kC_120 = true := by decide +kernel
private def kC_121 : List ℕ := [11, 6, 3, 16, 3, 10, 5, 2, 49, 2, 1, 10, 1, 20, 13, 4]
private theorem checkC_121 : checkBlk 1937 kC_121 = true := by decide +kernel
private def kC_122 : List ℕ := [5, 6, 5, 6, 9, 4, 5, 12, 17, 8, 3, 8, 11, 4, 5, 2]
private theorem checkC_122 : checkBlk 1953 kC_122 = true := by decide +kernel
private def kC_123 : List ℕ := [3, 8, 1, 4, 5, 2, 7, 4, 1, 4, 29, 6, 19, 2, 3, 16]
private theorem checkC_123 : checkBlk 1969 kC_123 = true := by decide +kernel
private def kC_124 : List ℕ := [1, 8, 3, 2, 3, 4, 1, 2, 3, 2, 1, 4, 1, 2, 7, 10]
private theorem checkC_124 : checkBlk 1985 kC_124 = true := by decide +kernel

end OEIS_A066818_H1

theorem OMA.solution : OMA.R_oeis_a066818_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_124 : n ≤ 1008
  · by_cases h_0_62 : n ≤ 512
    · by_cases h_0_31 : n ≤ 256
      · by_cases h_0_15 : n ≤ 128
        · by_cases h_0_7 : n ≤ 64
          · by_cases h_0_3 : n ≤ 32
            · by_cases h_0_1 : n ≤ 16
              · have hlen : n - 1 < OEIS_A066818_H1.kC_0.length := by
                  change n - 1 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1 _ OEIS_A066818_H1.checkC_0 (n - 1) hlen
                rw [show 1 + (n - 1) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 17 < OEIS_A066818_H1.kC_1.length := by
                  change n - 17 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 17 _ OEIS_A066818_H1.checkC_1 (n - 17) hlen
                rw [show 17 + (n - 17) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_2_3 : n ≤ 48
              · have hlen : n - 33 < OEIS_A066818_H1.kC_2.length := by
                  change n - 33 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 33 _ OEIS_A066818_H1.checkC_2 (n - 33) hlen
                rw [show 33 + (n - 33) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 49 < OEIS_A066818_H1.kC_3.length := by
                  change n - 49 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 49 _ OEIS_A066818_H1.checkC_3 (n - 49) hlen
                rw [show 49 + (n - 49) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_4_7 : n ≤ 96
            · by_cases h_4_5 : n ≤ 80
              · have hlen : n - 65 < OEIS_A066818_H1.kC_4.length := by
                  change n - 65 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 65 _ OEIS_A066818_H1.checkC_4 (n - 65) hlen
                rw [show 65 + (n - 65) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 81 < OEIS_A066818_H1.kC_5.length := by
                  change n - 81 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 81 _ OEIS_A066818_H1.checkC_5 (n - 81) hlen
                rw [show 81 + (n - 81) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_6_7 : n ≤ 112
              · have hlen : n - 97 < OEIS_A066818_H1.kC_6.length := by
                  change n - 97 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 97 _ OEIS_A066818_H1.checkC_6 (n - 97) hlen
                rw [show 97 + (n - 97) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 113 < OEIS_A066818_H1.kC_7.length := by
                  change n - 113 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 113 _ OEIS_A066818_H1.checkC_7 (n - 113) hlen
                rw [show 113 + (n - 113) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
        · by_cases h_8_15 : n ≤ 192
          · by_cases h_8_11 : n ≤ 160
            · by_cases h_8_9 : n ≤ 144
              · have hlen : n - 129 < OEIS_A066818_H1.kC_8.length := by
                  change n - 129 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 129 _ OEIS_A066818_H1.checkC_8 (n - 129) hlen
                rw [show 129 + (n - 129) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 145 < OEIS_A066818_H1.kC_9.length := by
                  change n - 145 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 145 _ OEIS_A066818_H1.checkC_9 (n - 145) hlen
                rw [show 145 + (n - 145) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_10_11 : n ≤ 176
              · have hlen : n - 161 < OEIS_A066818_H1.kC_10.length := by
                  change n - 161 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 161 _ OEIS_A066818_H1.checkC_10 (n - 161) hlen
                rw [show 161 + (n - 161) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 177 < OEIS_A066818_H1.kC_11.length := by
                  change n - 177 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 177 _ OEIS_A066818_H1.checkC_11 (n - 177) hlen
                rw [show 177 + (n - 177) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_12_15 : n ≤ 224
            · by_cases h_12_13 : n ≤ 208
              · have hlen : n - 193 < OEIS_A066818_H1.kC_12.length := by
                  change n - 193 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 193 _ OEIS_A066818_H1.checkC_12 (n - 193) hlen
                rw [show 193 + (n - 193) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 209 < OEIS_A066818_H1.kC_13.length := by
                  change n - 209 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 209 _ OEIS_A066818_H1.checkC_13 (n - 209) hlen
                rw [show 209 + (n - 209) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_14_15 : n ≤ 240
              · have hlen : n - 225 < OEIS_A066818_H1.kC_14.length := by
                  change n - 225 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 225 _ OEIS_A066818_H1.checkC_14 (n - 225) hlen
                rw [show 225 + (n - 225) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 241 < OEIS_A066818_H1.kC_15.length := by
                  change n - 241 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 241 _ OEIS_A066818_H1.checkC_15 (n - 241) hlen
                rw [show 241 + (n - 241) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
      · by_cases h_16_31 : n ≤ 384
        · by_cases h_16_23 : n ≤ 320
          · by_cases h_16_19 : n ≤ 288
            · by_cases h_16_17 : n ≤ 272
              · have hlen : n - 257 < OEIS_A066818_H1.kC_16.length := by
                  change n - 257 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 257 _ OEIS_A066818_H1.checkC_16 (n - 257) hlen
                rw [show 257 + (n - 257) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 273 < OEIS_A066818_H1.kC_17.length := by
                  change n - 273 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 273 _ OEIS_A066818_H1.checkC_17 (n - 273) hlen
                rw [show 273 + (n - 273) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_18_19 : n ≤ 304
              · have hlen : n - 289 < OEIS_A066818_H1.kC_18.length := by
                  change n - 289 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 289 _ OEIS_A066818_H1.checkC_18 (n - 289) hlen
                rw [show 289 + (n - 289) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 305 < OEIS_A066818_H1.kC_19.length := by
                  change n - 305 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 305 _ OEIS_A066818_H1.checkC_19 (n - 305) hlen
                rw [show 305 + (n - 305) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_20_23 : n ≤ 352
            · by_cases h_20_21 : n ≤ 336
              · have hlen : n - 321 < OEIS_A066818_H1.kC_20.length := by
                  change n - 321 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 321 _ OEIS_A066818_H1.checkC_20 (n - 321) hlen
                rw [show 321 + (n - 321) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 337 < OEIS_A066818_H1.kC_21.length := by
                  change n - 337 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 337 _ OEIS_A066818_H1.checkC_21 (n - 337) hlen
                rw [show 337 + (n - 337) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_22_23 : n ≤ 368
              · have hlen : n - 353 < OEIS_A066818_H1.kC_22.length := by
                  change n - 353 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 353 _ OEIS_A066818_H1.checkC_22 (n - 353) hlen
                rw [show 353 + (n - 353) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 369 < OEIS_A066818_H1.kC_23.length := by
                  change n - 369 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 369 _ OEIS_A066818_H1.checkC_23 (n - 369) hlen
                rw [show 369 + (n - 369) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
        · by_cases h_24_31 : n ≤ 448
          · by_cases h_24_27 : n ≤ 416
            · by_cases h_24_25 : n ≤ 400
              · have hlen : n - 385 < OEIS_A066818_H1.kC_24.length := by
                  change n - 385 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 385 _ OEIS_A066818_H1.checkC_24 (n - 385) hlen
                rw [show 385 + (n - 385) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 401 < OEIS_A066818_H1.kC_25.length := by
                  change n - 401 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 401 _ OEIS_A066818_H1.checkC_25 (n - 401) hlen
                rw [show 401 + (n - 401) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_26_27 : n ≤ 432
              · have hlen : n - 417 < OEIS_A066818_H1.kC_26.length := by
                  change n - 417 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 417 _ OEIS_A066818_H1.checkC_26 (n - 417) hlen
                rw [show 417 + (n - 417) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 433 < OEIS_A066818_H1.kC_27.length := by
                  change n - 433 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 433 _ OEIS_A066818_H1.checkC_27 (n - 433) hlen
                rw [show 433 + (n - 433) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_28_31 : n ≤ 480
            · by_cases h_28_29 : n ≤ 464
              · have hlen : n - 449 < OEIS_A066818_H1.kC_28.length := by
                  change n - 449 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 449 _ OEIS_A066818_H1.checkC_28 (n - 449) hlen
                rw [show 449 + (n - 449) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 465 < OEIS_A066818_H1.kC_29.length := by
                  change n - 465 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 465 _ OEIS_A066818_H1.checkC_29 (n - 465) hlen
                rw [show 465 + (n - 465) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_30_31 : n ≤ 496
              · have hlen : n - 481 < OEIS_A066818_H1.kC_30.length := by
                  change n - 481 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 481 _ OEIS_A066818_H1.checkC_30 (n - 481) hlen
                rw [show 481 + (n - 481) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 497 < OEIS_A066818_H1.kC_31.length := by
                  change n - 497 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 497 _ OEIS_A066818_H1.checkC_31 (n - 497) hlen
                rw [show 497 + (n - 497) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
    · by_cases h_32_62 : n ≤ 768
      · by_cases h_32_47 : n ≤ 640
        · by_cases h_32_39 : n ≤ 576
          · by_cases h_32_35 : n ≤ 544
            · by_cases h_32_33 : n ≤ 528
              · have hlen : n - 513 < OEIS_A066818_H1.kC_32.length := by
                  change n - 513 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 513 _ OEIS_A066818_H1.checkC_32 (n - 513) hlen
                rw [show 513 + (n - 513) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 529 < OEIS_A066818_H1.kC_33.length := by
                  change n - 529 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 529 _ OEIS_A066818_H1.checkC_33 (n - 529) hlen
                rw [show 529 + (n - 529) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_34_35 : n ≤ 560
              · have hlen : n - 545 < OEIS_A066818_H1.kC_34.length := by
                  change n - 545 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 545 _ OEIS_A066818_H1.checkC_34 (n - 545) hlen
                rw [show 545 + (n - 545) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 561 < OEIS_A066818_H1.kC_35.length := by
                  change n - 561 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 561 _ OEIS_A066818_H1.checkC_35 (n - 561) hlen
                rw [show 561 + (n - 561) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_36_39 : n ≤ 608
            · by_cases h_36_37 : n ≤ 592
              · have hlen : n - 577 < OEIS_A066818_H1.kC_36.length := by
                  change n - 577 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 577 _ OEIS_A066818_H1.checkC_36 (n - 577) hlen
                rw [show 577 + (n - 577) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 593 < OEIS_A066818_H1.kC_37.length := by
                  change n - 593 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 593 _ OEIS_A066818_H1.checkC_37 (n - 593) hlen
                rw [show 593 + (n - 593) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_38_39 : n ≤ 624
              · have hlen : n - 609 < OEIS_A066818_H1.kC_38.length := by
                  change n - 609 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 609 _ OEIS_A066818_H1.checkC_38 (n - 609) hlen
                rw [show 609 + (n - 609) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 625 < OEIS_A066818_H1.kC_39.length := by
                  change n - 625 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 625 _ OEIS_A066818_H1.checkC_39 (n - 625) hlen
                rw [show 625 + (n - 625) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
        · by_cases h_40_47 : n ≤ 704
          · by_cases h_40_43 : n ≤ 672
            · by_cases h_40_41 : n ≤ 656
              · have hlen : n - 641 < OEIS_A066818_H1.kC_40.length := by
                  change n - 641 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 641 _ OEIS_A066818_H1.checkC_40 (n - 641) hlen
                rw [show 641 + (n - 641) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 657 < OEIS_A066818_H1.kC_41.length := by
                  change n - 657 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 657 _ OEIS_A066818_H1.checkC_41 (n - 657) hlen
                rw [show 657 + (n - 657) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_42_43 : n ≤ 688
              · have hlen : n - 673 < OEIS_A066818_H1.kC_42.length := by
                  change n - 673 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 673 _ OEIS_A066818_H1.checkC_42 (n - 673) hlen
                rw [show 673 + (n - 673) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 689 < OEIS_A066818_H1.kC_43.length := by
                  change n - 689 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 689 _ OEIS_A066818_H1.checkC_43 (n - 689) hlen
                rw [show 689 + (n - 689) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_44_47 : n ≤ 736
            · by_cases h_44_45 : n ≤ 720
              · have hlen : n - 705 < OEIS_A066818_H1.kC_44.length := by
                  change n - 705 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 705 _ OEIS_A066818_H1.checkC_44 (n - 705) hlen
                rw [show 705 + (n - 705) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 721 < OEIS_A066818_H1.kC_45.length := by
                  change n - 721 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 721 _ OEIS_A066818_H1.checkC_45 (n - 721) hlen
                rw [show 721 + (n - 721) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_46_47 : n ≤ 752
              · have hlen : n - 737 < OEIS_A066818_H1.kC_46.length := by
                  change n - 737 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 737 _ OEIS_A066818_H1.checkC_46 (n - 737) hlen
                rw [show 737 + (n - 737) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 753 < OEIS_A066818_H1.kC_47.length := by
                  change n - 753 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 753 _ OEIS_A066818_H1.checkC_47 (n - 753) hlen
                rw [show 753 + (n - 753) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
      · by_cases h_48_62 : n ≤ 896
        · by_cases h_48_55 : n ≤ 832
          · by_cases h_48_51 : n ≤ 800
            · by_cases h_48_49 : n ≤ 784
              · have hlen : n - 769 < OEIS_A066818_H1.kC_48.length := by
                  change n - 769 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 769 _ OEIS_A066818_H1.checkC_48 (n - 769) hlen
                rw [show 769 + (n - 769) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 785 < OEIS_A066818_H1.kC_49.length := by
                  change n - 785 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 785 _ OEIS_A066818_H1.checkC_49 (n - 785) hlen
                rw [show 785 + (n - 785) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_50_51 : n ≤ 816
              · have hlen : n - 801 < OEIS_A066818_H1.kC_50.length := by
                  change n - 801 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 801 _ OEIS_A066818_H1.checkC_50 (n - 801) hlen
                rw [show 801 + (n - 801) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 817 < OEIS_A066818_H1.kC_51.length := by
                  change n - 817 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 817 _ OEIS_A066818_H1.checkC_51 (n - 817) hlen
                rw [show 817 + (n - 817) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_52_55 : n ≤ 864
            · by_cases h_52_53 : n ≤ 848
              · have hlen : n - 833 < OEIS_A066818_H1.kC_52.length := by
                  change n - 833 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 833 _ OEIS_A066818_H1.checkC_52 (n - 833) hlen
                rw [show 833 + (n - 833) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 849 < OEIS_A066818_H1.kC_53.length := by
                  change n - 849 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 849 _ OEIS_A066818_H1.checkC_53 (n - 849) hlen
                rw [show 849 + (n - 849) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_54_55 : n ≤ 880
              · have hlen : n - 865 < OEIS_A066818_H1.kC_54.length := by
                  change n - 865 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 865 _ OEIS_A066818_H1.checkC_54 (n - 865) hlen
                rw [show 865 + (n - 865) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 881 < OEIS_A066818_H1.kC_55.length := by
                  change n - 881 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 881 _ OEIS_A066818_H1.checkC_55 (n - 881) hlen
                rw [show 881 + (n - 881) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
        · by_cases h_56_62 : n ≤ 960
          · by_cases h_56_59 : n ≤ 928
            · by_cases h_56_57 : n ≤ 912
              · have hlen : n - 897 < OEIS_A066818_H1.kC_56.length := by
                  change n - 897 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 897 _ OEIS_A066818_H1.checkC_56 (n - 897) hlen
                rw [show 897 + (n - 897) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 913 < OEIS_A066818_H1.kC_57.length := by
                  change n - 913 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 913 _ OEIS_A066818_H1.checkC_57 (n - 913) hlen
                rw [show 913 + (n - 913) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_58_59 : n ≤ 944
              · have hlen : n - 929 < OEIS_A066818_H1.kC_58.length := by
                  change n - 929 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 929 _ OEIS_A066818_H1.checkC_58 (n - 929) hlen
                rw [show 929 + (n - 929) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 945 < OEIS_A066818_H1.kC_59.length := by
                  change n - 945 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 945 _ OEIS_A066818_H1.checkC_59 (n - 945) hlen
                rw [show 945 + (n - 945) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_60_62 : n ≤ 992
            · by_cases h_60_61 : n ≤ 976
              · have hlen : n - 961 < OEIS_A066818_H1.kC_60.length := by
                  change n - 961 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 961 _ OEIS_A066818_H1.checkC_60 (n - 961) hlen
                rw [show 961 + (n - 961) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 977 < OEIS_A066818_H1.kC_61.length := by
                  change n - 977 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 977 _ OEIS_A066818_H1.checkC_61 (n - 977) hlen
                rw [show 977 + (n - 977) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · have hlen : n - 993 < OEIS_A066818_H1.kC_62.length := by
                change n - 993 < 16; omega
              have hchk := OEIS_A066818_H1.checkBlk_sound 993 _ OEIS_A066818_H1.checkC_62 (n - 993) hlen
              rw [show 993 + (n - 993) = n by omega] at hchk
              exact OEIS_A066818_H1.checkWit_sound hchk
  · by_cases h_63_124 : n ≤ 1504
    · by_cases h_63_93 : n ≤ 1264
      · by_cases h_63_78 : n ≤ 1136
        · by_cases h_63_70 : n ≤ 1072
          · by_cases h_63_66 : n ≤ 1040
            · by_cases h_63_64 : n ≤ 1024
              · have hlen : n - 1009 < OEIS_A066818_H1.kC_63.length := by
                  change n - 1009 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1009 _ OEIS_A066818_H1.checkC_63 (n - 1009) hlen
                rw [show 1009 + (n - 1009) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1025 < OEIS_A066818_H1.kC_64.length := by
                  change n - 1025 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1025 _ OEIS_A066818_H1.checkC_64 (n - 1025) hlen
                rw [show 1025 + (n - 1025) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_65_66 : n ≤ 1056
              · have hlen : n - 1041 < OEIS_A066818_H1.kC_65.length := by
                  change n - 1041 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1041 _ OEIS_A066818_H1.checkC_65 (n - 1041) hlen
                rw [show 1041 + (n - 1041) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1057 < OEIS_A066818_H1.kC_66.length := by
                  change n - 1057 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1057 _ OEIS_A066818_H1.checkC_66 (n - 1057) hlen
                rw [show 1057 + (n - 1057) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_67_70 : n ≤ 1104
            · by_cases h_67_68 : n ≤ 1088
              · have hlen : n - 1073 < OEIS_A066818_H1.kC_67.length := by
                  change n - 1073 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1073 _ OEIS_A066818_H1.checkC_67 (n - 1073) hlen
                rw [show 1073 + (n - 1073) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1089 < OEIS_A066818_H1.kC_68.length := by
                  change n - 1089 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1089 _ OEIS_A066818_H1.checkC_68 (n - 1089) hlen
                rw [show 1089 + (n - 1089) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_69_70 : n ≤ 1120
              · have hlen : n - 1105 < OEIS_A066818_H1.kC_69.length := by
                  change n - 1105 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1105 _ OEIS_A066818_H1.checkC_69 (n - 1105) hlen
                rw [show 1105 + (n - 1105) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1121 < OEIS_A066818_H1.kC_70.length := by
                  change n - 1121 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1121 _ OEIS_A066818_H1.checkC_70 (n - 1121) hlen
                rw [show 1121 + (n - 1121) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
        · by_cases h_71_78 : n ≤ 1200
          · by_cases h_71_74 : n ≤ 1168
            · by_cases h_71_72 : n ≤ 1152
              · have hlen : n - 1137 < OEIS_A066818_H1.kC_71.length := by
                  change n - 1137 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1137 _ OEIS_A066818_H1.checkC_71 (n - 1137) hlen
                rw [show 1137 + (n - 1137) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1153 < OEIS_A066818_H1.kC_72.length := by
                  change n - 1153 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1153 _ OEIS_A066818_H1.checkC_72 (n - 1153) hlen
                rw [show 1153 + (n - 1153) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_73_74 : n ≤ 1184
              · have hlen : n - 1169 < OEIS_A066818_H1.kC_73.length := by
                  change n - 1169 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1169 _ OEIS_A066818_H1.checkC_73 (n - 1169) hlen
                rw [show 1169 + (n - 1169) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1185 < OEIS_A066818_H1.kC_74.length := by
                  change n - 1185 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1185 _ OEIS_A066818_H1.checkC_74 (n - 1185) hlen
                rw [show 1185 + (n - 1185) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_75_78 : n ≤ 1232
            · by_cases h_75_76 : n ≤ 1216
              · have hlen : n - 1201 < OEIS_A066818_H1.kC_75.length := by
                  change n - 1201 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1201 _ OEIS_A066818_H1.checkC_75 (n - 1201) hlen
                rw [show 1201 + (n - 1201) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1217 < OEIS_A066818_H1.kC_76.length := by
                  change n - 1217 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1217 _ OEIS_A066818_H1.checkC_76 (n - 1217) hlen
                rw [show 1217 + (n - 1217) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_77_78 : n ≤ 1248
              · have hlen : n - 1233 < OEIS_A066818_H1.kC_77.length := by
                  change n - 1233 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1233 _ OEIS_A066818_H1.checkC_77 (n - 1233) hlen
                rw [show 1233 + (n - 1233) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1249 < OEIS_A066818_H1.kC_78.length := by
                  change n - 1249 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1249 _ OEIS_A066818_H1.checkC_78 (n - 1249) hlen
                rw [show 1249 + (n - 1249) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
      · by_cases h_79_93 : n ≤ 1392
        · by_cases h_79_86 : n ≤ 1328
          · by_cases h_79_82 : n ≤ 1296
            · by_cases h_79_80 : n ≤ 1280
              · have hlen : n - 1265 < OEIS_A066818_H1.kC_79.length := by
                  change n - 1265 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1265 _ OEIS_A066818_H1.checkC_79 (n - 1265) hlen
                rw [show 1265 + (n - 1265) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1281 < OEIS_A066818_H1.kC_80.length := by
                  change n - 1281 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1281 _ OEIS_A066818_H1.checkC_80 (n - 1281) hlen
                rw [show 1281 + (n - 1281) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_81_82 : n ≤ 1312
              · have hlen : n - 1297 < OEIS_A066818_H1.kC_81.length := by
                  change n - 1297 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1297 _ OEIS_A066818_H1.checkC_81 (n - 1297) hlen
                rw [show 1297 + (n - 1297) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1313 < OEIS_A066818_H1.kC_82.length := by
                  change n - 1313 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1313 _ OEIS_A066818_H1.checkC_82 (n - 1313) hlen
                rw [show 1313 + (n - 1313) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_83_86 : n ≤ 1360
            · by_cases h_83_84 : n ≤ 1344
              · have hlen : n - 1329 < OEIS_A066818_H1.kC_83.length := by
                  change n - 1329 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1329 _ OEIS_A066818_H1.checkC_83 (n - 1329) hlen
                rw [show 1329 + (n - 1329) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1345 < OEIS_A066818_H1.kC_84.length := by
                  change n - 1345 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1345 _ OEIS_A066818_H1.checkC_84 (n - 1345) hlen
                rw [show 1345 + (n - 1345) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_85_86 : n ≤ 1376
              · have hlen : n - 1361 < OEIS_A066818_H1.kC_85.length := by
                  change n - 1361 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1361 _ OEIS_A066818_H1.checkC_85 (n - 1361) hlen
                rw [show 1361 + (n - 1361) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1377 < OEIS_A066818_H1.kC_86.length := by
                  change n - 1377 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1377 _ OEIS_A066818_H1.checkC_86 (n - 1377) hlen
                rw [show 1377 + (n - 1377) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
        · by_cases h_87_93 : n ≤ 1456
          · by_cases h_87_90 : n ≤ 1424
            · by_cases h_87_88 : n ≤ 1408
              · have hlen : n - 1393 < OEIS_A066818_H1.kC_87.length := by
                  change n - 1393 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1393 _ OEIS_A066818_H1.checkC_87 (n - 1393) hlen
                rw [show 1393 + (n - 1393) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1409 < OEIS_A066818_H1.kC_88.length := by
                  change n - 1409 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1409 _ OEIS_A066818_H1.checkC_88 (n - 1409) hlen
                rw [show 1409 + (n - 1409) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_89_90 : n ≤ 1440
              · have hlen : n - 1425 < OEIS_A066818_H1.kC_89.length := by
                  change n - 1425 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1425 _ OEIS_A066818_H1.checkC_89 (n - 1425) hlen
                rw [show 1425 + (n - 1425) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1441 < OEIS_A066818_H1.kC_90.length := by
                  change n - 1441 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1441 _ OEIS_A066818_H1.checkC_90 (n - 1441) hlen
                rw [show 1441 + (n - 1441) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_91_93 : n ≤ 1488
            · by_cases h_91_92 : n ≤ 1472
              · have hlen : n - 1457 < OEIS_A066818_H1.kC_91.length := by
                  change n - 1457 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1457 _ OEIS_A066818_H1.checkC_91 (n - 1457) hlen
                rw [show 1457 + (n - 1457) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1473 < OEIS_A066818_H1.kC_92.length := by
                  change n - 1473 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1473 _ OEIS_A066818_H1.checkC_92 (n - 1473) hlen
                rw [show 1473 + (n - 1473) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · have hlen : n - 1489 < OEIS_A066818_H1.kC_93.length := by
                change n - 1489 < 16; omega
              have hchk := OEIS_A066818_H1.checkBlk_sound 1489 _ OEIS_A066818_H1.checkC_93 (n - 1489) hlen
              rw [show 1489 + (n - 1489) = n by omega] at hchk
              exact OEIS_A066818_H1.checkWit_sound hchk
    · by_cases h_94_124 : n ≤ 1760
      · by_cases h_94_109 : n ≤ 1632
        · by_cases h_94_101 : n ≤ 1568
          · by_cases h_94_97 : n ≤ 1536
            · by_cases h_94_95 : n ≤ 1520
              · have hlen : n - 1505 < OEIS_A066818_H1.kC_94.length := by
                  change n - 1505 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1505 _ OEIS_A066818_H1.checkC_94 (n - 1505) hlen
                rw [show 1505 + (n - 1505) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1521 < OEIS_A066818_H1.kC_95.length := by
                  change n - 1521 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1521 _ OEIS_A066818_H1.checkC_95 (n - 1521) hlen
                rw [show 1521 + (n - 1521) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_96_97 : n ≤ 1552
              · have hlen : n - 1537 < OEIS_A066818_H1.kC_96.length := by
                  change n - 1537 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1537 _ OEIS_A066818_H1.checkC_96 (n - 1537) hlen
                rw [show 1537 + (n - 1537) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1553 < OEIS_A066818_H1.kC_97.length := by
                  change n - 1553 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1553 _ OEIS_A066818_H1.checkC_97 (n - 1553) hlen
                rw [show 1553 + (n - 1553) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_98_101 : n ≤ 1600
            · by_cases h_98_99 : n ≤ 1584
              · have hlen : n - 1569 < OEIS_A066818_H1.kC_98.length := by
                  change n - 1569 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1569 _ OEIS_A066818_H1.checkC_98 (n - 1569) hlen
                rw [show 1569 + (n - 1569) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1585 < OEIS_A066818_H1.kC_99.length := by
                  change n - 1585 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1585 _ OEIS_A066818_H1.checkC_99 (n - 1585) hlen
                rw [show 1585 + (n - 1585) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_100_101 : n ≤ 1616
              · have hlen : n - 1601 < OEIS_A066818_H1.kC_100.length := by
                  change n - 1601 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1601 _ OEIS_A066818_H1.checkC_100 (n - 1601) hlen
                rw [show 1601 + (n - 1601) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1617 < OEIS_A066818_H1.kC_101.length := by
                  change n - 1617 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1617 _ OEIS_A066818_H1.checkC_101 (n - 1617) hlen
                rw [show 1617 + (n - 1617) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
        · by_cases h_102_109 : n ≤ 1696
          · by_cases h_102_105 : n ≤ 1664
            · by_cases h_102_103 : n ≤ 1648
              · have hlen : n - 1633 < OEIS_A066818_H1.kC_102.length := by
                  change n - 1633 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1633 _ OEIS_A066818_H1.checkC_102 (n - 1633) hlen
                rw [show 1633 + (n - 1633) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1649 < OEIS_A066818_H1.kC_103.length := by
                  change n - 1649 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1649 _ OEIS_A066818_H1.checkC_103 (n - 1649) hlen
                rw [show 1649 + (n - 1649) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_104_105 : n ≤ 1680
              · have hlen : n - 1665 < OEIS_A066818_H1.kC_104.length := by
                  change n - 1665 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1665 _ OEIS_A066818_H1.checkC_104 (n - 1665) hlen
                rw [show 1665 + (n - 1665) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1681 < OEIS_A066818_H1.kC_105.length := by
                  change n - 1681 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1681 _ OEIS_A066818_H1.checkC_105 (n - 1681) hlen
                rw [show 1681 + (n - 1681) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_106_109 : n ≤ 1728
            · by_cases h_106_107 : n ≤ 1712
              · have hlen : n - 1697 < OEIS_A066818_H1.kC_106.length := by
                  change n - 1697 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1697 _ OEIS_A066818_H1.checkC_106 (n - 1697) hlen
                rw [show 1697 + (n - 1697) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1713 < OEIS_A066818_H1.kC_107.length := by
                  change n - 1713 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1713 _ OEIS_A066818_H1.checkC_107 (n - 1713) hlen
                rw [show 1713 + (n - 1713) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_108_109 : n ≤ 1744
              · have hlen : n - 1729 < OEIS_A066818_H1.kC_108.length := by
                  change n - 1729 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1729 _ OEIS_A066818_H1.checkC_108 (n - 1729) hlen
                rw [show 1729 + (n - 1729) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1745 < OEIS_A066818_H1.kC_109.length := by
                  change n - 1745 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1745 _ OEIS_A066818_H1.checkC_109 (n - 1745) hlen
                rw [show 1745 + (n - 1745) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
      · by_cases h_110_124 : n ≤ 1888
        · by_cases h_110_117 : n ≤ 1824
          · by_cases h_110_113 : n ≤ 1792
            · by_cases h_110_111 : n ≤ 1776
              · have hlen : n - 1761 < OEIS_A066818_H1.kC_110.length := by
                  change n - 1761 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1761 _ OEIS_A066818_H1.checkC_110 (n - 1761) hlen
                rw [show 1761 + (n - 1761) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1777 < OEIS_A066818_H1.kC_111.length := by
                  change n - 1777 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1777 _ OEIS_A066818_H1.checkC_111 (n - 1777) hlen
                rw [show 1777 + (n - 1777) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_112_113 : n ≤ 1808
              · have hlen : n - 1793 < OEIS_A066818_H1.kC_112.length := by
                  change n - 1793 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1793 _ OEIS_A066818_H1.checkC_112 (n - 1793) hlen
                rw [show 1793 + (n - 1793) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1809 < OEIS_A066818_H1.kC_113.length := by
                  change n - 1809 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1809 _ OEIS_A066818_H1.checkC_113 (n - 1809) hlen
                rw [show 1809 + (n - 1809) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_114_117 : n ≤ 1856
            · by_cases h_114_115 : n ≤ 1840
              · have hlen : n - 1825 < OEIS_A066818_H1.kC_114.length := by
                  change n - 1825 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1825 _ OEIS_A066818_H1.checkC_114 (n - 1825) hlen
                rw [show 1825 + (n - 1825) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1841 < OEIS_A066818_H1.kC_115.length := by
                  change n - 1841 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1841 _ OEIS_A066818_H1.checkC_115 (n - 1841) hlen
                rw [show 1841 + (n - 1841) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_116_117 : n ≤ 1872
              · have hlen : n - 1857 < OEIS_A066818_H1.kC_116.length := by
                  change n - 1857 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1857 _ OEIS_A066818_H1.checkC_116 (n - 1857) hlen
                rw [show 1857 + (n - 1857) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1873 < OEIS_A066818_H1.kC_117.length := by
                  change n - 1873 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1873 _ OEIS_A066818_H1.checkC_117 (n - 1873) hlen
                rw [show 1873 + (n - 1873) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
        · by_cases h_118_124 : n ≤ 1952
          · by_cases h_118_121 : n ≤ 1920
            · by_cases h_118_119 : n ≤ 1904
              · have hlen : n - 1889 < OEIS_A066818_H1.kC_118.length := by
                  change n - 1889 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1889 _ OEIS_A066818_H1.checkC_118 (n - 1889) hlen
                rw [show 1889 + (n - 1889) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1905 < OEIS_A066818_H1.kC_119.length := by
                  change n - 1905 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1905 _ OEIS_A066818_H1.checkC_119 (n - 1905) hlen
                rw [show 1905 + (n - 1905) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · by_cases h_120_121 : n ≤ 1936
              · have hlen : n - 1921 < OEIS_A066818_H1.kC_120.length := by
                  change n - 1921 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1921 _ OEIS_A066818_H1.checkC_120 (n - 1921) hlen
                rw [show 1921 + (n - 1921) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1937 < OEIS_A066818_H1.kC_121.length := by
                  change n - 1937 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1937 _ OEIS_A066818_H1.checkC_121 (n - 1937) hlen
                rw [show 1937 + (n - 1937) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
          · by_cases h_122_124 : n ≤ 1984
            · by_cases h_122_123 : n ≤ 1968
              · have hlen : n - 1953 < OEIS_A066818_H1.kC_122.length := by
                  change n - 1953 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1953 _ OEIS_A066818_H1.checkC_122 (n - 1953) hlen
                rw [show 1953 + (n - 1953) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
              · have hlen : n - 1969 < OEIS_A066818_H1.kC_123.length := by
                  change n - 1969 < 16; omega
                have hchk := OEIS_A066818_H1.checkBlk_sound 1969 _ OEIS_A066818_H1.checkC_123 (n - 1969) hlen
                rw [show 1969 + (n - 1969) = n by omega] at hchk
                exact OEIS_A066818_H1.checkWit_sound hchk
            · have hlen : n - 1985 < OEIS_A066818_H1.kC_124.length := by
                change n - 1985 < 16; omega
              have hchk := OEIS_A066818_H1.checkBlk_sound 1985 _ OEIS_A066818_H1.checkC_124 (n - 1985) hlen
              rw [show 1985 + (n - 1985) = n by omega] at hchk
              exact OEIS_A066818_H1.checkWit_sound hchk
