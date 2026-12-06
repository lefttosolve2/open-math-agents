import OMAReductions.R_oeis_a319012_R1

-- Step oeis-a319012.R1.H1: hypothesis H1 of reduction oeis-a319012.R1
-- Credit: @58trgrgy2s-oss
-- The first 256 primes are pinned (kernel trial-division certificates for all m < 1620), so a n is
-- computed for n <= 16: a 2 = 9, a 3 = 36 are squares and the others lie strictly between consecutive squares.

namespace OMA.P_oeis_a319012_R1_H1

/-- Trial division: `pl n f d` checks no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- `w` is a proper divisor of `n` -/
def divB (n w : ℕ) : Bool := decide (1 < w) && decide (w < n) && n % w == 0

theorem not_prime_of_divB {n w : ℕ} (h : divB n w = true) : ¬ n.Prime := by
  simp only [divB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  intro hp
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h.2) with h' | h' <;> omega

/-- First `d ≥ 2` dividing `n` within the fuel (only used as a witness, checked by `divB`). -/
def sf (n : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | f + 1, d => if n % d == 0 then d else sf n f (d + 1)

/-- The first 256 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619]

def chk (m : ℕ) : Bool := ptest m || decide (m < 2) || divB m (sf m m 2)

def allB : ℕ → Bool
  | 0 => true
  | k + 1 => chk k && allB k

theorem allB_spec : ∀ k, allB k = true → ∀ m < k, chk m = true := by
  intro k
  induction k with
  | zero => intro _ m hm; omega
  | succ k ih =>
    intro h m hm
    simp only [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact ih h.2 m hm
    · exact h.1

theorem allB_ok : allB 1620 = true := by decide +kernel

theorem L_eq : L = (List.range 1620).filter ptest := by decide +kernel

theorem L_sorted : L.Pairwise (· < ·) := by
  rw [L_eq]; exact List.Pairwise.filter _ List.pairwise_lt_range

theorem L_lt : ∀ x ∈ L, x < 1620 := by
  intro x hx
  rw [L_eq, List.mem_filter, List.mem_range] at hx
  exact hx.1

theorem L_iff (m : ℕ) (hm : m < 1620) : m.Prime ↔ m ∈ L := by
  rw [L_eq, List.mem_filter, List.mem_range]
  have hc := allB_spec 1620 allB_ok m hm
  constructor
  · intro hp
    refine ⟨hm, ?_⟩
    simp only [chk, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (h | h) | h
    · exact h
    · have := hp.two_le; omega
    · exact absurd hp (not_prime_of_divB h)
  · rintro ⟨-, h⟩
    exact ptest_sound m h

theorem L_len : L.length = 256 := by decide +kernel

/-- If `L` is strictly increasing, below `B`, and lists exactly the `m < B` with `P m`, then the
`i`-th element of `P` is `L[i]`. -/
theorem nth_of_list (P : ℕ → Prop) (L : List ℕ) (B : ℕ) (hs : L.Pairwise (· < ·))
    (hB : ∀ x ∈ L, x < B) (hiff : ∀ m < B, P m ↔ m ∈ L) (i : ℕ) (hi : i < L.length) :
    Nat.nth P i = L[i] := by
  classical
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hx : P (L[i]) := (hiff _ (hB _ hmem)).2 hmem
  have hcount : Nat.count P (L[i]) = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (L[i])).filter P = (L.take i).toFinset := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hm, hp⟩
        have hmL := (hiff m (lt_trans hm (hB _ hmem))).1 hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmL
        rw [List.mem_take_iff_getElem]
        refine ⟨j, by
          refine lt_min ?_ hj
          by_contra hc
          push Not at hc
          rcases Nat.eq_or_lt_of_le hc with h | h
          · subst h; omega
          · exact absurd hm (not_lt.2 (le_of_lt (List.pairwise_iff_getElem.1 hs _ _ hi hj h))), by
          simp⟩
      · intro hm
        rw [List.mem_take_iff_getElem] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        have hjl : j < L.length := lt_of_lt_of_le hj (min_le_right _ _)
        have hji : j < i := lt_of_lt_of_le hj (min_le_left _ _)
        refine ⟨List.pairwise_iff_getElem.1 hs _ _ hjl hi hji, ?_⟩
        exact (hiff _ (hB _ (List.getElem_mem hjl))).2 (List.getElem_mem hjl)
    have hnd : L.Nodup := hs.imp ne_of_lt
    rw [hset, List.card_toFinset, List.Nodup.dedup (hnd.sublist (List.take_sublist _ _)), List.length_take]
    omega
  have h := Nat.nth_count hx
  rw [hcount] at h
  exact h

theorem nthP (i : ℕ) (hi : i < 256) : Nat.nth Nat.Prime i = L.getD i 0 := by
  have hi' : i < L.length := by rw [L_len]; exact hi
  rw [nth_of_list Nat.Prime L 1620 L_sorted L_lt
    L_iff i hi']
  rw [List.getD_eq_getElem _ _ hi']

def aa (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, L.getD (n * (i - 1) + i - 1) 0

theorem a_eq (n : ℕ) (hn : n ≤ 16) : OMA.S_oeis_a319012.a n = aa n := by
  unfold OMA.S_oeis_a319012.a aa
  refine Finset.sum_congr rfl (fun i hi => nthP _ ?_)
  rw [Finset.mem_Icc] at hi
  have : n * (i - 1) ≤ 16 * 15 := Nat.mul_le_mul hn (by omega)
  omega

theorem not_sq (s k : ℕ) (h1 : k * k < s) (h2 : s < (k + 1) * (k + 1)) : ¬ IsSquare s := by
  rintro ⟨r, rfl⟩
  have a1 : k < r := Nat.mul_self_lt_mul_self_iff.mp h1
  have a2 : r < k + 1 := Nat.mul_self_lt_mul_self_iff.mp h2
  omega

def V : List ℕ := [2, 9, 36, 99, 224, 407, 724, 1129, 1700, 2451, 3382, 4543, 5986, 7661, 9724, 12041]

theorem vals : ∀ n < 17, 1 ≤ n → aa n = V.getD (n - 1) 0 := by
  decide +kernel

end OMA.P_oeis_a319012_R1_H1

open OMA.P_oeis_a319012_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a319012_R1.H1 := by
  intro n h1 h16
  rw [a_eq n h16, vals n (by omega) h1]
  interval_cases n
  · exact iff_of_false (not_sq 2 1 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_true ⟨3, rfl⟩ (by omega)
  · exact iff_of_true ⟨6, rfl⟩ (by omega)
  · exact iff_of_false (not_sq 99 9 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 224 14 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 407 20 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 724 26 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 1129 33 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 1700 41 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 2451 49 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 3382 58 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 4543 67 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 5986 77 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 7661 87 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 9724 98 (by norm_num) (by norm_num)) (by omega)
  · exact iff_of_false (not_sq 12041 109 (by norm_num) (by norm_num)) (by omega)
