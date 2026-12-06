import OMAReductions.R_oeis_a335226_R1

-- Step oeis-a335226.R1.H1: hypothesis H1 of reduction oeis-a335226.R1
-- Credit: @YevhenDiachenko0

/-!
# A335226, step H1: `22564` has `2 * G 45128 < G 90256`

The two Goldbach counts are computed by the kernel: `G 45128 = 293` and `G 90256 = 588`,
so `2 * 293 = 586 < 588`. Primality below `90601 = 301 ^ 2` is decided by trial division by the
primes below `301` while `d * d ≤ n`, proved equivalent to `Nat.Prime`; the
filter defining `G` is rewritten as a sum over `range (2 ^ h)` that a balanced binary
recursion (`cnt`) evaluates.
-/

namespace OMA.K1_oeis_a335226_H1

open Finset OMA.S_oeis_a335226

/-- The primes below `301`. -/
def P300 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
    193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

theorem P300_two_le : ∀ d ∈ P300, 2 ≤ d := by decide +kernel

theorem P300_sorted : P300.Pairwise (· < ·) := by decide +kernel

/-- Every number in `[2, 301)` missing from `P300` has a proper divisor. -/
theorem P300_complete : ∀ d < 301, 2 ≤ d → d ∉ P300 → ∃ k < d, 2 ≤ k ∧ d % k = 0 := by
  decide +kernel

/-- Trial division of `n` by the entries of `L` while `d * d ≤ n`. -/
def tdl (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => if n < d * d then true else if n % d = 0 then false else tdl n ds

theorem tdl_sound (n : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) → tdl n L = true →
    ∀ q ∈ L, q * q ≤ n → n % q ≠ 0 := by
  intro L
  induction L with
  | nil => intro _ _ q hq; simp at hq
  | cons d ds ih =>
    intro hs h q hq hqq hqn
    rw [List.pairwise_cons] at hs
    simp only [tdl] at h
    split_ifs at h with h1 h2
    · rcases List.mem_cons.mp hq with rfl | hq'
      · omega
      · have := hs.1 q hq'
        have := Nat.mul_le_mul this.le this.le
        omega
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact h2 hqn
      · exact ih hs.2 h q hq' hqq hqn

theorem tdl_complete {n : ℕ} (hn : n.Prime) : ∀ L : List ℕ, (∀ d ∈ L, 2 ≤ d) →
    tdl n L = true := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons d ds ih =>
    intro h2
    simp only [tdl]
    split_ifs with h3 h4
    · rfl
    · exfalso
      have hd := h2 d (by simp)
      rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero h4) with h5 | h5
      · omega
      · have h6 := hn.two_le
        rw [h5] at h3
        nlinarith
    · exact ih (fun e he => h2 e (List.mem_cons_of_mem d he))

/-- Primality test, correct below `90601 = 301 ^ 2`. -/
def pb (n : ℕ) : Bool := if n < 2 then false else tdl n P300

theorem pb_sound {n : ℕ} (hb : n < 90601) (h : pb n = true) : n.Prime := by
  unfold pb at h
  split_ifs at h with h1
  by_contra hn
  have hn0 : 0 < n := by omega
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self hn0 hn
  rw [pow_two] at hsq
  have hlt : n.minFac < 301 := by
    by_contra hc
    have := Nat.mul_le_mul (show 301 ≤ n.minFac by omega) (show 301 ≤ n.minFac by omega)
    omega
  by_cases hm : n.minFac ∈ P300
  · exact tdl_sound n P300 P300_sorted h n.minFac hm hsq
      (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · obtain ⟨k, hk, hk2, hkd⟩ := P300_complete n.minFac hlt hq.two_le hm
    rcases hq.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero hkd) with h5 | h5 <;> omega

theorem pb_iff {n : ℕ} (hb : n < 90601) : pb n = true ↔ n.Prime := by
  constructor
  · exact pb_sound hb
  · intro hn
    unfold pb
    rw [if_neg (by have := hn.two_le; omega)]
    exact tdl_complete hn P300 P300_two_le

/-- `p` is the smaller part of an unordered odd-prime partition of `n`. -/
def hit (n p : ℕ) : Bool :=
  p % 2 == 1 && (decide (p ≤ n - p) && (decide (n - p ≠ 2) && (pb p && pb (n - p))))

theorem hit_iff {n p : ℕ} (bn : n < 90601) (hp : p ≤ n) :
    hit n p = true ↔ p.Prime ∧ p ≠ 2 ∧ (n - p).Prime ∧ n - p ≠ 2 ∧ p ≤ n - p := by
  simp only [hit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    pb_iff (by omega : p < 90601), pb_iff (by omega : n - p < 90601)]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h4, by omega, h5, h3, h2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨Nat.odd_iff.mp (h1.odd_of_ne_two h2), h5, h4, h1, h3⟩

/-- Number of `i < 2 ^ h` with `hit n (a + i)`, by balanced recursion. -/
def cnt (n : ℕ) : ℕ → ℕ → ℕ
  | a, 0 => if hit n a then 1 else 0
  | a, h + 1 => cnt n a h + cnt n (a + 2 ^ h) h

theorem cnt_spec (n : ℕ) : ∀ h a,
    cnt n a h = ∑ i ∈ range (2 ^ h), if hit n (a + i) = true then 1 else 0 := by
  intro h
  induction h with
  | zero => intro a; simp only [cnt, pow_zero, Finset.sum_range_one, add_zero]
  | succ h ih =>
    intro a
    rw [cnt, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    simp only [add_assoc]

theorem G_eq (n h : ℕ) (bn : n < 90601) (lo : n / 2 < 2 ^ h) (hi : 2 ^ h ≤ n + 1) :
    G n = cnt n 0 h := by
  have e : (range (n + 1)).filter
      (fun p => p.Prime ∧ p ≠ 2 ∧ (n - p).Prime ∧ n - p ≠ 2 ∧ p ≤ n - p)
      = (range (2 ^ h)).filter (fun p => hit n p = true) := by
    ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      have h5 := h2.2.2.2.2
      exact ⟨by omega, (hit_iff bn (by omega)).mpr h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, (hit_iff bn (by omega)).mp h2⟩
  rw [cnt_spec]
  unfold G
  rw [e, Finset.card_filter]
  simp only [zero_add]

/-- Two adjacent blocks of height `h` make one block of height `h + 1`. -/
theorem join {n a h x y : ℕ} (hl : cnt n a h = x) (hr : cnt n (a + 2 ^ h) h = y) :
    cnt n a (h + 1) = x + y := by
  rw [cnt, hl, hr]

set_option maxHeartbeats 1000000 in
theorem c1 : cnt 45128 0 15 = 293 := by
  have l0 : cnt 45128 0 10 = 16 := by decide +kernel
  have l1 : cnt 45128 1024 10 = 11 := by decide +kernel
  have l2 : cnt 45128 2048 10 = 17 := by decide +kernel
  have l3 : cnt 45128 3072 10 = 17 := by decide +kernel
  have l4 : cnt 45128 4096 10 = 13 := by decide +kernel
  have l5 : cnt 45128 5120 10 = 7 := by decide +kernel
  have l6 : cnt 45128 6144 10 = 13 := by decide +kernel
  have l7 : cnt 45128 7168 10 = 16 := by decide +kernel
  have l8 : cnt 45128 8192 10 = 13 := by decide +kernel
  have l9 : cnt 45128 9216 10 = 15 := by decide +kernel
  have l10 : cnt 45128 10240 10 = 17 := by decide +kernel
  have l11 : cnt 45128 11264 10 = 14 := by decide +kernel
  have l12 : cnt 45128 12288 10 = 13 := by decide +kernel
  have l13 : cnt 45128 13312 10 = 6 := by decide +kernel
  have l14 : cnt 45128 14336 10 = 13 := by decide +kernel
  have l15 : cnt 45128 15360 10 = 17 := by decide +kernel
  have l16 : cnt 45128 16384 10 = 14 := by decide +kernel
  have l17 : cnt 45128 17408 10 = 14 := by decide +kernel
  have l18 : cnt 45128 18432 10 = 10 := by decide +kernel
  have l19 : cnt 45128 19456 10 = 16 := by decide +kernel
  have l20 : cnt 45128 20480 10 = 13 := by decide +kernel
  have l21 : cnt 45128 21504 10 = 8 := by decide +kernel
  have l22 : cnt 45128 22528 10 = 0 := by decide +kernel
  have l23 : cnt 45128 23552 10 = 0 := by decide +kernel
  have l24 : cnt 45128 24576 10 = 0 := by decide +kernel
  have l25 : cnt 45128 25600 10 = 0 := by decide +kernel
  have l26 : cnt 45128 26624 10 = 0 := by decide +kernel
  have l27 : cnt 45128 27648 10 = 0 := by decide +kernel
  have l28 : cnt 45128 28672 10 = 0 := by decide +kernel
  have l29 : cnt 45128 29696 10 = 0 := by decide +kernel
  have l30 : cnt 45128 30720 10 = 0 := by decide +kernel
  have l31 : cnt 45128 31744 10 = 0 := by decide +kernel
  exact Eq.trans (join
      (join
        (join
          (join
            (join l0 l1)
            (join l2 l3))
          (join
            (join l4 l5)
            (join l6 l7)))
        (join
          (join
            (join l8 l9)
            (join l10 l11))
          (join
            (join l12 l13)
            (join l14 l15))))
      (join
        (join
          (join
            (join l16 l17)
            (join l18 l19))
          (join
            (join l20 l21)
            (join l22 l23)))
        (join
          (join
            (join l24 l25)
            (join l26 l27))
          (join
            (join l28 l29)
            (join l30 l31)))))
    (by norm_num)

set_option maxHeartbeats 1000000 in
theorem c2 : cnt 90256 0 16 = 588 := by
  have u0 : cnt 90256 0 10 = 29 := by decide +kernel
  have u1 : cnt 90256 1024 10 = 13 := by decide +kernel
  have u2 : cnt 90256 2048 10 = 13 := by decide +kernel
  have u3 : cnt 90256 3072 10 = 11 := by decide +kernel
  have u4 : cnt 90256 4096 10 = 13 := by decide +kernel
  have u5 : cnt 90256 5120 10 = 14 := by decide +kernel
  have u6 : cnt 90256 6144 10 = 17 := by decide +kernel
  have u7 : cnt 90256 7168 10 = 16 := by decide +kernel
  have u8 : cnt 90256 8192 10 = 12 := by decide +kernel
  have u9 : cnt 90256 9216 10 = 16 := by decide +kernel
  have u10 : cnt 90256 10240 10 = 17 := by decide +kernel
  have u11 : cnt 90256 11264 10 = 15 := by decide +kernel
  have u12 : cnt 90256 12288 10 = 12 := by decide +kernel
  have u13 : cnt 90256 13312 10 = 13 := by decide +kernel
  have u14 : cnt 90256 14336 10 = 17 := by decide +kernel
  have u15 : cnt 90256 15360 10 = 15 := by decide +kernel
  have u16 : cnt 90256 16384 10 = 12 := by decide +kernel
  have u17 : cnt 90256 17408 10 = 9 := by decide +kernel
  have u18 : cnt 90256 18432 10 = 11 := by decide +kernel
  have u19 : cnt 90256 19456 10 = 9 := by decide +kernel
  have u20 : cnt 90256 20480 10 = 13 := by decide +kernel
  have u21 : cnt 90256 21504 10 = 12 := by decide +kernel
  have u22 : cnt 90256 22528 10 = 14 := by decide +kernel
  have u23 : cnt 90256 23552 10 = 16 := by decide +kernel
  have u24 : cnt 90256 24576 10 = 12 := by decide +kernel
  have u25 : cnt 90256 25600 10 = 12 := by decide +kernel
  have u26 : cnt 90256 26624 10 = 16 := by decide +kernel
  have u27 : cnt 90256 27648 10 = 12 := by decide +kernel
  have u28 : cnt 90256 28672 10 = 12 := by decide +kernel
  have u29 : cnt 90256 29696 10 = 9 := by decide +kernel
  have u30 : cnt 90256 30720 10 = 13 := by decide +kernel
  have u31 : cnt 90256 31744 10 = 10 := by decide +kernel
  have u32 : cnt 90256 32768 10 = 18 := by decide +kernel
  have u33 : cnt 90256 33792 10 = 14 := by decide +kernel
  have u34 : cnt 90256 34816 10 = 12 := by decide +kernel
  have u35 : cnt 90256 35840 10 = 12 := by decide +kernel
  have u36 : cnt 90256 36864 10 = 10 := by decide +kernel
  have u37 : cnt 90256 37888 10 = 12 := by decide +kernel
  have u38 : cnt 90256 38912 10 = 7 := by decide +kernel
  have u39 : cnt 90256 39936 10 = 13 := by decide +kernel
  have u40 : cnt 90256 40960 10 = 14 := by decide +kernel
  have u41 : cnt 90256 41984 10 = 11 := by decide +kernel
  have u42 : cnt 90256 43008 10 = 12 := by decide +kernel
  have u43 : cnt 90256 44032 10 = 16 := by decide +kernel
  have u44 : cnt 90256 45056 10 = 2 := by decide +kernel
  have u45 : cnt 90256 46080 10 = 0 := by decide +kernel
  have u46 : cnt 90256 47104 10 = 0 := by decide +kernel
  have u47 : cnt 90256 48128 10 = 0 := by decide +kernel
  have u48 : cnt 90256 49152 10 = 0 := by decide +kernel
  have u49 : cnt 90256 50176 10 = 0 := by decide +kernel
  have u50 : cnt 90256 51200 10 = 0 := by decide +kernel
  have u51 : cnt 90256 52224 10 = 0 := by decide +kernel
  have u52 : cnt 90256 53248 10 = 0 := by decide +kernel
  have u53 : cnt 90256 54272 10 = 0 := by decide +kernel
  have u54 : cnt 90256 55296 10 = 0 := by decide +kernel
  have u55 : cnt 90256 56320 10 = 0 := by decide +kernel
  have u56 : cnt 90256 57344 10 = 0 := by decide +kernel
  have u57 : cnt 90256 58368 10 = 0 := by decide +kernel
  have u58 : cnt 90256 59392 10 = 0 := by decide +kernel
  have u59 : cnt 90256 60416 10 = 0 := by decide +kernel
  have u60 : cnt 90256 61440 10 = 0 := by decide +kernel
  have u61 : cnt 90256 62464 10 = 0 := by decide +kernel
  have u62 : cnt 90256 63488 10 = 0 := by decide +kernel
  have u63 : cnt 90256 64512 10 = 0 := by decide +kernel
  exact Eq.trans (join
      (join
        (join
          (join
            (join
              (join u0 u1)
              (join u2 u3))
            (join
              (join u4 u5)
              (join u6 u7)))
          (join
            (join
              (join u8 u9)
              (join u10 u11))
            (join
              (join u12 u13)
              (join u14 u15))))
        (join
          (join
            (join
              (join u16 u17)
              (join u18 u19))
            (join
              (join u20 u21)
              (join u22 u23)))
          (join
            (join
              (join u24 u25)
              (join u26 u27))
            (join
              (join u28 u29)
              (join u30 u31)))))
      (join
        (join
          (join
            (join
              (join u32 u33)
              (join u34 u35))
            (join
              (join u36 u37)
              (join u38 u39)))
          (join
            (join
              (join u40 u41)
              (join u42 u43))
            (join
              (join u44 u45)
              (join u46 u47))))
        (join
          (join
            (join
              (join u48 u49)
              (join u50 u51))
            (join
              (join u52 u53)
              (join u54 u55)))
          (join
            (join
              (join u56 u57)
              (join u58 u59))
            (join
              (join u60 u61)
              (join u62 u63))))))
    (by norm_num)

end OMA.K1_oeis_a335226_H1

open OMA.S_oeis_a335226 OMA.K1_oeis_a335226_H1 in
theorem OMA.solution : OMA.R_oeis_a335226_R1.H1 := by
  show 1 ≤ 22564 ∧ 2 * G (2 * 22564) < G (4 * 22564)
  refine ⟨by norm_num, ?_⟩
  rw [show 2 * 22564 = 45128 by norm_num, show 4 * 22564 = 90256 by norm_num,
    G_eq 45128 15 (by norm_num) (by norm_num) (by norm_num),
    G_eq 90256 16 (by norm_num) (by norm_num) (by norm_num), c1, c2]
  all_goals norm_num
