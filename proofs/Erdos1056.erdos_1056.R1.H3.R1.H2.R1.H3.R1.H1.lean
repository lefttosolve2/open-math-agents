import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Step Erdos1056.erdos_1056.R1.H3.R1.H2.R1.H3.R1.H1: Erdos 1056 for k = 15

OEIS A060427 lists `a(15) = 34614961` (Paul J. Lee, 2026). The values
`m! mod 34614961` are equal to `33919633` at the sixteen indices
45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336, 11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461, so the fifteen
consecutive intervals between the boundaries `b = m + 1` have products
`≡ 1 (mod 34614961)`. The file checks those products in the Lean kernel.

The certificate scheme is the one used for the `k = 13` and `k = 14` steps: a loop
`lin8` multiplies eight consecutive factors per step and reduces modulo `p`;
`decide +kernel` evaluates it on segments of at most 200000 integers, and the
congruences are glued with `Finset.prod_Ico_consecutive`.
-/

namespace OMA.E1056K

open Finset

/-- `acc * a * (a + 1) * ⋯ * (a + n - 1)` modulo `p`. The patterns on `a` and `acc` make the
kernel evaluate both arguments at every step instead of building a deep unevaluated term. -/
def lin (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, 0, _ => lin p n 1 0
  | n + 1, a + 1, 0 => lin p n (a + 2) 0
  | n + 1, a + 1, acc + 1 => lin p n (a + 2) ((acc + 1) * (a + 1) % p)

/-- `acc * a * (a + 1) * ⋯ * (a + 8 n - 1)` modulo `p`, eight factors per step. -/
def lin8 (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, 0, _ => lin8 p n 8 0
  | n + 1, a + 1, 0 => lin8 p n (a + 9) 0
  | n + 1, a + 1, acc + 1 => lin8 p n (a + 9)
      ((acc + 1) * (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) * (a + 7) * (a + 8) % p)

theorem lin_succ (p n a acc : ℕ) : lin p (n + 1) a acc = lin p n (a + 1) (acc * a % p) := by
  rcases a with _ | a
  · simp [lin]
  · rcases acc with _ | acc
    · simp [lin]
    · simp [lin]

theorem lin8_succ (p n a acc : ℕ) :
    lin8 p (n + 1) a acc = lin8 p n (a + 8) ((acc * ∏ i ∈ Ico a (a + 8), i) % p) := by
  have h : ∏ i ∈ Ico a (a + 8), i =
      a * (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) * (a + 7) := by
    rw [prod_Ico_eq_prod_range, show a + 8 - a = 8 by omega]
    simp [prod_range_succ]
  rw [h]
  rcases a with _ | a
  · simp [lin8]
  · rcases acc with _ | acc
    · simp [lin8]
    · simp only [lin8]
      congr 1
      ring

theorem lin_modEq (p : ℕ) : ∀ n a acc, lin p n a acc ≡ acc * ∏ i ∈ Ico a (a + n), i [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro a acc
    exact congrArg (· % p) (by simp [lin] : lin p 0 a acc = acc * ∏ i ∈ Ico a (a + 0), i)
  | succ n ih =>
    intro a acc
    rw [lin_succ]
    refine (ih (a + 1) (acc * a % p)).trans ?_
    rw [prod_eq_prod_Ico_succ_bot (by omega : a < a + (n + 1)),
      show a + 1 + n = a + (n + 1) by omega, ← mul_assoc]
    exact (Nat.mod_modEq _ _).mul_right _

theorem lin8_modEq (p : ℕ) :
    ∀ n a acc, lin8 p n a acc ≡ acc * ∏ i ∈ Ico a (a + 8 * n), i [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro a acc
    exact congrArg (· % p) (by simp [lin8] : lin8 p 0 a acc = acc * ∏ i ∈ Ico a (a + 8 * 0), i)
  | succ n ih =>
    intro a acc
    rw [lin8_succ]
    refine (ih (a + 8) _).trans ?_
    rw [← prod_Ico_consecutive _ (show a ≤ a + 8 by omega)
      (show a + 8 ≤ a + 8 * (n + 1) by omega), show a + 8 + 8 * n = a + 8 * (n + 1) by ring,
      ← mul_assoc]
    exact (Nat.mod_modEq _ _).mul_right _

/-- A checked segment `[t, t')` of single steps: `v' ≡ v * ∏ [t, t')`. -/
theorem seg (p t t' v v' : ℕ) (h : t ≤ t') (hc : lin p (t' - t) t v = v') :
    v' ≡ v * ∏ i ∈ Ico t t', i [MOD p] := by
  have := lin_modEq p (t' - t) t v
  rw [hc, show t + (t' - t) = t' by omega] at this
  exact this

/-- A checked segment `[t, t + 8 n)` of steps of eight factors. -/
theorem seg8 (p n t t' v v' : ℕ) (h : t' = t + 8 * n) (hc : lin8 p n t v = v') :
    v' ≡ v * ∏ i ∈ Ico t t', i [MOD p] := by
  subst h
  rw [← hc]
  exact lin8_modEq p n t v

/-- The first segment of an interval, with running product `1`. -/
theorem start (p t t' v' : ℕ) (h : t ≤ t') (hc : lin p (t' - t) t 1 = v') :
    v' ≡ ∏ i ∈ Ico t t', i [MOD p] := by
  have := seg p t t' 1 v' h hc
  rwa [one_mul] at this

/-- The first segment of an interval, with running product `1`, eight factors per step. -/
theorem start8 (p n t t' v' : ℕ) (h : t' = t + 8 * n) (hc : lin8 p n t 1 = v') :
    v' ≡ ∏ i ∈ Ico t t', i [MOD p] := by
  have := seg8 p n t t' 1 v' h hc
  rwa [one_mul] at this

/-- Gluing two consecutive segments. -/
theorem glue {p t t' t'' v' v'' : ℕ} (h2 : v'' ≡ v' * ∏ i ∈ Ico t' t'', i [MOD p])
    (h1 : v' ≡ ∏ i ∈ Ico t t', i [MOD p]) (ht : t ≤ t') (ht' : t' ≤ t'') :
    v'' ≡ ∏ i ∈ Ico t t'', i [MOD p] := by
  rw [← prod_Ico_consecutive _ ht ht']
  exact h2.trans (h1.mul_right _)

end OMA.E1056K

namespace OMA.E1056K

theorem s0_0 : lin8 34614961 25000 45567 1 = 17935139 := by
  decide +kernel

theorem c0_0 : 17935139 ≡ ∏ n ∈ Finset.Ico 45567 245567, n [MOD 34614961] := by
  exact start8 34614961 25000 45567 245567 17935139 (by norm_num) s0_0

theorem s0_1 : lin8 34614961 5734 245567 17935139 = 29382769 := by
  decide +kernel

theorem c0_1 : 29382769 ≡ 17935139 * ∏ n ∈ Finset.Ico 245567 291439, n [MOD 34614961] := by
  exact seg8 34614961 5734 245567 291439 17935139 29382769 (by norm_num) s0_1

theorem s0_2 : lin 34614961 6 291439 29382769 = 1 := by
  decide +kernel

theorem c0_2 : 1 ≡ 29382769 * ∏ n ∈ Finset.Ico 291439 291445, n [MOD 34614961] := by
  exact seg 34614961 291439 291445 29382769 1 (by norm_num) s0_2

theorem I0 : (∏ n ∈ Finset.Ico 45567 291445, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c0_1) c0_0 (by norm_num) (by norm_num)
  have h2 := glue (c0_2) h1 (by norm_num) (by norm_num)
  exact h2.symm

theorem s1_0 : lin8 34614961 25000 291445 1 = 19353404 := by
  decide +kernel

theorem c1_0 : 19353404 ≡ ∏ n ∈ Finset.Ico 291445 491445, n [MOD 34614961] := by
  exact start8 34614961 25000 291445 491445 19353404 (by norm_num) s1_0

theorem s1_1 : lin8 34614961 25000 491445 19353404 = 15359337 := by
  decide +kernel

theorem c1_1 : 15359337 ≡ 19353404 * ∏ n ∈ Finset.Ico 491445 691445, n [MOD 34614961] := by
  exact seg8 34614961 25000 491445 691445 19353404 15359337 (by norm_num) s1_1

theorem s1_2 : lin8 34614961 25000 691445 15359337 = 3581661 := by
  decide +kernel

theorem c1_2 : 3581661 ≡ 15359337 * ∏ n ∈ Finset.Ico 691445 891445, n [MOD 34614961] := by
  exact seg8 34614961 25000 691445 891445 15359337 3581661 (by norm_num) s1_2

theorem s1_3 : lin8 34614961 25000 891445 3581661 = 29737668 := by
  decide +kernel

theorem c1_3 : 29737668 ≡ 3581661 * ∏ n ∈ Finset.Ico 891445 1091445, n [MOD 34614961] := by
  exact seg8 34614961 25000 891445 1091445 3581661 29737668 (by norm_num) s1_3

theorem s1_4 : lin8 34614961 3525 1091445 29737668 = 1 := by
  decide +kernel

theorem c1_4 : 1 ≡ 29737668 * ∏ n ∈ Finset.Ico 1091445 1119645, n [MOD 34614961] := by
  exact seg8 34614961 3525 1091445 1119645 29737668 1 (by norm_num) s1_4

theorem I1 : (∏ n ∈ Finset.Ico 291445 1119645, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c1_1) c1_0 (by norm_num) (by norm_num)
  have h2 := glue (c1_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c1_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c1_4) h3 (by norm_num) (by norm_num)
  exact h4.symm

theorem s2_0 : lin8 34614961 25000 1119645 1 = 18575768 := by
  decide +kernel

theorem c2_0 : 18575768 ≡ ∏ n ∈ Finset.Ico 1119645 1319645, n [MOD 34614961] := by
  exact start8 34614961 25000 1119645 1319645 18575768 (by norm_num) s2_0

theorem s2_1 : lin8 34614961 25000 1319645 18575768 = 21520937 := by
  decide +kernel

theorem c2_1 : 21520937 ≡ 18575768 * ∏ n ∈ Finset.Ico 1319645 1519645, n [MOD 34614961] := by
  exact seg8 34614961 25000 1319645 1519645 18575768 21520937 (by norm_num) s2_1

theorem s2_2 : lin8 34614961 25000 1519645 21520937 = 25827146 := by
  decide +kernel

theorem c2_2 : 25827146 ≡ 21520937 * ∏ n ∈ Finset.Ico 1519645 1719645, n [MOD 34614961] := by
  exact seg8 34614961 25000 1519645 1719645 21520937 25827146 (by norm_num) s2_2

theorem s2_3 : lin8 34614961 25000 1719645 25827146 = 26463446 := by
  decide +kernel

theorem c2_3 : 26463446 ≡ 25827146 * ∏ n ∈ Finset.Ico 1719645 1919645, n [MOD 34614961] := by
  exact seg8 34614961 25000 1719645 1919645 25827146 26463446 (by norm_num) s2_3

theorem s2_4 : lin8 34614961 25000 1919645 26463446 = 28975743 := by
  decide +kernel

theorem c2_4 : 28975743 ≡ 26463446 * ∏ n ∈ Finset.Ico 1919645 2119645, n [MOD 34614961] := by
  exact seg8 34614961 25000 1919645 2119645 26463446 28975743 (by norm_num) s2_4

theorem s2_5 : lin8 34614961 25000 2119645 28975743 = 18652800 := by
  decide +kernel

theorem c2_5 : 18652800 ≡ 28975743 * ∏ n ∈ Finset.Ico 2119645 2319645, n [MOD 34614961] := by
  exact seg8 34614961 25000 2119645 2319645 28975743 18652800 (by norm_num) s2_5

theorem s2_6 : lin8 34614961 25000 2319645 18652800 = 15417754 := by
  decide +kernel

theorem c2_6 : 15417754 ≡ 18652800 * ∏ n ∈ Finset.Ico 2319645 2519645, n [MOD 34614961] := by
  exact seg8 34614961 25000 2319645 2519645 18652800 15417754 (by norm_num) s2_6

theorem s2_7 : lin8 34614961 25000 2519645 15417754 = 10477266 := by
  decide +kernel

theorem c2_7 : 10477266 ≡ 15417754 * ∏ n ∈ Finset.Ico 2519645 2719645, n [MOD 34614961] := by
  exact seg8 34614961 25000 2519645 2719645 15417754 10477266 (by norm_num) s2_7

theorem s2_8 : lin8 34614961 25000 2719645 10477266 = 2592175 := by
  decide +kernel

theorem c2_8 : 2592175 ≡ 10477266 * ∏ n ∈ Finset.Ico 2719645 2919645, n [MOD 34614961] := by
  exact seg8 34614961 25000 2719645 2919645 10477266 2592175 (by norm_num) s2_8

theorem s2_9 : lin8 34614961 25000 2919645 2592175 = 12304326 := by
  decide +kernel

theorem c2_9 : 12304326 ≡ 2592175 * ∏ n ∈ Finset.Ico 2919645 3119645, n [MOD 34614961] := by
  exact seg8 34614961 25000 2919645 3119645 2592175 12304326 (by norm_num) s2_9

theorem s2_10 : lin8 34614961 25000 3119645 12304326 = 11575490 := by
  decide +kernel

theorem c2_10 : 11575490 ≡ 12304326 * ∏ n ∈ Finset.Ico 3119645 3319645, n [MOD 34614961] := by
  exact seg8 34614961 25000 3119645 3319645 12304326 11575490 (by norm_num) s2_10

theorem s2_11 : lin8 34614961 14919 3319645 11575490 = 3690426 := by
  decide +kernel

theorem c2_11 : 3690426 ≡ 11575490 * ∏ n ∈ Finset.Ico 3319645 3438997, n [MOD 34614961] := by
  exact seg8 34614961 14919 3319645 3438997 11575490 3690426 (by norm_num) s2_11

theorem s2_12 : lin 34614961 3 3438997 3690426 = 1 := by
  decide +kernel

theorem c2_12 : 1 ≡ 3690426 * ∏ n ∈ Finset.Ico 3438997 3439000, n [MOD 34614961] := by
  exact seg 34614961 3438997 3439000 3690426 1 (by norm_num) s2_12

theorem I2 : (∏ n ∈ Finset.Ico 1119645 3439000, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c2_1) c2_0 (by norm_num) (by norm_num)
  have h2 := glue (c2_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c2_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c2_4) h3 (by norm_num) (by norm_num)
  have h5 := glue (c2_5) h4 (by norm_num) (by norm_num)
  have h6 := glue (c2_6) h5 (by norm_num) (by norm_num)
  have h7 := glue (c2_7) h6 (by norm_num) (by norm_num)
  have h8 := glue (c2_8) h7 (by norm_num) (by norm_num)
  have h9 := glue (c2_9) h8 (by norm_num) (by norm_num)
  have h10 := glue (c2_10) h9 (by norm_num) (by norm_num)
  have h11 := glue (c2_11) h10 (by norm_num) (by norm_num)
  have h12 := glue (c2_12) h11 (by norm_num) (by norm_num)
  exact h12.symm

theorem s3_0 : lin8 34614961 21957 3439000 1 = 10525127 := by
  decide +kernel

theorem c3_0 : 10525127 ≡ ∏ n ∈ Finset.Ico 3439000 3614656, n [MOD 34614961] := by
  exact start8 34614961 21957 3439000 3614656 10525127 (by norm_num) s3_0

theorem s3_1 : lin 34614961 5 3614656 10525127 = 1 := by
  decide +kernel

theorem c3_1 : 1 ≡ 10525127 * ∏ n ∈ Finset.Ico 3614656 3614661, n [MOD 34614961] := by
  exact seg 34614961 3614656 3614661 10525127 1 (by norm_num) s3_1

theorem I3 : (∏ n ∈ Finset.Ico 3439000 3614661, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c3_1) c3_0 (by norm_num) (by norm_num)
  exact h1.symm

theorem s4_0 : lin8 34614961 25000 3614661 1 = 2583625 := by
  decide +kernel

theorem c4_0 : 2583625 ≡ ∏ n ∈ Finset.Ico 3614661 3814661, n [MOD 34614961] := by
  exact start8 34614961 25000 3614661 3814661 2583625 (by norm_num) s4_0

theorem s4_1 : lin8 34614961 25000 3814661 2583625 = 21620256 := by
  decide +kernel

theorem c4_1 : 21620256 ≡ 2583625 * ∏ n ∈ Finset.Ico 3814661 4014661, n [MOD 34614961] := by
  exact seg8 34614961 25000 3814661 4014661 2583625 21620256 (by norm_num) s4_1

theorem s4_2 : lin8 34614961 25000 4014661 21620256 = 9477914 := by
  decide +kernel

theorem c4_2 : 9477914 ≡ 21620256 * ∏ n ∈ Finset.Ico 4014661 4214661, n [MOD 34614961] := by
  exact seg8 34614961 25000 4014661 4214661 21620256 9477914 (by norm_num) s4_2

theorem s4_3 : lin8 34614961 25000 4214661 9477914 = 25812175 := by
  decide +kernel

theorem c4_3 : 25812175 ≡ 9477914 * ∏ n ∈ Finset.Ico 4214661 4414661, n [MOD 34614961] := by
  exact seg8 34614961 25000 4214661 4414661 9477914 25812175 (by norm_num) s4_3

theorem s4_4 : lin8 34614961 4273 4414661 25812175 = 2976113 := by
  decide +kernel

theorem c4_4 : 2976113 ≡ 25812175 * ∏ n ∈ Finset.Ico 4414661 4448845, n [MOD 34614961] := by
  exact seg8 34614961 4273 4414661 4448845 25812175 2976113 (by norm_num) s4_4

theorem s4_5 : lin 34614961 5 4448845 2976113 = 1 := by
  decide +kernel

theorem c4_5 : 1 ≡ 2976113 * ∏ n ∈ Finset.Ico 4448845 4448850, n [MOD 34614961] := by
  exact seg 34614961 4448845 4448850 2976113 1 (by norm_num) s4_5

theorem I4 : (∏ n ∈ Finset.Ico 3614661 4448850, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c4_1) c4_0 (by norm_num) (by norm_num)
  have h2 := glue (c4_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c4_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c4_4) h3 (by norm_num) (by norm_num)
  have h5 := glue (c4_5) h4 (by norm_num) (by norm_num)
  exact h5.symm

theorem s5_0 : lin8 34614961 25000 4448850 1 = 19390888 := by
  decide +kernel

theorem c5_0 : 19390888 ≡ ∏ n ∈ Finset.Ico 4448850 4648850, n [MOD 34614961] := by
  exact start8 34614961 25000 4448850 4648850 19390888 (by norm_num) s5_0

theorem s5_1 : lin8 34614961 25000 4648850 19390888 = 26890272 := by
  decide +kernel

theorem c5_1 : 26890272 ≡ 19390888 * ∏ n ∈ Finset.Ico 4648850 4848850, n [MOD 34614961] := by
  exact seg8 34614961 25000 4648850 4848850 19390888 26890272 (by norm_num) s5_1

theorem s5_2 : lin8 34614961 25000 4848850 26890272 = 9194769 := by
  decide +kernel

theorem c5_2 : 9194769 ≡ 26890272 * ∏ n ∈ Finset.Ico 4848850 5048850, n [MOD 34614961] := by
  exact seg8 34614961 25000 4848850 5048850 26890272 9194769 (by norm_num) s5_2

theorem s5_3 : lin8 34614961 25000 5048850 9194769 = 31814480 := by
  decide +kernel

theorem c5_3 : 31814480 ≡ 9194769 * ∏ n ∈ Finset.Ico 5048850 5248850, n [MOD 34614961] := by
  exact seg8 34614961 25000 5048850 5248850 9194769 31814480 (by norm_num) s5_3

theorem s5_4 : lin8 34614961 25000 5248850 31814480 = 26175319 := by
  decide +kernel

theorem c5_4 : 26175319 ≡ 31814480 * ∏ n ∈ Finset.Ico 5248850 5448850, n [MOD 34614961] := by
  exact seg8 34614961 25000 5248850 5448850 31814480 26175319 (by norm_num) s5_4

theorem s5_5 : lin8 34614961 25000 5448850 26175319 = 22477806 := by
  decide +kernel

theorem c5_5 : 22477806 ≡ 26175319 * ∏ n ∈ Finset.Ico 5448850 5648850, n [MOD 34614961] := by
  exact seg8 34614961 25000 5448850 5648850 26175319 22477806 (by norm_num) s5_5

theorem s5_6 : lin8 34614961 14781 5648850 22477806 = 14860479 := by
  decide +kernel

theorem c5_6 : 14860479 ≡ 22477806 * ∏ n ∈ Finset.Ico 5648850 5767098, n [MOD 34614961] := by
  exact seg8 34614961 14781 5648850 5767098 22477806 14860479 (by norm_num) s5_6

theorem s5_7 : lin 34614961 6 5767098 14860479 = 1 := by
  decide +kernel

theorem c5_7 : 1 ≡ 14860479 * ∏ n ∈ Finset.Ico 5767098 5767104, n [MOD 34614961] := by
  exact seg 34614961 5767098 5767104 14860479 1 (by norm_num) s5_7

theorem I5 : (∏ n ∈ Finset.Ico 4448850 5767104, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c5_1) c5_0 (by norm_num) (by norm_num)
  have h2 := glue (c5_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c5_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c5_4) h3 (by norm_num) (by norm_num)
  have h5 := glue (c5_5) h4 (by norm_num) (by norm_num)
  have h6 := glue (c5_6) h5 (by norm_num) (by norm_num)
  have h7 := glue (c5_7) h6 (by norm_num) (by norm_num)
  exact h7.symm

theorem s6_0 : lin8 34614961 25000 5767104 1 = 5410110 := by
  decide +kernel

theorem c6_0 : 5410110 ≡ ∏ n ∈ Finset.Ico 5767104 5967104, n [MOD 34614961] := by
  exact start8 34614961 25000 5767104 5967104 5410110 (by norm_num) s6_0

theorem s6_1 : lin8 34614961 25000 5967104 5410110 = 3238551 := by
  decide +kernel

theorem c6_1 : 3238551 ≡ 5410110 * ∏ n ∈ Finset.Ico 5967104 6167104, n [MOD 34614961] := by
  exact seg8 34614961 25000 5967104 6167104 5410110 3238551 (by norm_num) s6_1

theorem s6_2 : lin8 34614961 25000 6167104 3238551 = 6534673 := by
  decide +kernel

theorem c6_2 : 6534673 ≡ 3238551 * ∏ n ∈ Finset.Ico 6167104 6367104, n [MOD 34614961] := by
  exact seg8 34614961 25000 6167104 6367104 3238551 6534673 (by norm_num) s6_2

theorem s6_3 : lin8 34614961 25000 6367104 6534673 = 14441892 := by
  decide +kernel

theorem c6_3 : 14441892 ≡ 6534673 * ∏ n ∈ Finset.Ico 6367104 6567104, n [MOD 34614961] := by
  exact seg8 34614961 25000 6367104 6567104 6534673 14441892 (by norm_num) s6_3

theorem s6_4 : lin8 34614961 25000 6567104 14441892 = 4195368 := by
  decide +kernel

theorem c6_4 : 4195368 ≡ 14441892 * ∏ n ∈ Finset.Ico 6567104 6767104, n [MOD 34614961] := by
  exact seg8 34614961 25000 6567104 6767104 14441892 4195368 (by norm_num) s6_4

theorem s6_5 : lin8 34614961 25000 6767104 4195368 = 10167602 := by
  decide +kernel

theorem c6_5 : 10167602 ≡ 4195368 * ∏ n ∈ Finset.Ico 6767104 6967104, n [MOD 34614961] := by
  exact seg8 34614961 25000 6767104 6967104 4195368 10167602 (by norm_num) s6_5

theorem s6_6 : lin8 34614961 25000 6967104 10167602 = 58643 := by
  decide +kernel

theorem c6_6 : 58643 ≡ 10167602 * ∏ n ∈ Finset.Ico 6967104 7167104, n [MOD 34614961] := by
  exact seg8 34614961 25000 6967104 7167104 10167602 58643 (by norm_num) s6_6

theorem s6_7 : lin8 34614961 25000 7167104 58643 = 33583126 := by
  decide +kernel

theorem c6_7 : 33583126 ≡ 58643 * ∏ n ∈ Finset.Ico 7167104 7367104, n [MOD 34614961] := by
  exact seg8 34614961 25000 7167104 7367104 58643 33583126 (by norm_num) s6_7

theorem s6_8 : lin8 34614961 25000 7367104 33583126 = 5979811 := by
  decide +kernel

theorem c6_8 : 5979811 ≡ 33583126 * ∏ n ∈ Finset.Ico 7367104 7567104, n [MOD 34614961] := by
  exact seg8 34614961 25000 7367104 7567104 33583126 5979811 (by norm_num) s6_8

theorem s6_9 : lin8 34614961 25000 7567104 5979811 = 33256730 := by
  decide +kernel

theorem c6_9 : 33256730 ≡ 5979811 * ∏ n ∈ Finset.Ico 7567104 7767104, n [MOD 34614961] := by
  exact seg8 34614961 25000 7567104 7767104 5979811 33256730 (by norm_num) s6_9

theorem s6_10 : lin8 34614961 25000 7767104 33256730 = 31646481 := by
  decide +kernel

theorem c6_10 : 31646481 ≡ 33256730 * ∏ n ∈ Finset.Ico 7767104 7967104, n [MOD 34614961] := by
  exact seg8 34614961 25000 7767104 7967104 33256730 31646481 (by norm_num) s6_10

theorem s6_11 : lin8 34614961 25000 7967104 31646481 = 8895605 := by
  decide +kernel

theorem c6_11 : 8895605 ≡ 31646481 * ∏ n ∈ Finset.Ico 7967104 8167104, n [MOD 34614961] := by
  exact seg8 34614961 25000 7967104 8167104 31646481 8895605 (by norm_num) s6_11

theorem s6_12 : lin8 34614961 25000 8167104 8895605 = 22086616 := by
  decide +kernel

theorem c6_12 : 22086616 ≡ 8895605 * ∏ n ∈ Finset.Ico 8167104 8367104, n [MOD 34614961] := by
  exact seg8 34614961 25000 8167104 8367104 8895605 22086616 (by norm_num) s6_12

theorem s6_13 : lin8 34614961 25000 8367104 22086616 = 942770 := by
  decide +kernel

theorem c6_13 : 942770 ≡ 22086616 * ∏ n ∈ Finset.Ico 8367104 8567104, n [MOD 34614961] := by
  exact seg8 34614961 25000 8367104 8567104 22086616 942770 (by norm_num) s6_13

theorem s6_14 : lin8 34614961 25000 8567104 942770 = 244866 := by
  decide +kernel

theorem c6_14 : 244866 ≡ 942770 * ∏ n ∈ Finset.Ico 8567104 8767104, n [MOD 34614961] := by
  exact seg8 34614961 25000 8567104 8767104 942770 244866 (by norm_num) s6_14

theorem s6_15 : lin8 34614961 25000 8767104 244866 = 28515986 := by
  decide +kernel

theorem c6_15 : 28515986 ≡ 244866 * ∏ n ∈ Finset.Ico 8767104 8967104, n [MOD 34614961] := by
  exact seg8 34614961 25000 8767104 8967104 244866 28515986 (by norm_num) s6_15

theorem s6_16 : lin8 34614961 25000 8967104 28515986 = 27390629 := by
  decide +kernel

theorem c6_16 : 27390629 ≡ 28515986 * ∏ n ∈ Finset.Ico 8967104 9167104, n [MOD 34614961] := by
  exact seg8 34614961 25000 8967104 9167104 28515986 27390629 (by norm_num) s6_16

theorem s6_17 : lin8 34614961 25000 9167104 27390629 = 14743810 := by
  decide +kernel

theorem c6_17 : 14743810 ≡ 27390629 * ∏ n ∈ Finset.Ico 9167104 9367104, n [MOD 34614961] := by
  exact seg8 34614961 25000 9167104 9367104 27390629 14743810 (by norm_num) s6_17

theorem s6_18 : lin8 34614961 25000 9367104 14743810 = 4103038 := by
  decide +kernel

theorem c6_18 : 4103038 ≡ 14743810 * ∏ n ∈ Finset.Ico 9367104 9567104, n [MOD 34614961] := by
  exact seg8 34614961 25000 9367104 9567104 14743810 4103038 (by norm_num) s6_18

theorem s6_19 : lin8 34614961 25000 9567104 4103038 = 18450775 := by
  decide +kernel

theorem c6_19 : 18450775 ≡ 4103038 * ∏ n ∈ Finset.Ico 9567104 9767104, n [MOD 34614961] := by
  exact seg8 34614961 25000 9567104 9767104 4103038 18450775 (by norm_num) s6_19

theorem s6_20 : lin8 34614961 25000 9767104 18450775 = 15016289 := by
  decide +kernel

theorem c6_20 : 15016289 ≡ 18450775 * ∏ n ∈ Finset.Ico 9767104 9967104, n [MOD 34614961] := by
  exact seg8 34614961 25000 9767104 9967104 18450775 15016289 (by norm_num) s6_20

theorem s6_21 : lin8 34614961 25000 9967104 15016289 = 21766052 := by
  decide +kernel

theorem c6_21 : 21766052 ≡ 15016289 * ∏ n ∈ Finset.Ico 9967104 10167104, n [MOD 34614961] := by
  exact seg8 34614961 25000 9967104 10167104 15016289 21766052 (by norm_num) s6_21

theorem s6_22 : lin8 34614961 25000 10167104 21766052 = 13158292 := by
  decide +kernel

theorem c6_22 : 13158292 ≡ 21766052 * ∏ n ∈ Finset.Ico 10167104 10367104, n [MOD 34614961] := by
  exact seg8 34614961 25000 10167104 10367104 21766052 13158292 (by norm_num) s6_22

theorem s6_23 : lin8 34614961 25000 10367104 13158292 = 6319879 := by
  decide +kernel

theorem c6_23 : 6319879 ≡ 13158292 * ∏ n ∈ Finset.Ico 10367104 10567104, n [MOD 34614961] := by
  exact seg8 34614961 25000 10367104 10567104 13158292 6319879 (by norm_num) s6_23

theorem s6_24 : lin8 34614961 25000 10567104 6319879 = 7157370 := by
  decide +kernel

theorem c6_24 : 7157370 ≡ 6319879 * ∏ n ∈ Finset.Ico 10567104 10767104, n [MOD 34614961] := by
  exact seg8 34614961 25000 10567104 10767104 6319879 7157370 (by norm_num) s6_24

theorem s6_25 : lin8 34614961 25000 10767104 7157370 = 7855581 := by
  decide +kernel

theorem c6_25 : 7855581 ≡ 7157370 * ∏ n ∈ Finset.Ico 10767104 10967104, n [MOD 34614961] := by
  exact seg8 34614961 25000 10767104 10967104 7157370 7855581 (by norm_num) s6_25

theorem s6_26 : lin8 34614961 25000 10967104 7855581 = 11577221 := by
  decide +kernel

theorem c6_26 : 11577221 ≡ 7855581 * ∏ n ∈ Finset.Ico 10967104 11167104, n [MOD 34614961] := by
  exact seg8 34614961 25000 10967104 11167104 7855581 11577221 (by norm_num) s6_26

theorem s6_27 : lin8 34614961 9404 11167104 11577221 = 10733233 := by
  decide +kernel

theorem c6_27 : 10733233 ≡ 11577221 * ∏ n ∈ Finset.Ico 11167104 11242336, n [MOD 34614961] := by
  exact seg8 34614961 9404 11167104 11242336 11577221 10733233 (by norm_num) s6_27

theorem s6_28 : lin 34614961 1 11242336 10733233 = 1 := by
  decide +kernel

theorem c6_28 : 1 ≡ 10733233 * ∏ n ∈ Finset.Ico 11242336 11242337, n [MOD 34614961] := by
  exact seg 34614961 11242336 11242337 10733233 1 (by norm_num) s6_28

theorem I6 : (∏ n ∈ Finset.Ico 5767104 11242337, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c6_1) c6_0 (by norm_num) (by norm_num)
  have h2 := glue (c6_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c6_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c6_4) h3 (by norm_num) (by norm_num)
  have h5 := glue (c6_5) h4 (by norm_num) (by norm_num)
  have h6 := glue (c6_6) h5 (by norm_num) (by norm_num)
  have h7 := glue (c6_7) h6 (by norm_num) (by norm_num)
  have h8 := glue (c6_8) h7 (by norm_num) (by norm_num)
  have h9 := glue (c6_9) h8 (by norm_num) (by norm_num)
  have h10 := glue (c6_10) h9 (by norm_num) (by norm_num)
  have h11 := glue (c6_11) h10 (by norm_num) (by norm_num)
  have h12 := glue (c6_12) h11 (by norm_num) (by norm_num)
  have h13 := glue (c6_13) h12 (by norm_num) (by norm_num)
  have h14 := glue (c6_14) h13 (by norm_num) (by norm_num)
  have h15 := glue (c6_15) h14 (by norm_num) (by norm_num)
  have h16 := glue (c6_16) h15 (by norm_num) (by norm_num)
  have h17 := glue (c6_17) h16 (by norm_num) (by norm_num)
  have h18 := glue (c6_18) h17 (by norm_num) (by norm_num)
  have h19 := glue (c6_19) h18 (by norm_num) (by norm_num)
  have h20 := glue (c6_20) h19 (by norm_num) (by norm_num)
  have h21 := glue (c6_21) h20 (by norm_num) (by norm_num)
  have h22 := glue (c6_22) h21 (by norm_num) (by norm_num)
  have h23 := glue (c6_23) h22 (by norm_num) (by norm_num)
  have h24 := glue (c6_24) h23 (by norm_num) (by norm_num)
  have h25 := glue (c6_25) h24 (by norm_num) (by norm_num)
  have h26 := glue (c6_26) h25 (by norm_num) (by norm_num)
  have h27 := glue (c6_27) h26 (by norm_num) (by norm_num)
  have h28 := glue (c6_28) h27 (by norm_num) (by norm_num)
  exact h28.symm

theorem s7_0 : lin8 34614961 25000 11242337 1 = 8139088 := by
  decide +kernel

theorem c7_0 : 8139088 ≡ ∏ n ∈ Finset.Ico 11242337 11442337, n [MOD 34614961] := by
  exact start8 34614961 25000 11242337 11442337 8139088 (by norm_num) s7_0

theorem s7_1 : lin8 34614961 25000 11442337 8139088 = 10237841 := by
  decide +kernel

theorem c7_1 : 10237841 ≡ 8139088 * ∏ n ∈ Finset.Ico 11442337 11642337, n [MOD 34614961] := by
  exact seg8 34614961 25000 11442337 11642337 8139088 10237841 (by norm_num) s7_1

theorem s7_2 : lin8 34614961 5275 11642337 10237841 = 11057605 := by
  decide +kernel

theorem c7_2 : 11057605 ≡ 10237841 * ∏ n ∈ Finset.Ico 11642337 11684537, n [MOD 34614961] := by
  exact seg8 34614961 5275 11642337 11684537 10237841 11057605 (by norm_num) s7_2

theorem s7_3 : lin 34614961 5 11684537 11057605 = 1 := by
  decide +kernel

theorem c7_3 : 1 ≡ 11057605 * ∏ n ∈ Finset.Ico 11684537 11684542, n [MOD 34614961] := by
  exact seg 34614961 11684537 11684542 11057605 1 (by norm_num) s7_3

theorem I7 : (∏ n ∈ Finset.Ico 11242337 11684542, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c7_1) c7_0 (by norm_num) (by norm_num)
  have h2 := glue (c7_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c7_3) h2 (by norm_num) (by norm_num)
  exact h3.symm

theorem s8_0 : lin8 34614961 25000 11684542 1 = 6662567 := by
  decide +kernel

theorem c8_0 : 6662567 ≡ ∏ n ∈ Finset.Ico 11684542 11884542, n [MOD 34614961] := by
  exact start8 34614961 25000 11684542 11884542 6662567 (by norm_num) s8_0

theorem s8_1 : lin8 34614961 25000 11884542 6662567 = 179566 := by
  decide +kernel

theorem c8_1 : 179566 ≡ 6662567 * ∏ n ∈ Finset.Ico 11884542 12084542, n [MOD 34614961] := by
  exact seg8 34614961 25000 11884542 12084542 6662567 179566 (by norm_num) s8_1

theorem s8_2 : lin8 34614961 25000 12084542 179566 = 4479204 := by
  decide +kernel

theorem c8_2 : 4479204 ≡ 179566 * ∏ n ∈ Finset.Ico 12084542 12284542, n [MOD 34614961] := by
  exact seg8 34614961 25000 12084542 12284542 179566 4479204 (by norm_num) s8_2

theorem s8_3 : lin8 34614961 25000 12284542 4479204 = 3549163 := by
  decide +kernel

theorem c8_3 : 3549163 ≡ 4479204 * ∏ n ∈ Finset.Ico 12284542 12484542, n [MOD 34614961] := by
  exact seg8 34614961 25000 12284542 12484542 4479204 3549163 (by norm_num) s8_3

theorem s8_4 : lin8 34614961 25000 12484542 3549163 = 2586763 := by
  decide +kernel

theorem c8_4 : 2586763 ≡ 3549163 * ∏ n ∈ Finset.Ico 12484542 12684542, n [MOD 34614961] := by
  exact seg8 34614961 25000 12484542 12684542 3549163 2586763 (by norm_num) s8_4

theorem s8_5 : lin8 34614961 14531 12684542 2586763 = 22566064 := by
  decide +kernel

theorem c8_5 : 22566064 ≡ 2586763 * ∏ n ∈ Finset.Ico 12684542 12800790, n [MOD 34614961] := by
  exact seg8 34614961 14531 12684542 12800790 2586763 22566064 (by norm_num) s8_5

theorem s8_6 : lin 34614961 2 12800790 22566064 = 1 := by
  decide +kernel

theorem c8_6 : 1 ≡ 22566064 * ∏ n ∈ Finset.Ico 12800790 12800792, n [MOD 34614961] := by
  exact seg 34614961 12800790 12800792 22566064 1 (by norm_num) s8_6

theorem I8 : (∏ n ∈ Finset.Ico 11684542 12800792, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c8_1) c8_0 (by norm_num) (by norm_num)
  have h2 := glue (c8_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c8_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c8_4) h3 (by norm_num) (by norm_num)
  have h5 := glue (c8_5) h4 (by norm_num) (by norm_num)
  have h6 := glue (c8_6) h5 (by norm_num) (by norm_num)
  exact h6.symm

theorem s9_0 : lin8 34614961 25000 12800792 1 = 14088612 := by
  decide +kernel

theorem c9_0 : 14088612 ≡ ∏ n ∈ Finset.Ico 12800792 13000792, n [MOD 34614961] := by
  exact start8 34614961 25000 12800792 13000792 14088612 (by norm_num) s9_0

theorem s9_1 : lin8 34614961 25000 13000792 14088612 = 5143514 := by
  decide +kernel

theorem c9_1 : 5143514 ≡ 14088612 * ∏ n ∈ Finset.Ico 13000792 13200792, n [MOD 34614961] := by
  exact seg8 34614961 25000 13000792 13200792 14088612 5143514 (by norm_num) s9_1

theorem s9_2 : lin8 34614961 25000 13200792 5143514 = 24779028 := by
  decide +kernel

theorem c9_2 : 24779028 ≡ 5143514 * ∏ n ∈ Finset.Ico 13200792 13400792, n [MOD 34614961] := by
  exact seg8 34614961 25000 13200792 13400792 5143514 24779028 (by norm_num) s9_2

theorem s9_3 : lin8 34614961 25000 13400792 24779028 = 15025708 := by
  decide +kernel

theorem c9_3 : 15025708 ≡ 24779028 * ∏ n ∈ Finset.Ico 13400792 13600792, n [MOD 34614961] := by
  exact seg8 34614961 25000 13400792 13600792 24779028 15025708 (by norm_num) s9_3

theorem s9_4 : lin8 34614961 25000 13600792 15025708 = 13216226 := by
  decide +kernel

theorem c9_4 : 13216226 ≡ 15025708 * ∏ n ∈ Finset.Ico 13600792 13800792, n [MOD 34614961] := by
  exact seg8 34614961 25000 13600792 13800792 15025708 13216226 (by norm_num) s9_4

theorem s9_5 : lin8 34614961 25000 13800792 13216226 = 13018343 := by
  decide +kernel

theorem c9_5 : 13018343 ≡ 13216226 * ∏ n ∈ Finset.Ico 13800792 14000792, n [MOD 34614961] := by
  exact seg8 34614961 25000 13800792 14000792 13216226 13018343 (by norm_num) s9_5

theorem s9_6 : lin8 34614961 25000 14000792 13018343 = 18182811 := by
  decide +kernel

theorem c9_6 : 18182811 ≡ 13018343 * ∏ n ∈ Finset.Ico 14000792 14200792, n [MOD 34614961] := by
  exact seg8 34614961 25000 14000792 14200792 13018343 18182811 (by norm_num) s9_6

theorem s9_7 : lin8 34614961 25000 14200792 18182811 = 6361208 := by
  decide +kernel

theorem c9_7 : 6361208 ≡ 18182811 * ∏ n ∈ Finset.Ico 14200792 14400792, n [MOD 34614961] := by
  exact seg8 34614961 25000 14200792 14400792 18182811 6361208 (by norm_num) s9_7

theorem s9_8 : lin8 34614961 25000 14400792 6361208 = 23264567 := by
  decide +kernel

theorem c9_8 : 23264567 ≡ 6361208 * ∏ n ∈ Finset.Ico 14400792 14600792, n [MOD 34614961] := by
  exact seg8 34614961 25000 14400792 14600792 6361208 23264567 (by norm_num) s9_8

theorem s9_9 : lin8 34614961 25000 14600792 23264567 = 22886164 := by
  decide +kernel

theorem c9_9 : 22886164 ≡ 23264567 * ∏ n ∈ Finset.Ico 14600792 14800792, n [MOD 34614961] := by
  exact seg8 34614961 25000 14600792 14800792 23264567 22886164 (by norm_num) s9_9

theorem s9_10 : lin8 34614961 25000 14800792 22886164 = 9488255 := by
  decide +kernel

theorem c9_10 : 9488255 ≡ 22886164 * ∏ n ∈ Finset.Ico 14800792 15000792, n [MOD 34614961] := by
  exact seg8 34614961 25000 14800792 15000792 22886164 9488255 (by norm_num) s9_10

theorem s9_11 : lin8 34614961 25000 15000792 9488255 = 28595652 := by
  decide +kernel

theorem c9_11 : 28595652 ≡ 9488255 * ∏ n ∈ Finset.Ico 15000792 15200792, n [MOD 34614961] := by
  exact seg8 34614961 25000 15000792 15200792 9488255 28595652 (by norm_num) s9_11

theorem s9_12 : lin8 34614961 25000 15200792 28595652 = 18862958 := by
  decide +kernel

theorem c9_12 : 18862958 ≡ 28595652 * ∏ n ∈ Finset.Ico 15200792 15400792, n [MOD 34614961] := by
  exact seg8 34614961 25000 15200792 15400792 28595652 18862958 (by norm_num) s9_12

theorem s9_13 : lin8 34614961 25000 15400792 18862958 = 26386730 := by
  decide +kernel

theorem c9_13 : 26386730 ≡ 18862958 * ∏ n ∈ Finset.Ico 15400792 15600792, n [MOD 34614961] := by
  exact seg8 34614961 25000 15400792 15600792 18862958 26386730 (by norm_num) s9_13

theorem s9_14 : lin8 34614961 25000 15600792 26386730 = 102898 := by
  decide +kernel

theorem c9_14 : 102898 ≡ 26386730 * ∏ n ∈ Finset.Ico 15600792 15800792, n [MOD 34614961] := by
  exact seg8 34614961 25000 15600792 15800792 26386730 102898 (by norm_num) s9_14

theorem s9_15 : lin8 34614961 25000 15800792 102898 = 10983864 := by
  decide +kernel

theorem c9_15 : 10983864 ≡ 102898 * ∏ n ∈ Finset.Ico 15800792 16000792, n [MOD 34614961] := by
  exact seg8 34614961 25000 15800792 16000792 102898 10983864 (by norm_num) s9_15

theorem s9_16 : lin8 34614961 25000 16000792 10983864 = 29610273 := by
  decide +kernel

theorem c9_16 : 29610273 ≡ 10983864 * ∏ n ∈ Finset.Ico 16000792 16200792, n [MOD 34614961] := by
  exact seg8 34614961 25000 16000792 16200792 10983864 29610273 (by norm_num) s9_16

theorem s9_17 : lin8 34614961 25000 16200792 29610273 = 12497357 := by
  decide +kernel

theorem c9_17 : 12497357 ≡ 29610273 * ∏ n ∈ Finset.Ico 16200792 16400792, n [MOD 34614961] := by
  exact seg8 34614961 25000 16200792 16400792 29610273 12497357 (by norm_num) s9_17

theorem s9_18 : lin8 34614961 25000 16400792 12497357 = 27467356 := by
  decide +kernel

theorem c9_18 : 27467356 ≡ 12497357 * ∏ n ∈ Finset.Ico 16400792 16600792, n [MOD 34614961] := by
  exact seg8 34614961 25000 16400792 16600792 12497357 27467356 (by norm_num) s9_18

theorem s9_19 : lin8 34614961 25000 16600792 27467356 = 1351475 := by
  decide +kernel

theorem c9_19 : 1351475 ≡ 27467356 * ∏ n ∈ Finset.Ico 16600792 16800792, n [MOD 34614961] := by
  exact seg8 34614961 25000 16600792 16800792 27467356 1351475 (by norm_num) s9_19

theorem s9_20 : lin8 34614961 25000 16800792 1351475 = 28230285 := by
  decide +kernel

theorem c9_20 : 28230285 ≡ 1351475 * ∏ n ∈ Finset.Ico 16800792 17000792, n [MOD 34614961] := by
  exact seg8 34614961 25000 16800792 17000792 1351475 28230285 (by norm_num) s9_20

theorem s9_21 : lin8 34614961 25000 17000792 28230285 = 3488106 := by
  decide +kernel

theorem c9_21 : 3488106 ≡ 28230285 * ∏ n ∈ Finset.Ico 17000792 17200792, n [MOD 34614961] := by
  exact seg8 34614961 25000 17000792 17200792 28230285 3488106 (by norm_num) s9_21

theorem s9_22 : lin8 34614961 25000 17200792 3488106 = 26500382 := by
  decide +kernel

theorem c9_22 : 26500382 ≡ 3488106 * ∏ n ∈ Finset.Ico 17200792 17400792, n [MOD 34614961] := by
  exact seg8 34614961 25000 17200792 17400792 3488106 26500382 (by norm_num) s9_22

theorem s9_23 : lin8 34614961 25000 17400792 26500382 = 30574733 := by
  decide +kernel

theorem c9_23 : 30574733 ≡ 26500382 * ∏ n ∈ Finset.Ico 17400792 17600792, n [MOD 34614961] := by
  exact seg8 34614961 25000 17400792 17600792 26500382 30574733 (by norm_num) s9_23

theorem s9_24 : lin8 34614961 25000 17600792 30574733 = 34339979 := by
  decide +kernel

theorem c9_24 : 34339979 ≡ 30574733 * ∏ n ∈ Finset.Ico 17600792 17800792, n [MOD 34614961] := by
  exact seg8 34614961 25000 17600792 17800792 30574733 34339979 (by norm_num) s9_24

theorem s9_25 : lin8 34614961 25000 17800792 34339979 = 3397080 := by
  decide +kernel

theorem c9_25 : 3397080 ≡ 34339979 * ∏ n ∈ Finset.Ico 17800792 18000792, n [MOD 34614961] := by
  exact seg8 34614961 25000 17800792 18000792 34339979 3397080 (by norm_num) s9_25

theorem s9_26 : lin8 34614961 25000 18000792 3397080 = 9187079 := by
  decide +kernel

theorem c9_26 : 9187079 ≡ 3397080 * ∏ n ∈ Finset.Ico 18000792 18200792, n [MOD 34614961] := by
  exact seg8 34614961 25000 18000792 18200792 3397080 9187079 (by norm_num) s9_26

theorem s9_27 : lin8 34614961 25000 18200792 9187079 = 16322832 := by
  decide +kernel

theorem c9_27 : 16322832 ≡ 9187079 * ∏ n ∈ Finset.Ico 18200792 18400792, n [MOD 34614961] := by
  exact seg8 34614961 25000 18200792 18400792 9187079 16322832 (by norm_num) s9_27

theorem s9_28 : lin8 34614961 25000 18400792 16322832 = 16798675 := by
  decide +kernel

theorem c9_28 : 16798675 ≡ 16322832 * ∏ n ∈ Finset.Ico 18400792 18600792, n [MOD 34614961] := by
  exact seg8 34614961 25000 18400792 18600792 16322832 16798675 (by norm_num) s9_28

theorem s9_29 : lin8 34614961 23002 18600792 16798675 = 7731562 := by
  decide +kernel

theorem c9_29 : 7731562 ≡ 16798675 * ∏ n ∈ Finset.Ico 18600792 18784808, n [MOD 34614961] := by
  exact seg8 34614961 23002 18600792 18784808 16798675 7731562 (by norm_num) s9_29

theorem s9_30 : lin 34614961 3 18784808 7731562 = 1 := by
  decide +kernel

theorem c9_30 : 1 ≡ 7731562 * ∏ n ∈ Finset.Ico 18784808 18784811, n [MOD 34614961] := by
  exact seg 34614961 18784808 18784811 7731562 1 (by norm_num) s9_30

theorem I9 : (∏ n ∈ Finset.Ico 12800792 18784811, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c9_1) c9_0 (by norm_num) (by norm_num)
  have h2 := glue (c9_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c9_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c9_4) h3 (by norm_num) (by norm_num)
  have h5 := glue (c9_5) h4 (by norm_num) (by norm_num)
  have h6 := glue (c9_6) h5 (by norm_num) (by norm_num)
  have h7 := glue (c9_7) h6 (by norm_num) (by norm_num)
  have h8 := glue (c9_8) h7 (by norm_num) (by norm_num)
  have h9 := glue (c9_9) h8 (by norm_num) (by norm_num)
  have h10 := glue (c9_10) h9 (by norm_num) (by norm_num)
  have h11 := glue (c9_11) h10 (by norm_num) (by norm_num)
  have h12 := glue (c9_12) h11 (by norm_num) (by norm_num)
  have h13 := glue (c9_13) h12 (by norm_num) (by norm_num)
  have h14 := glue (c9_14) h13 (by norm_num) (by norm_num)
  have h15 := glue (c9_15) h14 (by norm_num) (by norm_num)
  have h16 := glue (c9_16) h15 (by norm_num) (by norm_num)
  have h17 := glue (c9_17) h16 (by norm_num) (by norm_num)
  have h18 := glue (c9_18) h17 (by norm_num) (by norm_num)
  have h19 := glue (c9_19) h18 (by norm_num) (by norm_num)
  have h20 := glue (c9_20) h19 (by norm_num) (by norm_num)
  have h21 := glue (c9_21) h20 (by norm_num) (by norm_num)
  have h22 := glue (c9_22) h21 (by norm_num) (by norm_num)
  have h23 := glue (c9_23) h22 (by norm_num) (by norm_num)
  have h24 := glue (c9_24) h23 (by norm_num) (by norm_num)
  have h25 := glue (c9_25) h24 (by norm_num) (by norm_num)
  have h26 := glue (c9_26) h25 (by norm_num) (by norm_num)
  have h27 := glue (c9_27) h26 (by norm_num) (by norm_num)
  have h28 := glue (c9_28) h27 (by norm_num) (by norm_num)
  have h29 := glue (c9_29) h28 (by norm_num) (by norm_num)
  have h30 := glue (c9_30) h29 (by norm_num) (by norm_num)
  exact h30.symm

theorem s10_0 : lin8 34614961 25000 18784811 1 = 24748852 := by
  decide +kernel

theorem c10_0 : 24748852 ≡ ∏ n ∈ Finset.Ico 18784811 18984811, n [MOD 34614961] := by
  exact start8 34614961 25000 18784811 18984811 24748852 (by norm_num) s10_0

theorem s10_1 : lin8 34614961 25000 18984811 24748852 = 22136728 := by
  decide +kernel

theorem c10_1 : 22136728 ≡ 24748852 * ∏ n ∈ Finset.Ico 18984811 19184811, n [MOD 34614961] := by
  exact seg8 34614961 25000 18984811 19184811 24748852 22136728 (by norm_num) s10_1

theorem s10_2 : lin8 34614961 25000 19184811 22136728 = 9968369 := by
  decide +kernel

theorem c10_2 : 9968369 ≡ 22136728 * ∏ n ∈ Finset.Ico 19184811 19384811, n [MOD 34614961] := by
  exact seg8 34614961 25000 19184811 19384811 22136728 9968369 (by norm_num) s10_2

theorem s10_3 : lin8 34614961 25000 19384811 9968369 = 17282136 := by
  decide +kernel

theorem c10_3 : 17282136 ≡ 9968369 * ∏ n ∈ Finset.Ico 19384811 19584811, n [MOD 34614961] := by
  exact seg8 34614961 25000 19384811 19584811 9968369 17282136 (by norm_num) s10_3

theorem s10_4 : lin8 34614961 25000 19584811 17282136 = 4893718 := by
  decide +kernel

theorem c10_4 : 4893718 ≡ 17282136 * ∏ n ∈ Finset.Ico 19584811 19784811, n [MOD 34614961] := by
  exact seg8 34614961 25000 19584811 19784811 17282136 4893718 (by norm_num) s10_4

theorem s10_5 : lin8 34614961 14075 19784811 4893718 = 15478288 := by
  decide +kernel

theorem c10_5 : 15478288 ≡ 4893718 * ∏ n ∈ Finset.Ico 19784811 19897411, n [MOD 34614961] := by
  exact seg8 34614961 14075 19784811 19897411 4893718 15478288 (by norm_num) s10_5

theorem s10_6 : lin 34614961 1 19897411 15478288 = 1 := by
  decide +kernel

theorem c10_6 : 1 ≡ 15478288 * ∏ n ∈ Finset.Ico 19897411 19897412, n [MOD 34614961] := by
  exact seg 34614961 19897411 19897412 15478288 1 (by norm_num) s10_6

theorem I10 : (∏ n ∈ Finset.Ico 18784811 19897412, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c10_1) c10_0 (by norm_num) (by norm_num)
  have h2 := glue (c10_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c10_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c10_4) h3 (by norm_num) (by norm_num)
  have h5 := glue (c10_5) h4 (by norm_num) (by norm_num)
  have h6 := glue (c10_6) h5 (by norm_num) (by norm_num)
  exact h6.symm

theorem s11_0 : lin8 34614961 9017 19897412 1 = 3256169 := by
  decide +kernel

theorem c11_0 : 3256169 ≡ ∏ n ∈ Finset.Ico 19897412 19969548, n [MOD 34614961] := by
  exact start8 34614961 9017 19897412 19969548 3256169 (by norm_num) s11_0

theorem s11_1 : lin 34614961 4 19969548 3256169 = 1 := by
  decide +kernel

theorem c11_1 : 1 ≡ 3256169 * ∏ n ∈ Finset.Ico 19969548 19969552, n [MOD 34614961] := by
  exact seg 34614961 19969548 19969552 3256169 1 (by norm_num) s11_1

theorem I11 : (∏ n ∈ Finset.Ico 19897412 19969552, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c11_1) c11_0 (by norm_num) (by norm_num)
  exact h1.symm

theorem s12_0 : lin8 34614961 25000 19969552 1 = 28197700 := by
  decide +kernel

theorem c12_0 : 28197700 ≡ ∏ n ∈ Finset.Ico 19969552 20169552, n [MOD 34614961] := by
  exact start8 34614961 25000 19969552 20169552 28197700 (by norm_num) s12_0

theorem s12_1 : lin8 34614961 25000 20169552 28197700 = 15775054 := by
  decide +kernel

theorem c12_1 : 15775054 ≡ 28197700 * ∏ n ∈ Finset.Ico 20169552 20369552, n [MOD 34614961] := by
  exact seg8 34614961 25000 20169552 20369552 28197700 15775054 (by norm_num) s12_1

theorem s12_2 : lin8 34614961 25000 20369552 15775054 = 32172052 := by
  decide +kernel

theorem c12_2 : 32172052 ≡ 15775054 * ∏ n ∈ Finset.Ico 20369552 20569552, n [MOD 34614961] := by
  exact seg8 34614961 25000 20369552 20569552 15775054 32172052 (by norm_num) s12_2

theorem s12_3 : lin8 34614961 25000 20569552 32172052 = 29248234 := by
  decide +kernel

theorem c12_3 : 29248234 ≡ 32172052 * ∏ n ∈ Finset.Ico 20569552 20769552, n [MOD 34614961] := by
  exact seg8 34614961 25000 20569552 20769552 32172052 29248234 (by norm_num) s12_3

theorem s12_4 : lin8 34614961 25000 20769552 29248234 = 31541162 := by
  decide +kernel

theorem c12_4 : 31541162 ≡ 29248234 * ∏ n ∈ Finset.Ico 20769552 20969552, n [MOD 34614961] := by
  exact seg8 34614961 25000 20769552 20969552 29248234 31541162 (by norm_num) s12_4

theorem s12_5 : lin8 34614961 25000 20969552 31541162 = 3500018 := by
  decide +kernel

theorem c12_5 : 3500018 ≡ 31541162 * ∏ n ∈ Finset.Ico 20969552 21169552, n [MOD 34614961] := by
  exact seg8 34614961 25000 20969552 21169552 31541162 3500018 (by norm_num) s12_5

theorem s12_6 : lin8 34614961 25000 21169552 3500018 = 33103921 := by
  decide +kernel

theorem c12_6 : 33103921 ≡ 3500018 * ∏ n ∈ Finset.Ico 21169552 21369552, n [MOD 34614961] := by
  exact seg8 34614961 25000 21169552 21369552 3500018 33103921 (by norm_num) s12_6

theorem s12_7 : lin8 34614961 25000 21369552 33103921 = 8050875 := by
  decide +kernel

theorem c12_7 : 8050875 ≡ 33103921 * ∏ n ∈ Finset.Ico 21369552 21569552, n [MOD 34614961] := by
  exact seg8 34614961 25000 21369552 21569552 33103921 8050875 (by norm_num) s12_7

theorem s12_8 : lin8 34614961 25000 21569552 8050875 = 22851419 := by
  decide +kernel

theorem c12_8 : 22851419 ≡ 8050875 * ∏ n ∈ Finset.Ico 21569552 21769552, n [MOD 34614961] := by
  exact seg8 34614961 25000 21569552 21769552 8050875 22851419 (by norm_num) s12_8

theorem s12_9 : lin8 34614961 25000 21769552 22851419 = 23737019 := by
  decide +kernel

theorem c12_9 : 23737019 ≡ 22851419 * ∏ n ∈ Finset.Ico 21769552 21969552, n [MOD 34614961] := by
  exact seg8 34614961 25000 21769552 21969552 22851419 23737019 (by norm_num) s12_9

theorem s12_10 : lin8 34614961 25000 21969552 23737019 = 24187241 := by
  decide +kernel

theorem c12_10 : 24187241 ≡ 23737019 * ∏ n ∈ Finset.Ico 21969552 22169552, n [MOD 34614961] := by
  exact seg8 34614961 25000 21969552 22169552 23737019 24187241 (by norm_num) s12_10

theorem s12_11 : lin8 34614961 25000 22169552 24187241 = 11177263 := by
  decide +kernel

theorem c12_11 : 11177263 ≡ 24187241 * ∏ n ∈ Finset.Ico 22169552 22369552, n [MOD 34614961] := by
  exact seg8 34614961 25000 22169552 22369552 24187241 11177263 (by norm_num) s12_11

theorem s12_12 : lin8 34614961 25000 22369552 11177263 = 4229561 := by
  decide +kernel

theorem c12_12 : 4229561 ≡ 11177263 * ∏ n ∈ Finset.Ico 22369552 22569552, n [MOD 34614961] := by
  exact seg8 34614961 25000 22369552 22569552 11177263 4229561 (by norm_num) s12_12

theorem s12_13 : lin8 34614961 25000 22569552 4229561 = 5262945 := by
  decide +kernel

theorem c12_13 : 5262945 ≡ 4229561 * ∏ n ∈ Finset.Ico 22569552 22769552, n [MOD 34614961] := by
  exact seg8 34614961 25000 22569552 22769552 4229561 5262945 (by norm_num) s12_13

theorem s12_14 : lin8 34614961 25000 22769552 5262945 = 9964529 := by
  decide +kernel

theorem c12_14 : 9964529 ≡ 5262945 * ∏ n ∈ Finset.Ico 22769552 22969552, n [MOD 34614961] := by
  exact seg8 34614961 25000 22769552 22969552 5262945 9964529 (by norm_num) s12_14

theorem s12_15 : lin8 34614961 25000 22969552 9964529 = 10005935 := by
  decide +kernel

theorem c12_15 : 10005935 ≡ 9964529 * ∏ n ∈ Finset.Ico 22969552 23169552, n [MOD 34614961] := by
  exact seg8 34614961 25000 22969552 23169552 9964529 10005935 (by norm_num) s12_15

theorem s12_16 : lin8 34614961 25000 23169552 10005935 = 32229928 := by
  decide +kernel

theorem c12_16 : 32229928 ≡ 10005935 * ∏ n ∈ Finset.Ico 23169552 23369552, n [MOD 34614961] := by
  exact seg8 34614961 25000 23169552 23369552 10005935 32229928 (by norm_num) s12_16

theorem s12_17 : lin8 34614961 25000 23369552 32229928 = 17300577 := by
  decide +kernel

theorem c12_17 : 17300577 ≡ 32229928 * ∏ n ∈ Finset.Ico 23369552 23569552, n [MOD 34614961] := by
  exact seg8 34614961 25000 23369552 23569552 32229928 17300577 (by norm_num) s12_17

theorem s12_18 : lin8 34614961 24139 23569552 17300577 = 31559842 := by
  decide +kernel

theorem c12_18 : 31559842 ≡ 17300577 * ∏ n ∈ Finset.Ico 23569552 23762664, n [MOD 34614961] := by
  exact seg8 34614961 24139 23569552 23762664 17300577 31559842 (by norm_num) s12_18

theorem s12_19 : lin 34614961 5 23762664 31559842 = 1 := by
  decide +kernel

theorem c12_19 : 1 ≡ 31559842 * ∏ n ∈ Finset.Ico 23762664 23762669, n [MOD 34614961] := by
  exact seg 34614961 23762664 23762669 31559842 1 (by norm_num) s12_19

theorem I12 : (∏ n ∈ Finset.Ico 19969552 23762669, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c12_1) c12_0 (by norm_num) (by norm_num)
  have h2 := glue (c12_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c12_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c12_4) h3 (by norm_num) (by norm_num)
  have h5 := glue (c12_5) h4 (by norm_num) (by norm_num)
  have h6 := glue (c12_6) h5 (by norm_num) (by norm_num)
  have h7 := glue (c12_7) h6 (by norm_num) (by norm_num)
  have h8 := glue (c12_8) h7 (by norm_num) (by norm_num)
  have h9 := glue (c12_9) h8 (by norm_num) (by norm_num)
  have h10 := glue (c12_10) h9 (by norm_num) (by norm_num)
  have h11 := glue (c12_11) h10 (by norm_num) (by norm_num)
  have h12 := glue (c12_12) h11 (by norm_num) (by norm_num)
  have h13 := glue (c12_13) h12 (by norm_num) (by norm_num)
  have h14 := glue (c12_14) h13 (by norm_num) (by norm_num)
  have h15 := glue (c12_15) h14 (by norm_num) (by norm_num)
  have h16 := glue (c12_16) h15 (by norm_num) (by norm_num)
  have h17 := glue (c12_17) h16 (by norm_num) (by norm_num)
  have h18 := glue (c12_18) h17 (by norm_num) (by norm_num)
  have h19 := glue (c12_19) h18 (by norm_num) (by norm_num)
  exact h19.symm

theorem s13_0 : lin8 34614961 25000 23762669 1 = 31369907 := by
  decide +kernel

theorem c13_0 : 31369907 ≡ ∏ n ∈ Finset.Ico 23762669 23962669, n [MOD 34614961] := by
  exact start8 34614961 25000 23762669 23962669 31369907 (by norm_num) s13_0

theorem s13_1 : lin8 34614961 25000 23962669 31369907 = 6390529 := by
  decide +kernel

theorem c13_1 : 6390529 ≡ 31369907 * ∏ n ∈ Finset.Ico 23962669 24162669, n [MOD 34614961] := by
  exact seg8 34614961 25000 23962669 24162669 31369907 6390529 (by norm_num) s13_1

theorem s13_2 : lin8 34614961 25000 24162669 6390529 = 29571841 := by
  decide +kernel

theorem c13_2 : 29571841 ≡ 6390529 * ∏ n ∈ Finset.Ico 24162669 24362669, n [MOD 34614961] := by
  exact seg8 34614961 25000 24162669 24362669 6390529 29571841 (by norm_num) s13_2

theorem s13_3 : lin8 34614961 25000 24362669 29571841 = 19692330 := by
  decide +kernel

theorem c13_3 : 19692330 ≡ 29571841 * ∏ n ∈ Finset.Ico 24362669 24562669, n [MOD 34614961] := by
  exact seg8 34614961 25000 24362669 24562669 29571841 19692330 (by norm_num) s13_3

theorem s13_4 : lin8 34614961 25000 24562669 19692330 = 5282713 := by
  decide +kernel

theorem c13_4 : 5282713 ≡ 19692330 * ∏ n ∈ Finset.Ico 24562669 24762669, n [MOD 34614961] := by
  exact seg8 34614961 25000 24562669 24762669 19692330 5282713 (by norm_num) s13_4

theorem s13_5 : lin8 34614961 25000 24762669 5282713 = 919134 := by
  decide +kernel

theorem c13_5 : 919134 ≡ 5282713 * ∏ n ∈ Finset.Ico 24762669 24962669, n [MOD 34614961] := by
  exact seg8 34614961 25000 24762669 24962669 5282713 919134 (by norm_num) s13_5

theorem s13_6 : lin8 34614961 25000 24962669 919134 = 3536153 := by
  decide +kernel

theorem c13_6 : 3536153 ≡ 919134 * ∏ n ∈ Finset.Ico 24962669 25162669, n [MOD 34614961] := by
  exact seg8 34614961 25000 24962669 25162669 919134 3536153 (by norm_num) s13_6

theorem s13_7 : lin8 34614961 25000 25162669 3536153 = 32900877 := by
  decide +kernel

theorem c13_7 : 32900877 ≡ 3536153 * ∏ n ∈ Finset.Ico 25162669 25362669, n [MOD 34614961] := by
  exact seg8 34614961 25000 25162669 25362669 3536153 32900877 (by norm_num) s13_7

theorem s13_8 : lin8 34614961 25000 25362669 32900877 = 17624478 := by
  decide +kernel

theorem c13_8 : 17624478 ≡ 32900877 * ∏ n ∈ Finset.Ico 25362669 25562669, n [MOD 34614961] := by
  exact seg8 34614961 25000 25362669 25562669 32900877 17624478 (by norm_num) s13_8

theorem s13_9 : lin8 34614961 25000 25562669 17624478 = 13477204 := by
  decide +kernel

theorem c13_9 : 13477204 ≡ 17624478 * ∏ n ∈ Finset.Ico 25562669 25762669, n [MOD 34614961] := by
  exact seg8 34614961 25000 25562669 25762669 17624478 13477204 (by norm_num) s13_9

theorem s13_10 : lin8 34614961 25000 25762669 13477204 = 5346920 := by
  decide +kernel

theorem c13_10 : 5346920 ≡ 13477204 * ∏ n ∈ Finset.Ico 25762669 25962669, n [MOD 34614961] := by
  exact seg8 34614961 25000 25762669 25962669 13477204 5346920 (by norm_num) s13_10

theorem s13_11 : lin8 34614961 25000 25962669 5346920 = 32040292 := by
  decide +kernel

theorem c13_11 : 32040292 ≡ 5346920 * ∏ n ∈ Finset.Ico 25962669 26162669, n [MOD 34614961] := by
  exact seg8 34614961 25000 25962669 26162669 5346920 32040292 (by norm_num) s13_11

theorem s13_12 : lin8 34614961 25000 26162669 32040292 = 14426326 := by
  decide +kernel

theorem c13_12 : 14426326 ≡ 32040292 * ∏ n ∈ Finset.Ico 26162669 26362669, n [MOD 34614961] := by
  exact seg8 34614961 25000 26162669 26362669 32040292 14426326 (by norm_num) s13_12

theorem s13_13 : lin8 34614961 25000 26362669 14426326 = 740633 := by
  decide +kernel

theorem c13_13 : 740633 ≡ 14426326 * ∏ n ∈ Finset.Ico 26362669 26562669, n [MOD 34614961] := by
  exact seg8 34614961 25000 26362669 26562669 14426326 740633 (by norm_num) s13_13

theorem s13_14 : lin8 34614961 25000 26562669 740633 = 10290505 := by
  decide +kernel

theorem c13_14 : 10290505 ≡ 740633 * ∏ n ∈ Finset.Ico 26562669 26762669, n [MOD 34614961] := by
  exact seg8 34614961 25000 26562669 26762669 740633 10290505 (by norm_num) s13_14

theorem s13_15 : lin8 34614961 25000 26762669 10290505 = 24088942 := by
  decide +kernel

theorem c13_15 : 24088942 ≡ 10290505 * ∏ n ∈ Finset.Ico 26762669 26962669, n [MOD 34614961] := by
  exact seg8 34614961 25000 26762669 26962669 10290505 24088942 (by norm_num) s13_15

theorem s13_16 : lin8 34614961 25000 26962669 24088942 = 15344161 := by
  decide +kernel

theorem c13_16 : 15344161 ≡ 24088942 * ∏ n ∈ Finset.Ico 26962669 27162669, n [MOD 34614961] := by
  exact seg8 34614961 25000 26962669 27162669 24088942 15344161 (by norm_num) s13_16

theorem s13_17 : lin8 34614961 25000 27162669 15344161 = 11091835 := by
  decide +kernel

theorem c13_17 : 11091835 ≡ 15344161 * ∏ n ∈ Finset.Ico 27162669 27362669, n [MOD 34614961] := by
  exact seg8 34614961 25000 27162669 27362669 15344161 11091835 (by norm_num) s13_17

theorem s13_18 : lin8 34614961 25000 27362669 11091835 = 23299605 := by
  decide +kernel

theorem c13_18 : 23299605 ≡ 11091835 * ∏ n ∈ Finset.Ico 27362669 27562669, n [MOD 34614961] := by
  exact seg8 34614961 25000 27362669 27562669 11091835 23299605 (by norm_num) s13_18

theorem s13_19 : lin8 34614961 25000 27562669 23299605 = 24796248 := by
  decide +kernel

theorem c13_19 : 24796248 ≡ 23299605 * ∏ n ∈ Finset.Ico 27562669 27762669, n [MOD 34614961] := by
  exact seg8 34614961 25000 27562669 27762669 23299605 24796248 (by norm_num) s13_19

theorem s13_20 : lin8 34614961 25000 27762669 24796248 = 25428070 := by
  decide +kernel

theorem c13_20 : 25428070 ≡ 24796248 * ∏ n ∈ Finset.Ico 27762669 27962669, n [MOD 34614961] := by
  exact seg8 34614961 25000 27762669 27962669 24796248 25428070 (by norm_num) s13_20

theorem s13_21 : lin8 34614961 25000 27962669 25428070 = 7702113 := by
  decide +kernel

theorem c13_21 : 7702113 ≡ 25428070 * ∏ n ∈ Finset.Ico 27962669 28162669, n [MOD 34614961] := by
  exact seg8 34614961 25000 27962669 28162669 25428070 7702113 (by norm_num) s13_21

theorem s13_22 : lin8 34614961 25000 28162669 7702113 = 3689346 := by
  decide +kernel

theorem c13_22 : 3689346 ≡ 7702113 * ∏ n ∈ Finset.Ico 28162669 28362669, n [MOD 34614961] := by
  exact seg8 34614961 25000 28162669 28362669 7702113 3689346 (by norm_num) s13_22

theorem s13_23 : lin8 34614961 25000 28362669 3689346 = 10973152 := by
  decide +kernel

theorem c13_23 : 10973152 ≡ 3689346 * ∏ n ∈ Finset.Ico 28362669 28562669, n [MOD 34614961] := by
  exact seg8 34614961 25000 28362669 28562669 3689346 10973152 (by norm_num) s13_23

theorem s13_24 : lin8 34614961 25000 28562669 10973152 = 19763174 := by
  decide +kernel

theorem c13_24 : 19763174 ≡ 10973152 * ∏ n ∈ Finset.Ico 28562669 28762669, n [MOD 34614961] := by
  exact seg8 34614961 25000 28562669 28762669 10973152 19763174 (by norm_num) s13_24

theorem s13_25 : lin8 34614961 25000 28762669 19763174 = 32602881 := by
  decide +kernel

theorem c13_25 : 32602881 ≡ 19763174 * ∏ n ∈ Finset.Ico 28762669 28962669, n [MOD 34614961] := by
  exact seg8 34614961 25000 28762669 28962669 19763174 32602881 (by norm_num) s13_25

theorem s13_26 : lin8 34614961 25000 28962669 32602881 = 26501849 := by
  decide +kernel

theorem c13_26 : 26501849 ≡ 32602881 * ∏ n ∈ Finset.Ico 28962669 29162669, n [MOD 34614961] := by
  exact seg8 34614961 25000 28962669 29162669 32602881 26501849 (by norm_num) s13_26

theorem s13_27 : lin8 34614961 25000 29162669 26501849 = 16005273 := by
  decide +kernel

theorem c13_27 : 16005273 ≡ 26501849 * ∏ n ∈ Finset.Ico 29162669 29362669, n [MOD 34614961] := by
  exact seg8 34614961 25000 29162669 29362669 26501849 16005273 (by norm_num) s13_27

theorem s13_28 : lin8 34614961 25000 29362669 16005273 = 30569760 := by
  decide +kernel

theorem c13_28 : 30569760 ≡ 16005273 * ∏ n ∈ Finset.Ico 29362669 29562669, n [MOD 34614961] := by
  exact seg8 34614961 25000 29362669 29562669 16005273 30569760 (by norm_num) s13_28

theorem s13_29 : lin8 34614961 25000 29562669 30569760 = 8153330 := by
  decide +kernel

theorem c13_29 : 8153330 ≡ 30569760 * ∏ n ∈ Finset.Ico 29562669 29762669, n [MOD 34614961] := by
  exact seg8 34614961 25000 29562669 29762669 30569760 8153330 (by norm_num) s13_29

theorem s13_30 : lin8 34614961 25000 29762669 8153330 = 34407281 := by
  decide +kernel

theorem c13_30 : 34407281 ≡ 8153330 * ∏ n ∈ Finset.Ico 29762669 29962669, n [MOD 34614961] := by
  exact seg8 34614961 25000 29762669 29962669 8153330 34407281 (by norm_num) s13_30

theorem s13_31 : lin8 34614961 25000 29962669 34407281 = 28835938 := by
  decide +kernel

theorem c13_31 : 28835938 ≡ 34407281 * ∏ n ∈ Finset.Ico 29962669 30162669, n [MOD 34614961] := by
  exact seg8 34614961 25000 29962669 30162669 34407281 28835938 (by norm_num) s13_31

theorem s13_32 : lin8 34614961 25000 30162669 28835938 = 3508436 := by
  decide +kernel

theorem c13_32 : 3508436 ≡ 28835938 * ∏ n ∈ Finset.Ico 30162669 30362669, n [MOD 34614961] := by
  exact seg8 34614961 25000 30162669 30362669 28835938 3508436 (by norm_num) s13_32

theorem s13_33 : lin8 34614961 25000 30362669 3508436 = 3078626 := by
  decide +kernel

theorem c13_33 : 3078626 ≡ 3508436 * ∏ n ∈ Finset.Ico 30362669 30562669, n [MOD 34614961] := by
  exact seg8 34614961 25000 30362669 30562669 3508436 3078626 (by norm_num) s13_33

theorem s13_34 : lin8 34614961 25000 30562669 3078626 = 5992291 := by
  decide +kernel

theorem c13_34 : 5992291 ≡ 3078626 * ∏ n ∈ Finset.Ico 30562669 30762669, n [MOD 34614961] := by
  exact seg8 34614961 25000 30562669 30762669 3078626 5992291 (by norm_num) s13_34

theorem s13_35 : lin8 34614961 25000 30762669 5992291 = 5092510 := by
  decide +kernel

theorem c13_35 : 5092510 ≡ 5992291 * ∏ n ∈ Finset.Ico 30762669 30962669, n [MOD 34614961] := by
  exact seg8 34614961 25000 30762669 30962669 5992291 5092510 (by norm_num) s13_35

theorem s13_36 : lin8 34614961 25000 30962669 5092510 = 3293647 := by
  decide +kernel

theorem c13_36 : 3293647 ≡ 5092510 * ∏ n ∈ Finset.Ico 30962669 31162669, n [MOD 34614961] := by
  exact seg8 34614961 25000 30962669 31162669 5092510 3293647 (by norm_num) s13_36

theorem s13_37 : lin8 34614961 25000 31162669 3293647 = 8729934 := by
  decide +kernel

theorem c13_37 : 8729934 ≡ 3293647 * ∏ n ∈ Finset.Ico 31162669 31362669, n [MOD 34614961] := by
  exact seg8 34614961 25000 31162669 31362669 3293647 8729934 (by norm_num) s13_37

theorem s13_38 : lin8 34614961 25000 31362669 8729934 = 4181529 := by
  decide +kernel

theorem c13_38 : 4181529 ≡ 8729934 * ∏ n ∈ Finset.Ico 31362669 31562669, n [MOD 34614961] := by
  exact seg8 34614961 25000 31362669 31562669 8729934 4181529 (by norm_num) s13_38

theorem s13_39 : lin8 34614961 25000 31562669 4181529 = 21126319 := by
  decide +kernel

theorem c13_39 : 21126319 ≡ 4181529 * ∏ n ∈ Finset.Ico 31562669 31762669, n [MOD 34614961] := by
  exact seg8 34614961 25000 31562669 31762669 4181529 21126319 (by norm_num) s13_39

theorem s13_40 : lin8 34614961 25000 31762669 21126319 = 23748014 := by
  decide +kernel

theorem c13_40 : 23748014 ≡ 21126319 * ∏ n ∈ Finset.Ico 31762669 31962669, n [MOD 34614961] := by
  exact seg8 34614961 25000 31762669 31962669 21126319 23748014 (by norm_num) s13_40

theorem s13_41 : lin8 34614961 25000 31962669 23748014 = 15647984 := by
  decide +kernel

theorem c13_41 : 15647984 ≡ 23748014 * ∏ n ∈ Finset.Ico 31962669 32162669, n [MOD 34614961] := by
  exact seg8 34614961 25000 31962669 32162669 23748014 15647984 (by norm_num) s13_41

theorem s13_42 : lin8 34614961 25000 32162669 15647984 = 21567416 := by
  decide +kernel

theorem c13_42 : 21567416 ≡ 15647984 * ∏ n ∈ Finset.Ico 32162669 32362669, n [MOD 34614961] := by
  exact seg8 34614961 25000 32162669 32362669 15647984 21567416 (by norm_num) s13_42

theorem s13_43 : lin8 34614961 25000 32362669 21567416 = 24051545 := by
  decide +kernel

theorem c13_43 : 24051545 ≡ 21567416 * ∏ n ∈ Finset.Ico 32362669 32562669, n [MOD 34614961] := by
  exact seg8 34614961 25000 32362669 32562669 21567416 24051545 (by norm_num) s13_43

theorem s13_44 : lin8 34614961 25000 32562669 24051545 = 94737 := by
  decide +kernel

theorem c13_44 : 94737 ≡ 24051545 * ∏ n ∈ Finset.Ico 32562669 32762669, n [MOD 34614961] := by
  exact seg8 34614961 25000 32562669 32762669 24051545 94737 (by norm_num) s13_44

theorem s13_45 : lin8 34614961 25000 32762669 94737 = 25001974 := by
  decide +kernel

theorem c13_45 : 25001974 ≡ 94737 * ∏ n ∈ Finset.Ico 32762669 32962669, n [MOD 34614961] := by
  exact seg8 34614961 25000 32762669 32962669 94737 25001974 (by norm_num) s13_45

theorem s13_46 : lin8 34614961 25000 32962669 25001974 = 21362355 := by
  decide +kernel

theorem c13_46 : 21362355 ≡ 25001974 * ∏ n ∈ Finset.Ico 32962669 33162669, n [MOD 34614961] := by
  exact seg8 34614961 25000 32962669 33162669 25001974 21362355 (by norm_num) s13_46

theorem s13_47 : lin8 34614961 25000 33162669 21362355 = 31848519 := by
  decide +kernel

theorem c13_47 : 31848519 ≡ 21362355 * ∏ n ∈ Finset.Ico 33162669 33362669, n [MOD 34614961] := by
  exact seg8 34614961 25000 33162669 33362669 21362355 31848519 (by norm_num) s13_47

theorem s13_48 : lin8 34614961 17890 33362669 31848519 = 15056349 := by
  decide +kernel

theorem c13_48 : 15056349 ≡ 31848519 * ∏ n ∈ Finset.Ico 33362669 33505789, n [MOD 34614961] := by
  exact seg8 34614961 17890 33362669 33505789 31848519 15056349 (by norm_num) s13_48

theorem s13_49 : lin 34614961 6 33505789 15056349 = 1 := by
  decide +kernel

theorem c13_49 : 1 ≡ 15056349 * ∏ n ∈ Finset.Ico 33505789 33505795, n [MOD 34614961] := by
  exact seg 34614961 33505789 33505795 15056349 1 (by norm_num) s13_49

theorem I13 : (∏ n ∈ Finset.Ico 23762669 33505795, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c13_1) c13_0 (by norm_num) (by norm_num)
  have h2 := glue (c13_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c13_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c13_4) h3 (by norm_num) (by norm_num)
  have h5 := glue (c13_5) h4 (by norm_num) (by norm_num)
  have h6 := glue (c13_6) h5 (by norm_num) (by norm_num)
  have h7 := glue (c13_7) h6 (by norm_num) (by norm_num)
  have h8 := glue (c13_8) h7 (by norm_num) (by norm_num)
  have h9 := glue (c13_9) h8 (by norm_num) (by norm_num)
  have h10 := glue (c13_10) h9 (by norm_num) (by norm_num)
  have h11 := glue (c13_11) h10 (by norm_num) (by norm_num)
  have h12 := glue (c13_12) h11 (by norm_num) (by norm_num)
  have h13 := glue (c13_13) h12 (by norm_num) (by norm_num)
  have h14 := glue (c13_14) h13 (by norm_num) (by norm_num)
  have h15 := glue (c13_15) h14 (by norm_num) (by norm_num)
  have h16 := glue (c13_16) h15 (by norm_num) (by norm_num)
  have h17 := glue (c13_17) h16 (by norm_num) (by norm_num)
  have h18 := glue (c13_18) h17 (by norm_num) (by norm_num)
  have h19 := glue (c13_19) h18 (by norm_num) (by norm_num)
  have h20 := glue (c13_20) h19 (by norm_num) (by norm_num)
  have h21 := glue (c13_21) h20 (by norm_num) (by norm_num)
  have h22 := glue (c13_22) h21 (by norm_num) (by norm_num)
  have h23 := glue (c13_23) h22 (by norm_num) (by norm_num)
  have h24 := glue (c13_24) h23 (by norm_num) (by norm_num)
  have h25 := glue (c13_25) h24 (by norm_num) (by norm_num)
  have h26 := glue (c13_26) h25 (by norm_num) (by norm_num)
  have h27 := glue (c13_27) h26 (by norm_num) (by norm_num)
  have h28 := glue (c13_28) h27 (by norm_num) (by norm_num)
  have h29 := glue (c13_29) h28 (by norm_num) (by norm_num)
  have h30 := glue (c13_30) h29 (by norm_num) (by norm_num)
  have h31 := glue (c13_31) h30 (by norm_num) (by norm_num)
  have h32 := glue (c13_32) h31 (by norm_num) (by norm_num)
  have h33 := glue (c13_33) h32 (by norm_num) (by norm_num)
  have h34 := glue (c13_34) h33 (by norm_num) (by norm_num)
  have h35 := glue (c13_35) h34 (by norm_num) (by norm_num)
  have h36 := glue (c13_36) h35 (by norm_num) (by norm_num)
  have h37 := glue (c13_37) h36 (by norm_num) (by norm_num)
  have h38 := glue (c13_38) h37 (by norm_num) (by norm_num)
  have h39 := glue (c13_39) h38 (by norm_num) (by norm_num)
  have h40 := glue (c13_40) h39 (by norm_num) (by norm_num)
  have h41 := glue (c13_41) h40 (by norm_num) (by norm_num)
  have h42 := glue (c13_42) h41 (by norm_num) (by norm_num)
  have h43 := glue (c13_43) h42 (by norm_num) (by norm_num)
  have h44 := glue (c13_44) h43 (by norm_num) (by norm_num)
  have h45 := glue (c13_45) h44 (by norm_num) (by norm_num)
  have h46 := glue (c13_46) h45 (by norm_num) (by norm_num)
  have h47 := glue (c13_47) h46 (by norm_num) (by norm_num)
  have h48 := glue (c13_48) h47 (by norm_num) (by norm_num)
  have h49 := glue (c13_49) h48 (by norm_num) (by norm_num)
  exact h49.symm

theorem s14_0 : lin8 34614961 25000 33505795 1 = 876539 := by
  decide +kernel

theorem c14_0 : 876539 ≡ ∏ n ∈ Finset.Ico 33505795 33705795, n [MOD 34614961] := by
  exact start8 34614961 25000 33505795 33705795 876539 (by norm_num) s14_0

theorem s14_1 : lin8 34614961 25000 33705795 876539 = 18296888 := by
  decide +kernel

theorem c14_1 : 18296888 ≡ 876539 * ∏ n ∈ Finset.Ico 33705795 33905795, n [MOD 34614961] := by
  exact seg8 34614961 25000 33705795 33905795 876539 18296888 (by norm_num) s14_1

theorem s14_2 : lin8 34614961 25000 33905795 18296888 = 18947325 := by
  decide +kernel

theorem c14_2 : 18947325 ≡ 18296888 * ∏ n ∈ Finset.Ico 33905795 34105795, n [MOD 34614961] := by
  exact seg8 34614961 25000 33905795 34105795 18296888 18947325 (by norm_num) s14_2

theorem s14_3 : lin8 34614961 25000 34105795 18947325 = 7138688 := by
  decide +kernel

theorem c14_3 : 7138688 ≡ 18947325 * ∏ n ∈ Finset.Ico 34105795 34305795, n [MOD 34614961] := by
  exact seg8 34614961 25000 34105795 34305795 18947325 7138688 (by norm_num) s14_3

theorem s14_4 : lin8 34614961 11083 34305795 7138688 = 33430385 := by
  decide +kernel

theorem c14_4 : 33430385 ≡ 7138688 * ∏ n ∈ Finset.Ico 34305795 34394459, n [MOD 34614961] := by
  exact seg8 34614961 11083 34305795 34394459 7138688 33430385 (by norm_num) s14_4

theorem s14_5 : lin 34614961 3 34394459 33430385 = 1 := by
  decide +kernel

theorem c14_5 : 1 ≡ 33430385 * ∏ n ∈ Finset.Ico 34394459 34394462, n [MOD 34614961] := by
  exact seg 34614961 34394459 34394462 33430385 1 (by norm_num) s14_5

theorem I14 : (∏ n ∈ Finset.Ico 33505795 34394462, n) ≡ 1 [MOD 34614961] := by
  have h1 := glue (c14_1) c14_0 (by norm_num) (by norm_num)
  have h2 := glue (c14_2) h1 (by norm_num) (by norm_num)
  have h3 := glue (c14_3) h2 (by norm_num) (by norm_num)
  have h4 := glue (c14_4) h3 (by norm_num) (by norm_num)
  have h5 := glue (c14_5) h4 (by norm_num) (by norm_num)
  exact h5.symm

end OMA.E1056K

set_option maxRecDepth 1000000 in
open OMA.E1056K in
theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1.H1 := by
  refine ⟨34614961, by norm_num, ![45567, 291445, 1119645, 3439000, 3614661, 4448850, 5767104, 11242337, 11684542, 12800792, 18784811, 19897412, 19969552, 23762669, 33505795, 34394462], by decide +kernel, ?_⟩
  intro i
  fin_cases i
  exacts [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11, I12, I13, I14]
