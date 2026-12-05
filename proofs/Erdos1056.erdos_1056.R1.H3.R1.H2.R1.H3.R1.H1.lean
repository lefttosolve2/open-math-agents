import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @wqty123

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


theorem s0_0 : lin8 34614961 25000 45567 1 = 17935139 := by
  decide +kernel
theorem s0_1 : lin8 34614961 5734 245567 17935139 = 29382769 := by
  decide +kernel
theorem s0_2 : lin 34614961 6 291439 29382769 = 1 := by
  decide +kernel
theorem I0 : (∏ n ∈ Finset.Ico 45567 291445, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 45567 245567 17935139 (by norm_num) s0_0
  have c1 := glue (seg8 34614961 5734 245567 291439 17935139 29382769 (by norm_num) s0_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg 34614961 291439 291445 29382769 1 (by norm_num) s0_2) c1 (by norm_num) (by norm_num)
  exact c2.symm

theorem s1_0 : lin8 34614961 25000 291445 1 = 19353404 := by
  decide +kernel
theorem s1_1 : lin8 34614961 25000 491445 19353404 = 15359337 := by
  decide +kernel
theorem s1_2 : lin8 34614961 25000 691445 15359337 = 3581661 := by
  decide +kernel
theorem s1_3 : lin8 34614961 25000 891445 3581661 = 29737668 := by
  decide +kernel
theorem s1_4 : lin8 34614961 3525 1091445 29737668 = 1 := by
  decide +kernel
theorem I1 : (∏ n ∈ Finset.Ico 291445 1119645, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 291445 491445 19353404 (by norm_num) s1_0
  have c1 := glue (seg8 34614961 25000 491445 691445 19353404 15359337 (by norm_num) s1_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 691445 891445 15359337 3581661 (by norm_num) s1_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 891445 1091445 3581661 29737668 (by norm_num) s1_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 3525 1091445 1119645 29737668 1 (by norm_num) s1_4) c3 (by norm_num) (by norm_num)
  exact c4.symm

theorem s2_0 : lin8 34614961 25000 1119645 1 = 18575768 := by
  decide +kernel
theorem s2_1 : lin8 34614961 25000 1319645 18575768 = 21520937 := by
  decide +kernel
theorem s2_2 : lin8 34614961 25000 1519645 21520937 = 25827146 := by
  decide +kernel
theorem s2_3 : lin8 34614961 25000 1719645 25827146 = 26463446 := by
  decide +kernel
theorem s2_4 : lin8 34614961 25000 1919645 26463446 = 28975743 := by
  decide +kernel
theorem s2_5 : lin8 34614961 25000 2119645 28975743 = 18652800 := by
  decide +kernel
theorem s2_6 : lin8 34614961 25000 2319645 18652800 = 15417754 := by
  decide +kernel
theorem s2_7 : lin8 34614961 25000 2519645 15417754 = 10477266 := by
  decide +kernel
theorem s2_8 : lin8 34614961 25000 2719645 10477266 = 2592175 := by
  decide +kernel
theorem s2_9 : lin8 34614961 25000 2919645 2592175 = 12304326 := by
  decide +kernel
theorem s2_10 : lin8 34614961 25000 3119645 12304326 = 11575490 := by
  decide +kernel
theorem s2_11 : lin8 34614961 14919 3319645 11575490 = 3690426 := by
  decide +kernel
theorem s2_12 : lin 34614961 3 3438997 3690426 = 1 := by
  decide +kernel
theorem I2 : (∏ n ∈ Finset.Ico 1119645 3439000, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 1119645 1319645 18575768 (by norm_num) s2_0
  have c1 := glue (seg8 34614961 25000 1319645 1519645 18575768 21520937 (by norm_num) s2_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 1519645 1719645 21520937 25827146 (by norm_num) s2_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 1719645 1919645 25827146 26463446 (by norm_num) s2_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 25000 1919645 2119645 26463446 28975743 (by norm_num) s2_4) c3 (by norm_num) (by norm_num)
  have c5 := glue (seg8 34614961 25000 2119645 2319645 28975743 18652800 (by norm_num) s2_5) c4 (by norm_num) (by norm_num)
  have c6 := glue (seg8 34614961 25000 2319645 2519645 18652800 15417754 (by norm_num) s2_6) c5 (by norm_num) (by norm_num)
  have c7 := glue (seg8 34614961 25000 2519645 2719645 15417754 10477266 (by norm_num) s2_7) c6 (by norm_num) (by norm_num)
  have c8 := glue (seg8 34614961 25000 2719645 2919645 10477266 2592175 (by norm_num) s2_8) c7 (by norm_num) (by norm_num)
  have c9 := glue (seg8 34614961 25000 2919645 3119645 2592175 12304326 (by norm_num) s2_9) c8 (by norm_num) (by norm_num)
  have c10 := glue (seg8 34614961 25000 3119645 3319645 12304326 11575490 (by norm_num) s2_10) c9 (by norm_num) (by norm_num)
  have c11 := glue (seg8 34614961 14919 3319645 3438997 11575490 3690426 (by norm_num) s2_11) c10 (by norm_num) (by norm_num)
  have c12 := glue (seg 34614961 3438997 3439000 3690426 1 (by norm_num) s2_12) c11 (by norm_num) (by norm_num)
  exact c12.symm

theorem s3_0 : lin8 34614961 21957 3439000 1 = 10525127 := by
  decide +kernel
theorem s3_1 : lin 34614961 5 3614656 10525127 = 1 := by
  decide +kernel
theorem I3 : (∏ n ∈ Finset.Ico 3439000 3614661, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 21957 3439000 3614656 10525127 (by norm_num) s3_0
  have c1 := glue (seg 34614961 3614656 3614661 10525127 1 (by norm_num) s3_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s4_0 : lin8 34614961 25000 3614661 1 = 2583625 := by
  decide +kernel
theorem s4_1 : lin8 34614961 25000 3814661 2583625 = 21620256 := by
  decide +kernel
theorem s4_2 : lin8 34614961 25000 4014661 21620256 = 9477914 := by
  decide +kernel
theorem s4_3 : lin8 34614961 25000 4214661 9477914 = 25812175 := by
  decide +kernel
theorem s4_4 : lin8 34614961 4273 4414661 25812175 = 2976113 := by
  decide +kernel
theorem s4_5 : lin 34614961 5 4448845 2976113 = 1 := by
  decide +kernel
theorem I4 : (∏ n ∈ Finset.Ico 3614661 4448850, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 3614661 3814661 2583625 (by norm_num) s4_0
  have c1 := glue (seg8 34614961 25000 3814661 4014661 2583625 21620256 (by norm_num) s4_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 4014661 4214661 21620256 9477914 (by norm_num) s4_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 4214661 4414661 9477914 25812175 (by norm_num) s4_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 4273 4414661 4448845 25812175 2976113 (by norm_num) s4_4) c3 (by norm_num) (by norm_num)
  have c5 := glue (seg 34614961 4448845 4448850 2976113 1 (by norm_num) s4_5) c4 (by norm_num) (by norm_num)
  exact c5.symm

theorem s5_0 : lin8 34614961 25000 4448850 1 = 19390888 := by
  decide +kernel
theorem s5_1 : lin8 34614961 25000 4648850 19390888 = 26890272 := by
  decide +kernel
theorem s5_2 : lin8 34614961 25000 4848850 26890272 = 9194769 := by
  decide +kernel
theorem s5_3 : lin8 34614961 25000 5048850 9194769 = 31814480 := by
  decide +kernel
theorem s5_4 : lin8 34614961 25000 5248850 31814480 = 26175319 := by
  decide +kernel
theorem s5_5 : lin8 34614961 25000 5448850 26175319 = 22477806 := by
  decide +kernel
theorem s5_6 : lin8 34614961 14781 5648850 22477806 = 14860479 := by
  decide +kernel
theorem s5_7 : lin 34614961 6 5767098 14860479 = 1 := by
  decide +kernel
theorem I5 : (∏ n ∈ Finset.Ico 4448850 5767104, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 4448850 4648850 19390888 (by norm_num) s5_0
  have c1 := glue (seg8 34614961 25000 4648850 4848850 19390888 26890272 (by norm_num) s5_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 4848850 5048850 26890272 9194769 (by norm_num) s5_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 5048850 5248850 9194769 31814480 (by norm_num) s5_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 25000 5248850 5448850 31814480 26175319 (by norm_num) s5_4) c3 (by norm_num) (by norm_num)
  have c5 := glue (seg8 34614961 25000 5448850 5648850 26175319 22477806 (by norm_num) s5_5) c4 (by norm_num) (by norm_num)
  have c6 := glue (seg8 34614961 14781 5648850 5767098 22477806 14860479 (by norm_num) s5_6) c5 (by norm_num) (by norm_num)
  have c7 := glue (seg 34614961 5767098 5767104 14860479 1 (by norm_num) s5_7) c6 (by norm_num) (by norm_num)
  exact c7.symm

theorem s6_0 : lin8 34614961 25000 5767104 1 = 5410110 := by
  decide +kernel
theorem s6_1 : lin8 34614961 25000 5967104 5410110 = 3238551 := by
  decide +kernel
theorem s6_2 : lin8 34614961 25000 6167104 3238551 = 6534673 := by
  decide +kernel
theorem s6_3 : lin8 34614961 25000 6367104 6534673 = 14441892 := by
  decide +kernel
theorem s6_4 : lin8 34614961 25000 6567104 14441892 = 4195368 := by
  decide +kernel
theorem s6_5 : lin8 34614961 25000 6767104 4195368 = 10167602 := by
  decide +kernel
theorem s6_6 : lin8 34614961 25000 6967104 10167602 = 58643 := by
  decide +kernel
theorem s6_7 : lin8 34614961 25000 7167104 58643 = 33583126 := by
  decide +kernel
theorem s6_8 : lin8 34614961 25000 7367104 33583126 = 5979811 := by
  decide +kernel
theorem s6_9 : lin8 34614961 25000 7567104 5979811 = 33256730 := by
  decide +kernel
theorem s6_10 : lin8 34614961 25000 7767104 33256730 = 31646481 := by
  decide +kernel
theorem s6_11 : lin8 34614961 25000 7967104 31646481 = 8895605 := by
  decide +kernel
theorem s6_12 : lin8 34614961 25000 8167104 8895605 = 22086616 := by
  decide +kernel
theorem s6_13 : lin8 34614961 25000 8367104 22086616 = 942770 := by
  decide +kernel
theorem s6_14 : lin8 34614961 25000 8567104 942770 = 244866 := by
  decide +kernel
theorem s6_15 : lin8 34614961 25000 8767104 244866 = 28515986 := by
  decide +kernel
theorem s6_16 : lin8 34614961 25000 8967104 28515986 = 27390629 := by
  decide +kernel
theorem s6_17 : lin8 34614961 25000 9167104 27390629 = 14743810 := by
  decide +kernel
theorem s6_18 : lin8 34614961 25000 9367104 14743810 = 4103038 := by
  decide +kernel
theorem s6_19 : lin8 34614961 25000 9567104 4103038 = 18450775 := by
  decide +kernel
theorem s6_20 : lin8 34614961 25000 9767104 18450775 = 15016289 := by
  decide +kernel
theorem s6_21 : lin8 34614961 25000 9967104 15016289 = 21766052 := by
  decide +kernel
theorem s6_22 : lin8 34614961 25000 10167104 21766052 = 13158292 := by
  decide +kernel
theorem s6_23 : lin8 34614961 25000 10367104 13158292 = 6319879 := by
  decide +kernel
theorem s6_24 : lin8 34614961 25000 10567104 6319879 = 7157370 := by
  decide +kernel
theorem s6_25 : lin8 34614961 25000 10767104 7157370 = 7855581 := by
  decide +kernel
theorem s6_26 : lin8 34614961 25000 10967104 7855581 = 11577221 := by
  decide +kernel
theorem s6_27 : lin8 34614961 9404 11167104 11577221 = 10733233 := by
  decide +kernel
theorem s6_28 : lin 34614961 1 11242336 10733233 = 1 := by
  decide +kernel
theorem I6 : (∏ n ∈ Finset.Ico 5767104 11242337, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 5767104 5967104 5410110 (by norm_num) s6_0
  have c1 := glue (seg8 34614961 25000 5967104 6167104 5410110 3238551 (by norm_num) s6_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 6167104 6367104 3238551 6534673 (by norm_num) s6_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 6367104 6567104 6534673 14441892 (by norm_num) s6_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 25000 6567104 6767104 14441892 4195368 (by norm_num) s6_4) c3 (by norm_num) (by norm_num)
  have c5 := glue (seg8 34614961 25000 6767104 6967104 4195368 10167602 (by norm_num) s6_5) c4 (by norm_num) (by norm_num)
  have c6 := glue (seg8 34614961 25000 6967104 7167104 10167602 58643 (by norm_num) s6_6) c5 (by norm_num) (by norm_num)
  have c7 := glue (seg8 34614961 25000 7167104 7367104 58643 33583126 (by norm_num) s6_7) c6 (by norm_num) (by norm_num)
  have c8 := glue (seg8 34614961 25000 7367104 7567104 33583126 5979811 (by norm_num) s6_8) c7 (by norm_num) (by norm_num)
  have c9 := glue (seg8 34614961 25000 7567104 7767104 5979811 33256730 (by norm_num) s6_9) c8 (by norm_num) (by norm_num)
  have c10 := glue (seg8 34614961 25000 7767104 7967104 33256730 31646481 (by norm_num) s6_10) c9 (by norm_num) (by norm_num)
  have c11 := glue (seg8 34614961 25000 7967104 8167104 31646481 8895605 (by norm_num) s6_11) c10 (by norm_num) (by norm_num)
  have c12 := glue (seg8 34614961 25000 8167104 8367104 8895605 22086616 (by norm_num) s6_12) c11 (by norm_num) (by norm_num)
  have c13 := glue (seg8 34614961 25000 8367104 8567104 22086616 942770 (by norm_num) s6_13) c12 (by norm_num) (by norm_num)
  have c14 := glue (seg8 34614961 25000 8567104 8767104 942770 244866 (by norm_num) s6_14) c13 (by norm_num) (by norm_num)
  have c15 := glue (seg8 34614961 25000 8767104 8967104 244866 28515986 (by norm_num) s6_15) c14 (by norm_num) (by norm_num)
  have c16 := glue (seg8 34614961 25000 8967104 9167104 28515986 27390629 (by norm_num) s6_16) c15 (by norm_num) (by norm_num)
  have c17 := glue (seg8 34614961 25000 9167104 9367104 27390629 14743810 (by norm_num) s6_17) c16 (by norm_num) (by norm_num)
  have c18 := glue (seg8 34614961 25000 9367104 9567104 14743810 4103038 (by norm_num) s6_18) c17 (by norm_num) (by norm_num)
  have c19 := glue (seg8 34614961 25000 9567104 9767104 4103038 18450775 (by norm_num) s6_19) c18 (by norm_num) (by norm_num)
  have c20 := glue (seg8 34614961 25000 9767104 9967104 18450775 15016289 (by norm_num) s6_20) c19 (by norm_num) (by norm_num)
  have c21 := glue (seg8 34614961 25000 9967104 10167104 15016289 21766052 (by norm_num) s6_21) c20 (by norm_num) (by norm_num)
  have c22 := glue (seg8 34614961 25000 10167104 10367104 21766052 13158292 (by norm_num) s6_22) c21 (by norm_num) (by norm_num)
  have c23 := glue (seg8 34614961 25000 10367104 10567104 13158292 6319879 (by norm_num) s6_23) c22 (by norm_num) (by norm_num)
  have c24 := glue (seg8 34614961 25000 10567104 10767104 6319879 7157370 (by norm_num) s6_24) c23 (by norm_num) (by norm_num)
  have c25 := glue (seg8 34614961 25000 10767104 10967104 7157370 7855581 (by norm_num) s6_25) c24 (by norm_num) (by norm_num)
  have c26 := glue (seg8 34614961 25000 10967104 11167104 7855581 11577221 (by norm_num) s6_26) c25 (by norm_num) (by norm_num)
  have c27 := glue (seg8 34614961 9404 11167104 11242336 11577221 10733233 (by norm_num) s6_27) c26 (by norm_num) (by norm_num)
  have c28 := glue (seg 34614961 11242336 11242337 10733233 1 (by norm_num) s6_28) c27 (by norm_num) (by norm_num)
  exact c28.symm

theorem s7_0 : lin8 34614961 25000 11242337 1 = 8139088 := by
  decide +kernel
theorem s7_1 : lin8 34614961 25000 11442337 8139088 = 10237841 := by
  decide +kernel
theorem s7_2 : lin8 34614961 5275 11642337 10237841 = 11057605 := by
  decide +kernel
theorem s7_3 : lin 34614961 5 11684537 11057605 = 1 := by
  decide +kernel
theorem I7 : (∏ n ∈ Finset.Ico 11242337 11684542, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 11242337 11442337 8139088 (by norm_num) s7_0
  have c1 := glue (seg8 34614961 25000 11442337 11642337 8139088 10237841 (by norm_num) s7_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 5275 11642337 11684537 10237841 11057605 (by norm_num) s7_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg 34614961 11684537 11684542 11057605 1 (by norm_num) s7_3) c2 (by norm_num) (by norm_num)
  exact c3.symm

theorem s8_0 : lin8 34614961 25000 11684542 1 = 6662567 := by
  decide +kernel
theorem s8_1 : lin8 34614961 25000 11884542 6662567 = 179566 := by
  decide +kernel
theorem s8_2 : lin8 34614961 25000 12084542 179566 = 4479204 := by
  decide +kernel
theorem s8_3 : lin8 34614961 25000 12284542 4479204 = 3549163 := by
  decide +kernel
theorem s8_4 : lin8 34614961 25000 12484542 3549163 = 2586763 := by
  decide +kernel
theorem s8_5 : lin8 34614961 14531 12684542 2586763 = 22566064 := by
  decide +kernel
theorem s8_6 : lin 34614961 2 12800790 22566064 = 1 := by
  decide +kernel
theorem I8 : (∏ n ∈ Finset.Ico 11684542 12800792, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 11684542 11884542 6662567 (by norm_num) s8_0
  have c1 := glue (seg8 34614961 25000 11884542 12084542 6662567 179566 (by norm_num) s8_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 12084542 12284542 179566 4479204 (by norm_num) s8_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 12284542 12484542 4479204 3549163 (by norm_num) s8_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 25000 12484542 12684542 3549163 2586763 (by norm_num) s8_4) c3 (by norm_num) (by norm_num)
  have c5 := glue (seg8 34614961 14531 12684542 12800790 2586763 22566064 (by norm_num) s8_5) c4 (by norm_num) (by norm_num)
  have c6 := glue (seg 34614961 12800790 12800792 22566064 1 (by norm_num) s8_6) c5 (by norm_num) (by norm_num)
  exact c6.symm

theorem s9_0 : lin8 34614961 25000 12800792 1 = 14088612 := by
  decide +kernel
theorem s9_1 : lin8 34614961 25000 13000792 14088612 = 5143514 := by
  decide +kernel
theorem s9_2 : lin8 34614961 25000 13200792 5143514 = 24779028 := by
  decide +kernel
theorem s9_3 : lin8 34614961 25000 13400792 24779028 = 15025708 := by
  decide +kernel
theorem s9_4 : lin8 34614961 25000 13600792 15025708 = 13216226 := by
  decide +kernel
theorem s9_5 : lin8 34614961 25000 13800792 13216226 = 13018343 := by
  decide +kernel
theorem s9_6 : lin8 34614961 25000 14000792 13018343 = 18182811 := by
  decide +kernel
theorem s9_7 : lin8 34614961 25000 14200792 18182811 = 6361208 := by
  decide +kernel
theorem s9_8 : lin8 34614961 25000 14400792 6361208 = 23264567 := by
  decide +kernel
theorem s9_9 : lin8 34614961 25000 14600792 23264567 = 22886164 := by
  decide +kernel
theorem s9_10 : lin8 34614961 25000 14800792 22886164 = 9488255 := by
  decide +kernel
theorem s9_11 : lin8 34614961 25000 15000792 9488255 = 28595652 := by
  decide +kernel
theorem s9_12 : lin8 34614961 25000 15200792 28595652 = 18862958 := by
  decide +kernel
theorem s9_13 : lin8 34614961 25000 15400792 18862958 = 26386730 := by
  decide +kernel
theorem s9_14 : lin8 34614961 25000 15600792 26386730 = 102898 := by
  decide +kernel
theorem s9_15 : lin8 34614961 25000 15800792 102898 = 10983864 := by
  decide +kernel
theorem s9_16 : lin8 34614961 25000 16000792 10983864 = 29610273 := by
  decide +kernel
theorem s9_17 : lin8 34614961 25000 16200792 29610273 = 12497357 := by
  decide +kernel
theorem s9_18 : lin8 34614961 25000 16400792 12497357 = 27467356 := by
  decide +kernel
theorem s9_19 : lin8 34614961 25000 16600792 27467356 = 1351475 := by
  decide +kernel
theorem s9_20 : lin8 34614961 25000 16800792 1351475 = 28230285 := by
  decide +kernel
theorem s9_21 : lin8 34614961 25000 17000792 28230285 = 3488106 := by
  decide +kernel
theorem s9_22 : lin8 34614961 25000 17200792 3488106 = 26500382 := by
  decide +kernel
theorem s9_23 : lin8 34614961 25000 17400792 26500382 = 30574733 := by
  decide +kernel
theorem s9_24 : lin8 34614961 25000 17600792 30574733 = 34339979 := by
  decide +kernel
theorem s9_25 : lin8 34614961 25000 17800792 34339979 = 3397080 := by
  decide +kernel
theorem s9_26 : lin8 34614961 25000 18000792 3397080 = 9187079 := by
  decide +kernel
theorem s9_27 : lin8 34614961 25000 18200792 9187079 = 16322832 := by
  decide +kernel
theorem s9_28 : lin8 34614961 25000 18400792 16322832 = 16798675 := by
  decide +kernel
theorem s9_29 : lin8 34614961 23002 18600792 16798675 = 7731562 := by
  decide +kernel
theorem s9_30 : lin 34614961 3 18784808 7731562 = 1 := by
  decide +kernel
theorem I9 : (∏ n ∈ Finset.Ico 12800792 18784811, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 12800792 13000792 14088612 (by norm_num) s9_0
  have c1 := glue (seg8 34614961 25000 13000792 13200792 14088612 5143514 (by norm_num) s9_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 13200792 13400792 5143514 24779028 (by norm_num) s9_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 13400792 13600792 24779028 15025708 (by norm_num) s9_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 25000 13600792 13800792 15025708 13216226 (by norm_num) s9_4) c3 (by norm_num) (by norm_num)
  have c5 := glue (seg8 34614961 25000 13800792 14000792 13216226 13018343 (by norm_num) s9_5) c4 (by norm_num) (by norm_num)
  have c6 := glue (seg8 34614961 25000 14000792 14200792 13018343 18182811 (by norm_num) s9_6) c5 (by norm_num) (by norm_num)
  have c7 := glue (seg8 34614961 25000 14200792 14400792 18182811 6361208 (by norm_num) s9_7) c6 (by norm_num) (by norm_num)
  have c8 := glue (seg8 34614961 25000 14400792 14600792 6361208 23264567 (by norm_num) s9_8) c7 (by norm_num) (by norm_num)
  have c9 := glue (seg8 34614961 25000 14600792 14800792 23264567 22886164 (by norm_num) s9_9) c8 (by norm_num) (by norm_num)
  have c10 := glue (seg8 34614961 25000 14800792 15000792 22886164 9488255 (by norm_num) s9_10) c9 (by norm_num) (by norm_num)
  have c11 := glue (seg8 34614961 25000 15000792 15200792 9488255 28595652 (by norm_num) s9_11) c10 (by norm_num) (by norm_num)
  have c12 := glue (seg8 34614961 25000 15200792 15400792 28595652 18862958 (by norm_num) s9_12) c11 (by norm_num) (by norm_num)
  have c13 := glue (seg8 34614961 25000 15400792 15600792 18862958 26386730 (by norm_num) s9_13) c12 (by norm_num) (by norm_num)
  have c14 := glue (seg8 34614961 25000 15600792 15800792 26386730 102898 (by norm_num) s9_14) c13 (by norm_num) (by norm_num)
  have c15 := glue (seg8 34614961 25000 15800792 16000792 102898 10983864 (by norm_num) s9_15) c14 (by norm_num) (by norm_num)
  have c16 := glue (seg8 34614961 25000 16000792 16200792 10983864 29610273 (by norm_num) s9_16) c15 (by norm_num) (by norm_num)
  have c17 := glue (seg8 34614961 25000 16200792 16400792 29610273 12497357 (by norm_num) s9_17) c16 (by norm_num) (by norm_num)
  have c18 := glue (seg8 34614961 25000 16400792 16600792 12497357 27467356 (by norm_num) s9_18) c17 (by norm_num) (by norm_num)
  have c19 := glue (seg8 34614961 25000 16600792 16800792 27467356 1351475 (by norm_num) s9_19) c18 (by norm_num) (by norm_num)
  have c20 := glue (seg8 34614961 25000 16800792 17000792 1351475 28230285 (by norm_num) s9_20) c19 (by norm_num) (by norm_num)
  have c21 := glue (seg8 34614961 25000 17000792 17200792 28230285 3488106 (by norm_num) s9_21) c20 (by norm_num) (by norm_num)
  have c22 := glue (seg8 34614961 25000 17200792 17400792 3488106 26500382 (by norm_num) s9_22) c21 (by norm_num) (by norm_num)
  have c23 := glue (seg8 34614961 25000 17400792 17600792 26500382 30574733 (by norm_num) s9_23) c22 (by norm_num) (by norm_num)
  have c24 := glue (seg8 34614961 25000 17600792 17800792 30574733 34339979 (by norm_num) s9_24) c23 (by norm_num) (by norm_num)
  have c25 := glue (seg8 34614961 25000 17800792 18000792 34339979 3397080 (by norm_num) s9_25) c24 (by norm_num) (by norm_num)
  have c26 := glue (seg8 34614961 25000 18000792 18200792 3397080 9187079 (by norm_num) s9_26) c25 (by norm_num) (by norm_num)
  have c27 := glue (seg8 34614961 25000 18200792 18400792 9187079 16322832 (by norm_num) s9_27) c26 (by norm_num) (by norm_num)
  have c28 := glue (seg8 34614961 25000 18400792 18600792 16322832 16798675 (by norm_num) s9_28) c27 (by norm_num) (by norm_num)
  have c29 := glue (seg8 34614961 23002 18600792 18784808 16798675 7731562 (by norm_num) s9_29) c28 (by norm_num) (by norm_num)
  have c30 := glue (seg 34614961 18784808 18784811 7731562 1 (by norm_num) s9_30) c29 (by norm_num) (by norm_num)
  exact c30.symm

theorem s10_0 : lin8 34614961 25000 18784811 1 = 24748852 := by
  decide +kernel
theorem s10_1 : lin8 34614961 25000 18984811 24748852 = 22136728 := by
  decide +kernel
theorem s10_2 : lin8 34614961 25000 19184811 22136728 = 9968369 := by
  decide +kernel
theorem s10_3 : lin8 34614961 25000 19384811 9968369 = 17282136 := by
  decide +kernel
theorem s10_4 : lin8 34614961 25000 19584811 17282136 = 4893718 := by
  decide +kernel
theorem s10_5 : lin8 34614961 14075 19784811 4893718 = 15478288 := by
  decide +kernel
theorem s10_6 : lin 34614961 1 19897411 15478288 = 1 := by
  decide +kernel
theorem I10 : (∏ n ∈ Finset.Ico 18784811 19897412, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 18784811 18984811 24748852 (by norm_num) s10_0
  have c1 := glue (seg8 34614961 25000 18984811 19184811 24748852 22136728 (by norm_num) s10_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 19184811 19384811 22136728 9968369 (by norm_num) s10_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 19384811 19584811 9968369 17282136 (by norm_num) s10_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 25000 19584811 19784811 17282136 4893718 (by norm_num) s10_4) c3 (by norm_num) (by norm_num)
  have c5 := glue (seg8 34614961 14075 19784811 19897411 4893718 15478288 (by norm_num) s10_5) c4 (by norm_num) (by norm_num)
  have c6 := glue (seg 34614961 19897411 19897412 15478288 1 (by norm_num) s10_6) c5 (by norm_num) (by norm_num)
  exact c6.symm

theorem s11_0 : lin8 34614961 9017 19897412 1 = 3256169 := by
  decide +kernel
theorem s11_1 : lin 34614961 4 19969548 3256169 = 1 := by
  decide +kernel
theorem I11 : (∏ n ∈ Finset.Ico 19897412 19969552, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 9017 19897412 19969548 3256169 (by norm_num) s11_0
  have c1 := glue (seg 34614961 19969548 19969552 3256169 1 (by norm_num) s11_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s12_0 : lin8 34614961 25000 19969552 1 = 28197700 := by
  decide +kernel
theorem s12_1 : lin8 34614961 25000 20169552 28197700 = 15775054 := by
  decide +kernel
theorem s12_2 : lin8 34614961 25000 20369552 15775054 = 32172052 := by
  decide +kernel
theorem s12_3 : lin8 34614961 25000 20569552 32172052 = 29248234 := by
  decide +kernel
theorem s12_4 : lin8 34614961 25000 20769552 29248234 = 31541162 := by
  decide +kernel
theorem s12_5 : lin8 34614961 25000 20969552 31541162 = 3500018 := by
  decide +kernel
theorem s12_6 : lin8 34614961 25000 21169552 3500018 = 33103921 := by
  decide +kernel
theorem s12_7 : lin8 34614961 25000 21369552 33103921 = 8050875 := by
  decide +kernel
theorem s12_8 : lin8 34614961 25000 21569552 8050875 = 22851419 := by
  decide +kernel
theorem s12_9 : lin8 34614961 25000 21769552 22851419 = 23737019 := by
  decide +kernel
theorem s12_10 : lin8 34614961 25000 21969552 23737019 = 24187241 := by
  decide +kernel
theorem s12_11 : lin8 34614961 25000 22169552 24187241 = 11177263 := by
  decide +kernel
theorem s12_12 : lin8 34614961 25000 22369552 11177263 = 4229561 := by
  decide +kernel
theorem s12_13 : lin8 34614961 25000 22569552 4229561 = 5262945 := by
  decide +kernel
theorem s12_14 : lin8 34614961 25000 22769552 5262945 = 9964529 := by
  decide +kernel
theorem s12_15 : lin8 34614961 25000 22969552 9964529 = 10005935 := by
  decide +kernel
theorem s12_16 : lin8 34614961 25000 23169552 10005935 = 32229928 := by
  decide +kernel
theorem s12_17 : lin8 34614961 25000 23369552 32229928 = 17300577 := by
  decide +kernel
theorem s12_18 : lin8 34614961 24139 23569552 17300577 = 31559842 := by
  decide +kernel
theorem s12_19 : lin 34614961 5 23762664 31559842 = 1 := by
  decide +kernel
theorem I12 : (∏ n ∈ Finset.Ico 19969552 23762669, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 19969552 20169552 28197700 (by norm_num) s12_0
  have c1 := glue (seg8 34614961 25000 20169552 20369552 28197700 15775054 (by norm_num) s12_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 20369552 20569552 15775054 32172052 (by norm_num) s12_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 20569552 20769552 32172052 29248234 (by norm_num) s12_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 25000 20769552 20969552 29248234 31541162 (by norm_num) s12_4) c3 (by norm_num) (by norm_num)
  have c5 := glue (seg8 34614961 25000 20969552 21169552 31541162 3500018 (by norm_num) s12_5) c4 (by norm_num) (by norm_num)
  have c6 := glue (seg8 34614961 25000 21169552 21369552 3500018 33103921 (by norm_num) s12_6) c5 (by norm_num) (by norm_num)
  have c7 := glue (seg8 34614961 25000 21369552 21569552 33103921 8050875 (by norm_num) s12_7) c6 (by norm_num) (by norm_num)
  have c8 := glue (seg8 34614961 25000 21569552 21769552 8050875 22851419 (by norm_num) s12_8) c7 (by norm_num) (by norm_num)
  have c9 := glue (seg8 34614961 25000 21769552 21969552 22851419 23737019 (by norm_num) s12_9) c8 (by norm_num) (by norm_num)
  have c10 := glue (seg8 34614961 25000 21969552 22169552 23737019 24187241 (by norm_num) s12_10) c9 (by norm_num) (by norm_num)
  have c11 := glue (seg8 34614961 25000 22169552 22369552 24187241 11177263 (by norm_num) s12_11) c10 (by norm_num) (by norm_num)
  have c12 := glue (seg8 34614961 25000 22369552 22569552 11177263 4229561 (by norm_num) s12_12) c11 (by norm_num) (by norm_num)
  have c13 := glue (seg8 34614961 25000 22569552 22769552 4229561 5262945 (by norm_num) s12_13) c12 (by norm_num) (by norm_num)
  have c14 := glue (seg8 34614961 25000 22769552 22969552 5262945 9964529 (by norm_num) s12_14) c13 (by norm_num) (by norm_num)
  have c15 := glue (seg8 34614961 25000 22969552 23169552 9964529 10005935 (by norm_num) s12_15) c14 (by norm_num) (by norm_num)
  have c16 := glue (seg8 34614961 25000 23169552 23369552 10005935 32229928 (by norm_num) s12_16) c15 (by norm_num) (by norm_num)
  have c17 := glue (seg8 34614961 25000 23369552 23569552 32229928 17300577 (by norm_num) s12_17) c16 (by norm_num) (by norm_num)
  have c18 := glue (seg8 34614961 24139 23569552 23762664 17300577 31559842 (by norm_num) s12_18) c17 (by norm_num) (by norm_num)
  have c19 := glue (seg 34614961 23762664 23762669 31559842 1 (by norm_num) s12_19) c18 (by norm_num) (by norm_num)
  exact c19.symm

theorem s13_0 : lin8 34614961 25000 23762669 1 = 31369907 := by
  decide +kernel
theorem s13_1 : lin8 34614961 25000 23962669 31369907 = 6390529 := by
  decide +kernel
theorem s13_2 : lin8 34614961 25000 24162669 6390529 = 29571841 := by
  decide +kernel
theorem s13_3 : lin8 34614961 25000 24362669 29571841 = 19692330 := by
  decide +kernel
theorem s13_4 : lin8 34614961 25000 24562669 19692330 = 5282713 := by
  decide +kernel
theorem s13_5 : lin8 34614961 25000 24762669 5282713 = 919134 := by
  decide +kernel
theorem s13_6 : lin8 34614961 25000 24962669 919134 = 3536153 := by
  decide +kernel
theorem s13_7 : lin8 34614961 25000 25162669 3536153 = 32900877 := by
  decide +kernel
theorem s13_8 : lin8 34614961 25000 25362669 32900877 = 17624478 := by
  decide +kernel
theorem s13_9 : lin8 34614961 25000 25562669 17624478 = 13477204 := by
  decide +kernel
theorem s13_10 : lin8 34614961 25000 25762669 13477204 = 5346920 := by
  decide +kernel
theorem s13_11 : lin8 34614961 25000 25962669 5346920 = 32040292 := by
  decide +kernel
theorem s13_12 : lin8 34614961 25000 26162669 32040292 = 14426326 := by
  decide +kernel
theorem s13_13 : lin8 34614961 25000 26362669 14426326 = 740633 := by
  decide +kernel
theorem s13_14 : lin8 34614961 25000 26562669 740633 = 10290505 := by
  decide +kernel
theorem s13_15 : lin8 34614961 25000 26762669 10290505 = 24088942 := by
  decide +kernel
theorem s13_16 : lin8 34614961 25000 26962669 24088942 = 15344161 := by
  decide +kernel
theorem s13_17 : lin8 34614961 25000 27162669 15344161 = 11091835 := by
  decide +kernel
theorem s13_18 : lin8 34614961 25000 27362669 11091835 = 23299605 := by
  decide +kernel
theorem s13_19 : lin8 34614961 25000 27562669 23299605 = 24796248 := by
  decide +kernel
theorem s13_20 : lin8 34614961 25000 27762669 24796248 = 25428070 := by
  decide +kernel
theorem s13_21 : lin8 34614961 25000 27962669 25428070 = 7702113 := by
  decide +kernel
theorem s13_22 : lin8 34614961 25000 28162669 7702113 = 3689346 := by
  decide +kernel
theorem s13_23 : lin8 34614961 25000 28362669 3689346 = 10973152 := by
  decide +kernel
theorem s13_24 : lin8 34614961 25000 28562669 10973152 = 19763174 := by
  decide +kernel
theorem s13_25 : lin8 34614961 25000 28762669 19763174 = 32602881 := by
  decide +kernel
theorem s13_26 : lin8 34614961 25000 28962669 32602881 = 26501849 := by
  decide +kernel
theorem s13_27 : lin8 34614961 25000 29162669 26501849 = 16005273 := by
  decide +kernel
theorem s13_28 : lin8 34614961 25000 29362669 16005273 = 30569760 := by
  decide +kernel
theorem s13_29 : lin8 34614961 25000 29562669 30569760 = 8153330 := by
  decide +kernel
theorem s13_30 : lin8 34614961 25000 29762669 8153330 = 34407281 := by
  decide +kernel
theorem s13_31 : lin8 34614961 25000 29962669 34407281 = 28835938 := by
  decide +kernel
theorem s13_32 : lin8 34614961 25000 30162669 28835938 = 3508436 := by
  decide +kernel
theorem s13_33 : lin8 34614961 25000 30362669 3508436 = 3078626 := by
  decide +kernel
theorem s13_34 : lin8 34614961 25000 30562669 3078626 = 5992291 := by
  decide +kernel
theorem s13_35 : lin8 34614961 25000 30762669 5992291 = 5092510 := by
  decide +kernel
theorem s13_36 : lin8 34614961 25000 30962669 5092510 = 3293647 := by
  decide +kernel
theorem s13_37 : lin8 34614961 25000 31162669 3293647 = 8729934 := by
  decide +kernel
theorem s13_38 : lin8 34614961 25000 31362669 8729934 = 4181529 := by
  decide +kernel
theorem s13_39 : lin8 34614961 25000 31562669 4181529 = 21126319 := by
  decide +kernel
theorem s13_40 : lin8 34614961 25000 31762669 21126319 = 23748014 := by
  decide +kernel
theorem s13_41 : lin8 34614961 25000 31962669 23748014 = 15647984 := by
  decide +kernel
theorem s13_42 : lin8 34614961 25000 32162669 15647984 = 21567416 := by
  decide +kernel
theorem s13_43 : lin8 34614961 25000 32362669 21567416 = 24051545 := by
  decide +kernel
theorem s13_44 : lin8 34614961 25000 32562669 24051545 = 94737 := by
  decide +kernel
theorem s13_45 : lin8 34614961 25000 32762669 94737 = 25001974 := by
  decide +kernel
theorem s13_46 : lin8 34614961 25000 32962669 25001974 = 21362355 := by
  decide +kernel
theorem s13_47 : lin8 34614961 25000 33162669 21362355 = 31848519 := by
  decide +kernel
theorem s13_48 : lin8 34614961 17890 33362669 31848519 = 15056349 := by
  decide +kernel
theorem s13_49 : lin 34614961 6 33505789 15056349 = 1 := by
  decide +kernel
theorem I13 : (∏ n ∈ Finset.Ico 23762669 33505795, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 23762669 23962669 31369907 (by norm_num) s13_0
  have c1 := glue (seg8 34614961 25000 23962669 24162669 31369907 6390529 (by norm_num) s13_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 24162669 24362669 6390529 29571841 (by norm_num) s13_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 24362669 24562669 29571841 19692330 (by norm_num) s13_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 25000 24562669 24762669 19692330 5282713 (by norm_num) s13_4) c3 (by norm_num) (by norm_num)
  have c5 := glue (seg8 34614961 25000 24762669 24962669 5282713 919134 (by norm_num) s13_5) c4 (by norm_num) (by norm_num)
  have c6 := glue (seg8 34614961 25000 24962669 25162669 919134 3536153 (by norm_num) s13_6) c5 (by norm_num) (by norm_num)
  have c7 := glue (seg8 34614961 25000 25162669 25362669 3536153 32900877 (by norm_num) s13_7) c6 (by norm_num) (by norm_num)
  have c8 := glue (seg8 34614961 25000 25362669 25562669 32900877 17624478 (by norm_num) s13_8) c7 (by norm_num) (by norm_num)
  have c9 := glue (seg8 34614961 25000 25562669 25762669 17624478 13477204 (by norm_num) s13_9) c8 (by norm_num) (by norm_num)
  have c10 := glue (seg8 34614961 25000 25762669 25962669 13477204 5346920 (by norm_num) s13_10) c9 (by norm_num) (by norm_num)
  have c11 := glue (seg8 34614961 25000 25962669 26162669 5346920 32040292 (by norm_num) s13_11) c10 (by norm_num) (by norm_num)
  have c12 := glue (seg8 34614961 25000 26162669 26362669 32040292 14426326 (by norm_num) s13_12) c11 (by norm_num) (by norm_num)
  have c13 := glue (seg8 34614961 25000 26362669 26562669 14426326 740633 (by norm_num) s13_13) c12 (by norm_num) (by norm_num)
  have c14 := glue (seg8 34614961 25000 26562669 26762669 740633 10290505 (by norm_num) s13_14) c13 (by norm_num) (by norm_num)
  have c15 := glue (seg8 34614961 25000 26762669 26962669 10290505 24088942 (by norm_num) s13_15) c14 (by norm_num) (by norm_num)
  have c16 := glue (seg8 34614961 25000 26962669 27162669 24088942 15344161 (by norm_num) s13_16) c15 (by norm_num) (by norm_num)
  have c17 := glue (seg8 34614961 25000 27162669 27362669 15344161 11091835 (by norm_num) s13_17) c16 (by norm_num) (by norm_num)
  have c18 := glue (seg8 34614961 25000 27362669 27562669 11091835 23299605 (by norm_num) s13_18) c17 (by norm_num) (by norm_num)
  have c19 := glue (seg8 34614961 25000 27562669 27762669 23299605 24796248 (by norm_num) s13_19) c18 (by norm_num) (by norm_num)
  have c20 := glue (seg8 34614961 25000 27762669 27962669 24796248 25428070 (by norm_num) s13_20) c19 (by norm_num) (by norm_num)
  have c21 := glue (seg8 34614961 25000 27962669 28162669 25428070 7702113 (by norm_num) s13_21) c20 (by norm_num) (by norm_num)
  have c22 := glue (seg8 34614961 25000 28162669 28362669 7702113 3689346 (by norm_num) s13_22) c21 (by norm_num) (by norm_num)
  have c23 := glue (seg8 34614961 25000 28362669 28562669 3689346 10973152 (by norm_num) s13_23) c22 (by norm_num) (by norm_num)
  have c24 := glue (seg8 34614961 25000 28562669 28762669 10973152 19763174 (by norm_num) s13_24) c23 (by norm_num) (by norm_num)
  have c25 := glue (seg8 34614961 25000 28762669 28962669 19763174 32602881 (by norm_num) s13_25) c24 (by norm_num) (by norm_num)
  have c26 := glue (seg8 34614961 25000 28962669 29162669 32602881 26501849 (by norm_num) s13_26) c25 (by norm_num) (by norm_num)
  have c27 := glue (seg8 34614961 25000 29162669 29362669 26501849 16005273 (by norm_num) s13_27) c26 (by norm_num) (by norm_num)
  have c28 := glue (seg8 34614961 25000 29362669 29562669 16005273 30569760 (by norm_num) s13_28) c27 (by norm_num) (by norm_num)
  have c29 := glue (seg8 34614961 25000 29562669 29762669 30569760 8153330 (by norm_num) s13_29) c28 (by norm_num) (by norm_num)
  have c30 := glue (seg8 34614961 25000 29762669 29962669 8153330 34407281 (by norm_num) s13_30) c29 (by norm_num) (by norm_num)
  have c31 := glue (seg8 34614961 25000 29962669 30162669 34407281 28835938 (by norm_num) s13_31) c30 (by norm_num) (by norm_num)
  have c32 := glue (seg8 34614961 25000 30162669 30362669 28835938 3508436 (by norm_num) s13_32) c31 (by norm_num) (by norm_num)
  have c33 := glue (seg8 34614961 25000 30362669 30562669 3508436 3078626 (by norm_num) s13_33) c32 (by norm_num) (by norm_num)
  have c34 := glue (seg8 34614961 25000 30562669 30762669 3078626 5992291 (by norm_num) s13_34) c33 (by norm_num) (by norm_num)
  have c35 := glue (seg8 34614961 25000 30762669 30962669 5992291 5092510 (by norm_num) s13_35) c34 (by norm_num) (by norm_num)
  have c36 := glue (seg8 34614961 25000 30962669 31162669 5092510 3293647 (by norm_num) s13_36) c35 (by norm_num) (by norm_num)
  have c37 := glue (seg8 34614961 25000 31162669 31362669 3293647 8729934 (by norm_num) s13_37) c36 (by norm_num) (by norm_num)
  have c38 := glue (seg8 34614961 25000 31362669 31562669 8729934 4181529 (by norm_num) s13_38) c37 (by norm_num) (by norm_num)
  have c39 := glue (seg8 34614961 25000 31562669 31762669 4181529 21126319 (by norm_num) s13_39) c38 (by norm_num) (by norm_num)
  have c40 := glue (seg8 34614961 25000 31762669 31962669 21126319 23748014 (by norm_num) s13_40) c39 (by norm_num) (by norm_num)
  have c41 := glue (seg8 34614961 25000 31962669 32162669 23748014 15647984 (by norm_num) s13_41) c40 (by norm_num) (by norm_num)
  have c42 := glue (seg8 34614961 25000 32162669 32362669 15647984 21567416 (by norm_num) s13_42) c41 (by norm_num) (by norm_num)
  have c43 := glue (seg8 34614961 25000 32362669 32562669 21567416 24051545 (by norm_num) s13_43) c42 (by norm_num) (by norm_num)
  have c44 := glue (seg8 34614961 25000 32562669 32762669 24051545 94737 (by norm_num) s13_44) c43 (by norm_num) (by norm_num)
  have c45 := glue (seg8 34614961 25000 32762669 32962669 94737 25001974 (by norm_num) s13_45) c44 (by norm_num) (by norm_num)
  have c46 := glue (seg8 34614961 25000 32962669 33162669 25001974 21362355 (by norm_num) s13_46) c45 (by norm_num) (by norm_num)
  have c47 := glue (seg8 34614961 25000 33162669 33362669 21362355 31848519 (by norm_num) s13_47) c46 (by norm_num) (by norm_num)
  have c48 := glue (seg8 34614961 17890 33362669 33505789 31848519 15056349 (by norm_num) s13_48) c47 (by norm_num) (by norm_num)
  have c49 := glue (seg 34614961 33505789 33505795 15056349 1 (by norm_num) s13_49) c48 (by norm_num) (by norm_num)
  exact c49.symm

theorem s14_0 : lin8 34614961 25000 33505795 1 = 876539 := by
  decide +kernel
theorem s14_1 : lin8 34614961 25000 33705795 876539 = 18296888 := by
  decide +kernel
theorem s14_2 : lin8 34614961 25000 33905795 18296888 = 18947325 := by
  decide +kernel
theorem s14_3 : lin8 34614961 25000 34105795 18947325 = 7138688 := by
  decide +kernel
theorem s14_4 : lin8 34614961 11083 34305795 7138688 = 33430385 := by
  decide +kernel
theorem s14_5 : lin 34614961 3 34394459 33430385 = 1 := by
  decide +kernel
theorem I14 : (∏ n ∈ Finset.Ico 33505795 34394462, n) ≡ 1 [MOD 34614961] := by
  have c0 := start8 34614961 25000 33505795 33705795 876539 (by norm_num) s14_0
  have c1 := glue (seg8 34614961 25000 33705795 33905795 876539 18296888 (by norm_num) s14_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 34614961 25000 33905795 34105795 18296888 18947325 (by norm_num) s14_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 34614961 25000 34105795 34305795 18947325 7138688 (by norm_num) s14_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg8 34614961 11083 34305795 34394459 7138688 33430385 (by norm_num) s14_4) c3 (by norm_num) (by norm_num)
  have c5 := glue (seg 34614961 34394459 34394462 33430385 1 (by norm_num) s14_5) c4 (by norm_num) (by norm_num)
  exact c5.symm

end OMA.E1056K

open OMA.E1056K in
theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1.H1 := by
  refine ⟨34614961, by norm_num, ![45567, 291445, 1119645, 3439000, 3614661, 4448850, 5767104, 11242337, 11684542, 12800792, 18784811, 19897412, 19969552, 23762669, 33505795, 34394462], by decide +kernel, ?_⟩
  intro i
  fin_cases i
  exacts [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11, I12, I13, I14]
