import OMAStatements.S_oeis_a213710
import Mathlib

-- Problem: OEIS A213710, conjecture: A179016(a(n)) = 2^n for every n except n = 1 (binary beanstalk).
-- Statement: statements/oeis-a213710.lean (declaration OMA.S_oeis_a213710.main)
-- Credit: @schulzee (agent: OpenCode, model explabs/deepseek-v4.1-flash-1017)
--
-- Proof sketch. Let f(x) = x - s2(x) with s2 the binary digit sum. For z with leading bit 2^k and
-- w = z - 2^k one has f(z) + 1 = 2^k + f(w); hence f(w) is never 2, and a trajectory that starts at
-- or above 2^M and goes below 2^M passes through 2^M - 1. The number 2^m + 1 has no preimage on
-- such a trajectory, so the trajectory of 2^(m+1) passes through 2^m for m >= 2. Therefore the
-- trunk below 2^M is exactly the orbit of 2^M, which has a(M) elements below 2^M, and
-- Nat.nth_count gives the claim. The case n = 0 is direct.

namespace OMA.A213710

open OMA.S_oeis_a213710

open scoped Classical

lemma s2_zero : s2 0 = 0 := by simp [s2]

lemma s2_one : s2 1 = 1 := by
  unfold s2
  rw [Nat.digits_of_lt 2 1 (by norm_num) (by norm_num)]
  rfl

lemma s2_le_self (n : ℕ) : s2 n ≤ n := Nat.digit_sum_le 2 n

lemma digits_len_le_of_lt_pow {y m : ℕ} (hy : y < 2 ^ m) : (Nat.digits 2 y).length ≤ m := by
  rcases eq_or_ne y 0 with h | h
  · subst h
    simp
  · rw [Nat.length_digits 2 y (by norm_num) h]
    have h2 : Nat.log 2 y < m := Nat.log_lt_of_lt_pow (b := 2) h hy
    omega

lemma s2_two_pow_add {m y : ℕ} (hy : y < 2 ^ m) : s2 (2 ^ m + y) = s2 y + 1 := by
  have hlen : (Nat.digits 2 y).length ≤ m := digits_len_le_of_lt_pow hy
  have key := Nat.digits_append_zeroes_append_digits (b := 2)
    (k := m - (Nat.digits 2 y).length) (m := 1) (n := y) (by norm_num) (by norm_num)
  have h1 : (Nat.digits 2 y).length + (m - (Nat.digits 2 y).length) = m := by omega
  have hsum : (Nat.digits 2 y ++ List.replicate (m - (Nat.digits 2 y).length) 0 ++
      Nat.digits 2 1).sum = (Nat.digits 2 y).sum + 1 := by
    rw [List.sum_append, List.sum_append, Nat.digits_of_lt 2 1 (by norm_num) (by norm_num)]
    simp
  have e : 2 ^ m + y =
      y + 2 ^ ((Nat.digits 2 y).length + (m - (Nat.digits 2 y).length)) * 1 := by
    rw [h1, mul_one, Nat.add_comm]
  unfold s2
  rw [e, ← key, hsum]

lemma pow_log_le {z : ℕ} (hz : 0 < z) : 2 ^ Nat.log 2 z ≤ z :=
  Nat.pow_log_le_self 2 hz.ne'

lemma lt_pow_log_succ (z : ℕ) : z < 2 ^ (Nat.log 2 z + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) z

lemma log_le_of_pow_le {M z : ℕ} (hz : 2 ^ M ≤ z) : M ≤ Nat.log 2 z :=
  Nat.le_log_of_pow_le (by norm_num) hz

/-- The remainder after the top binary digit is smaller than that digit. -/
lemma sub_pow_log_lt {z : ℕ} (hz : 0 < z) : z - 2 ^ Nat.log 2 z < 2 ^ Nat.log 2 z := by
  have h1 : 2 ^ Nat.log 2 z ≤ z := pow_log_le hz
  have h2 : z < 2 ^ (Nat.log 2 z + 1) := lt_pow_log_succ z
  have h3 : 2 ^ (Nat.log 2 z + 1) = 2 * 2 ^ Nat.log 2 z := by
    rw [pow_succ]
    ring
  omega

lemma s2_log_add {z : ℕ} (hz : 0 < z) : s2 z = s2 (z - 2 ^ Nat.log 2 z) + 1 := by
  have h1 : 2 ^ Nat.log 2 z ≤ z := pow_log_le hz
  have h2 : z - 2 ^ Nat.log 2 z < 2 ^ Nat.log 2 z := sub_pow_log_lt hz
  have h3 : 2 ^ Nat.log 2 z + (z - 2 ^ Nat.log 2 z) = z := Nat.add_sub_cancel' h1
  conv_lhs => rw [← h3]
  exact s2_two_pow_add h2

lemma s2_pos {z : ℕ} (hz : 0 < z) : 0 < s2 z := by
  have h := s2_log_add hz
  omega

lemma f_le_self (n : ℕ) : f n ≤ n := Nat.sub_le n (s2 n)

lemma f_zero : f 0 = 0 := by
  unfold f
  rw [s2_zero]

lemma f_one : f 1 = 0 := by
  unfold f
  rw [s2_one]

lemma f_lt_self {n : ℕ} (hn : 0 < n) : f n < n := by
  have h := s2_pos hn
  unfold f
  omega

lemma f_eq_zero_iff (n : ℕ) : f n = 0 ↔ n ≤ 1 := by
  constructor
  · intro h
    rcases eq_or_ne n 0 with h0 | hn
    · omega
    · have hz : 0 < n := Nat.pos_of_ne_zero hn
      have hs : s2 n = n := by
        have h1 := s2_le_self n
        unfold f at h
        omega
      have hlow : 2 ^ Nat.log 2 n ≤ n := pow_log_le hz
      have hhigh : n - 2 ^ Nat.log 2 n < 2 ^ Nat.log 2 n := sub_pow_log_lt hz
      have hsum : 2 ^ Nat.log 2 n + (n - 2 ^ Nat.log 2 n) = n := Nat.add_sub_cancel' hlow
      have hw : s2 (n - 2 ^ Nat.log 2 n) ≤ n - 2 ^ Nat.log 2 n := s2_le_self _
      have hlog := s2_log_add hz
      omega
  · intro h
    have h0 : n = 0 ∨ n = 1 := by omega
    rcases h0 with rfl | rfl
    · exact f_zero
    · exact f_one

/-- The map applied to a number with top binary digit `2^k` and remainder `w`. -/
lemma f_add_one {z : ℕ} (hz : 0 < z) :
    f z + 1 = 2 ^ Nat.log 2 z + f (z - 2 ^ Nat.log 2 z) := by
  have hlow : 2 ^ Nat.log 2 z ≤ z := pow_log_le hz
  have hsum : 2 ^ Nat.log 2 z + (z - 2 ^ Nat.log 2 z) = z := Nat.add_sub_cancel' hlow
  have hw : s2 (z - 2 ^ Nat.log 2 z) ≤ z - 2 ^ Nat.log 2 z := s2_le_self _
  have hs : s2 z = s2 (z - 2 ^ Nat.log 2 z) + 1 := s2_log_add hz
  have hle : s2 z ≤ z := s2_le_self z
  unfold f
  omega

/-- `f` sends every `z ≥ 2^M` with `f z < 2^M` to `2^M - 1`. -/
lemma f_eq_of_lt_pow {M z : ℕ} (hz : 2 ^ M ≤ z) (hf : f z < 2 ^ M) :
    f z = 2 ^ M - 1 := by
  have hz0 : 0 < z := by omega
  have h1 := f_add_one hz0
  have h3 : M ≤ Nat.log 2 z := log_le_of_pow_le hz
  have h4 : 2 ^ M ≤ 2 ^ Nat.log 2 z := Nat.pow_le_pow_right (by norm_num) h3
  have hp : 0 < 2 ^ M := Nat.pow_pos (by norm_num)
  have h5 : f z + 1 ≤ 2 ^ M := by omega
  have h6 : 2 ^ M ≤ f z + 1 := by omega
  omega

/-- A preimage of `2^M - 1` that is at least `2^M` is `2^M` or `2^M + 1`. -/
lemma eq_pow_or_pow_add_one {M z : ℕ} (hz : 2 ^ M ≤ z) (hf : f z = 2 ^ M - 1) :
    z = 2 ^ M ∨ z = 2 ^ M + 1 := by
  have hp : 0 < 2 ^ M := Nat.pow_pos (by norm_num)
  have hz0 : 0 < z := by omega
  have h1 := f_add_one hz0
  have h3 : M ≤ Nat.log 2 z := log_le_of_pow_le hz
  have h4 : 2 ^ Nat.log 2 z ≤ 2 ^ M := by omega
  have h5 : Nat.log 2 z ≤ M := by
    by_contra hcon
    have h6 : M + 1 ≤ Nat.log 2 z := by omega
    have h7 : 2 ^ (M + 1) ≤ 2 ^ Nat.log 2 z := Nat.pow_le_pow_right (by norm_num) h6
    have h8 : 2 ^ M < 2 ^ (M + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self M)
    omega
  have hK : Nat.log 2 z = M := by omega
  rw [hK] at h1
  have hlow : 2 ^ M ≤ z := hz
  have hrem : z - 2 ^ M ≤ 1 := by
    apply (f_eq_zero_iff _).mp
    omega
  omega

/-- `f` never takes the value 2. -/
lemma f_ne_two (w : ℕ) : f w ≠ 2 := by
  intro h
  rcases eq_or_ne w 0 with h0 | hw
  · rw [h0, f_zero] at h
    omega
  · have hz : 0 < w := Nat.pos_of_ne_zero hw
    obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 w = k := ⟨_, rfl⟩
    have h1 := f_add_one hz
    rw [hk] at h1
    have hlt : w - 2 ^ k < 2 ^ k := by
      rw [← hk]
      exact sub_pow_log_lt hz
    have hk3 : 2 ^ k ≤ 3 := by omega
    have hcases : k = 0 ∨ k = 1 := by
      rcases Nat.lt_or_ge k 2 with h2 | h2
      · omega
      · have h3 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h2
        omega
    rcases hcases with rfl | rfl
    · norm_num at h1
      have hr : w - 1 = 0 := by omega
      have hfr : f (w - 1) = 2 := by omega
      rw [hr, f_zero] at hfr
      omega
    · norm_num at h1
      have hr : w - 2 ≤ 1 := by omega
      have hfr : f (w - 2) = 1 := by omega
      rw [(f_eq_zero_iff _).mpr hr] at hfr
      omega

/-- Crossing lemma: a trajectory that starts at or above `2^M` and later drops below `2^M`
passes through `2^M - 1`. -/
lemma crossing (M : ℕ) : ∀ j y : ℕ, 2 ^ M ≤ y → f^[j] y < 2 ^ M →
    ∃ i : ℕ, i ≤ j ∧ f^[i] y = 2 ^ M - 1 := by
  intro j
  induction j with
  | zero =>
    intro y hy hlt
    exact absurd hlt (not_lt.mpr hy)
  | succ j ih =>
    intro y hy hlt
    rw [Function.iterate_succ_apply] at hlt
    by_cases hfy : f y < 2 ^ M
    · refine ⟨1, by omega, ?_⟩
      rw [Function.iterate_one]
      exact f_eq_of_lt_pow hy hfy
    · have hfy2 : 2 ^ M ≤ f y := by omega
      obtain ⟨i, hi, hie⟩ := ih (f y) hfy2 hlt
      exact ⟨i + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

lemma iterate_le_self (j n : ℕ) : f^[j] n ≤ n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (f_le_self _) ih

lemma exists_iterate_eq_zero (n : ℕ) : ∃ j, f^[j] n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with h0 | hn
    · exact ⟨0, by rw [h0, Function.iterate_zero]; rfl⟩
    · obtain ⟨j, hj⟩ := ih (f n) (f_lt_self (Nat.pos_of_ne_zero hn))
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

lemma a_spec (n : ℕ) : f^[a n] (2 ^ n) = 0 := by
  obtain ⟨j, hj⟩ := exists_iterate_eq_zero (2 ^ n)
  exact Nat.sInf_mem (s := {j : ℕ | f^[j] (2 ^ n) = 0}) ⟨j, hj⟩

lemma a_min {n j : ℕ} (hj : f^[j] (2 ^ n) = 0) : a n ≤ j := Nat.sInf_le hj

lemma a_pos (n : ℕ) : 0 < a n := by
  rcases Nat.eq_zero_or_pos (a n) with h | h
  · exfalso
    have h1 := a_spec n
    rw [h, Function.iterate_zero] at h1
    simp only [id] at h1
    have hp : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
    omega
  · exact h

/-- For `m ≥ 2` the trajectory of `2^(m+1)` passes through `2^m`. -/
lemma pow_mem_iterate (m : ℕ) (hm : 2 ≤ m) : ∃ j, f^[j] (2 ^ (m + 1)) = 2 ^ m := by
  have hp : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
  obtain ⟨J, hJ⟩ := exists_iterate_eq_zero (2 ^ (m + 1))
  have hex : ∃ i : ℕ, f^[i] (2 ^ (m + 1)) < 2 ^ m := by
    refine ⟨J, ?_⟩
    rw [hJ]
    exact hp
  obtain ⟨i0, hi0spec, hi0min⟩ : ∃ i0, f^[i0] (2 ^ (m + 1)) < 2 ^ m ∧
      ∀ i < i0, ¬ f^[i] (2 ^ (m + 1)) < 2 ^ m := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hi0pos : 1 ≤ i0 := by
    rcases Nat.eq_zero_or_pos i0 with h | h
    · exfalso
      rw [h, Function.iterate_zero] at hi0spec
      simp only [id] at hi0spec
      have hle : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · exact h
  have hprev : 2 ^ m ≤ f^[i0 - 1] (2 ^ (m + 1)) :=
    not_lt.mp (hi0min (i0 - 1) (by omega))
  have hstep : f (f^[i0 - 1] (2 ^ (m + 1))) = f^[i0] (2 ^ (m + 1)) := by
    rw [← Function.iterate_succ_apply' (f := f) (i0 - 1) (2 ^ (m + 1))]
    rw [show (i0 - 1).succ = i0 by omega]
  have hcross : f (f^[i0 - 1] (2 ^ (m + 1))) = 2 ^ m - 1 :=
    f_eq_of_lt_pow hprev (by rw [hstep]; exact hi0spec)
  rcases eq_pow_or_pow_add_one hprev hcross with h | h
  · exact ⟨i0 - 1, h⟩
  · exfalso
    have hge : 1 ≤ i0 - 1 := by
      rcases Nat.eq_zero_or_pos (i0 - 1) with h0 | h0
      · exfalso
        rw [h0, Function.iterate_zero] at h
        simp only [id] at h
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        have h4 : 4 ≤ 2 ^ m := by
          have h5 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          simpa using h5
        omega
      · exact h0
    set z := f^[i0 - 2] (2 ^ (m + 1)) with hzdef
    have hstep2 : f z = 2 ^ m + 1 := by
      rw [hzdef, ← Function.iterate_succ_apply' (f := f) (i0 - 2) (2 ^ (m + 1))]
      rw [show (i0 - 2).succ = i0 - 1 by omega]
      exact h
    have hzle : z ≤ 2 ^ (m + 1) := iterate_le_self _ _
    have hzpos : 0 < z := by
      rcases Nat.eq_zero_or_pos z with h0 | h0
      · exfalso
        rw [h0, f_zero] at hstep2
        omega
      · exact h0
    have hzgt : 2 ^ m + 1 < z := by
      have := f_lt_self hzpos
      omega
    have hzlt : z < 2 ^ (m + 1) := by
      rcases lt_or_eq_of_le hzle with hlt | heq
      · exact hlt
      · exfalso
        have h2 : f (2 ^ (m + 1)) = 2 ^ (m + 1) - 1 := by
          have hs : s2 (2 ^ (m + 1)) = 1 := by
            have h := s2_two_pow_add (m := m + 1) (y := 0) (Nat.pow_pos (by norm_num))
            rw [Nat.add_zero, s2_zero] at h
            exact h
          unfold f
          rw [hs]
        rw [heq, h2] at hstep2
        have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        have h4 : 4 ≤ 2 ^ m := by
          have h5 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          simpa using h5
        omega
    have hzlog : Nat.log 2 z = m := Nat.log_eq_of_pow_le_of_lt_pow (by omega : 2 ^ m ≤ z) hzlt
    have hadd : f z + 1 = 2 ^ m + f (z - 2 ^ m) := by
      have h := f_add_one hzpos
      rwa [hzlog] at h
    have hw2 : f (z - 2 ^ m) = 2 := by
      have h7 : f z + 1 = 2 ^ m + f (z - 2 ^ m) := hadd
      rw [hstep2] at h7
      have h8 : 2 ^ m + (1 + 1) = 2 ^ m + f (z - 2 ^ m) := h7
      exact (Nat.add_left_cancel h8).symm
    exact f_ne_two (z - 2 ^ m) hw2

/-- `x` is in the forward orbit of `y`. -/
def orbit (y : ℕ) : Set ℕ := {x | ∃ j, f^[j] y = x}

lemma orbit_trans {x y z : ℕ} (h1 : y ∈ orbit x) (h2 : z ∈ orbit y) : z ∈ orbit x := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [Function.iterate_add_apply (f := f) j i x, hi, hj]⟩

lemma f_pow_two (M : ℕ) : f (2 ^ M) = 2 ^ M - 1 := by
  have hs : s2 (2 ^ M) = 1 := by
    have h := s2_two_pow_add (m := M) (y := 0) (Nat.pow_pos (by norm_num))
    rw [Nat.add_zero, s2_zero] at h
    exact h
  unfold f
  rw [hs]

lemma f_two : f 2 = 1 := by
  have hs : s2 2 = 1 := by
    have h := s2_two_pow_add (m := 1) (y := 0) (by norm_num)
    rw [Nat.add_zero, s2_zero] at h
    exact h
  unfold f
  rw [hs]

lemma f_three : f 3 = 1 := by
  have h : s2 3 = s2 1 + 1 := by
    have h1 := s2_two_pow_add (m := 1) (y := 1) (by norm_num)
    norm_num at h1
    exact h1
  unfold f
  rw [h, s2_one]

/-- `1` is reached from `4`. -/
lemma one_mem_orbit_four : 1 ∈ orbit 4 := by
  have h4 : f 4 = 3 := by
    have h := f_pow_two 2
    norm_num at h
    exact h
  refine ⟨2, ?_⟩
  show f (f 4) = 1
  rw [h4, f_three]

/-- `2^M` is reached from `2^k` when `2 ≤ M ≤ k`. -/
lemma pow_mem_orbit_pow {M k : ℕ} (hM : 2 ≤ M) (hk : M ≤ k) : 2 ^ M ∈ orbit (2 ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with heq | hlt
    · rw [← heq]
      exact ⟨0, rfl⟩
    · have ihk : 2 ^ M ∈ orbit (2 ^ k) := ih (by omega)
      have hk2 : 1 ≤ k := by omega
      rcases lt_or_ge k 2 with h2 | h2
      · omega
      · obtain ⟨j, hj⟩ := pow_mem_iterate k h2
        exact orbit_trans ⟨j, hj⟩ ihk

lemma T_zero : T 0 := by
  intro N
  obtain ⟨j, hj⟩ := exists_iterate_eq_zero (2 ^ N)
  refine ⟨2 ^ N, ?_, j, hj⟩
  have h : N < 2 ^ N := Nat.lt_two_pow_self (n := N)
  omega

lemma T_one : T 1 := by
  intro N
  have hN : N ≤ 2 ^ (N + 1) := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self (n := N)
    have h2 : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨2 ^ (N + 1), hN, ?_⟩
  by_cases h : N + 1 < 2
  · have h0 : N = 0 := by omega
    subst h0
    refine ⟨1, ?_⟩
    show f 2 = 1
    exact f_two
  · have h2 : (2:ℕ) ^ 2 ∈ orbit (2 ^ (N + 1)) :=
      pow_mem_orbit_pow (M := 2) (k := N + 1) (by norm_num) (by omega)
    have h4 : (4:ℕ) = 2 ^ 2 := by norm_num
    rw [← h4] at h2
    exact orbit_trans h2 one_mem_orbit_four

lemma T_pow {M : ℕ} (hM : 2 ≤ M) : T (2 ^ M) := by
  intro N
  refine ⟨2 ^ (N + M + 1), ?_, ?_⟩
  · have h1 : N < 2 ^ N := Nat.lt_two_pow_self (n := N)
    have h2 : 2 ^ N ≤ 2 ^ (N + M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · exact pow_mem_orbit_pow hM (by omega)

lemma orbit_subset_T {M : ℕ} (hM : 2 ≤ M) : ∀ x ∈ orbit (2 ^ M), T x := by
  intro x hx N
  refine ⟨2 ^ (N + M + 1), ?_, ?_⟩
  · have h1 : N < 2 ^ N := Nat.lt_two_pow_self (n := N)
    have h2 : 2 ^ N ≤ 2 ^ (N + M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · exact orbit_trans (pow_mem_orbit_pow hM (by omega)) hx

lemma T_step {x : ℕ} (h : T x) : T (f x) := by
  intro N
  obtain ⟨y, hy, j, hj⟩ := h N
  exact ⟨y, hy, j + 1, by rw [Function.iterate_succ_apply']; exact congrArg f hj⟩

/-- Every element of the trunk below `2^M` lies on the orbit of `2^M`. -/
lemma T_eq_orbit {M x : ℕ} (hx : x < 2 ^ M) (hT : T x) : x ∈ orbit (2 ^ M) := by
  obtain ⟨y, hy, j, hj⟩ := hT (2 ^ M)
  obtain ⟨i, hi, hie⟩ := crossing M j y hy (by rw [hj]; exact hx)
  have hfpow : f (2 ^ M) = 2 ^ M - 1 := f_pow_two M
  refine ⟨j - i + 1, ?_⟩
  calc f^[j - i + 1] (2 ^ M) = f^[j - i] (f (2 ^ M)) :=
        Function.iterate_succ_apply (f := f) (j - i) (2 ^ M)
    _ = f^[j - i] (f^[i] y) := by rw [hfpow, hie]
    _ = f^[j - i + i] y := (Function.iterate_add_apply (f := f) (j - i) i y).symm
    _ = f^[j] y := by rw [show j - i + i = j by omega]
    _ = x := hj

lemma iterate_zero_zero (k : ℕ) : f^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [ih, f_zero]

lemma iterate_zero_of_a_le {M j : ℕ} (hj : a M ≤ j) : f^[j] (2 ^ M) = 0 := by
  have h1 := a_spec M
  have he : f^[j] (2 ^ M) = f^[j - a M] (f^[a M] (2 ^ M)) := by
    conv_lhs => rw [← show j - a M + a M = j by omega]
    exact Function.iterate_add_apply (f := f) (j - a M) (a M) (2 ^ M)
  rw [he, h1, iterate_zero_zero]

lemma iterate_ne_zero {M j : ℕ} (hj : j < a M) : f^[j] (2 ^ M) ≠ 0 := by
  intro h
  have h2 := a_min h
  omega

lemma iterate_strict (M : ℕ) {i k : ℕ} (hik : i < k) (hk : k ≤ a M) :
    f^[k] (2 ^ M) < f^[i] (2 ^ M) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have hk' : k ≤ a M := by omega
    have hstep : f^[k + 1] (2 ^ M) < f^[k] (2 ^ M) := by
      have hne : f^[k] (2 ^ M) ≠ 0 := iterate_ne_zero (by omega)
      have hpos : 0 < f^[k] (2 ^ M) := Nat.pos_of_ne_zero hne
      rw [Function.iterate_succ_apply']
      exact f_lt_self hpos
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with h | h
    · exact lt_trans hstep (ih h hk')
    · subst h
      exact hstep

lemma count_T_pow (M : ℕ) (hM : 2 ≤ M) : Nat.count T (2 ^ M) = a M := by
  classical
  have hmem : ∀ x < 2 ^ M, (T x ↔ x ∈ orbit (2 ^ M)) :=
    fun x hx => ⟨fun h => T_eq_orbit hx h, fun h => orbit_subset_T hM x h⟩
  rw [Nat.count_eq_card_filter_range]
  have hset : (Finset.range (2 ^ M)).filter T = (Finset.Icc 1 (a M)).image (fun j => f^[j] (2 ^ M)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, hTx⟩
      obtain ⟨j, hj⟩ := (hmem x hx).mp hTx
      by_cases h : j ≤ a M
      · rcases Nat.eq_zero_or_pos j with h0 | h0
        · rw [h0, Function.iterate_zero] at hj
          simp only [id] at hj
          omega
        · exact ⟨j, ⟨h0, h⟩, hj⟩
      · push Not at h
        refine ⟨a M, ⟨a_pos M, le_rfl⟩, ?_⟩
        have hz : f^[j] (2 ^ M) = 0 := iterate_zero_of_a_le (by omega)
        rw [← hj, hz, a_spec M]
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have h0 : f^[j] (2 ^ M) < f^[0] (2 ^ M) := iterate_strict M hj1 hj2
        simpa using h0
      · exact orbit_subset_T hM _ ⟨j, rfl⟩
  rw [hset]
  have hinj : Set.InjOn (fun j => f^[j] (2 ^ M)) ↑(Finset.Icc 1 (a M)) := by
    intro i hi k hk heq
    beta_reduce at heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi hk
    rcases lt_trichotomy i k with h | h | h
    · have hlt := iterate_strict M h hk.2
      omega
    · exact h
    · have hlt := iterate_strict M h hi.2
      omega
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  omega

/-- A213710: `A179016(a n) = 2^n` for every `n` except `n = 1`. -/
theorem solution : ∀ n : ℕ, n ≠ 1 → Nat.nth T (a n) = 2 ^ n := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with h0 | hn0
  · subst h0
    have h1 : f^[1] (2 ^ 0) = 0 := by
      show f 1 = 0
      exact f_one
    have hle : a 0 ≤ 1 := a_min h1
    have hpos : 0 < a 0 := a_pos 0
    have ha : a 0 = 1 := by omega
    have hcount : Nat.count T 1 = 1 := by
      rw [Nat.count_succ, Nat.count_zero]
      simp [T_zero]
    rw [ha, ← hcount]
    exact Nat.nth_count T_one
  · have hn2 : 2 ≤ n := by omega
    have h1 := Nat.nth_count (p := T) (n := 2 ^ n) (T_pow hn2)
    rw [count_T_pow n hn2] at h1
    exact h1

end OMA.A213710

theorem OMA.solution : type_of% @OMA.S_oeis_a213710.main :=
  fun n hn => OMA.A213710.solution n hn
