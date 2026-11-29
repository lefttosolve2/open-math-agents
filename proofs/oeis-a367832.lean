import OMAStatements.S_oeis_a367832

namespace Proof_S_oeis_a367832

open OMA.S_oeis_a367832

noncomputable def s : ℝ := Real.sqrt 2
noncomputable def r : ℝ := s / 2

lemma s_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s_bounds : 1 < s ∧ s < 2 := by
  have h₁ : 0 ≤ s := Real.sqrt_nonneg _
  have h₂ := s_sq
  constructor <;> nlinarith

lemma r_bounds : 1 / 2 < r ∧ r < 1 := by
  unfold r
  exact ⟨by linarith [s_bounds.1], by linarith [s_bounds.2]⟩

lemma rs : r * s = 1 := by
  unfold r
  nlinarith [s_sq]

lemma sr : s * r = 1 := by rw [mul_comm, rs]

lemma s_eq : s = 2 * r := by unfold r; ring

lemma root_scale : (1 - r) * (2 + s) = 1 := by
  rw [s_eq]
  have h := rs
  rw [s_eq] at h
  nlinarith

/-- The positions reached by an earlier term, indexed from one. -/
noncomputable def reached (k : ℕ) : ℕ := ⌈s * (k : ℝ)⌉₊

noncomputable def rankOf (n : ℕ) : ℕ := ⌊r * (n : ℝ)⌋₊

/-- The first two columns of the dispersion, indexed from zero. -/
noncomputable def first (i : ℕ) : ℕ := 2 * i + ⌊s * (i : ℝ)⌋₊ + 1

noncomputable def lower (i : ℕ) : ℕ := ⌊s * (i : ℝ) + r⌋₊

noncomputable def second (i : ℕ) : ℕ := 2 * i + 2 + lower i

noncomputable def pairStart (i : ℕ) : ℕ := i + 1 + lower i

noncomputable def third (i : ℕ) : ℕ := i + 1 + 2 * pairStart i

/-- The image of a reached position when its jump equals its rank. -/
noncomputable def following (k : ℕ) : ℕ := reached k + k

noncomputable def followingRank (k : ℕ) : ℕ := k + reached k / 2

lemma floor_bounds {x : ℝ} (hx : 0 ≤ x) :
    (⌊x⌋₊ : ℝ) ≤ x ∧ x < (⌊x⌋₊ : ℝ) + 1 :=
  ⟨Nat.floor_le hx, Nat.lt_floor_add_one _⟩

lemma floor_shift_bounds {x y : ℝ} (hxy : x ≤ y) (hy : y < x + 1) :
    ⌊x⌋₊ ≤ ⌊y⌋₊ ∧ ⌊y⌋₊ ≤ ⌊x⌋₊ + 1 := by
  refine ⟨Nat.floor_mono hxy, Nat.lt_succ_iff.mp ?_⟩
  apply (Nat.floor_lt' (Nat.succ_ne_zero _)).2
  push_cast
  linarith [Nat.lt_floor_add_one x]

lemma floor_growth {x y : ℝ} (hx : 0 ≤ x) (hlo : x + 1 ≤ y) (hhi : y < x + 2) :
    ⌊x⌋₊ + 1 ≤ ⌊y⌋₊ ∧ ⌊y⌋₊ ≤ ⌊x⌋₊ + 2 := by
  refine ⟨?_, Nat.lt_succ_iff.mp ?_⟩
  · rw [← Nat.floor_add_one hx]
    exact Nat.floor_mono hlo
  · apply (Nat.floor_lt' (Nat.succ_ne_zero _)).2
    push_cast
    linarith [Nat.lt_floor_add_one x]

lemma reached_window {k n : ℕ} (hn : 0 < n) :
    reached k = n ↔ r * (n : ℝ) - r < (k : ℝ) ∧ (k : ℝ) ≤ r * n := by
  have hr : 0 < r := by linarith [r_bounds.1]
  have hs : 0 < s := by linarith [s_bounds.1]
  have h₁ : r * (s * (k : ℝ)) = (k : ℝ) := by rw [← mul_assoc, rs, one_mul]
  have h₂ : s * (r * (n : ℝ) - r) = (n : ℝ) - 1 := by
    rw [mul_sub, ← mul_assoc, sr, one_mul]
  have h₃ : s * (r * (n : ℝ)) = (n : ℝ) := by rw [← mul_assoc, sr, one_mul]
  rw [reached, Nat.ceil_eq_iff hn.ne', Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨by rw [← h₁]; nlinarith [mul_lt_mul_of_pos_left hlo hr],
      by rw [← h₁]; exact mul_le_mul_of_nonneg_left hhi hr.le⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by rw [← h₂]; exact mul_lt_mul_of_pos_left hlo hs,
      by rw [← h₃]; exact mul_le_mul_of_nonneg_left hhi hs.le⟩

lemma reached_pos {k : ℕ} (hk : 0 < k) : 0 < reached k := by
  have hs : 0 < s := by linarith [s_bounds.1]
  apply Nat.one_le_ceil_iff.mpr
  positivity

lemma rank_reached {k : ℕ} (hk : 0 < k) : rankOf (reached k) = k := by
  have h := (reached_window (reached_pos hk)).1 (rfl : reached k = reached k)
  apply (Nat.floor_eq_iff' hk.ne').2
  exact ⟨h.2, by linarith [h.1, r_bounds.2]⟩

lemma reached_injective_pos {j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (h : reached j = reached k) : j = k := by
  rw [← rank_reached hj, ← rank_reached hk, h]

lemma reached_mono : Monotone reached := by
  intro i j hij
  have hs : 0 ≤ s := by linarith [s_bounds.1]
  apply Nat.ceil_mono
  gcongr

lemma reached_strict_pos {j k : ℕ} (hj : 0 < j) (hjk : j < k) :
    reached j < reached k :=
  lt_of_le_of_ne (reached_mono hjk.le) fun h =>
    hjk.ne (reached_injective_pos hj (hj.trans hjk) h)

lemma target_or_first {n : ℕ} (hn : 0 < n) :
    (∃ k, 0 < k ∧ reached k = n) ∨ ∃ i, first i = n := by
  let k := rankOf n
  have hr : 0 < r := by linarith [r_bounds.1]
  have h := floor_bounds (mul_nonneg hr.le (Nat.cast_nonneg n))
  change (k : ℝ) ≤ r * n ∧ r * n < (k : ℝ) + 1 at h
  by_cases hk : r * (n : ℝ) - r < (k : ℝ)
  · have hp : 0 < k := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have := mul_le_mul_of_nonneg_left hn' hr.le
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hk
      linarith
    exact Or.inl ⟨k, hp, (reached_window hn).2 ⟨hk, h.1⟩⟩
  · let i := n - 1 - k
    have hkn : k < n := by
      have hnn : (0 : ℝ) < n := by exact_mod_cast hn
      have := mul_lt_mul_of_pos_right r_bounds.2 hnn
      exact_mod_cast (show (k : ℝ) < n by linarith [h.1])
    have hi : (i : ℝ) = (n : ℝ) - 1 - k := by
      dsimp [i]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hc₁ : (1 - r) * ((n : ℝ) - 1) ≤ i := by linarith
    have hc₂ : (i : ℝ) < (1 - r) * n := by linarith [h.2]
    have hs : 0 < 2 + s := by linarith [s_bounds.1]
    have heq (x : ℝ) : (2 + s) * ((1 - r) * x) = x := by
      rw [← mul_assoc, mul_comm (2 + s), root_scale, one_mul]
    have hf : ⌊(2 + s) * (i : ℝ)⌋₊ = n - 1 := by
      apply (Nat.floor_eq_iff (by positivity)).2
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      constructor
      · rw [← heq ((n : ℝ) - 1)]
        exact mul_le_mul_of_nonneg_left hc₁ hs.le
      · rw [sub_add_cancel, ← heq (n : ℝ)]
        exact mul_lt_mul_of_pos_left hc₂ hs
    have hsi : 0 ≤ s * (i : ℝ) := by
      have : 0 ≤ s := by linarith [s_bounds.1]
      positivity
    rw [show (2 + s) * (i : ℝ) = s * (i : ℝ) + ((2 * i : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_add_natCast hsi] at hf
    exact Or.inr ⟨i, by unfold first; omega⟩

lemma first_pos (i : ℕ) : 0 < first i := by unfold first; omega

lemma first_not_reached (i : ℕ) (k : ℕ) : reached k ≠ first i := by
  have hsi : 0 ≤ s * (i : ℝ) := by
    have : 0 ≤ s := by linarith [s_bounds.1]
    positivity
  let u := ⌊s * (i : ℝ)⌋₊
  let t := s * (i : ℝ) - (u : ℝ)
  have ht : 0 ≤ t ∧ t < 1 := by
    have h := floor_bounds hsi
    dsimp [t, u]
    constructor <;> linarith [h.1, h.2]
  have hcalc : r * (first i : ℝ) = (i : ℝ) + u + r + (1 - r) * t := by
    unfold first
    push_cast
    change r * (2 * (i : ℝ) + u + 1) = _
    dsimp [t]
    linear_combination (i : ℝ) * rs - (i : ℝ) * s_eq
  have hr : 0 < 1 - r := by linarith [r_bounds.2]
  have hl : (i : ℝ) + u + r ≤ r * (first i : ℝ) := by
    rw [hcalc]
    linarith [mul_nonneg hr.le ht.1]
  have hu : r * (first i : ℝ) < (i : ℝ) + u + 1 := by
    rw [hcalc]
    linarith [mul_lt_mul_of_pos_left ht.2 hr]
  intro heq
  have h := (reached_window (first_pos i)).1 heq
  have hlt : (i : ℝ) + u < k := by linarith [h.1]
  have hge : i + u + 1 ≤ k := by exact_mod_cast (show (i : ℝ) + u + 1 ≤ k by
    have hnat : i + u < k := by exact_mod_cast hlt
    exact_mod_cast Nat.succ_le_of_lt hnat)
  have hge' : (i : ℝ) + u + 1 ≤ k := by exact_mod_cast hge
  linarith [h.2]

lemma first_gap (i : ℕ) : first i + 3 ≤ first (i + 1) := by
  have hs : 0 < s := by linarith [s_bounds.1]
  have h := (floor_growth (x := s * (i : ℝ)) (y := s * ((i + 1 : ℕ) : ℝ))
    (by positivity) (by push_cast; nlinarith [s_bounds.1])
    (by push_cast; nlinarith [s_bounds.2])).1
  unfold first
  omega

lemma first_strict : StrictMono first :=
  strictMono_nat_of_lt_succ fun i => by linarith [first_gap i]

lemma second_near_first (i : ℕ) : first i + 1 ≤ second i ∧ second i ≤ first i + 2 := by
  have h := floor_shift_bounds (x := s * (i : ℝ)) (y := s * (i : ℝ) + r)
    (by linarith [r_bounds.1]) (by linarith [r_bounds.2])
  unfold first second lower
  omega

lemma r_sq : r ^ 2 = 1 / 2 := by
  unfold r
  nlinarith [s_sq]

lemma lower_bounds (i : ℕ) :
    (lower i : ℝ) ≤ s * (i : ℝ) + r ∧
    s * (i : ℝ) + r < (lower i : ℝ) + 1 := by
  have hs : 0 < s := by linarith [s_bounds.1]
  have hr : 0 < r := by linarith [r_bounds.1]
  exact floor_bounds (by positivity)

lemma pairStart_pos (i : ℕ) : 0 < pairStart i := by unfold pairStart; omega

lemma second_reached (i : ℕ) : reached (pairStart i) = second i := by
  have hu := lower_bounds i
  let t := s * (i : ℝ) + r - (lower i : ℝ)
  have ht : 0 ≤ t ∧ t < 1 := by
    dsimp [t]
    constructor <;> linarith [hu.1, hu.2]
  have hcalc : r * (second i : ℝ) = (pairStart i : ℝ) +
      (r - 1 / 2) + (1 - r) * t := by
    unfold second pairStart
    dsimp [t]
    push_cast
    linear_combination (i : ℝ) * rs - (i : ℝ) * s_eq + r_sq
  have hr : 0 < 1 - r := by linarith [r_bounds.2]
  have hn : 0 < second i := by unfold second; omega
  apply (reached_window hn).2
  rw [hcalc]
  constructor
  · linarith [mul_lt_mul_of_pos_left ht.2 hr, r_bounds.1]
  · linarith [mul_nonneg hr.le ht.1, r_bounds.1]

lemma reached_error {k : ℕ} (hk : 0 < k) :
    0 < (reached k : ℝ) - s * (k : ℝ) ∧ (reached k : ℝ) - s * (k : ℝ) < 1 := by
  have hi : Irrational (s * (k : ℝ)) := irrational_sqrt_two.mul_natCast hk.ne'
  have hlo : s * (k : ℝ) ≤ reached k := Nat.le_ceil _
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ s * (k : ℝ) by
    have : 0 < s := by linarith [s_bounds.1]
    positivity)
  change (reached k : ℝ) < s * (k : ℝ) + 1 at hhi
  exact ⟨sub_pos.mpr (lt_of_le_of_ne hlo (hi.ne_nat _)), by linarith⟩

lemma following_reached {k : ℕ} (hk : 0 < k) : reached (followingRank k) = following k := by
  let t := (reached k : ℝ) - s * (k : ℝ)
  have ht : 0 < t ∧ t < 1 := reached_error hk
  have hcalc : r * (following k : ℝ) = (k : ℝ) + (reached k : ℝ) / 2 +
      (r - 1 / 2) * t := by
    unfold following
    dsimp [t]
    push_cast
    linear_combination (k : ℝ) * rs - (k : ℝ) / 2 * s_eq
  have hr : 0 < r - 1 / 2 := by linarith [r_bounds.1]
  have hlo := mul_nonneg hr.le ht.1.le
  have hhi := mul_lt_mul_of_pos_left ht.2 hr
  have hn : 0 < following k := by unfold following; omega
  apply (reached_window hn).2
  rw [hcalc]
  unfold followingRank
  push_cast
  have hpar : reached k = 2 * (reached k / 2) ∨ reached k = 2 * (reached k / 2) + 1 := by omega
  rcases hpar with h | h
  · have hh : (reached k : ℝ) = 2 * ((reached k / 2 : ℕ) : ℝ) := by exact_mod_cast h
    constructor <;> linarith [hh]
  · have hh : (reached k : ℝ) = 2 * ((reached k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h
    constructor <;> linarith [hh]

lemma followingRank_pos {k : ℕ} (hk : 0 < k) : 0 < followingRank k := by unfold followingRank; omega

lemma followingRank_floor {k : ℕ} (hk : 0 < k) :
    followingRank k = ⌊(1 + r) * (k : ℝ) + 1 / 2⌋₊ := by
  symm
  apply (Nat.floor_eq_iff' (followingRank_pos hk).ne').2
  have ht := reached_error hk
  have hpar : reached k = 2 * (reached k / 2) ∨ reached k = 2 * (reached k / 2) + 1 := by omega
  unfold followingRank
  push_cast
  have heq : s * (k : ℝ) = 2 * (r * (k : ℝ)) := by rw [s_eq]; ring
  rw [heq] at ht
  rcases hpar with h | h
  · have hh : (reached k : ℝ) = 2 * ((reached k / 2 : ℕ) : ℝ) := by exact_mod_cast h
    constructor <;> linarith [hh, ht.1, ht.2]
  · have hh : (reached k : ℝ) = 2 * ((reached k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h
    constructor <;> linarith [hh, ht.1, ht.2]

lemma pairStart_floor (i : ℕ) : pairStart i = ⌊(1 + s) * (i : ℝ) + 1 + r⌋₊ := by
  symm
  apply (Nat.floor_eq_iff' (pairStart_pos i).ne').2
  have h := lower_bounds i
  unfold pairStart
  push_cast
  constructor <;> linarith [h.1, h.2]

noncomputable def cutFollowing (n : ℕ) : ℝ := (2 - s) * ((n : ℝ) - 1 / 2)
noncomputable def cutPairs (n : ℕ) : ℝ := (s - 1) * ((n : ℝ) - 1 - r)

lemma cut_sum (n : ℕ) : cutFollowing n + cutPairs n = (n : ℝ) - 1 := by
  unfold cutFollowing cutPairs
  linear_combination - (1 / 2 : ℝ) * s_eq - sr

lemma cutFollowing_irrational (n : ℕ) : Irrational (cutFollowing n) := by
  have hs : Irrational (2 - s) := irrational_sqrt_two.intCast_sub 2
  have hq : (n : ℚ) - 1 / 2 ≠ 0 := by
    have h : n = 0 ∨ 1 ≤ n := by omega
    rcases h with rfl | h
    · norm_num
    · have hn : (1 : ℚ) ≤ n := by exact_mod_cast h
      linarith
  convert hs.mul_ratCast hq using 1
  push_cast
  rfl

lemma floor_interval {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    {i n : ℕ} (hn : 0 < n) :
    ⌊a * (i : ℝ) + c⌋₊ = n ↔
      b * ((n : ℝ) - c) ≤ i ∧ (i : ℝ) < b * ((n : ℝ) + 1 - c) := by
  rw [Nat.floor_eq_iff' hn.ne']
  have hba : b * a = 1 := by rwa [mul_comm]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' := mul_le_mul_of_nonneg_left (show (n : ℝ) - c ≤ a * i by linarith) hb.le
    have h₂' := mul_lt_mul_of_pos_left (show a * (i : ℝ) < (n : ℝ) + 1 - c by linarith) hb
    rw [← mul_assoc, hba, one_mul] at h₁' h₂'
    exact ⟨h₁', h₂'⟩
  · rintro ⟨h₁, h₂⟩
    have h₁' := mul_le_mul_of_nonneg_left h₁ ha.le
    have h₂' := mul_lt_mul_of_pos_left h₂ ha
    rw [← mul_assoc, hab, one_mul] at h₁' h₂'
    exact ⟨by linarith, by linarith⟩

lemma following_window {i n : ℕ} (hi : 0 < i) (hn : 0 < n) :
    followingRank i = n ↔ cutFollowing n ≤ i ∧ (i : ℝ) < cutFollowing (n + 1) := by
  rw [followingRank_floor hi, cutFollowing, cutFollowing, Nat.cast_add, Nat.cast_one]
  have h : (1 + r) * (2 - s) = 1 := by
    linear_combination -s_eq - sr
  exact floor_interval (by linarith [r_bounds.1]) (by linarith [s_bounds.2]) h hn

lemma pairs_window {i n : ℕ} (hn : 0 < n) :
    pairStart i = n ↔ cutPairs n ≤ i ∧ (i : ℝ) < cutPairs (n + 1) := by
  rw [pairStart_floor, cutPairs, cutPairs, Nat.cast_add, Nat.cast_one]
  have h : (1 + s) * (s - 1) = 1 := by linear_combination s_sq
  convert floor_interval (c := 1 + r) (by linarith [s_bounds.1])
    (by linarith [s_bounds.1]) h (i := i) hn using 1 <;>
    ring_nf

/-- The ranks of the second-column entries and the other reached entries partition the positive integers. -/
lemma rank_partition {n : ℕ} (hn : 0 < n) :
    (∃ k, 0 < k ∧ followingRank k = n) ∨ (∃ i, pairStart i = n) := by
  let j := ⌈cutFollowing n⌉
  have hj₁ : cutFollowing n ≤ (j : ℝ) := Int.le_ceil _
  have hj₂ : (j : ℝ) < cutFollowing n + 1 := Int.ceil_lt_add_one _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcut : 0 < cutFollowing n := by
    unfold cutFollowing
    exact mul_pos (by linarith [s_bounds.2]) (by linarith)
  have hjpos : 0 < j := by exact_mod_cast (hcut.trans_le hj₁)
  by_cases hj : (j : ℝ) < cutFollowing (n + 1)
  · have hcast : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hjpos.le
    have hnat : 0 < j.toNat := by omega
    exact Or.inl ⟨j.toNat, hnat, (following_window hnat hn).2 (by rw [hcast]; exact ⟨hj₁, hj⟩)⟩
  · have hj' : cutFollowing (n + 1) < (j : ℝ) :=
      lt_of_le_of_ne (le_of_not_gt hj) ((cutFollowing_irrational _).ne_int j)
    have hjle : j ≤ (n : ℤ) := by
      have hlt : cutFollowing n < (n : ℝ) := by
        unfold cutFollowing
        have h := mul_lt_mul_of_pos_right (show 2 - s < 1 by linarith [s_bounds.1])
          (show 0 < (n : ℝ) - 1 / 2 by linarith)
        linarith
      have hr : (j : ℝ) < (n : ℝ) + 1 := by linarith
      have hr' : j < (n : ℤ) + 1 := by exact_mod_cast hr
      omega
    let i := ((n : ℤ) - j).toNat
    have hi : (i : ℝ) = (n : ℝ) - (j : ℝ) := by
      have hcast := Int.toNat_of_nonneg (sub_nonneg.mpr hjle)
      dsimp [i]
      exact_mod_cast hcast
    have hsum := cut_sum (n + 1)
    push_cast at hsum
    exact Or.inr ⟨i, (pairs_window hn).2 ⟨by linarith [cut_sum n], by linarith⟩⟩

lemma ranks_disjoint {k i : ℕ} (hk : 0 < k) : followingRank k ≠ pairStart i := by
  intro heq
  let n := pairStart i
  have hn : 0 < n := pairStart_pos i
  have h₁ := (following_window hk hn).1 heq
  have h₂ := (pairs_window hn).1 (rfl : pairStart i = n)
  have hs := cut_sum n
  have hs' := cut_sum (n + 1)
  push_cast at hs'
  have hlt : (k : ℝ) + i < n := by linarith [h₁.2, h₂.2]
  have hgt : (n : ℝ) - 1 < (k : ℝ) + i := by
    have h := lt_of_le_of_ne h₁.1 ((cutFollowing_irrational n).ne_nat k)
    linarith [h₂.1]
  have hkn : k + i < n := by exact_mod_cast hlt
  have hle : k + i + 1 ≤ n := by omega
  have hle' : (k : ℝ) + i + 1 ≤ n := by exact_mod_cast hle
  linarith

lemma incoming_partition {n : ℕ} (hn : 0 < n) :
    (∃ k, 0 < k ∧ following k = reached n) ∨ ∃ i, second i = reached n := by
  rcases rank_partition hn with ⟨k, hk, heq⟩ | ⟨i, heq⟩
  · exact Or.inl ⟨k, hk, by rw [← following_reached hk, heq]⟩
  · exact Or.inr ⟨i, by rw [← second_reached, heq]⟩

lemma incoming_disjoint {k : ℕ} (hk : 0 < k) (i : ℕ) : following k ≠ second i := by
  rw [← following_reached hk, ← second_reached]
  intro heq
  exact ranks_disjoint hk (reached_injective_pos (followingRank_pos hk) (pairStart_pos i) heq)

lemma lower_growth (i : ℕ) : lower i + 1 ≤ lower (i + 1) ∧ lower (i + 1) ≤ lower i + 2 := by
  have hs : 0 < s := by linarith [s_bounds.1]
  have hr : 0 < r := by linarith [r_bounds.1]
  exact floor_growth (x := s * (i : ℝ) + r) (y := s * ((i + 1 : ℕ) : ℝ) + r)
    (by positivity) (by push_cast; nlinarith [s_bounds.1]) (by push_cast; nlinarith [s_bounds.2])

lemma pairStart_gap (i : ℕ) :
    pairStart i + 2 ≤ pairStart (i + 1) ∧ pairStart (i + 1) ≤ pairStart i + 3 := by
  have h := lower_growth i
  unfold pairStart
  omega

lemma pairStart_strict : StrictMono pairStart :=
  strictMono_nat_of_lt_succ fun i => by linarith [(pairStart_gap i).1]

lemma second_strict : StrictMono second := by
  intro i j hij
  have h : pairStart i < pairStart j := pairStart_strict hij
  unfold pairStart at h
  unfold second
  omega

lemma following_strict : StrictMono following := by
  intro i j hij
  have h := reached_mono hij.le
  unfold following
  omega

noncomputable def candidate (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, first i = n then second (Classical.choose h) - n else rankOf n

def jump (f : ℕ → ℕ) (n : ℕ) : ℕ := n + f n

lemma candidate_first (i : ℕ) : candidate (first i) = second i - first i := by
  unfold candidate
  have h : ∃ j, first j = first i := ⟨i, rfl⟩
  rw [dif_pos h]
  rw [first_strict.injective (Classical.choose_spec h)]

lemma candidate_reached {k : ℕ} (hk : 0 < k) : candidate (reached k) = k := by
  unfold candidate
  have h : ¬ ∃ i, first i = reached k := fun ⟨i, hi⟩ => first_not_reached i k hi.symm
  rw [dif_neg h, rank_reached hk]

lemma candidate_pos {n : ℕ} (hn : 0 < n) : 0 < candidate n := by
  rcases target_or_first hn with ⟨k, hk, rfl⟩ | ⟨i, rfl⟩
  · rwa [candidate_reached hk]
  · rw [candidate_first]
    have := (second_near_first i).1
    omega

lemma jump_first (i : ℕ) : jump candidate (first i) = second i := by
  rw [jump, candidate_first]
  have := (second_near_first i).1
  omega

lemma jump_reached {k : ℕ} (hk : 0 < k) : jump candidate (reached k) = following k := by
  rw [jump, candidate_reached hk, following]

lemma jump_lands {n : ℕ} (hn : 0 < n) : ∃ k, 0 < k ∧ reached k = jump candidate n := by
  rcases target_or_first hn with ⟨k, hk, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨followingRank k, followingRank_pos hk, by rw [jump_reached hk, following_reached hk]⟩
  · exact ⟨pairStart i, pairStart_pos i, by rw [jump_first, second_reached]⟩

lemma jump_covers {k : ℕ} (hk : 0 < k) : ∃ n, 0 < n ∧ jump candidate n = reached k := by
  rcases incoming_partition hk with ⟨j, hj, heq⟩ | ⟨i, heq⟩
  · exact ⟨reached j, reached_pos hj, (jump_reached hj).trans heq⟩
  · exact ⟨first i, first_pos i, (jump_first i).trans heq⟩

lemma jump_candidate_injective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : jump candidate m = jump candidate n) : m = n := by
  rcases target_or_first hm with ⟨j, hj, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases target_or_first hn with ⟨k, hk, rfl⟩ | ⟨l, rfl⟩
  · rw [jump_reached hj, jump_reached hk] at h
    rw [following_strict.injective h]
  · rw [jump_reached hj, jump_first] at h
    exact (incoming_disjoint hj l h).elim
  · rw [jump_first, jump_reached hk] at h
    exact (incoming_disjoint hk i h.symm).elim
  · rw [jump_first, jump_first] at h
    rw [second_strict.injective h]

lemma candidate_valid : Valid candidate := by
  refine ⟨fun n hn => candidate_pos hn, ?_⟩
  intro m n hm hn heq
  change candidate (jump candidate m) = candidate (jump candidate n) at heq
  obtain ⟨j, hj, h₁⟩ := jump_lands hm
  obtain ⟨k, hk, h₂⟩ := jump_lands hn
  rw [← h₁, ← h₂, candidate_reached hj, candidate_reached hk] at heq
  exact jump_candidate_injective hm hn (by rw [← h₁, ← h₂, heq])

lemma valid_jump_injective {f : ℕ → ℕ} (hf : Valid f) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : jump f m = jump f n) : m = n := hf.2 m n hm hn (congrArg f h)

lemma prefix_hits {f : ℕ → ℕ} {n k : ℕ} (hk : 0 < k) (hle : reached k ≤ n)
    (hprefix : ∀ m, 0 < m → m < n → f m = candidate m) :
    ∃ m, 0 < m ∧ jump f m = reached k := by
  obtain ⟨m, hm, heq⟩ := jump_covers hk
  have hmn : m < n := by
    have := candidate_pos hm
    unfold jump at heq
    omega
  exact ⟨m, hm, by rw [jump, hprefix m hm hmn, ← jump, heq]⟩

lemma first_gap_le {i j : ℕ} (h : i < j) : first i + 3 ≤ first j :=
  (first_gap i).trans (first_strict.monotone (Nat.succ_le_of_lt h))

lemma first_plus_one_following {i : ℕ} (hi : second i = first i + 2) :
    ∃ k, 0 < k ∧ following k = first i + 1 := by
  rcases target_or_first (show 0 < first i + 1 by omega) with ⟨k, hk, heq⟩ | ⟨j, heq⟩
  · rcases incoming_partition hk with ⟨l, hl, h⟩ | ⟨j, h⟩
    · exact ⟨l, hl, h.trans heq⟩
    · have h₂ := second_near_first j
      have h₃ := h.trans heq
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have := first_gap_le hlt
        omega
      · omega
      · have := first_gap_le hgt
        omega
  · rcases lt_trichotomy j i with hlt | rfl | hgt
    · have := first_gap_le hlt
      omega
    · omega
    · have := first_gap_le hgt
      omega

/-- A valid sequence agreeing with the candidate before position n cannot make a smaller jump. -/
lemma candidate_le {f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hf : Valid f)
    (hprefix : ∀ m, 0 < m → m < n → f m = candidate m) : candidate n ≤ f n := by
  by_contra! hlt
  have hpos := hf.1 n hn
  rcases target_or_first hn with ⟨k, hk, rfl⟩ | ⟨i, rfl⟩
  · rw [candidate_reached hk] at hlt
    let j := f (reached k)
    have hj : 0 < j := hpos
    have hjk : reached j < reached k := reached_strict_pos hj hlt
    obtain ⟨p, hp, hp'⟩ := prefix_hits hk (le_refl _) hprefix
    obtain ⟨q, hq, hq'⟩ := prefix_hits hj hjk.le hprefix
    have hfq : f (reached j) = j := by
      rw [hprefix _ (reached_pos hj) hjk, candidate_reached hj]
    have hvalues : f (jump f p) = f (jump f q) := by rw [hp', hq', hfq]
    have hpq : p = q := hf.2 p q hp hq hvalues
    have heq : reached j = reached k := by rw [← hp', ← hq', hpq]
    exact hjk.ne heq
  · rw [candidate_first] at hlt
    have hnear := second_near_first i
    have hf' : f (first i) = 1 := by omega
    have hsecond : second i = first i + 2 := by omega
    obtain ⟨k, hk, heq⟩ := first_plus_one_following hsecond
    have hkn : reached k < first i := by
      have hne := first_not_reached i k
      unfold following at heq
      omega
    have h₁ : jump f (reached k) = first i + 1 := by
      rw [jump, hprefix _ (reached_pos hk) hkn, candidate_reached hk, ← following, heq]
    have h₂ : jump f (first i) = first i + 1 := by rw [jump, hf']
    exact hkn.ne (valid_jump_injective hf (reached_pos hk) hn (h₁.trans h₂.symm))

lemma lex_agrees {a : ℕ → ℕ} (ha : IsLexEarliest a) : ∀ n, 0 < n → a n = candidate n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hprefix : ∀ m, 1 ≤ m → m < n → candidate m = a m :=
      fun m hm hmn => (ih m hmn hm).symm
    rw [ha n hn]
    have hmem : candidate n ∈ {v : ℕ | ∃ f, Valid f ∧
        (∀ i, 1 ≤ i → i < n → f i = a i) ∧ f n = v} :=
      ⟨candidate, candidate_valid, hprefix, rfl⟩
    refine le_antisymm (csInf_le (by simp) hmem) (le_csInf ⟨_, hmem⟩ ?_)
    rintro v ⟨f, hf, hagree, rfl⟩
    exact candidate_le hn hf (fun m hm hmn => (hagree m hm hmn).trans (ih m hmn hm))

def firstPred (a : ℕ → ℕ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m, 1 ≤ m → a m + m ≠ n

lemma first_pred_eq {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} :
    firstPred a n ↔ ∃ i, first i = n := by
  have hagree := lex_agrees ha
  constructor
  · rintro ⟨hn, h⟩
    rcases target_or_first hn with ⟨k, hk, hkn⟩ | hi
    · obtain ⟨m, hm, heq⟩ := jump_covers hk
      have heq' := heq.trans hkn
      unfold jump at heq'
      exact (h m hm (by rw [hagree m hm, add_comm]; exact heq')).elim
    · exact hi
  · rintro ⟨i, rfl⟩
    refine ⟨first_pos i, fun m hm heq => ?_⟩
    obtain ⟨k, _, hk⟩ := jump_lands hm
    rw [hagree m hm, add_comm, ← jump] at heq
    exact first_not_reached i k (hk.trans heq)

lemma col1_eq {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    col1 a n = first (n - 1) := by
  have hinf : (Set.ofPred (firstPred a)).Infinite := by
    have heq : Set.ofPred (firstPred a) = Set.range first :=
      Set.ext fun _ => first_pred_eq ha
    rw [heq]
    exact Set.infinite_range_of_injective first_strict.injective
  have hdomain (i : ℕ) : ∀ hf : (Set.ofPred (firstPred a)).Finite, i < hf.toFinset.card :=
    fun hf => (hinf hf).elim
  have hs : Set.SurjOn first
      {n : ℕ | ∀ hf : (Set.ofPred (firstPred a)).Finite, n < hf.toFinset.card}
      (Set.ofPred (firstPred a)) := by
    intro m hm
    obtain ⟨i, hi⟩ := (first_pred_eq ha).1 hm
    exact ⟨i, hdomain i, hi⟩
  have hm : Set.MapsTo first
      {n : ℕ | ∀ hf : (Set.ofPred (firstPred a)).Finite, n < hf.toFinset.card}
      (Set.ofPred (firstPred a)) := by
    intro i _
    exact (first_pred_eq ha).2 ⟨i, rfl⟩
  exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn first hs hm (first_strict.strictMonoOn _)
    (hdomain (n - 1))).symm

lemma T_three {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    T a n 3 = third (n - 1) := by
  let i := n - 1
  have hagree := lex_agrees ha
  have hf : a (first i) + first i = second i := by
    rw [hagree _ (first_pos i), add_comm, ← jump, jump_first]
  have hs : a (second i) = pairStart i := by
    rw [← second_reached, hagree _ (reached_pos (pairStart_pos i)),
      candidate_reached (pairStart_pos i)]
  change a (a (col1 a n) + col1 a n) + (a (col1 a n) + col1 a n) = third i
  rw [col1_eq ha, hf, hs]
  unfold third pairStart second
  omega

/-- The fractional part used in the formulas for the mex pairs. -/
noncomputable def frac (i : ℕ) : ℝ := s * (i : ℝ) + r - (lower i : ℝ)

lemma frac_bounds (i : ℕ) : 0 < frac i ∧ frac i < 1 := by
  have hq : (i : ℚ) + 1 / 2 ≠ 0 := by positivity
  have hirr : Irrational (s * (i : ℝ) + r) := by
    have h := (show Irrational s from irrational_sqrt_two).mul_ratCast hq
    convert h using 1
    push_cast
    unfold r
    ring
  have h := lower_bounds i
  unfold frac
  exact ⟨sub_pos.mpr (lt_of_le_of_ne h.1 (hirr.ne_nat _).symm), by linarith [h.2]⟩

/-- The third-column entry in row i lies between the pairs starting at indices
    pairStart i - 1 and pairStart i. -/
lemma third_gap (i : ℕ) :
    pairStart (pairStart i - 1) + 2 = third i ∧
    pairStart (pairStart i) = third i + 1 := by
  let k := pairStart i
  have hk : 1 ≤ k := pairStart_pos i
  have hfrac := frac_bounds i
  have h₁ : 0 < (s - 1) * (1 - frac i) :=
    mul_pos (by linarith [s_bounds.1]) (by linarith [hfrac.2])
  have h₂ : (s - 1) * (1 - frac i) < s - 1 := by
    simpa using mul_lt_mul_of_pos_left (show 1 - frac i < 1 by linarith [hfrac.1])
      (show 0 < s - 1 by linarith [s_bounds.1])
  have hcalc : s * (k : ℝ) + r = (second i : ℝ) + (s - 1) * (1 - frac i) := by
    dsimp [k, pairStart, second, frac]
    push_cast
    linear_combination (i : ℝ) * s_sq + sr
  have hcurrent : lower k = second i := by
    have hp : 0 < second i := by unfold second; omega
    apply (Nat.floor_eq_iff' hp.ne').2
    rw [hcalc]
    constructor <;> linarith [s_bounds.2]
  have hprev : lower (k - 1) = 2 * i + lower i := by
    have hnon : 0 ≤ s * ((k - 1 : ℕ) : ℝ) + r := by
      have hs : 0 < s := by linarith [s_bounds.1]
      have hr : 0 < r := by linarith [r_bounds.1]
      positivity
    apply (Nat.floor_eq_iff hnon).2
    rw [Nat.cast_sub hk, Nat.cast_one,
      show s * ((k : ℝ) - 1) + r = (s * (k : ℝ) + r) - s by ring, hcalc]
    unfold second
    push_cast
    constructor <;> linarith [s_bounds.2]
  change pairStart (k - 1) + 2 = third i ∧ pairStart k = third i + 1
  unfold third
  change pairStart (k - 1) + 2 = i + 1 + 2 * k ∧ pairStart k = i + 1 + 2 * k + 1
  have heq : k = i + 1 + lower i := rfl
  unfold pairStart
  rw [hprev, hcurrent]
  unfold second
  omega

lemma third_not_pair (i j : ℕ) :
    third i ≠ pairStart j ∧ third i ≠ pairStart j + 1 := by
  have h := third_gap i
  rcases le_or_gt j (pairStart i - 1) with hj | hj
  · have hh := pairStart_strict.monotone hj
    omega
  · have hh := pairStart_strict.monotone (show pairStart i ≤ j by omega)
    omega

/-- Every gap between consecutive pairs is a third-column entry. -/
lemma gap_is_third {i : ℕ} (hgap : pairStart (i + 1) = pairStart i + 3) :
    ∃ j, third j = pairStart i + 2 := by
  have hlo : i ≤ lower i := by
    have hs := mul_le_mul_of_nonneg_right s_bounds.1.le (Nat.cast_nonneg i : 0 ≤ (i : ℝ))
    have hi : (i : ℝ) ≤ s * (i : ℝ) + r := by linarith [r_bounds.1]
    simpa [lower] using Nat.floor_mono hi
  let j := lower i - i
  have hj : (j : ℝ) = (lower i : ℝ) - i := by
    dsimp [j]
    rw [Nat.cast_sub hlo]
  have hl : lower (i + 1) = lower i + 2 := by unfold pairStart at hgap; omega
  have hfrac : 2 - s < frac i := by
    have h := (frac_bounds (i + 1)).1
    unfold frac at h ⊢
    rw [hl] at h
    push_cast at h
    linarith
  have hcalc : (1 + s) * (j : ℝ) + 1 + r = (i : ℝ) + 2 + s - (1 + s) * frac i := by
    rw [hj]
    unfold frac
    linear_combination (i : ℝ) * s_sq - s_eq + sr
  have hscale : (1 + s) * (2 - s) = s := by linear_combination -s_sq
  have hs : 0 < 1 + s := by linarith [s_bounds.1]
  have h₁ := mul_lt_mul_of_pos_left (frac_bounds i).2 hs
  have h₂ := mul_lt_mul_of_pos_left hfrac hs
  rw [hscale] at h₂
  have heq : pairStart j = i + 1 := by
    rw [pairStart_floor]
    apply (Nat.floor_eq_iff' (Nat.succ_ne_zero i)).2
    rw [hcalc]
    push_cast
    constructor <;> linarith
  refine ⟨j, ?_⟩
  unfold third
  rw [heq]
  have hj' : j + i = lower i := Nat.sub_add_cancel hlo
  unfold pairStart
  omega

lemma pairStart_zero : pairStart 0 = 1 := by
  simp [pairStart, lower, Nat.floor_eq_zero.mpr r_bounds.2]

lemma triple_partition {m : ℕ} (hm : 0 < m) :
    ∃ i, m = pairStart i ∨ m = pairStart i + 1 ∨ m = third i := by
  have hex : ∃ i, m < pairStart i := ⟨m, by unfold pairStart; omega⟩
  have hfind := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pairStart_zero] at hfind
    omega
  let i := Nat.find hex - 1
  have hi : i + 1 = Nat.find hex := by omega
  have hlo : pairStart i ≤ m :=
    le_of_not_gt (Nat.find_min hex (show i < Nat.find hex by omega))
  have hhi : m < pairStart (i + 1) := by rwa [hi]
  by_cases h₁ : m = pairStart i
  · exact ⟨i, Or.inl h₁⟩
  by_cases h₂ : m = pairStart i + 1
  · exact ⟨i, Or.inr (Or.inl h₂)⟩
  have hgap := (pairStart_gap i).2
  have h₃ : m = pairStart i + 2 := by omega
  have h₄ : pairStart (i + 1) = pairStart i + 3 := by omega
  obtain ⟨j, hj⟩ := gap_is_third h₄
  exact ⟨j, Or.inr (Or.inr (h₃.trans hj.symm))⟩

noncomputable def formulaTriple (i : ℕ) : ℕ × ℕ × ℕ :=
  (pairStart i, pairStart i + 1, third i)

noncomputable def usedValues (i : ℕ) : List ℕ :=
  ((List.range i).reverse.map formulaTriple).flatMap fun t => [t.1, t.2.1, t.2.2]

lemma used_values_spec {i m : ℕ} :
    m ∈ usedValues i ↔
      ∃ j < i, m = pairStart j ∨ m = pairStart j + 1 ∨ m = third j := by
  unfold usedValues
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hm⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
    exact ⟨j, by simpa using hj, by simpa [formulaTriple] using hm⟩
  · rintro ⟨j, hj, hm⟩
    exact ⟨formulaTriple j, List.mem_map.2 ⟨j, by simpa using hj, rfl⟩,
      by simpa [formulaTriple] using hm⟩

lemma used_below {i m : ℕ} (hm : 0 < m) (hlt : m < pairStart i) : m ∈ usedValues i := by
  obtain ⟨j, hj⟩ := triple_partition hm
  have hji : j < i := by
    by_contra! h
    have hpair := pairStart_strict.monotone h
    have hthird : pairStart j < third j := by unfold third; omega
    rcases hj with heq | heq | heq <;> omega
  exact used_values_spec.2 ⟨j, hji, hj⟩

lemma pair_unused (i : ℕ) : pairStart i ∉ usedValues i ∧ pairStart i + 1 ∉ usedValues i := by
  constructor
  · intro hm
    obtain ⟨j, hj, heq⟩ := used_values_spec.1 hm
    have hlt := (pairStart_gap j).1.trans (pairStart_strict.monotone (Nat.succ_le_of_lt hj))
    rcases heq with heq | heq | heq
    · omega
    · omega
    · exact (third_not_pair j i).1 heq.symm
  · intro hm
    obtain ⟨j, hj, heq⟩ := used_values_spec.1 hm
    have hlt := (pairStart_gap j).1.trans (pairStart_strict.monotone (Nat.succ_le_of_lt hj))
    rcases heq with heq | heq | heq
    · omega
    · omega
    · exact (third_not_pair j i).2 heq.symm

lemma mex_eq {L : List ℕ} {m : ℕ} (hm : 0 < m) (hnot : m ∉ L)
    (hless : ∀ b, 0 < b → b < m → b ∈ L) : mex L = m := by
  unfold mex
  have hmem : m ∈ {x : ℕ | 0 < x ∧ x ∉ L} := ⟨hm, hnot⟩
  refine le_antisymm (csInf_le (by simp) hmem) (le_csInf ⟨m, hmem⟩ ?_)
  rintro b ⟨hb, hnotb⟩
  exact le_of_not_gt fun h => hnotb (hless b hb h)

lemma mex_first (i : ℕ) : mex (usedValues i) = pairStart i :=
  mex_eq (pairStart_pos i) (pair_unused i).1 fun _ => used_below

lemma mex_second (i : ℕ) : mex (pairStart i :: usedValues i) = pairStart i + 1 := by
  refine mex_eq (by omega) (by simp [(pair_unused i).2]) ?_
  intro b hb hlt
  rw [List.mem_cons]
  by_cases heq : b = pairStart i
  · exact Or.inl heq
  · exact Or.inr (used_below hb (by omega))

lemma trip_eq (n : ℕ) : trip n = (List.range (n + 1)).reverse.map formulaTriple := by
  induction n with
  | zero => simp [trip, formulaTriple, pairStart_zero, third]
  | succ n ih =>
    have h : trip (n + 1) = formulaTriple (n + 1) :: trip n := by
      rw [trip, ih]
      change (mex (usedValues (n + 1)),
        mex (mex (usedValues (n + 1)) :: usedValues (n + 1)),
        n + 1 + mex (usedValues (n + 1)) +
          mex (mex (usedValues (n + 1)) :: usedValues (n + 1))) :: _ = _
      rw [mex_first, mex_second]
      have hthird : n + 1 + pairStart (n + 1) + (pairStart (n + 1) + 1) =
          third (n + 1) := by unfold third; omega
      rw [hthird]
      rfl
    rw [h, ih, List.range_succ (n := n + 1)]
    simp

lemma C_eq (n : ℕ) : C n = third n := by
  rw [C, trip_eq, List.range_succ]
  simp [formulaTriple]

lemma equality {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    T a n 3 = C (n - 1) := by
  rw [T_three ha, C_eq]

end Proof_S_oeis_a367832

theorem OMA.solution : type_of% @OMA.S_oeis_a367832.main := by
  intro a ha n _
  exact Proof_S_oeis_a367832.equality ha n
