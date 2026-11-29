import OMAStatements.S_oeis_a316472

/-!
# Proof of oeis-a316472

We construct the greedy AND-constrained permutation `f : ℕ → ℕ` explicitly by
strong recursion:
- `f 0 = 0`, `f 1 = 1`
- `f (2 * m) = 2 ^ ((f m).log2 + 1) + f m`
- `f (2 * b + 1) = 2 ^ (b.log2 + 1) + (b - 2 ^ b.log2)`

We show that `f` and `pos x := if x = 0 then 0 else position x.log2 (x - 2 ^ x.log2)`
are mutual inverses on positive integers, verify `Greedy f` by strong induction on
the index, and deduce uniqueness from `IsLeast.unique`.
-/

namespace OeisA316472

open OMA.S_oeis_a316472

private def pos (x : ℕ) : ℕ :=
  if x = 0 then 0 else position x.log2 (x - 2 ^ x.log2)

private def f : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then
      let m := (n + 2) / 2
      2 ^ ((f m).log2 + 1) + f m
    else
      let b := (n + 2) / 2
      2 ^ (b.log2 + 1) + (b - 2 ^ b.log2)

private lemma changed_lt : ∀ k i, i < 2 ^ k → changed k i < 2 ^ k
  | 0, _, _ => by simp [changed]
  | k + 1, i, hi => by
    simp only [changed]
    split_ifs with h
    · have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    · have h1 : i - 2 ^ k < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have h2 := changed_lt k (i - 2 ^ k) h1
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega

private lemma position_pos (k i : ℕ) : 0 < position k i := by
  unfold position
  positivity

private lemma position_lt (k i : ℕ) (hi : i < 2 ^ k) : position k i < 2 ^ (k + 1) := by
  unfold position
  set b := changed k i
  have hb : b < 2 ^ k := changed_lt k i hi
  by_cases hb0 : b = 0
  · simp only [hb0, ↓reduceIte, mul_zero, zero_add, one_mul, Nat.sub_zero]
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)
  · simp only [hb0, ↓reduceIte]
    have hlog : b.log2 < k := (Nat.log2_lt hb0).mpr hb
    have h2b : 2 * b + 1 < 2 ^ (b.log2 + 2) := by
      have hlt : b < 2 ^ (b.log2 + 1) := Nat.lt_log2_self
      have hpow : 2 ^ (b.log2 + 2) = 2 * 2 ^ (b.log2 + 1) := by ring
      omega
    calc (2 * b + 1) * 2 ^ (k - (b.log2 + 1))
        < 2 ^ (b.log2 + 2) * 2 ^ (k - (b.log2 + 1)) :=
          Nat.mul_lt_mul_of_pos_right h2b (by positivity)
      _ = 2 ^ (b.log2 + 2 + (k - (b.log2 + 1))) := (Nat.pow_add _ _ _).symm
      _ = 2 ^ (k + 1) := by congr 1; omega

private lemma pos_lt (x : ℕ) (hx : 0 < x) : pos x < 2 ^ (x.log2 + 1) := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  simp only [pos, hx0, ↓reduceIte]
  apply position_lt
  have h1 : 2 ^ x.log2 ≤ x := Nat.log2_self_le hx0
  have h2 : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
  have h3 : 2 ^ (x.log2 + 1) = 2 ^ x.log2 + 2 ^ x.log2 := by ring
  omega

private lemma position_step_lt (k i : ℕ) (hi : i < 2 ^ k) :
    position (k + 1) i = 2 * (2 ^ k + i) + 1 := by
  unfold position
  simp only [changed, hi, ↓reduceIte]
  set b := 2 ^ k + i
  have hb0 : b ≠ 0 := by positivity
  have hblog : b.log2 = k := by
    rw [Nat.log2_eq_iff hb0]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
  simp [hb0, hblog]

private lemma position_step_ge (k i : ℕ) (hlo : 2 ^ k ≤ i) (hhi : i < 2 ^ (k + 1)) :
    position (k + 1) i = 2 * position k (i - 2 ^ k) := by
  unfold position
  have hnotlt : ¬ i < 2 ^ k := not_lt.mpr hlo
  simp only [changed, hnotlt, ↓reduceIte]
  set b := changed k (i - 2 ^ k)
  have hi' : i - 2 ^ k < 2 ^ k := by
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
  have hb : b < 2 ^ k := changed_lt k (i - 2 ^ k) hi'
  have hexp : (if b = 0 then 0 else b.log2 + 1) ≤ k := by
    split_ifs with hb0
    · exact Nat.zero_le k
    · exact Nat.succ_le_of_lt ((Nat.log2_lt hb0).mpr hb)
  have hsub : k + 1 - (if b = 0 then 0 else b.log2 + 1) =
      (k - (if b = 0 then 0 else b.log2 + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  ring

private lemma f_even (m : ℕ) (hm : 0 < m) :
    f (2 * m) = 2 ^ ((f m).log2 + 1) + f m := by
  have h2m : 2 * m = (2 * m - 2) + 2 := by omega
  conv_lhs => rw [h2m, f]
  have hmod : ((2 * m - 2) + 2) % 2 = 0 := by omega
  have hdiv : ((2 * m - 2) + 2) / 2 = m := by omega
  simp only [hmod, ↓reduceIte, hdiv]

private lemma f_odd (b : ℕ) (hb : 0 < b) :
    f (2 * b + 1) = 2 ^ (b.log2 + 1) + (b - 2 ^ b.log2) := by
  have h2b : 2 * b + 1 = (2 * b - 1) + 2 := by omega
  conv_lhs => rw [h2b, f]
  have hmod : ((2 * b - 1) + 2) % 2 ≠ 0 := by omega
  have hdiv : ((2 * b - 1) + 2) / 2 = b := by omega
  simp only [hmod, ↓reduceIte, hdiv]

private lemma f_pos (n : ℕ) (hn : 0 < n) : 0 < f n := by
  match n with
  | 1 => simp [f]
  | n + 2 =>
    rw [f]
    split_ifs <;> positivity

private lemma f_position : ∀ k i, i < 2 ^ k → f (position k i) = 2 ^ k + i
  | 0, i, hi => by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp [position, changed, f]
  | k + 1, i, hi => by
    by_cases hlt : i < 2 ^ k
    · rw [position_step_lt k i hlt]
      set b := 2 ^ k + i
      have hbpos : 0 < b := by positivity
      have hb0 : b ≠ 0 := Nat.ne_of_gt hbpos
      have hblog : b.log2 = k := by
        rw [Nat.log2_eq_iff hb0]
        refine ⟨Nat.le_add_right _ _, ?_⟩
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      rw [f_odd b hbpos, hblog]
      omega
    · have hge : 2 ^ k ≤ i := not_lt.mp hlt
      rw [position_step_ge k i hge hi]
      have hpos : 0 < position k (i - 2 ^ k) := position_pos k (i - 2 ^ k)
      rw [f_even _ hpos]
      have hi' : i - 2 ^ k < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      rw [f_position k (i - 2 ^ k) hi']
      have hsum : 2 ^ k + (i - 2 ^ k) = i := by omega
      rw [hsum]
      have hi0 : i ≠ 0 := by
        have : 0 < 2 ^ k := by positivity
        omega
      have hilog : i.log2 = k := by
        rw [Nat.log2_eq_iff hi0]
        exact ⟨hge, hi⟩
      rw [hilog]

private lemma f_pos_inv (x : ℕ) (hx : 0 < x) : f (pos x) = x := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  simp only [pos, hx0, ↓reduceIte]
  have h1 : 2 ^ x.log2 ≤ x := Nat.log2_self_le hx0
  have h2 : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
  have h3 : 2 ^ (x.log2 + 1) = 2 ^ x.log2 + 2 ^ x.log2 := by ring
  rw [f_position x.log2 (x - 2 ^ x.log2) (by omega)]
  omega

private lemma pos_f : ∀ n, 0 < n → pos (f n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
    · simp only [Nat.succ_eq_add_one, Nat.zero_add, f, pos, position]
      decide
    · by_cases heven : n % 2 = 0
      · set m := n / 2
        have hm_eq : n = 2 * m := by omega
        have hm_pos : 0 < m := by omega
        have hm_lt : m < n := by omega
        rw [hm_eq, f_even m hm_pos]
        set y := f m
        have hy_pos : 0 < y := f_pos m hm_pos
        have hy0 : y ≠ 0 := Nat.ne_of_gt hy_pos
        set k := y.log2
        have hy_lo : 2 ^ k ≤ y := Nat.log2_self_le hy0
        have hy_hi : y < 2 ^ (k + 1) := Nat.lt_log2_self
        have hval0 : 2 ^ (k + 1) + y ≠ 0 := by positivity
        have hlog : (2 ^ (k + 1) + y).log2 = k + 1 := by
          rw [Nat.log2_eq_iff hval0]
          refine ⟨Nat.le_add_right _ _, ?_⟩
          have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
          omega
        simp only [pos, hval0, ↓reduceIte, hlog, Nat.add_sub_cancel_left]
        rw [position_step_ge k y hy_lo hy_hi]
        have hih : pos y = m := ih m hm_lt hm_pos
        simp only [pos, hy0, ↓reduceIte] at hih
        rw [hih]
      · set b := n / 2
        have hb_eq : n = 2 * b + 1 := by omega
        have hb_pos : 0 < b := by omega
        have hb0 : b ≠ 0 := Nat.ne_of_gt hb_pos
        rw [hb_eq, f_odd b hb_pos]
        set r := b.log2
        have hb_lo : 2 ^ r ≤ b := Nat.log2_self_le hb0
        have hb_hi : b < 2 ^ (r + 1) := Nat.lt_log2_self
        have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        have hval0 : 2 ^ (r + 1) + (b - 2 ^ r) ≠ 0 := by positivity
        have hlog : (2 ^ (r + 1) + (b - 2 ^ r)).log2 = r + 1 := by
          rw [Nat.log2_eq_iff hval0]
          refine ⟨Nat.le_add_right _ _, ?_⟩
          have : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by ring
          omega
        simp only [pos, hval0, ↓reduceIte, hlog, Nat.add_sub_cancel_left]
        rw [position_step_lt r (b - 2 ^ r) (by omega)]
        omega

private lemma testBit_two_pow_add_of_lt {r y j : ℕ} (hj : j < r) :
    (2 ^ r + y).testBit j = y.testBit j := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdvd : 2 ^ j ∣ 2 ^ r := Nat.pow_dvd_pow 2 (le_of_lt hj)
  rw [Nat.add_div_of_dvd_right hdvd]
  have hdiv : 2 ^ r / 2 ^ j = 2 ^ (r - j) := Nat.pow_div (le_of_lt hj) (by norm_num)
  rw [hdiv]
  have hsub : r - j = (r - j - 1) + 1 := by omega
  rw [hsub, pow_succ]
  have : (2 ^ (r - j - 1) * 2 + y / 2 ^ j) % 2 = (y / 2 ^ j) % 2 := by omega
  simp [this]

private lemma land_two_pow_add {a r y : ℕ} (ha : a < 2 ^ r) :
    a &&& (2 ^ r + y) = a &&& y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and]
  by_cases hj : j < r
  · rw [testBit_two_pow_add_of_lt hj]
  · have hfa : a.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)))
    simp [hfa]

private lemma f_even_and (m : ℕ) (hm : 0 < m) :
    f m &&& f (2 * m) = f m := by
  rw [f_even m hm, land_two_pow_add Nat.lt_log2_self, Nat.and_self]

private lemma land_drop_pow {a b r : ℕ} (ha : a < 2 ^ r)
    (h : (2 ^ r + a) &&& (2 ^ r + b) = 2 ^ r + a) :
    a &&& b = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and]
  by_cases hj : j < r
  · have hbit := congr_arg (fun z => z.testBit j) h
    simp only [Nat.testBit_and, testBit_two_pow_add_of_lt hj] at hbit
    exact hbit
  · have hfa : a.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)))
    simp [hfa]

private lemma pos_lt_of_lt : ∀ n, 0 < n → ∀ x, 0 < x → x < f n →
    (n % 2 = 0 → f (n / 2) &&& x = f (n / 2)) → pos x < n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn x hx hxf hand
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
    · simp [f] at hxf
      omega
    · by_cases heven : n % 2 = 0
      · set m := n / 2
        have hm_eq : n = 2 * m := by omega
        have hm_pos : 0 < m := by omega
        have hm_lt : m < n := by omega
        have hmx : f m &&& x = f m := hand heven
        have hfm_le_x : f m ≤ x := by
          rw [← hmx]
          exact Nat.and_le_right
        rw [hm_eq, f_even m hm_pos] at hxf
        set k := (f m).log2
        have hfm_pos : 0 < f m := f_pos m hm_pos
        have hfm0 : f m ≠ 0 := Nat.ne_of_gt hfm_pos
        have hfm_lo : 2 ^ k ≤ f m := Nat.log2_self_le hfm0
        have hfm_hi : f m < 2 ^ (k + 1) := Nat.lt_log2_self
        have hx_lt_pow : x < 2 ^ (k + 1) := by
          by_contra hge
          push Not at hge
          set y := x - 2 ^ (k + 1)
          have hxy : x = 2 ^ (k + 1) + y := by omega
          have hy_lt : y < f m := by omega
          rw [hxy, land_two_pow_add hfm_hi] at hmx
          have : f m ≤ y := by
            rw [← hmx]
            exact Nat.and_le_right
          omega
        have hx0 : x ≠ 0 := Nat.ne_of_gt hx
        have hxlog : x.log2 = k := by
          rw [Nat.log2_eq_iff hx0]
          exact ⟨le_trans hfm_lo hfm_le_x, hx_lt_pow⟩
        rcases eq_or_lt_of_le hfm_le_x with hxeq | hfm_lt_x
        · rw [← hxeq, pos_f m hm_pos]
          omega
        · by_cases hmeven : m % 2 = 0
          · set m' := m / 2
            have hm'_eq : m = 2 * m' := by omega
            have hm'_pos : 0 < m' := by omega
            have hfm_eq : f m = 2 ^ ((f m').log2 + 1) + f m' := by
              rw [hm'_eq, f_even m' hm'_pos]
            have hfm'_pos : 0 < f m' := f_pos m' hm'_pos
            have hfm'0 : f m' ≠ 0 := Nat.ne_of_gt hfm'_pos
            have hk_eq : k = (f m').log2 + 1 := by
              show (f m).log2 = (f m').log2 + 1
              rw [hfm_eq, Nat.log2_eq_iff (by positivity)]
              refine ⟨Nat.le_add_right _ _, ?_⟩
              have h1 : f m' < 2 ^ ((f m').log2 + 1) := Nat.lt_log2_self
              have h2 : 2 ^ ((f m').log2 + 2) = 2 ^ ((f m').log2 + 1) + 2 ^ ((f m').log2 + 1) := by
                ring
              omega
            set k' := (f m').log2
            have hfm_eq' : f m = 2 ^ (k' + 1) + f m' := hfm_eq
            have hfm'_lo : 2 ^ k' ≤ f m' := Nat.log2_self_le hfm'0
            have hfm'_hi : f m' < 2 ^ (k' + 1) := Nat.lt_log2_self
            set y := x - 2 ^ (k' + 1)
            have hxy : x = 2 ^ (k' + 1) + y := by
              have : 2 ^ (k' + 1) ≤ x := by rw [← hk_eq]; exact le_trans hfm_lo hfm_le_x
              omega
            have hand_y : f m' &&& y = f m' := by
              rw [hfm_eq', hxy] at hmx
              exact land_drop_pow hfm'_hi hmx
            have hfm'_le_y : f m' ≤ y := by
              rw [← hand_y]
              exact Nat.and_le_right
            have hy_pos : 0 < y := lt_of_lt_of_le hfm'_pos hfm'_le_y
            have hy0 : y ≠ 0 := Nat.ne_of_gt hy_pos
            have hy_hi : y < 2 ^ (k' + 1) := by
              have : 2 ^ (k' + 2) = 2 ^ (k' + 1) + 2 ^ (k' + 1) := by ring
              have : x < 2 ^ (k' + 2) := by rwa [hk_eq] at hx_lt_pow
              omega
            have hylog : y.log2 = k' := by
              rw [Nat.log2_eq_iff hy0]
              exact ⟨le_trans hfm'_lo hfm'_le_y, hy_hi⟩
            have hy_lt_fm : y < f m := by omega
            have hposy_lt : pos y < m := by
              apply ih m hm_lt hm_pos y hy_pos hy_lt_fm
              intro _
              exact hand_y
            have hposx_eq : pos x = 2 * pos y := by
              simp only [pos, hx0, hy0, ↓reduceIte, hxlog, hylog, hk_eq]
              have hlo_y : 2 ^ k' ≤ y := le_trans hfm'_lo hfm'_le_y
              exact position_step_ge k' y hlo_y hy_hi
            omega
          · by_cases hm1 : m = 1
            · have hfm1 : f m = 1 := by rw [hm1]; simp [f]
              have hk0 : k = 0 := by show (f m).log2 = 0; rw [hfm1]; decide
              rw [hfm1] at hfm_lt_x
              rw [hk0] at hx_lt_pow
              omega
            · set b := m / 2
              have hb_eq : m = 2 * b + 1 := by omega
              have hb_pos : 0 < b := by omega
              have hb0 : b ≠ 0 := Nat.ne_of_gt hb_pos
              have hk_eq : k = b.log2 + 1 := by
                show (f m).log2 = b.log2 + 1
                rw [hb_eq, f_odd b hb_pos, Nat.log2_eq_iff (by positivity)]
                refine ⟨Nat.le_add_right _ _, ?_⟩
                have h1 : b < 2 ^ (b.log2 + 1) := Nat.lt_log2_self
                have h2 : 2 ^ (b.log2 + 2) = 2 ^ (b.log2 + 1) + 2 ^ (b.log2 + 1) := by ring
                omega
              have hpow_le : 2 ^ (b.log2 + 1) ≤ 2 * b := by
                have h1 : 2 ^ b.log2 ≤ b := Nat.log2_self_le hb0
                have h2 : 2 ^ (b.log2 + 1) = 2 * 2 ^ b.log2 := by ring
                omega
              have hpos_lt := pos_lt x hx
              rw [hxlog, hk_eq] at hpos_lt
              have hpow2 : 2 ^ (b.log2 + 2) = 2 * 2 ^ (b.log2 + 1) := by ring
              omega
      · set b := n / 2
        have hb_eq : n = 2 * b + 1 := by omega
        have hb_pos : 0 < b := by omega
        have hb0 : b ≠ 0 := Nat.ne_of_gt hb_pos
        rw [hb_eq, f_odd b hb_pos] at hxf
        set r := b.log2
        have hb_lo : 2 ^ r ≤ b := Nat.log2_self_le hb0
        have hb_hi : b < 2 ^ (r + 1) := Nat.lt_log2_self
        have hpow_r : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        have hx0 : x ≠ 0 := Nat.ne_of_gt hx
        by_cases hxlog : x.log2 < r + 1
        · have hpos_lt := pos_lt x hx
          have hle : 2 ^ (x.log2 + 1) ≤ 2 ^ (r + 1) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hxlog)
          omega
        · have hx_lo : 2 ^ (r + 1) ≤ x := by
            have h1 : 2 ^ x.log2 ≤ x := Nat.log2_self_le hx0
            have h2 : 2 ^ (r + 1) ≤ 2 ^ x.log2 :=
              Nat.pow_le_pow_right (by norm_num) (not_lt.mp hxlog)
            exact le_trans h2 h1
          have hxlog_eq : x.log2 = r + 1 := by
            rw [Nat.log2_eq_iff hx0]
            refine ⟨hx_lo, ?_⟩
            have : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by ring
            omega
          simp only [pos, hx0, ↓reduceIte, hxlog_eq]
          have hsub_lt : x - 2 ^ (r + 1) < 2 ^ r := by omega
          rw [position_step_lt r (x - 2 ^ (r + 1)) hsub_lt]
          omega

private lemma greedy_f : Greedy f := by
  refine ⟨by simp [f], fun n hn => ⟨?_, ?_⟩⟩
  · refine ⟨f_pos n hn, ?_, ?_⟩
    · intro j hj hjn heq
      have := congr_arg pos heq
      rw [pos_f j hj, pos_f n hn] at this
      omega
    · intro heven
      have hm_pos : 0 < n / 2 := by omega
      have hne : n = 2 * (n / 2) := by omega
      conv_lhs => rhs; rw [hne]
      exact f_even_and (n / 2) hm_pos
  · intro x ⟨hxpos, hunused, hand⟩
    by_contra hlt
    push Not at hlt
    have hpos_lt : pos x < n := pos_lt_of_lt n hn x hxpos hlt hand
    have hpos_pos : 0 < pos x := by
      have hx0 : x ≠ 0 := Nat.ne_of_gt hxpos
      simp only [pos, hx0, ↓reduceIte]
      exact position_pos _ _
    exact hunused (pos x) hpos_pos hpos_lt (f_pos_inv x hxpos)

private lemma greedy_unique (g : ℕ → ℕ) (hg : Greedy g) : g = f := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hg.1.trans greedy_f.1.symm
    · have hgf : ∀ j, j < n → g j = f j := fun j hj => ih j hj
      have hset : {x : ℕ | 0 < x ∧ (∀ j, 0 < j → j < n → g j ≠ x) ∧
          (n % 2 = 0 → g (n / 2) &&& x = g (n / 2))} =
        {x : ℕ | 0 < x ∧ (∀ j, 0 < j → j < n → f j ≠ x) ∧
          (n % 2 = 0 → f (n / 2) &&& x = f (n / 2))} := by
        ext x
        have hdiv_lt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
        constructor
        · rintro ⟨hx, hu, ha⟩
          refine ⟨hx, fun j hj hjn => ?_, fun he => ?_⟩
          · rw [← hgf j hjn]; exact hu j hj hjn
          · rw [← hgf (n / 2) hdiv_lt]; exact ha he
        · rintro ⟨hx, hu, ha⟩
          refine ⟨hx, fun j hj hjn => ?_, fun he => ?_⟩
          · rw [hgf j hjn]; exact hu j hj hjn
          · rw [hgf (n / 2) hdiv_lt]; exact ha he
      have h1 := hg.2 n hn
      rw [hset] at h1
      exact h1.unique (greedy_f.2 n hn)

end OeisA316472

theorem OMA.solution : type_of% @OMA.S_oeis_a316472.main :=
  ⟨OeisA316472.f, OeisA316472.greedy_f, OeisA316472.greedy_unique, OeisA316472.f_position⟩
