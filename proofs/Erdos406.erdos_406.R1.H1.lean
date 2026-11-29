import OMAReductions.R_Erdos406_erdos_406_R1
import Mathlib

/-! Erdos 406, step R1.H1: sparse ternary exponents and repunit exponents.
A verified tree search over the low ternary digits of the exponent, plus a 3-adic
transfer lemma that handles arbitrarily long runs of zero digits. -/

namespace E406

def dig (i x : ℕ) : ℕ := x / 3 ^ i % 3

def nz (m : ℕ) : ℕ := ((Nat.digits 3 m).filter (fun d => d != 0)).length

theorem dig_congr {i a b : ℕ} (h : a % 3 ^ (i + 1) = b % 3 ^ (i + 1)) : dig i a = dig i b := by
  have key : ∀ c : ℕ, dig i c = c % 3 ^ (i + 1) / 3 ^ i := by
    intro c
    unfold dig
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [key a, key b, h]

theorem dig_congr_le {i n a b : ℕ} (hin : i < n) (h : a % 3 ^ n = b % 3 ^ n) :
    dig i a = dig i b :=
  dig_congr (Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) h)

theorem mem_of_dig : ∀ (i n : ℕ), dig i n = 2 → 2 ∈ Nat.digits 3 n := by
  intro i
  induction i with
  | zero =>
    intro n h
    have h' : n % 3 = 2 := by simpa [dig] using h
    have hn : 0 < n := by omega
    rw [Nat.digits_def' (by norm_num) hn, h']
    exact List.mem_cons_self
  | succ i ih =>
    intro n h
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at h
        simp [dig] at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hn]
    apply List.mem_cons_of_mem
    apply ih
    unfold dig at h ⊢
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

theorem nz_div0 (q : ℕ) : nz q ≤ nz (3 * q) := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    simp [nz]
  · have h3 : 0 < 3 * q := by omega
    have e1 : 3 * q % 3 = 0 := by omega
    have e2 : 3 * q / 3 = q := by omega
    unfold nz
    rw [Nat.digits_def' (by norm_num) h3, e1, e2]
    simp

theorem nz_div1 (q c : ℕ) (hc : c = 1 ∨ c = 2) : nz q + 1 ≤ nz (3 * q + c) := by
  have h3 : 0 < 3 * q + c := by omega
  have e1 : (3 * q + c) % 3 = c := by omega
  have e2 : (3 * q + c) / 3 = q := by omega
  unfold nz
  rw [Nat.digits_def' (by norm_num) h3, e1, e2]
  rcases hc with rfl | rfl <;> simp

theorem exU : ∀ k : ℕ, ∃ U : ℕ, 4 ^ 3 ^ k = 1 + 3 ^ (k + 1) * U := by
  intro k
  induction k with
  | zero => exact ⟨1, by norm_num⟩
  | succ k ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨U + 3 ^ (k + 1) * (U ^ 2 + 3 ^ k * U ^ 3), ?_⟩
    have h3 : 4 ^ 3 ^ (k + 1) = (4 ^ 3 ^ k) ^ 3 := by
      rw [pow_succ 3 k, pow_mul]
    rw [h3, hU]
    ring

theorem exU_congr (K U0 : ℕ) (h0 : 4 ^ 3 ^ K = 1 + 3 ^ (K + 1) * U0) :
    ∀ d : ℕ, ∃ U : ℕ, 4 ^ 3 ^ (K + d) = 1 + 3 ^ (K + d + 1) * U ∧
      U % 3 ^ (K + 1) = U0 % 3 ^ (K + 1) := by
  intro d
  induction d with
  | zero => exact ⟨U0, h0, rfl⟩
  | succ d ih =>
    obtain ⟨U, hU, hc⟩ := ih
    refine ⟨U + 3 ^ (K + d + 1) * (U ^ 2 + 3 ^ (K + d) * U ^ 3), ?_, ?_⟩
    · have h3 : 4 ^ 3 ^ (K + (d + 1)) = (4 ^ 3 ^ (K + d)) ^ 3 := by
        rw [show K + (d + 1) = K + d + 1 from rfl, pow_succ 3 (K + d), pow_mul]
      rw [h3, hU]
      ring
    · rw [← hc]
      have e : 3 ^ (K + d + 1) * (U ^ 2 + 3 ^ (K + d) * U ^ 3) =
          3 ^ (K + 1) * (3 ^ d * (U ^ 2 + 3 ^ (K + d) * U ^ 3)) := by ring
      rw [e, Nat.add_mul_mod_self_left]

theorem one_lt_three_pow (j : ℕ) : 1 < 3 ^ (j + 1) := by
  have h : 0 < 3 ^ j := by positivity
  rw [pow_succ]
  omega

theorem four_pow_mod (j : ℕ) : 4 ^ 3 ^ j % 3 ^ (j + 1) = 1 := by
  obtain ⟨U, hU⟩ := exU j
  rw [hU, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (one_lt_three_pow j)

theorem lowdig (j r t : ℕ) : 4 ^ (r + 3 ^ j * t) % 3 ^ (j + 1) = 4 ^ r % 3 ^ (j + 1) := by
  have h1 : (4 ^ 3 ^ j) ^ t % 3 ^ (j + 1) = 1 := by
    rw [Nat.pow_mod, four_pow_mod, one_pow]
    exact Nat.mod_eq_of_lt (one_lt_three_pow j)
  rw [pow_add 4 r (3 ^ j * t), pow_mul 4 (3 ^ j) t, Nat.mul_mod, h1, mul_one, Nat.mod_mod]

/-- The search. A node `(j, r, s)` stands for all exponents `r + 3 ^ j * m'` where `m'` has at
most `s` nonzero ternary digits; `x = 4 ^ r % N`, `y = 4 ^ 3 ^ j % N`, `p = 3 ^ j`. -/
def chk (N : ℕ) (E : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, j, r, s, x, _, p => (x / p % 3 == 2) || E j r s
  | f + 1, j, r, s, x, y, p =>
    (x / p % 3 == 2) || E j r s ||
      (chk N E f (j + 1) r s x (y * y % N * y % N) (3 * p) &&
        (s == 0 ||
          (chk N E f (j + 1) (r + p) (s - 1) (x * y % N) (y * y % N * y % N) (3 * p) &&
            chk N E f (j + 1) (r + 2 * p) (s - 1) (x * y % N * y % N) (y * y % N * y % N)
              (3 * p))))

theorem dig_node (L j r x m' : ℕ) (hj : j ≤ L) (hx : x = 4 ^ r % 3 ^ (L + 1))
    (h : x / 3 ^ j % 3 = 2) : dig j (4 ^ (r + 3 ^ j * m')) = 2 := by
  subst hx
  have h2 : dig j (4 ^ r % 3 ^ (L + 1)) = dig j (4 ^ r) :=
    dig_congr_le (n := L + 1) (by omega) (Nat.mod_mod _ _)
  have h3 : dig j (4 ^ (r + 3 ^ j * m')) = dig j (4 ^ r) := dig_congr (lowdig j r m')
  rw [h3, ← h2]
  exact h

theorem cube_mod (a N : ℕ) : a % N * (a % N) % N * (a % N) % N = a * a * a % N := by
  rw [← Nat.mul_mod a a N, ← Nat.mul_mod (a * a) a N]

theorem cube_pow (j : ℕ) : 4 ^ 3 ^ (j + 1) = 4 ^ 3 ^ j * 4 ^ 3 ^ j * 4 ^ 3 ^ j := by
  rw [pow_succ 3 j, pow_mul]
  ring

theorem chk_sound (L : ℕ) (E : ℕ → ℕ → ℕ → Bool) :
    ∀ f j r s x y p : ℕ, f + j = L → p = 3 ^ j → x = 4 ^ r % 3 ^ (L + 1) →
      y = 4 ^ 3 ^ j % 3 ^ (L + 1) →
      chk (3 ^ (L + 1)) E f j r s x y p = true →
      ∀ m' : ℕ, nz m' ≤ s →
        (∃ i, i ≤ L ∧ dig i (4 ^ (r + 3 ^ j * m')) = 2) ∨
        (∃ j' r' s' m'', E j' r' s' = true ∧ nz m'' ≤ s' ∧
          r + 3 ^ j * m' = r' + 3 ^ j' * m'') := by
  intro f
  induction f with
  | zero =>
    intro j r s x y p hf hp hx hy h m' hm
    subst hp
    simp only [chk, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inl ⟨j, by omega, dig_node L j r x m' (by omega) hx h⟩
    · exact Or.inr ⟨j, r, s, m', h, hm, rfl⟩
  | succ f ih =>
    intro j r s x y p hf hp hx hy h m' hm
    subst hp
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | ⟨h1, h2⟩
    · exact Or.inl ⟨j, by omega, dig_node L j r x m' (by omega) hx h⟩
    · exact Or.inr ⟨j, r, s, m', h, hm, rfl⟩
    · have hp1 : 3 * 3 ^ j = 3 ^ (j + 1) := by ring
      have hy1 : y * y % 3 ^ (L + 1) * y % 3 ^ (L + 1) = 4 ^ 3 ^ (j + 1) % 3 ^ (L + 1) := by
        rw [hy, cube_pow j]
        exact cube_mod _ _
      obtain ⟨q, hq⟩ : ∃ q, m' = 3 * q ∨ m' = 3 * q + 1 ∨ m' = 3 * q + 2 :=
        ⟨m' / 3, by omega⟩
      rcases hq with rfl | rfl | rfl
      · have e : r + 3 ^ j * (3 * q) = r + 3 ^ (j + 1) * q := by ring
        rw [e]
        exact ih (j + 1) r s x _ _ (by omega) hp1 hx hy1 h1 q ((nz_div0 q).trans hm)
      · have hs := nz_div1 q 1 (Or.inl rfl)
        have h2' := h2.resolve_left (by omega)
        have e : r + 3 ^ j * (3 * q + 1) = (r + 3 ^ j) + 3 ^ (j + 1) * q := by ring
        have hx1 : x * y % 3 ^ (L + 1) = 4 ^ (r + 3 ^ j) % 3 ^ (L + 1) := by
          rw [hx, hy, pow_add 4 r (3 ^ j)]
          exact (Nat.mul_mod _ _ _).symm
        rw [e]
        exact ih (j + 1) (r + 3 ^ j) (s - 1) _ _ _ (by omega) hp1 hx1 hy1 h2'.1 q (by omega)
      · have hs := nz_div1 q 2 (Or.inr rfl)
        have h2' := h2.resolve_left (by omega)
        have e : r + 3 ^ j * (3 * q + 2) = (r + 2 * 3 ^ j) + 3 ^ (j + 1) * q := by ring
        have e2 : 4 ^ (r + 2 * 3 ^ j) = 4 ^ r * 4 ^ 3 ^ j * 4 ^ 3 ^ j := by
          rw [two_mul, ← add_assoc, pow_add 4 (r + 3 ^ j) (3 ^ j), pow_add 4 r (3 ^ j)]
        have hx2 : x * y % 3 ^ (L + 1) * y % 3 ^ (L + 1) =
            4 ^ (r + 2 * 3 ^ j) % 3 ^ (L + 1) := by
          rw [hx, hy, e2, Nat.mul_mod (4 ^ r * 4 ^ 3 ^ j) (4 ^ 3 ^ j) _,
            Nat.mul_mod (4 ^ r) (4 ^ 3 ^ j) _]
        rw [e]
        exact ih (j + 1) (r + 2 * 3 ^ j) (s - 1) _ _ _ (by omega) hp1 hx2 hy1 h2'.2 q
          (by omega)

def E1 (j r s : ℕ) : Bool :=
  (j == 50) && ((r == 0 && s == 6) || ((r == 1 && s == 5) || (r == 4 && s == 4)))

def E2 (r0 j r _s : ℕ) : Bool := (j == 51) && (r == r0)

def adv (N : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | k + 1, y => adv N k (y * y % N * y % N)

theorem adv_spec (N : ℕ) : ∀ k j y : ℕ, y = 4 ^ 3 ^ j % N → adv N k y = 4 ^ 3 ^ (j + k) % N := by
  intro k
  induction k with
  | zero =>
    intro j y hy
    exact hy
  | succ k ih =>
    intro j y hy
    have h1 : y * y % N * y % N = 4 ^ 3 ^ (j + 1) % N := by
      rw [hy, cube_pow j]
      exact cube_mod _ _
    have h2 := ih (j + 1) _ h1
    rw [show j + (k + 1) = j + 1 + k by omega]
    exact h2

set_option maxRecDepth 100000 in
theorem main_chk : chk (3 ^ (101 + 1)) E1 101 0 0 6 1 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem q0_chk :
    chk (3 ^ (101 + 1)) (E2 0) 51 50 0 6 1 (adv (3 ^ (101 + 1)) 50 4) (3 ^ 50) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem q1_chk :
    chk (3 ^ (101 + 1)) (E2 1) 51 50 1 5 4 (adv (3 ^ (101 + 1)) 50 4) (3 ^ 50) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem q4_chk :
    chk (3 ^ (101 + 1)) (E2 4) 51 50 4 4 256 (adv (3 ^ (101 + 1)) 50 4) (3 ^ 50) = true := by
  decide +kernel

theorem main_sound (m : ℕ) (hm : nz m ≤ 6) :
    (∃ i, dig i (4 ^ m) = 2) ∨
    ∃ r s m', ((r = 0 ∧ s = 6) ∨ ((r = 1 ∧ s = 5) ∨ (r = 4 ∧ s = 4))) ∧ nz m' ≤ s ∧
      m = r + 3 ^ 50 * m' := by
  have h := chk_sound 101 E1 101 0 0 6 1 4 1 rfl (by norm_num) (by norm_num) (by norm_num)
    main_chk m hm
  have e : 0 + 3 ^ 0 * m = m := by simp
  rw [e] at h
  rcases h with ⟨i, _, hi⟩ | ⟨j', r', s', m'', hE, hn, he⟩
  · exact Or.inl ⟨i, hi⟩
  · simp only [E1, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hE
    obtain ⟨rfl, hrs⟩ := hE
    exact Or.inr ⟨r', s', m'', hrs, hn, he⟩

theorem q_sound (r0 s0 x0 : ℕ) (hx : x0 = 4 ^ r0 % 3 ^ (101 + 1))
    (h : chk (3 ^ (101 + 1)) (E2 r0) 51 50 r0 s0 x0 (adv (3 ^ (101 + 1)) 50 4) (3 ^ 50) = true)
    (t : ℕ) (ht : nz t ≤ s0) (h3 : t % 3 ≠ 0) :
    ∃ i, i ≤ 101 ∧ dig i (4 ^ (r0 + 3 ^ 50 * t)) = 2 := by
  have hy : adv (3 ^ (101 + 1)) 50 4 = 4 ^ 3 ^ 50 % 3 ^ (101 + 1) := by
    have hy0 := adv_spec (3 ^ (101 + 1)) 50 0 4 (by norm_num)
    rw [Nat.zero_add] at hy0
    exact hy0
  rcases chk_sound 101 (E2 r0) 51 50 r0 s0 x0 _ _ rfl rfl hx hy h t ht with
    h' | ⟨j', r', s', m'', hE, _, he⟩
  · exact h'
  · exfalso
    simp only [E2, Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨hj', hr'⟩ := hE
    subst hj'
    subst hr'
    have h1 : 3 ^ 50 * t = 3 ^ 51 * m'' := Nat.add_left_cancel he
    have h2 : (3 : ℕ) ^ 51 = 3 ^ 50 * 3 := by norm_num
    rw [h2, mul_assoc] at h1
    have h4 : t = 3 * m'' := Nat.eq_of_mul_eq_mul_left (by positivity) h1
    exact h3 (by rw [h4]; exact Nat.mul_mod_right 3 m'')

theorem binom2 (q U : ℕ) : ∀ t : ℕ, ∃ Z : ℕ, (1 + q * U) ^ t = 1 + q * (t * U) + q * q * Z := by
  intro t
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨Z + t * U * U + q * U * Z, ?_⟩
    rw [pow_succ, hZ]
    ring

theorem lin (k r t U i : ℕ) (hU : 4 ^ 3 ^ k = 1 + 3 ^ (k + 1) * U) (hr : 4 ^ r < 3 ^ (k + 1))
    (hi : i ≤ k) : dig (k + 1 + i) (4 ^ (r + 3 ^ k * t)) = dig i (4 ^ r * t * U) := by
  obtain ⟨Z, hZ⟩ := binom2 (3 ^ (k + 1)) U t
  have h4 : 4 ^ (r + 3 ^ k * t) =
      4 ^ r + 3 ^ (k + 1) * (4 ^ r * t * U + 3 ^ (k + 1) * (4 ^ r * Z)) := by
    rw [pow_add 4 r (3 ^ k * t), pow_mul 4 (3 ^ k) t, hU, hZ]
    ring
  have e1 : (4 ^ r + 3 ^ (k + 1) * (4 ^ r * t * U + 3 ^ (k + 1) * (4 ^ r * Z))) /
      3 ^ (k + 1 + i) = (4 ^ r * t * U + 3 ^ (k + 1) * (4 ^ r * Z)) / 3 ^ i := by
    rw [pow_add 3 (k + 1) i, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (show 0 < 3 ^ (k + 1) by positivity), Nat.div_eq_of_lt hr,
      zero_add]
  have e2 : dig (k + 1 + i) (4 ^ (r + 3 ^ k * t)) =
      dig i (4 ^ r * t * U + 3 ^ (k + 1) * (4 ^ r * Z)) := by
    unfold dig
    rw [h4, e1]
  rw [e2]
  exact dig_congr_le (n := k + 1) (by omega) (Nat.add_mul_mod_self_left _ _ _)

theorem transfer (K r t d i : ℕ) (hr : 4 ^ r < 3 ^ (K + 1)) (hi : i ≤ K) :
    dig (K + d + 1 + i) (4 ^ (r + 3 ^ (K + d) * t)) = dig (K + 1 + i) (4 ^ (r + 3 ^ K * t)) := by
  obtain ⟨U0, h0⟩ := exU K
  obtain ⟨U, hU, hc⟩ := exU_congr K U0 h0 d
  have hr' : 4 ^ r < 3 ^ (K + d + 1) :=
    lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [lin (K + d) r t U i hU hr' (by omega), lin K r t U0 i h0 hr hi]
  exact dig_congr_le (n := K + 1) (by omega) (Nat.ModEq.mul_left _ hc)

theorem zero_run (r s : ℕ) (hr : 4 ^ r < 3 ^ (50 + 1))
    (Q : ∀ t : ℕ, nz t ≤ s → t % 3 ≠ 0 → ∃ i, i ≤ 101 ∧ dig i (4 ^ (r + 3 ^ 50 * t)) = 2) :
    ∀ m' : ℕ, m' ≠ 0 → nz m' ≤ s → ∀ d : ℕ, ∃ i, dig i (4 ^ (r + 3 ^ (50 + d) * m')) = 2 := by
  intro m'
  induction m' using Nat.strong_induction_on with
  | _ m' ih =>
    intro hm0 hnz d
    by_cases h3 : m' % 3 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, m' = 3 * q := ⟨m' / 3, by omega⟩
      have h := ih q (by omega) (by omega) ((nz_div0 q).trans hnz) (d + 1)
      have e : r + 3 ^ (50 + d) * (3 * q) = r + 3 ^ (50 + (d + 1)) * q := by ring
      rw [e]
      exact h
    · obtain ⟨i, hi, hd⟩ := Q m' hnz h3
      by_cases hlow : i ≤ 50
      · refine ⟨i, ?_⟩
        have a1 := dig_congr_le (i := i) (n := 50 + d + 1) (by omega) (lowdig (50 + d) r m')
        have a2 := dig_congr_le (i := i) (n := 50 + 1) (by omega) (lowdig 50 r m')
        rw [a1, ← a2]
        exact hd
      · obtain ⟨i', rfl⟩ : ∃ i', i = 50 + 1 + i' := ⟨i - 51, by omega⟩
        refine ⟨50 + d + 1 + i', ?_⟩
        rw [transfer 50 r m' d i' hr (by omega)]
        exact hd

theorem sparse (m : ℕ) (hm : nz m ≤ 6) (hb : ¬ ∃ i, dig i (4 ^ m) = 2) :
    m = 0 ∨ m = 1 ∨ m = 4 := by
  rcases main_sound m hm with h | ⟨r, s, m', hrs, hn, he⟩
  · exact absurd h hb
  · by_cases h0 : m' = 0
    · subst h0
      rcases hrs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [he]
    · exfalso
      apply hb
      rw [he]
      rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact zero_run 0 6 (by norm_num) (q_sound 0 6 1 (by norm_num) q0_chk) m' h0 hn 0
      · exact zero_run 1 5 (by norm_num) (q_sound 1 5 4 (by norm_num) q1_chk) m' h0 hn 0
      · exact zero_run 4 4 (by norm_num) (q_sound 4 4 256 (by norm_num) q4_chk) m' h0 hn 0

theorem repunit_big (m d : ℕ) (hj : 2 * m + 1 = 3 ^ (4 + d)) : ∃ i, dig i (4 ^ m) = 2 := by
  have h0 : 4 ^ 3 ^ 4 = 1 + 3 ^ (4 + 1) * ((4 ^ 3 ^ 4 - 1) / 3 ^ (4 + 1)) := by decide +kernel
  obtain ⟨U, hU, hc⟩ := exU_congr 4 _ h0 d
  have hX : (2 * 4 ^ m) * (2 * 4 ^ m) = 1 + 3 ^ (4 + d + 1) * U := by
    rw [← hU, ← hj, pow_succ, pow_mul']
    ring
  obtain ⟨X, hXdef⟩ : ∃ X, X = 2 * 4 ^ m := ⟨_, rfl⟩
  rw [← hXdef] at hX
  have hXmod : X % 3 = 2 := by
    have h1 : 4 ^ m % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have hq : 0 < 3 ^ (4 + d + 1) := by positivity
  have hfac : (X + 1) * (X - 1) = 3 ^ (4 + d + 1) * U := by
    have h1 : (X + 1) * (X - 1) + 1 = X * X := by
      obtain ⟨w, rfl⟩ : ∃ w, X = w + 1 := ⟨X - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    rw [hX] at h1
    exact Nat.add_right_cancel (h1.trans (Nat.add_comm _ _))
  have hcop3 : Nat.Coprime 3 (X - 1) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
  have hcop : Nat.Coprime (3 ^ (4 + d + 1)) (X - 1) := Nat.Coprime.pow_left _ hcop3
  have hdvd : 3 ^ (4 + d + 1) ∣ X + 1 := hcop.dvd_of_dvd_mul_right (Dvd.intro _ hfac.symm)
  obtain ⟨w, hw⟩ := hdvd
  have hq2 : 3 ^ (4 + d + 1) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hwodd : w % 2 = 1 := by
    have h1 : (X + 1) % 2 = 1 := by omega
    rw [hw, Nat.mul_mod, hq2] at h1
    omega
  obtain ⟨Y, hY⟩ : ∃ Y, w = 2 * Y + 1 := ⟨w / 2, by omega⟩
  subst hY
  have hkey : U + 2 + 4 * Y = 3 ^ (4 + d + 1) * ((2 * Y + 1) * (2 * Y + 1)) := by
    have h1 : (X + 1) * (X + 1) + 1 = X * X + 2 * (X + 1) := by ring
    rw [hw, hX] at h1
    have h2 : 3 ^ (4 + d + 1) * (U + 2 + 4 * Y) + 1 =
        3 ^ (4 + d + 1) * (3 ^ (4 + d + 1) * ((2 * Y + 1) * (2 * Y + 1))) + 1 := by
      calc 3 ^ (4 + d + 1) * (U + 2 + 4 * Y) + 1
          = 1 + 3 ^ (4 + d + 1) * U + 2 * (3 ^ (4 + d + 1) * (2 * Y + 1)) := by ring
        _ = 3 ^ (4 + d + 1) * (2 * Y + 1) * (3 ^ (4 + d + 1) * (2 * Y + 1)) + 1 := h1.symm
        _ = 3 ^ (4 + d + 1) * (3 ^ (4 + d + 1) * ((2 * Y + 1) * (2 * Y + 1))) + 1 := by ring
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h2)
  have hmod : (U + 2 + 4 * Y) % 3 ^ (4 + 1) = 0 := by
    have e : 3 ^ (4 + d + 1) * ((2 * Y + 1) * (2 * Y + 1)) =
        3 ^ (4 + 1) * (3 ^ d * ((2 * Y + 1) * (2 * Y + 1))) := by ring
    rw [hkey, e, Nat.mul_mod_right]
  have hY198 : Y % 3 ^ (4 + 1) = 198 := by
    have hc0 : ((4 ^ 3 ^ 4 - 1) / 3 ^ (4 + 1)) % 3 ^ (4 + 1) = 178 := by decide +kernel
    rw [hc0] at hc
    have e243 : (3 : ℕ) ^ (4 + 1) = 243 := by norm_num
    rw [e243] at hc hmod ⊢
    omega
  obtain ⟨h, hh⟩ : ∃ h, 3 ^ (4 + d + 1) = 2 * h + 1 := ⟨3 ^ (4 + d + 1) / 2, by omega⟩
  have h5 : 4 ^ m = h + 3 ^ (4 + d + 1) * Y := by
    have e : 3 ^ (4 + d + 1) * (2 * Y + 1) = 2 * (3 ^ (4 + d + 1) * Y) + 3 ^ (4 + d + 1) := by
      ring
    rw [e] at hw
    omega
  have hlt : h < 3 ^ (4 + d + 1) := by omega
  refine ⟨4 + d + 1 + 4, ?_⟩
  have e3 : dig (4 + d + 1 + 4) (4 ^ m) = dig 4 Y := by
    unfold dig
    rw [h5, pow_add 3 (4 + d + 1) 4, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hlt, zero_add]
  rw [e3, dig_congr (i := 4) (a := Y) (b := 198) (hY198.trans (by norm_num))]
  decide

theorem repunit (m j : ℕ) (hj : 2 * m + 1 = 3 ^ j) (hb : ¬ ∃ i, dig i (4 ^ m) = 2) :
    m = 0 ∨ m = 1 ∨ m = 4 := by
  by_cases h4 : j < 4
  · have e0 : (3 : ℕ) ^ 0 = 1 := by norm_num
    have e1 : (3 : ℕ) ^ 1 = 3 := by norm_num
    have e2 : (3 : ℕ) ^ 2 = 9 := by norm_num
    have e3 : (3 : ℕ) ^ 3 = 27 := by norm_num
    interval_cases j
    · rw [e0] at hj
      omega
    · rw [e1] at hj
      omega
    · rw [e2] at hj
      omega
    · exfalso
      apply hb
      rw [e3] at hj
      have h13 : m = 13 := by omega
      subst h13
      exact ⟨10, by decide +kernel⟩
  · exfalso
    apply hb
    obtain ⟨d, rfl⟩ : ∃ d, j = 4 + d := ⟨j - 4, by omega⟩
    exact repunit_big m d hj

end E406

theorem OMA.solution : OMA.R_Erdos406_erdos_406_R1.H1 := by
  unfold OMA.R_Erdos406_erdos_406_R1.H1
  intro m hm hg
  have hb : ¬ ∃ i, E406.dig i (4 ^ m) = 2 := by
    rintro ⟨i, hi⟩
    have h2 := hg (E406.mem_of_dig i _ hi)
    simp at h2
  rcases hm with hm | ⟨j, hj⟩
  · exact E406.sparse m hm hb
  · exact E406.repunit m j hj hb
