import OMAStatements.S_mo_221344
import Mathlib

/-!
`t_n → 0`, with the bound `ℓ_n ≤ 16 · 7^n`.

Bit model. Write `dep n a t` for the `n`-bit number obtained from `a` by filling the zero bits
of `a` (among bits `0, …, n-1`), from the lowest up, with the successive bits of `t`. Then
`x *_n y = dep n x (y - 1) + 1` on `{1, …, 2^n}` (`op_eq`), so with `a = x mod 2^n`, `b = y - 1`,
`c = z - 1` the self-distributive law reads

  `dep a (dep (b+1) c) = dep (dep a b + 1) (dep a c)`                                    (good)

and `ℓ_n = G n`, the number of `(a, b, c) ∈ [0, 2^n)³` satisfying it.

Splitting off the lowest bits of `a` and `b`:
* `a` odd: (good) at level `n+1` for `(2a'+1, b, c)` is (good) at level `n` for `(a', b, c)`;
* `a = 2a'`, `b = 2b'+1`: it is (good) at level `n` for `(a', b', c/2)`;
* `a = 2a'`, `b = 2b'`: it is `dep a' (dep b' c) = dep (dep a' b') (dep (2a') c)`.
So `G (n+1) = 6 G n + Q n`. In the last case the composition law
`dep (dep a b) w = dep a (dep_{z(a)} b w)` (`z(a)` = number of zero bits of `a`) forces
`c ≡ dep (2a') c (mod 2^k)`, `k = z(b')` counted in the low `z(a')` bits of `b'`. Above the
lowest set bit of `a'`, each of these bits of `c` is a function of the lower bits, which gives
`Q n ≤ 16 · 7^n` after summing over `a'` and `b'`. Hence `G n ≤ 16 · 7^n`.
-/

namespace OMA.P_mo_221344

open OMA.S_mo_221344 Finset

/-- Fill the zero bits of `a` among the low `n` bits with the bits of `t`, lowest first. -/
def dep : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, t =>
    if a % 2 = 1 then 2 * dep n (a / 2) t + 1 else 2 * dep n (a / 2) (t / 2) + t % 2

/-- Number of zero bits of `a` among the low `n` bits. -/
def z : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => if a % 2 = 1 then z n (a / 2) else z n (a / 2) + 1

/-- Position of the lowest set bit of `a` among the low `n` bits (`n` if there is none). -/
def low : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => if a % 2 = 1 then 0 else low n (a / 2) + 1

lemma dep_succ (n a t : ℕ) : dep (n + 1) a t =
    if a % 2 = 1 then 2 * dep n (a / 2) t + 1 else 2 * dep n (a / 2) (t / 2) + t % 2 := rfl

lemma z_succ (n a : ℕ) : z (n + 1) a = if a % 2 = 1 then z n (a / 2) else z n (a / 2) + 1 := rfl

lemma low_succ (n a : ℕ) : low (n + 1) a = if a % 2 = 1 then 0 else low n (a / 2) + 1 := rfl

/-- `(2X + r) mod 2P = 2 (X mod P) + r` for a bit `r`. -/
lemma two_mul_add_mod (X r P : ℕ) (hr : r < 2) (hP : 0 < P) :
    (2 * X + r) % (2 * P) = 2 * (X % P) + r := by
  have h := Nat.div_add_mod X P
  have hs : X % P < P := Nat.mod_lt _ hP
  have : 2 * X + r = (2 * (X % P) + r) + (2 * P) * (X / P) := by
    nth_rewrite 1 [← h]; ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma mod_two_mul (t P : ℕ) (hP : 0 < P) : t % (2 * P) = 2 * ((t / 2) % P) + t % 2 := by
  have h := two_mul_add_mod (t / 2) (t % 2) P (Nat.mod_lt _ (by norm_num)) hP
  rwa [Nat.div_add_mod] at h

lemma pow_succ_two (k : ℕ) : 2 ^ (k + 1) = 2 * 2 ^ k := by ring

lemma dep_lt (n a t : ℕ) : dep n a t < 2 ^ n := by
  induction n generalizing a t with
  | zero => simp [dep]
  | succ n ih =>
    rw [dep_succ, pow_succ_two]
    have h1 := ih (a / 2) t
    have h2 := ih (a / 2) (t / 2)
    have : t % 2 < 2 := Nat.mod_lt _ (by norm_num)
    split_ifs <;> omega

lemma z_le (n a : ℕ) : z n a ≤ n := by
  induction n generalizing a with
  | zero => simp [z]
  | succ n ih =>
    rw [z_succ]; have := ih (a / 2); split_ifs <;> omega

/-- Truncation is a homomorphism: the low `m` bits of `dep n a t` are `dep m a t`. -/
lemma dep_mod (m n a t : ℕ) (h : m ≤ n) : dep n a t % 2 ^ m = dep m a t := by
  induction m generalizing n a t with
  | zero => simp [dep, Nat.mod_one]
  | succ m ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [dep_succ, dep_succ, pow_succ_two]
    have hP : 0 < 2 ^ m := by positivity
    split_ifs
    · rw [two_mul_add_mod _ _ _ (by norm_num) hP, ih n _ _ (by omega)]
    · rw [two_mul_add_mod _ _ _ (Nat.mod_lt _ (by norm_num)) hP, ih n _ _ (by omega)]

lemma dep_congr (n a t s : ℕ) (h : t % 2 ^ z n a = s % 2 ^ z n a) : dep n a t = dep n a s := by
  induction n generalizing a t s with
  | zero => simp [dep]
  | succ n ih =>
    rw [z_succ] at h
    rw [dep_succ, dep_succ]
    split_ifs with ha
    · rw [if_pos ha] at h; rw [ih _ _ _ h]
    · rw [if_neg ha, pow_succ_two, mod_two_mul _ _ (by positivity),
        mod_two_mul s _ (by positivity)] at h
      have h1 : t % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h2 : s % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have e1 : (t / 2) % 2 ^ z n (a / 2) = (s / 2) % 2 ^ z n (a / 2) := by omega
      have e2 : t % 2 = s % 2 := by omega
      rw [ih _ _ _ e1, e2]

lemma dep_inj (n a t s : ℕ) (h : dep n a t = dep n a s) : t % 2 ^ z n a = s % 2 ^ z n a := by
  induction n generalizing a t s with
  | zero => simp [z, Nat.mod_one]
  | succ n ih =>
    rw [z_succ]
    rw [dep_succ, dep_succ] at h
    split_ifs at h ⊢ with ha
    · exact ih _ _ _ (by omega)
    · have h1 : t % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h2 : s % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have e := ih (a / 2) (t / 2) (s / 2) (by omega)
      rw [pow_succ_two, mod_two_mul _ _ (by positivity), mod_two_mul s _ (by positivity), e]
      omega

lemma dep_mod_a (n a t : ℕ) : dep n (a % 2 ^ n) t = dep n a t := by
  induction n generalizing a t with
  | zero => simp [dep]
  | succ n ih =>
    rw [dep_succ, dep_succ, pow_succ_two, mod_two_mul _ _ (by positivity)]
    have h1 : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have e1 : (2 * (a / 2 % 2 ^ n) + a % 2) % 2 = a % 2 := by omega
    have e2 : (2 * (a / 2 % 2 ^ n) + a % 2) / 2 = a / 2 % 2 ^ n := by omega
    rw [e1, e2, ih, ih]

lemma dep_add_pow_a (n a t : ℕ) : dep n (a + 2 ^ n) t = dep n a t := by
  rw [← dep_mod_a, Nat.add_mod_right, dep_mod_a]

lemma mod_add_pow (t k n : ℕ) (h : k ≤ n) : (t + 2 ^ n) % 2 ^ k = t % 2 ^ k := by
  have : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add]; congr 1; omega
  rw [this, Nat.add_mul_mod_self_left]

lemma dep_add_pow_t (n a t : ℕ) : dep n a (t + 2 ^ n) = dep n a t :=
  dep_congr _ _ _ _ (mod_add_pow _ _ _ (z_le n a))

lemma dep_zero_t (n a : ℕ) : dep n a 0 = a % 2 ^ n := by
  induction n generalizing a with
  | zero => simp [dep, Nat.mod_one]
  | succ n ih =>
    rw [dep_succ, pow_succ_two, mod_two_mul _ _ (by positivity), ih]
    split_ifs <;> omega

lemma dep_zero_a (n t : ℕ) : dep n 0 t = t % 2 ^ n := by
  induction n generalizing t with
  | zero => simp [dep, Nat.mod_one]
  | succ n ih =>
    rw [dep_succ, pow_succ_two, mod_two_mul _ _ (by positivity)]
    simp [ih]

lemma z_lt (n a : ℕ) (h : a % 2 ^ n ≠ 0) : z n a < n := by
  induction n generalizing a with
  | zero => simp [Nat.mod_one] at h
  | succ n ih =>
    rw [z_succ]
    split_ifs with ha
    · have := z_le n (a / 2); omega
    · rw [pow_succ_two, mod_two_mul _ _ (by positivity)] at h
      have : a / 2 % 2 ^ n ≠ 0 := by omega
      have := ih _ this; omega

lemma div_pow_succ (a n : ℕ) : a / 2 ^ (n + 1) = a / 2 / 2 ^ n := by
  rw [Nat.div_div_eq_div_mul, pow_succ_two]

/-- The top bit of `dep (n+1) a t`. -/
lemma dep_top (n a t : ℕ) : dep (n + 1) a t =
    dep n a t + 2 ^ n * (if a / 2 ^ n % 2 = 1 then 1 else t / 2 ^ z n a % 2) := by
  induction n generalizing a t with
  | zero => simp [dep, z]
  | succ n ih =>
    rw [dep_succ (n + 1) a t, dep_succ n a t, z_succ n a, div_pow_succ a]
    by_cases ha : a % 2 = 1
    · simp only [ha, if_true]
      rw [ih]; ring
    · simp only [ha, if_false]
      rw [ih, div_pow_succ t]; ring

lemma z_top (n a : ℕ) : z (n + 1) a = z n a + (if a / 2 ^ n % 2 = 1 then 0 else 1) := by
  induction n generalizing a with
  | zero => simp [z]
  | succ n ih =>
    rw [z_succ (n + 1) a, z_succ n a, ih (a / 2), div_pow_succ a]
    split_ifs <;> omega

lemma dep_allones (n a : ℕ) : dep n a (2 ^ z n a - 1) = 2 ^ n - 1 := by
  induction n generalizing a with
  | zero => simp [dep]
  | succ n ih =>
    rw [dep_succ, z_succ]
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    split_ifs with ha
    · rw [ih, pow_succ_two]; omega
    · have hq : 1 ≤ 2 ^ z n (a / 2) := Nat.one_le_two_pow
      have e1 : (2 ^ (z n (a / 2) + 1) - 1) / 2 = 2 ^ z n (a / 2) - 1 := by
        rw [pow_succ_two]; omega
      have e2 : (2 ^ (z n (a / 2) + 1) - 1) % 2 = 1 := by rw [pow_succ_two]; omega
      rw [e1, e2, ih, pow_succ_two]; omega

lemma dep_eq_allones_iff (n a t : ℕ) :
    dep n a t = 2 ^ n - 1 ↔ t % 2 ^ z n a = 2 ^ z n a - 1 := by
  have hq : 1 ≤ 2 ^ z n a := Nat.one_le_two_pow
  have hm : (2 ^ z n a - 1) % 2 ^ z n a = 2 ^ z n a - 1 := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h
    rw [← dep_allones n a] at h
    rw [dep_inj _ _ _ _ h, hm]
  · intro h
    rw [← dep_allones n a]
    exact dep_congr _ _ _ _ (by rw [h, hm])

/-- Adding one changes bit `k` exactly when the low `k` bits are all ones. -/
lemma carry (t k : ℕ) :
    (t + 1) / 2 ^ k % 2 = t / 2 ^ k % 2 ↔ t % 2 ^ k ≠ 2 ^ k - 1 := by
  set P := 2 ^ k with hP
  have hP0 : 0 < P := by positivity
  have ht := Nat.div_add_mod t P
  have hr : t % P < P := Nat.mod_lt _ hP0
  set q := t / P
  set r := t % P
  have e : t + 1 = (r + 1) + P * q := by omega
  rw [e, Nat.add_mul_div_left _ _ hP0]
  rcases Nat.lt_or_ge (r + 1) P with h | h
  · rw [Nat.div_eq_of_lt h]; omega
  · have : r + 1 = P := by omega
    rw [this, Nat.div_self hP0]; omega

/-- Composition law for deposits. -/
lemma dep_comp (n a b w : ℕ) : dep n (dep n a b) w = dep n a (dep (z n a) b w) := by
  induction n generalizing a b w with
  | zero => simp [dep]
  | succ n ih =>
    rw [z_succ]
    by_cases ha : a % 2 = 1
    · rw [if_pos ha, dep_succ n a b, if_pos ha, dep_succ, dep_succ n a, if_pos ha]
      have e1 : (2 * dep n (a / 2) b + 1) % 2 = 1 := by omega
      have e2 : (2 * dep n (a / 2) b + 1) / 2 = dep n (a / 2) b := by omega
      rw [if_pos e1, e2, ih]
    · rw [if_neg ha, dep_succ n a b, if_neg ha, dep_succ (z n (a / 2)) b w, dep_succ n a, if_neg ha,
        dep_succ n (2 * dep n (a / 2) (b / 2) + b % 2) w]
      have hb : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have e2 : (2 * dep n (a / 2) (b / 2) + b % 2) / 2 = dep n (a / 2) (b / 2) := by omega
      by_cases hb1 : b % 2 = 1
      · have e1 : (2 * dep n (a / 2) (b / 2) + b % 2) % 2 = 1 := by omega
        have e3 : (2 * dep (z n (a / 2)) (b / 2) w + 1) / 2 = dep (z n (a / 2)) (b / 2) w := by omega
        have e4 : (2 * dep (z n (a / 2)) (b / 2) w + 1) % 2 = 1 := by omega
        rw [if_pos e1, e2, if_pos hb1, e3, e4, ih]
      · have hw : w % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have e1 : ¬ (2 * dep n (a / 2) (b / 2) + b % 2) % 2 = 1 := by omega
        have e3 : (2 * dep (z n (a / 2)) (b / 2) (w / 2) + w % 2) / 2 =
            dep (z n (a / 2)) (b / 2) (w / 2) := by omega
        have e4 : (2 * dep (z n (a / 2)) (b / 2) (w / 2) + w % 2) % 2 = w % 2 := by omega
        rw [if_neg e1, e2, if_neg hb1, e3, e4, ih]

lemma low_spec (n a : ℕ) (h : low n a < n) : a % 2 ^ (low n a + 1) ≠ 0 := by
  induction n generalizing a with
  | zero => simp [low] at h
  | succ n ih =>
    rw [low_succ] at h ⊢
    split_ifs with ha
    · simp; omega
    · rw [if_neg ha] at h
      have := ih (a / 2) (by omega)
      rw [pow_succ_two, mod_two_mul _ _ (by positivity)]; omega

lemma low_le (n a : ℕ) : low n a ≤ n := by
  induction n generalizing a with
  | zero => simp [low]
  | succ n ih => rw [low_succ]; have := ih (a / 2); split_ifs <;> omega

/-- The fake Laver table in the bit model: `x *_n y = dep n x (y - 1) + 1`. -/
theorem op_eq (n : ℕ) : ∀ x y, 1 ≤ x → x ≤ 2 ^ n → 1 ≤ y → y ≤ 2 ^ n →
    op n x y = dep n x (y - 1) + 1 := by
  induction n with
  | zero => intro x y _ _ _ _; rw [op.eq_1]; simp [dep]
  | succ n ih =>
    intro x y
    induction y using Nat.strong_induction_on with
    | _ y ihy =>
    intro hx1 hx2 hy1 hy2
    have hN : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ_two n
    have hh : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [op.eq_2]
    by_cases hxN : x = 2 ^ (n + 1)
    · rw [if_pos hxN, ← dep_mod_a, hxN, Nat.mod_self, dep_zero_a, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_neg hxN]
    by_cases hy1' : y ≤ 1
    · rw [if_pos hy1', show y - 1 = 0 by omega, dep_zero_t, Nat.mod_eq_of_lt (by omega)]
    rw [if_neg hy1']
    by_cases hxh : 2 ^ n < x
    · rw [if_pos hxh]
      have htop : x / 2 ^ n % 2 = 1 := by
        have : x / 2 ^ n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [this]
      have hsh : ∀ t, dep (n + 1) x t = dep n (x - 2 ^ n) t + 2 ^ n := by
        intro t
        rw [dep_top, if_pos htop, ← dep_add_pow_a n (x - 2 ^ n), Nat.sub_add_cancel (by omega)]
        ring
      by_cases hyh : y ≤ 2 ^ n
      · rw [if_pos hyh, ih (x - 2 ^ n) y (by omega) (by omega) hy1 hyh, hsh]; ring
      · rw [if_neg hyh, ih (x - 2 ^ n) (y - 2 ^ n) (by omega) (by omega) (by omega) (by omega), hsh,
          ← dep_add_pow_t n (x - 2 ^ n) (y - 2 ^ n - 1), show y - 2 ^ n - 1 + 2 ^ n = y - 1 by omega]
        ring
    rw [if_neg hxh]
    by_cases hyh : y ≤ 2 ^ n
    · rw [if_pos hyh, ihy (y - 1) (by omega) hx1 hx2 (by omega) (by omega),
        ih x y hx1 (by omega) hy1 hyh, show y - 1 - 1 = y - 2 by omega]
      by_cases hxe : x = 2 ^ n
      · have hsh : ∀ t, dep (n + 1) x t = t % 2 ^ n + 2 ^ n := by
          intro t
          have htop : x / 2 ^ n % 2 = 1 := by rw [hxe, Nat.div_self (by omega)]
          rw [dep_top, if_pos htop, hxe, ← dep_mod_a, Nat.mod_self, dep_zero_a]; ring
        have hd : dep n x (y - 1) = y - 1 := by
          rw [hxe, ← dep_mod_a, Nat.mod_self, dep_zero_a, Nat.mod_eq_of_lt (by omega)]
        rw [hsh, hsh, hd, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [if_neg (by omega)]; omega
      · have htop : x / 2 ^ n % 2 = 0 := by rw [Nat.div_eq_of_lt (by omega)]
        have hsh : ∀ t, dep (n + 1) x t = dep n x t + 2 ^ n * (t / 2 ^ z n x % 2) := by
          intro t; rw [dep_top, if_neg (by omega)]
        rw [hsh, hsh]
        have hc := carry (y - 2) (z n x)
        rw [show y - 2 + 1 = y - 1 by omega] at hc
        have ha := dep_eq_allones_iff n x (y - 2)
        have hD := dep_lt n x (y - 2)
        have hf : (y - 1) / 2 ^ z n x % 2 = (y - 2) / 2 ^ z n x % 2 ↔
            dep n x (y - 2) ≠ 2 ^ n - 1 := by rw [hc]; exact not_congr ha.symm
        have hb := Nat.mod_lt ((y - 2) / 2 ^ z n x) two_pos
        have hb' := Nat.mod_lt ((y - 1) / 2 ^ z n x) two_pos
        generalize (y - 2) / 2 ^ z n x % 2 = β at hf hb ⊢
        generalize (y - 1) / 2 ^ z n x % 2 = β' at hf hb' ⊢
        generalize dep n x (y - 2) = D at hf hD ⊢
        rw [hN]
        rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl <;>
          rcases (by omega : β' = 0 ∨ β' = 1) with rfl | rfl <;>
          simp only [mul_zero, mul_one, add_zero] <;> simp at hf <;> split_ifs <;> omega
    · rw [if_neg hyh, ihy (y - 2 ^ n) (by omega) hx1 hx2 (by omega) (by omega)]
      have hz : z (n + 1) x ≤ n := by
        have := z_lt (n + 1) x (by rw [Nat.mod_eq_of_lt (by omega)]; omega); omega
      rw [← dep_congr (n + 1) x (y - 2 ^ n - 1 + 2 ^ n) (y - 2 ^ n - 1) (mod_add_pow _ _ _ hz),
        show y - 2 ^ n - 1 + 2 ^ n = y - 1 by omega]

/-! ### Counting -/

/-- The self-distributive law in the bit model (`a = x`, `b = y - 1`, `c = z - 1`). -/
def good (n a b c : ℕ) : Prop := dep n a (dep n (b + 1) c) = dep n (dep n a b + 1) (dep n a c)

instance (n a b c : ℕ) : Decidable (good n a b c) := inferInstanceAs (Decidable (_ = _))

/-- The case `a = 2a'`, `b = 2b'` of `good (n+1)`. -/
def qgood (n a b c : ℕ) : Prop := dep n a (dep n b c) = dep n (dep n a b) (dep (n + 1) (2 * a) c)

instance (n a b c : ℕ) : Decidable (qgood n a b c) := inferInstanceAs (Decidable (_ = _))

def G (n : ℕ) : ℕ :=
  ∑ a ∈ range (2 ^ n), ∑ b ∈ range (2 ^ n), ∑ c ∈ range (2 ^ n), if good n a b c then 1 else 0

def Q (n : ℕ) : ℕ :=
  ∑ a ∈ range (2 ^ n), ∑ b ∈ range (2 ^ n), ∑ c ∈ range (2 ^ (n + 1)),
    if qgood n a b c then 1 else 0

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (P : ℕ) :
    ∑ i ∈ range (2 * P), f i = ∑ i ∈ range P, (f (2 * i) + f (2 * i + 1)) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [show 2 * (P + 1) = 2 * P + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma sum_range_periodic (f : ℕ → ℕ) (P : ℕ) (h : ∀ i, f (P + i) = f i) :
    ∑ i ∈ range (2 * P), f i = 2 * ∑ i ∈ range P, f i := by
  rw [two_mul, sum_range_add]; simp only [h]; ring

lemma dep_odd (n a t : ℕ) : dep (n + 1) (2 * a + 1) t = 2 * dep n a t + 1 := by
  rw [dep_succ, if_pos (by omega), show (2 * a + 1) / 2 = a by omega]

lemma dep_even (n a t : ℕ) : dep (n + 1) (2 * a) t = 2 * dep n a (t / 2) + t % 2 := by
  rw [dep_succ, if_neg (by omega), show 2 * a / 2 = a by omega]

lemma dep_trunc (n a b c : ℕ) : dep n a (dep (n + 1) b c) = dep n a (dep n b c) := by
  apply dep_congr
  have hd : 2 ^ z n a ∣ 2 ^ n := Nat.pow_dvd_pow 2 (z_le n a)
  rw [← Nat.mod_mod_of_dvd _ hd, dep_mod n (n + 1) b c (by omega)]

lemma good_odd (n a b c : ℕ) : good (n + 1) (2 * a + 1) b c ↔ good n a b c := by
  unfold good
  rw [dep_odd, dep_odd, dep_odd, dep_trunc, show 2 * dep n a b + 1 + 1 = 2 * (dep n a b + 1) by ring,
    dep_even, show (2 * dep n a c + 1) / 2 = dep n a c by omega,
    show (2 * dep n a c + 1) % 2 = 1 by omega]
  omega

lemma good_even_odd (n a b c : ℕ) : good (n + 1) (2 * a) (2 * b + 1) c ↔ good n a b (c / 2) := by
  unfold good
  have hc : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [show 2 * b + 1 + 1 = 2 * (b + 1) by ring, dep_even, dep_even, dep_even,
    show (2 * b + 1) / 2 = b by omega, show (2 * b + 1) % 2 = 1 by omega,
    show 2 * dep n a b + 1 + 1 = 2 * (dep n a b + 1) by ring, dep_even, dep_even,
    show (2 * dep n (b + 1) (c / 2) + c % 2) / 2 = dep n (b + 1) (c / 2) by omega,
    show (2 * dep n (b + 1) (c / 2) + c % 2) % 2 = c % 2 by omega,
    show (2 * dep n a (c / 2) + c % 2) / 2 = dep n a (c / 2) by omega,
    show (2 * dep n a (c / 2) + c % 2) % 2 = c % 2 by omega]
  omega

lemma good_even_even (n a b c : ℕ) : good (n + 1) (2 * a) (2 * b) c ↔ qgood n a b c := by
  unfold good qgood
  rw [dep_odd, dep_even, dep_even (t := 2 * b), show 2 * b / 2 = b by omega,
    show 2 * b % 2 = 0 by omega, add_zero, dep_odd,
    show (2 * dep n b c + 1) / 2 = dep n b c by omega, show (2 * dep n b c + 1) % 2 = 1 by omega]
  omega

lemma good_period_b (n a b c : ℕ) : good n a (2 ^ n + b) c ↔ good n a b c := by
  unfold good
  rw [add_comm (2 ^ n) b, dep_add_pow_t, show b + 2 ^ n + 1 = b + 1 + 2 ^ n by ring, dep_add_pow_a]

lemma good_period_c (n a b c : ℕ) : good n a b (2 ^ n + c) ↔ good n a b c := by
  unfold good
  rw [add_comm (2 ^ n) c, dep_add_pow_t, dep_add_pow_t]

lemma inner_odd (n a : ℕ) :
    ∑ b ∈ range (2 * 2 ^ n), ∑ c ∈ range (2 * 2 ^ n), (if good (n + 1) (2 * a + 1) b c then 1 else 0)
      = 4 * ∑ b ∈ range (2 ^ n), ∑ c ∈ range (2 ^ n), if good n a b c then 1 else 0 := by
  simp only [good_odd]
  rw [sum_range_periodic _ _ (fun i => by simp only [good_period_b])]
  rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl (fun b _ => ?_)
  exact sum_range_periodic _ _ (fun i => by simp only [good_period_c])

lemma inner_even (n a : ℕ) :
    ∑ b ∈ range (2 * 2 ^ n), ∑ c ∈ range (2 * 2 ^ n), (if good (n + 1) (2 * a) b c then 1 else 0)
      = 2 * (∑ b ∈ range (2 ^ n), ∑ c ∈ range (2 ^ n), if good n a b c then 1 else 0)
        + ∑ b ∈ range (2 ^ n), ∑ c ∈ range (2 * 2 ^ n), if qgood n a b c then 1 else 0 := by
  rw [sum_range_two_mul, sum_add_distrib, add_comm, mul_sum]
  congr 1
  · refine sum_congr rfl (fun b _ => ?_)
    simp only [good_even_odd]
    rw [sum_range_two_mul]
    simp only [show ∀ i, 2 * i / 2 = i from fun i => by omega,
      show ∀ i, (2 * i + 1) / 2 = i from fun i => by omega, ← two_mul, ← mul_sum]
  · refine sum_congr rfl (fun b _ => ?_)
    simp only [good_even_even]

lemma G_succ (n : ℕ) : G (n + 1) = 6 * G n + Q n := by
  unfold G Q
  rw [pow_succ_two, sum_range_two_mul]
  simp only [inner_odd, inner_even, sum_add_distrib, ← mul_sum]
  ring

/-! ### The case `a = 2a'`, `b = 2b'` -/

lemma qgood_imp (n a b c : ℕ) (h : qgood n a b c) :
    c % 2 ^ z (z n a) b = dep (n + 1) (2 * a) c % 2 ^ z (z n a) b := by
  unfold qgood at h
  rw [dep_comp] at h
  have h1 := dep_inj _ _ _ _ h
  rw [dep_mod _ n b c (z_le n a), Nat.mod_eq_of_lt (dep_lt _ b _)] at h1
  exact dep_inj _ _ _ _ h1

/-- Above the lowest set bit of `a`, the bits of a solution `c` of `c ≡ dep (2a) c` are
determined by the lower bits. -/
lemma card_S (a j k L : ℕ) (ha : a % 2 ^ (j + 1) ≠ 0) (hjk : j + 1 ≤ k) (hkL : k ≤ L) :
    ((range (2 ^ L)).filter (fun c => c % 2 ^ k = dep L (2 * a) c % 2 ^ k)).card
      ≤ 2 ^ (j + 1) * 2 ^ (L - k) := by
  have hL : 2 ^ (L - k) * 2 ^ k = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel hkL]
  calc _ ≤ (range (2 ^ (j + 1)) ×ˢ range (2 ^ (L - k))).card := by
        refine card_le_card_of_injOn (fun c => (c % 2 ^ (j + 1), c / 2 ^ k)) ?_ ?_
        · intro c hc
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hc
          simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
          refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
          rw [Nat.div_lt_iff_lt_mul (by positivity), hL]; exact hc.1
        · intro c hc c' hc' heq
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hc hc'
          simp only [Prod.mk.injEq] at heq
          have key : ∀ i, j + 1 ≤ i → i ≤ k → c % 2 ^ i = c' % 2 ^ i := by
            intro i hi
            induction i, hi using Nat.le_induction with
            | base => intro _; exact heq.1
            | succ i hji ih =>
              intro hik
              have hai : a % 2 ^ i ≠ 0 := by
                intro h0
                apply ha
                exact Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow 2 hji)
                  (Nat.dvd_of_mod_eq_zero h0))
              have hz : z (i + 1) (2 * a) ≤ i := by
                rw [z_succ, if_neg (by omega), show 2 * a / 2 = a by omega]
                have := z_lt i a hai; omega
              have e : ∀ d, d % 2 ^ k = dep L (2 * a) d % 2 ^ k →
                  d % 2 ^ (i + 1) = dep (i + 1) (2 * a) (d % 2 ^ i) := by
                intro d hd
                have hd1 : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hik
                rw [← Nat.mod_mod_of_dvd d hd1, hd, Nat.mod_mod_of_dvd _ hd1,
                  dep_mod _ _ _ _ (by omega)]
                apply dep_congr
                exact (Nat.mod_mod_of_dvd d (Nat.pow_dvd_pow 2 hz)).symm
              rw [e c hc.2, e c' hc'.2, ih (by omega)]
          have hk := key k hjk le_rfl
          rw [← Nat.mod_add_div c (2 ^ k), ← Nat.mod_add_div c' (2 ^ k), hk, heq.2]
    _ = 2 ^ (j + 1) * 2 ^ (L - k) := by simp [card_product]

lemma qcount (n a b : ℕ) :
    (((∑ c ∈ range (2 ^ (n + 1)), if qgood n a b c then 1 else 0 : ℕ)) : ℝ)
      ≤ 2 ^ (n + 1) * 2 ^ (low n a + 1) * (1 / 2 : ℝ) ^ z (z n a) b := by
  set k := z (z n a) b with hkdef
  have hk : k ≤ n := le_trans (z_le _ b) (z_le n a)
  rw [← card_filter]
  have hsub : (range (2 ^ (n + 1))).filter (fun c => qgood n a b c) ⊆
      (range (2 ^ (n + 1))).filter (fun c => c % 2 ^ k = dep (n + 1) (2 * a) c % 2 ^ k) := by
    intro c hc
    simp only [mem_filter] at hc ⊢
    exact ⟨hc.1, qgood_imp n a b c hc.2⟩
  have hhalf : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
  rcases Nat.lt_or_ge (low n a + 1) k with hlt | hge
  · have hlow : low n a < n := by omega
    have hc := le_trans (card_le_card hsub) (card_S a (low n a) k (n + 1) (low_spec n a hlow) hlt.le
      (by omega))
    have hc' : ((((range (2 ^ (n + 1))).filter (fun c => qgood n a b c)).card : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (low n a + 1) * 2 ^ (n + 1 - k) := by exact_mod_cast hc
    refine le_trans hc' (le_of_eq ?_)
    rw [hhalf, pow_sub₀ _ (by norm_num) (by omega)]; ring
  · have hc : (((range (2 ^ (n + 1))).filter (fun c => qgood n a b c)).card : ℝ) ≤ 2 ^ (n + 1) := by
      have := card_filter_le (range (2 ^ (n + 1))) (fun c => qgood n a b c)
      rw [card_range] at this; exact_mod_cast this
    refine le_trans hc ?_
    have h1 : (1 : ℝ) ≤ 2 ^ (low n a + 1) * (1 / 2 : ℝ) ^ k := by
      rw [hhalf, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hge
    have h2 : (0 : ℝ) ≤ 2 ^ (n + 1) := by positivity
    nlinarith

lemma z_even (m b : ℕ) : z (m + 1) (2 * b) = z m b + 1 := by
  rw [z_succ, if_neg (by omega), show 2 * b / 2 = b by omega]

lemma z_odd (m b : ℕ) : z (m + 1) (2 * b + 1) = z m b := by
  rw [z_succ, if_pos (by omega), show (2 * b + 1) / 2 = b by omega]

lemma low_even (m b : ℕ) : low (m + 1) (2 * b) = low m b + 1 := by
  rw [low_succ, if_neg (by omega), show 2 * b / 2 = b by omega]

lemma low_odd (m b : ℕ) : low (m + 1) (2 * b + 1) = 0 := by
  rw [low_succ, if_pos (by omega)]

lemma sum_z_pow (x : ℝ) (m : ℕ) : ∀ n, m ≤ n →
    ∑ b ∈ range (2 ^ n), x ^ z m b * 2 ^ m = 2 ^ n * (1 + x) ^ m := by
  induction m with
  | zero => intro n _; simp [z]
  | succ m ih =>
    intro n hmn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ_two, sum_range_two_mul]
    simp only [z_even, z_odd]
    have := ih n (by omega)
    calc ∑ i ∈ range (2 ^ n), (x ^ (z m i + 1) * 2 ^ (m + 1) + x ^ z m i * 2 ^ (m + 1))
        = 2 * (1 + x) * ∑ i ∈ range (2 ^ n), x ^ z m i * 2 ^ m := by
          rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_); ring
      _ = _ := by rw [this]; ring

lemma sum_half (n a : ℕ) :
    ∑ b ∈ range (2 ^ n), (1 / 2 : ℝ) ^ z (z n a) b = 2 ^ n * (3 / 4 : ℝ) ^ z n a := by
  have h := sum_z_pow (1 / 2) (z n a) n (z_le n a)
  rw [← sum_mul] at h
  have hp : (0 : ℝ) < 2 ^ z n a := by positivity
  have h2 : ∑ b ∈ range (2 ^ n), (1 / 2 : ℝ) ^ z (z n a) b
      = 2 ^ n * (1 + 1 / 2) ^ z n a / 2 ^ z n a := by rw [eq_div_iff hp.ne', h]
  rw [h2, show (3 / 4 : ℝ) ^ z n a = (1 + 1 / 2) ^ z n a / 2 ^ z n a by
    rw [← div_pow]; norm_num]
  ring

lemma sum_z_all (x : ℝ) (n : ℕ) : ∑ a ∈ range (2 ^ n), x ^ z n a = (1 + x) ^ n := by
  have h := sum_z_pow x n n le_rfl
  rw [← sum_mul] at h
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  field_simp at h ⊢
  linarith

lemma A_bound (n : ℕ) :
    ∑ a ∈ range (2 ^ n), (2 : ℝ) ^ low n a * (3 / 4 : ℝ) ^ z n a ≤ 4 * (7 / 4 : ℝ) ^ n := by
  induction n with
  | zero => simp [low, z]
  | succ n ih =>
    rw [pow_succ_two, sum_range_two_mul]
    simp only [z_even, z_odd, low_even, low_odd]
    have hz := sum_z_all (3 / 4) n
    calc ∑ i ∈ range (2 ^ n), ((2 : ℝ) ^ (low n i + 1) * (3 / 4) ^ (z n i + 1)
          + 2 ^ 0 * (3 / 4) ^ z n i)
        = 3 / 2 * ∑ i ∈ range (2 ^ n), (2 : ℝ) ^ low n i * (3 / 4) ^ z n i
          + ∑ i ∈ range (2 ^ n), (3 / 4 : ℝ) ^ z n i := by
          rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl (fun i _ => ?_); ring
      _ ≤ 3 / 2 * (4 * (7 / 4) ^ n) + (7 / 4) ^ n := by
          rw [hz, show (1 : ℝ) + 3 / 4 = 7 / 4 by norm_num]; linarith
      _ = 4 * (7 / 4 : ℝ) ^ (n + 1) := by ring

lemma Q_bound (n : ℕ) : (Q n : ℝ) ≤ 16 * 7 ^ n := by
  unfold Q
  push_cast
  calc ∑ a ∈ range (2 ^ n), ∑ b ∈ range (2 ^ n), ∑ c ∈ range (2 ^ (n + 1)),
        (if qgood n a b c then 1 else 0 : ℝ)
      ≤ ∑ a ∈ range (2 ^ n), ∑ b ∈ range (2 ^ n),
          2 ^ (n + 1) * 2 ^ (low n a + 1) * (1 / 2 : ℝ) ^ z (z n a) b := by
        refine sum_le_sum (fun a _ => sum_le_sum (fun b _ => ?_))
        have := qcount n a b
        push_cast at this
        exact this
    _ = 4 ^ (n + 1) * ∑ a ∈ range (2 ^ n), (2 : ℝ) ^ low n a * (3 / 4 : ℝ) ^ z n a := by
        rw [mul_sum]; refine sum_congr rfl (fun a _ => ?_)
        rw [← mul_sum, sum_half]
        rw [show (4 : ℝ) ^ (n + 1) = 2 ^ (n + 1) * 2 ^ n * 2 by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring]
        ring
    _ ≤ 4 ^ (n + 1) * (4 * (7 / 4 : ℝ) ^ n) := by
        gcongr; exact A_bound n
    _ = 16 * 7 ^ n := by
        rw [pow_succ, show (7 : ℝ) = 4 * (7 / 4) by norm_num, mul_pow]; ring

lemma G_zero : G 0 = 1 := by decide

lemma G_bound (n : ℕ) : (G n : ℝ) ≤ 16 * 7 ^ n := by
  induction n with
  | zero => rw [G_zero]; norm_num
  | succ n ih =>
    rw [G_succ]; push_cast
    have := Q_bound n
    rw [pow_succ]; linarith

/-! ### From `op` to the bit model -/

lemma op_cond (n x y w : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2 ^ n) (hy1 : 1 ≤ y) (hy2 : y ≤ 2 ^ n)
    (hw1 : 1 ≤ w) (hw2 : w ≤ 2 ^ n) :
    op n x (op n y w) = op n (op n x y) (op n x w) ↔ good n x (y - 1) (w - 1) := by
  have l1 := dep_lt n y (w - 1)
  have l2 := dep_lt n x (y - 1)
  have l3 := dep_lt n x (w - 1)
  rw [op_eq n y w hy1 hy2 hw1 hw2, op_eq n x y hx1 hx2 hy1 hy2, op_eq n x w hx1 hx2 hw1 hw2,
    op_eq n x _ hx1 hx2 (by omega) (by omega), op_eq n _ _ (by omega) (by omega) (by omega) (by omega)]
  unfold good
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.sub_add_cancel hy1]
  omega

lemma Icc_eq_map (N : ℕ) : Icc 1 N = (range N).map ⟨Nat.succ, Nat.succ_injective⟩ := by
  ext x; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
  constructor
  · intro h; exact ⟨x - 1, by omega, by omega⟩
  · rintro ⟨a, ha, rfl⟩; omega

lemma ell_eq (n : ℕ) : ell n = G n := by
  unfold ell G
  rw [card_filter]
  simp only [sum_product]
  have step : ∀ x ∈ Icc 1 (2 ^ n), ∀ y ∈ Icc 1 (2 ^ n), ∀ w ∈ Icc 1 (2 ^ n),
      (if op n x (op n y w) = op n (op n x y) (op n x w) then 1 else 0)
        = if good n x (y - 1) (w - 1) then 1 else 0 := by
    intro x hx y hy w hw
    simp only [mem_Icc] at hx hy hw
    exact if_congr (op_cond n x y w hx.1 hx.2 hy.1 hy.2 hw.1 hw.2) rfl rfl
  rw [sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => sum_congr rfl (fun w hw =>
    step x hx y hy w hw)))]
  simp only [Icc_eq_map, sum_map, Function.Embedding.coeFn_mk, Nat.succ_sub_one]
  set g : ℕ → ℕ := fun x => ∑ b ∈ range (2 ^ n), ∑ c ∈ range (2 ^ n),
    if good n x b c then 1 else 0 with hg
  have hper : g (2 ^ n) = g 0 := by
    simp only [hg]
    refine sum_congr rfl (fun b _ => sum_congr rfl (fun c _ => if_congr ?_ rfl rfl))
    unfold good
    rw [show 2 ^ n = 0 + 2 ^ n by ring, dep_add_pow_a, dep_add_pow_a, dep_add_pow_a]
  have h1 := sum_range_succ' g (2 ^ n)
  have h2 := sum_range_succ g (2 ^ n)
  show ∑ x ∈ range (2 ^ n), g (Nat.succ x) = ∑ x ∈ range (2 ^ n), g x
  simp only [Nat.succ_eq_add_one]
  omega

theorem tendsto_zero : Filter.Tendsto (fun n : ℕ => (ell n : ℝ) / 8 ^ n) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n => by positivity) (g := fun n => 16 * (7 / 8 : ℝ) ^ n) (fun n => ?_) ?_
  · rw [ell_eq, div_le_iff₀ (by positivity)]
    calc (G n : ℝ) ≤ 16 * 7 ^ n := G_bound n
      _ = 16 * (7 / 8 : ℝ) ^ n * 8 ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 8 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 16

end OMA.P_mo_221344

theorem OMA.solution : type_of% @OMA.S_mo_221344.main := OMA.P_mo_221344.tendsto_zero
