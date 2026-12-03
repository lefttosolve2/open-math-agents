import OMAStatements.S_mo_461904
import Mathlib

namespace OMA.W228

def f0 (μ : ℚ) : ℚ := if μ ≤ 5/4 then μ else if μ ≤ 3/2 then 2*μ - 5/4 else μ/2 + 1
def g0 (v : ℚ) : ℚ := if v ≤ 5/4 then v else if v ≤ 7/4 then (v + 5/4)/2 else 2*v - 2

def T (f : ℚ → ℚ) (u : ℚ) : ℚ := (2:ℚ)^(Int.log 2 u) * f (u / (2:ℚ)^(Int.log 2 u))

structure Good (f : ℚ → ℚ) : Prop where
  one : f 1 = 1
  two : f 2 = 2
  mono : ∀ a b, 1 ≤ a → a < b → b ≤ 2 → f a < f b

lemma f0_good : Good f0 := by
  refine ⟨by norm_num [f0], by norm_num [f0], ?_⟩
  intro a b h1 h2 h3
  unfold f0
  split_ifs <;> linarith

lemma g0_good : Good g0 := by
  refine ⟨by norm_num [g0], by norm_num [g0], ?_⟩
  intro a b h1 h2 h3
  unfold g0
  split_ifs <;> linarith

lemma g0_f0 (a : ℚ) : g0 (f0 a) = a := by
  unfold f0 g0
  split_ifs <;> linarith

lemma f0_g0 (a : ℚ) : f0 (g0 a) = a := by
  unfold f0 g0
  split_ifs <;> linarith

lemma Good.range {f : ℚ → ℚ} (hf : Good f) {a : ℚ} (h1 : 1 ≤ a) (h2 : a < 2) :
    1 ≤ f a ∧ f a < 2 := by
  constructor
  · rcases h1.lt_or_eq with h | h
    · have := hf.mono 1 a le_rfl h h2.le
      rw [hf.one] at this; exact this.le
    · rw [← h, hf.one]
  · have := hf.mono a 2 h1 h2 le_rfl
    rw [hf.two] at this; exact this

lemma log_eq {u : ℚ} {e : ℤ} (hu : 0 < u) (h1 : (2:ℚ)^e ≤ u) (h2 : u < (2:ℚ)^(e+1)) :
    Int.log 2 u = e := by
  have a := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hu).1 (by exact_mod_cast h1)
  have b := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hu).1 (by exact_mod_cast h2)
  omega

lemma exists_e {u : ℚ} (hu : 0 < u) : ∃ e : ℤ, (2:ℚ)^e ≤ u ∧ u < (2:ℚ)^(e+1) := by
  refine ⟨Int.log 2 u, ?_, ?_⟩
  · have := Int.zpow_log_le_self (b := 2) (by norm_num) hu
    exact_mod_cast this
  · have := Int.lt_zpow_succ_log_self (b := 2) (R := ℚ) (by norm_num) u
    exact_mod_cast this

lemma T_eq {f : ℚ → ℚ} (hf : Good f) {u : ℚ} {e : ℤ} (h1 : (2:ℚ)^e ≤ u)
    (h2 : u ≤ (2:ℚ)^(e+1)) : T f u = (2:ℚ)^e * f (u / (2:ℚ)^e) := by
  have hpos : (0:ℚ) < (2:ℚ)^e := zpow_pos (by norm_num) e
  have hu : 0 < u := lt_of_lt_of_le hpos h1
  rcases h2.lt_or_eq with h | h
  · unfold T; rw [log_eq hu h1 h]
  · have hl : Int.log 2 u = e + 1 := by
      apply log_eq hu (le_of_eq h.symm)
      rw [h, zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0) (e+1)]
      have : (0:ℚ) < (2:ℚ)^(e+1) := zpow_pos (by norm_num) _
      linarith
    unfold T; rw [hl, h, div_self (ne_of_gt (zpow_pos (by norm_num) _)), hf.one,
      zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0), mul_div_cancel_left₀ _ (ne_of_gt hpos), hf.two]
    ring

lemma T_pos {f : ℚ → ℚ} (hf : Good f) {u : ℚ} (hu : 0 < u) : 0 < T f u := by
  obtain ⟨e, h1, h2⟩ := exists_e hu
  have hpos : (0:ℚ) < (2:ℚ)^e := zpow_pos (by norm_num) e
  rw [T_eq hf h1 h2.le]
  have r := hf.range (a := u / 2^e) (by rw [le_div_iff₀ hpos]; linarith)
    (by rw [div_lt_iff₀ hpos]; rw [zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0)] at h2; linarith)
  have : (0:ℚ) < f (u / 2^e) := by linarith [r.1]
  positivity

lemma T_two {f : ℚ → ℚ} (hf : Good f) {u : ℚ} (hu : 0 < u) : T f (2 * u) = 2 * T f u := by
  obtain ⟨e, h1, h2⟩ := exists_e hu
  have hpos : (0:ℚ) < (2:ℚ)^e := zpow_pos (by norm_num) e
  have z1 := zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0) e
  have z2 := zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0) (e+1)
  rw [T_eq hf h1 h2.le, T_eq (e := e + 1) hf (by rw [z1]; linarith) (by rw [z2, z1]; rw [z1] at h2; linarith)]
  rw [z1]
  have : 2 * u / (2 ^ e * 2) = u / 2^e := by field_simp
  rw [this]; ring

lemma T_mono {f : ℚ → ℚ} (hf : Good f) {u v : ℚ} (hu : 0 < u) (huv : u < v) : T f u < T f v := by
  obtain ⟨e, h1, h2⟩ := exists_e hu
  obtain ⟨e', h1', h2'⟩ := exists_e (hu.trans huv)
  have hpos : (0:ℚ) < (2:ℚ)^e := zpow_pos (by norm_num) e
  have hpos' : (0:ℚ) < (2:ℚ)^e' := zpow_pos (by norm_num) e'
  have z1 := zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0) e
  have z1' := zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0) e'
  rw [T_eq hf h1 h2.le, T_eq hf h1' h2'.le]
  have r := hf.range (a := u / 2^e) (by rw [le_div_iff₀ hpos]; linarith)
    (by rw [div_lt_iff₀ hpos]; rw [z1] at h2; linarith)
  have r' := hf.range (a := v / 2^e') (by rw [le_div_iff₀ hpos']; linarith)
    (by rw [div_lt_iff₀ hpos']; rw [z1'] at h2'; linarith)
  rcases lt_trichotomy e e' with h | h | h
  · have : (2:ℚ)^(e+1) ≤ 2^e' := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [z1] at this
    nlinarith
  · subst h
    have := hf.mono (u / 2^e) (v / 2^e) (by rw [le_div_iff₀ hpos]; linarith)
      (div_lt_div_of_pos_right huv hpos) (by rw [div_le_iff₀ hpos]; rw [z1] at h2'; linarith)
    exact mul_lt_mul_of_pos_left this hpos
  · have : (2:ℚ)^(e'+1) ≤ 2^e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith

lemma T_inv {f g : ℚ → ℚ} (hf : Good f) (hg : Good g) (hgf : ∀ a, g (f a) = a) {u : ℚ}
    (hu : 0 < u) : T g (T f u) = u := by
  obtain ⟨e, h1, h2⟩ := exists_e hu
  have hpos : (0:ℚ) < (2:ℚ)^e := zpow_pos (by norm_num) e
  have z1 := zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0) e
  have r := hf.range (a := u / 2^e) (by rw [le_div_iff₀ hpos]; linarith)
    (by rw [div_lt_iff₀ hpos]; rw [z1] at h2; linarith)
  rw [T_eq hf h1 h2.le, T_eq (e := e) hg (by nlinarith [r.1]) (by rw [z1]; nlinarith [r.2]),
    mul_div_cancel_left₀ _ (ne_of_gt hpos), hgf]
  field_simp

def S (f : ℚ → ℚ) (x : ℚ) : ℚ := if 0 ≤ x then x else -T f (-x)

lemma S_nonneg (f : ℚ → ℚ) {x : ℚ} (hx : 0 ≤ x) : S f x = x := by simp [S, hx]

lemma S_neg {f : ℚ → ℚ} (hf : Good f) {x : ℚ} (hx : x < 0) : S f x < 0 := by
  have := T_pos hf (u := -x) (by linarith)
  simp only [S, not_le.2 hx, if_false]; linarith

lemma S_inv {f g : ℚ → ℚ} (hf : Good f) (hg : Good g) (hgf : ∀ a, g (f a) = a) (x : ℚ) :
    S g (S f x) = x := by
  by_cases hx : 0 ≤ x
  · rw [S_nonneg f hx, S_nonneg g hx]
  · have hx' : x < 0 := lt_of_not_ge hx
    have hT := T_pos hf (u := -x) (by linarith)
    simp only [S, hx, if_false]
    rw [if_neg (by linarith), neg_neg, T_inv hf hg hgf (by linarith)]; ring

lemma S_mono {f : ℚ → ℚ} (hf : Good f) {x y : ℚ} (hxy : x < y) : S f x < S f y := by
  by_cases hy : 0 ≤ y
  · rw [S_nonneg f hy]
    by_cases hx : 0 ≤ x
    · rw [S_nonneg f hx]; exact hxy
    · linarith [S_neg hf (lt_of_not_ge hx)]
  · have hy' : y < 0 := lt_of_not_ge hy
    have hx' : x < 0 := by linarith
    simp only [S, not_le.2 hy', not_le.2 hx', if_false]
    have := T_mono hf (u := -y) (v := -x) (by linarith) (by linarith)
    linarith

lemma S_two {f : ℚ → ℚ} (hf : Good f) (x : ℚ) : S f (x * 2) = S f x * 2 := by
  by_cases hx : 0 ≤ x
  · rw [S_nonneg f hx, S_nonneg f (by linarith)]
  · have hx' : x < 0 := lt_of_not_ge hx
    simp only [S, not_le.2 hx', not_le.2 (by linarith : x * 2 < 0), if_false]
    have := T_two hf (u := -x) (by linarith)
    rw [show -(x*2) = 2 * -x by ring, this]; ring

def m (x y : ℚ) : ℚ := S g0 (S f0 x * S f0 y)

lemma Sgf (x : ℚ) : S g0 (S f0 x) = x := S_inv f0_good g0_good g0_f0 x
lemma Sfg (x : ℚ) : S f0 (S g0 x) = x := S_inv g0_good f0_good f0_g0 x

lemma T_one {f : ℚ → ℚ} (hf : Good f) : T f 1 = 1 := by
  rw [T_eq (e := 0) hf (by norm_num) (by norm_num)]; simp [hf.one]

theorem aux : ∃ m : ℚ → ℚ → ℚ,
      (∀ x, m x 1 = x) ∧
      (∀ x y, m x y = m y x) ∧
      (∀ x y z, m (m x y) z = m x (m y z)) ∧
      (∀ a b : ℕ, ∃ c : ℕ, m a b = c) ∧
      (∀ x, m x 2 = x + x) ∧
      (∀ x : ℚ, ∃ y : ℚ, x = y + y) ∧
      (∀ x y z, x < y → 0 < z → m x z < m y z) ∧
      (∀ x, ∃ k c : ℕ, 0 < k ∧ (m x k = c ∨ m x k + c = 0)) ∧
      (∃ x, m x 3 ≠ x + x + x) := by
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp only [m]; rw [S_nonneg f0 (by norm_num : (0:ℚ) ≤ 1), mul_one, Sgf]
  · intro x y; simp only [m]; rw [mul_comm]
  · intro x y z; simp only [m]; rw [Sfg, Sfg, mul_assoc]
  · intro a b
    refine ⟨a * b, ?_⟩
    simp only [m]
    rw [S_nonneg f0 (by positivity : (0:ℚ) ≤ a), S_nonneg f0 (by positivity : (0:ℚ) ≤ b),
      S_nonneg g0 (by positivity)]
    push_cast; ring
  · intro x; simp only [m]
    rw [S_nonneg f0 (by norm_num : (0:ℚ) ≤ 2), ← S_two f0_good, Sgf]; ring
  · intro x; exact ⟨x / 2, by ring⟩
  · intro x y z hxy hz
    simp only [m]
    rw [S_nonneg f0 hz.le]
    exact S_mono g0_good (mul_lt_mul_of_pos_right (S_mono f0_good hxy) hz)
  · intro x
    by_cases hx : 0 ≤ x
    · refine ⟨x.den, x.num.toNat, x.den_pos, Or.inl ?_⟩
      simp only [m]
      rw [S_nonneg f0 hx, S_nonneg f0 (by positivity), S_nonneg g0 (by positivity),
        Rat.mul_den_eq_num]
      have : 0 ≤ x.num := Rat.num_nonneg.2 hx
      exact_mod_cast (Int.toNat_of_nonneg this).symm
    · have hx' : x < 0 := lt_of_not_ge hx
      set t := T f0 (-x) with ht
      have tpos : 0 < t := T_pos f0_good (by linarith)
      have hS : S f0 x = -t := by simp only [S, hx, if_false, ht]
      have hnum : 0 < t.num := Rat.num_pos.2 tpos
      set a := t.num.toNat with ha
      have ha' : (a : ℤ) = t.num := Int.toNat_of_nonneg hnum.le
      have apos : 0 < a := by omega
      set N := a + 2
      set j := 2 ^ N / a + 1
      have hj1 : 2 ^ N < a * j := Nat.lt_mul_div_succ _ apos
      have hj2 : a * j ≤ 2 ^ N + a := by
        have := Nat.mul_div_le (2 ^ N) a
        simp only [j]; rw [mul_add, mul_one]; linarith
      have h4 : 4 * a ≤ 2 ^ N := by
        have := Nat.lt_two_pow_self (n := a)
        simp only [N]; rw [pow_add]; norm_num; omega
      refine ⟨t.den * j, a * j, by positivity, Or.inr ?_⟩
      simp only [m]
      rw [hS, S_nonneg f0 (by positivity)]
      have key : t * ((t.den * j : ℕ) : ℚ) = ((a * j : ℕ) : ℚ) := by
        push_cast
        rw [← mul_assoc, Rat.mul_den_eq_num, ← ha']; push_cast; ring
      rw [neg_mul, key]
      have cpos : (0:ℚ) < ((a * j : ℕ) : ℚ) := by
        have : 0 < a * j := by omega
        exact_mod_cast this
      simp only [S, not_le.2 (neg_lt_zero.2 cpos), if_false, neg_neg]
      have hN1 : ((2:ℚ) ^ (N:ℤ)) ≤ ((a * j : ℕ) : ℚ) := by
        rw [zpow_natCast]; exact_mod_cast hj1.le
      have hN2 : ((a * j : ℕ) : ℚ) ≤ (2:ℚ) ^ ((N:ℤ) + 1) := by
        rw [zpow_add_one₀ (by norm_num), zpow_natCast]
        have : a * j ≤ 2 ^ N * 2 := by omega
        exact_mod_cast this
      rw [T_eq g0_good hN1 hN2]
      have hle : ((a * j : ℕ) : ℚ) / (2:ℚ) ^ (N:ℤ) ≤ 5/4 := by
        rw [zpow_natCast, div_le_iff₀ (by positivity)]
        have : 4 * (a * j) ≤ 5 * 2 ^ N := by omega
        have : (4:ℚ) * ((a * j : ℕ) : ℚ) ≤ 5 * (2:ℚ) ^ N := by exact_mod_cast this
        linarith
      simp only [g0, hle, if_true]
      rw [mul_div_cancel₀ _ (ne_of_gt (zpow_pos (by norm_num) _))]
      ring
  · refine ⟨-1, ?_⟩
    simp only [m]
    have h1 : S f0 (-1) = -1 := by
      simp only [S]; norm_num; exact T_one f0_good
    rw [h1, S_nonneg f0 (by norm_num : (0:ℚ) ≤ 3)]
    have h3 : T g0 3 = 11/4 := by
      rw [T_eq (e := 1) g0_good (by norm_num) (by norm_num)]
      norm_num [g0]
    simp only [S]; norm_num; rw [h3]; norm_num

end OMA.W228

theorem OMA.solution : type_of% @OMA.S_mo_461904.main := OMA.W228.aux
