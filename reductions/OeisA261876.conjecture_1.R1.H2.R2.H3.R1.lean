import OMAReductions.R_OeisA261876_conjecture_1_R1_H2_R2
import Mathlib

/-!
# A261876, conjecture (i), the class n ≡ 7 (mod 24) outside the norm-6 family: what the norm-70 point settles

The point (5, 3, 6) of the surface s² = (5x² + 7y² + 9z²)·y·z has norm 70, so every
n = w² + 70 e² with e > 0 has a n > 0. Since 70 is idoneal, congruences decide this form:
main proves (Thue's pigeonhole lemma, quotients up to 70 removed by residues mod 3, 5, 7, 8,
9, 11, 13, 16) that every m ≡ 7 (mod 8) that is a nonzero square mod 5 and mod 7, with -70 a
square mod m, is w² + 70 e² with e > 0; scaling then covers every n = k² m. Of the 83334
values n ≡ 7 (mod 24) up to 2·10⁶, the scaled norm-6 family of the parent reduction covers
49461; of the 33873 it misses, the norm-70 family covers 2908, leaving 30965.

H1, H2, H3 are the n ≡ 7 (mod 24) outside the norm-6 family left over, split by n mod 5 and
n mod 7:
* H1: n ≡ 2, 3 (mod 5). No such n is k² m with m a nonzero square mod 5, so H1 is a whole class.
* H2: n ≡ 0, 1, 4 (mod 5) and n ≡ 3, 5, 6 (mod 7); likewise a whole class (5 ∣ n or 7 ∣ k
  would give 5 ∣ n or 7 ∣ n).
* H3: the rest, outside the scaled norm-70 family.

Tested range: a n > 0 for every n ≡ 7 (mod 8) with n ≤ 4·10⁹ (surf2.c on the research branch
oma/OeisA261876.conjecture_1.R1.H2-research), which covers all three classes over the same
range as the step itself.
-/

namespace OMA.R_OeisA261876_conjecture_1_R1_H2_R2_H3_R1

open OeisA261876

/-- The class n ≡ 7 (mod 24) outside the norm-6 family, with n ≡ 2, 3 (mod 5). -/
def H1 : Prop := ∀ n : ℕ, n % 24 = 7 →
  (¬ ∃ k m : ℕ, n = k ^ 2 * m ∧ m % 24 = 7 ∧ ∃ r : ZMod m, r ^ 2 = -6) →
  (n % 5 = 2 ∨ n % 5 = 3) → 0 < a n

/-- The class n ≡ 7 (mod 24) outside the norm-6 family, with n ≡ 0, 1, 4 (mod 5) and
n ≡ 3, 5, 6 (mod 7). -/
def H2 : Prop := ∀ n : ℕ, n % 24 = 7 →
  (¬ ∃ k m : ℕ, n = k ^ 2 * m ∧ m % 24 = 7 ∧ ∃ r : ZMod m, r ^ 2 = -6) →
  (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) →
  (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) → 0 < a n

/-- The rest of the class n ≡ 7 (mod 24), outside the scaled norm-6 and norm-70 families. -/
def H3 : Prop := ∀ n : ℕ, n % 24 = 7 →
  (¬ ∃ k m : ℕ, n = k ^ 2 * m ∧ m % 24 = 7 ∧ ∃ r : ZMod m, r ^ 2 = -6) →
  (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) →
  (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) →
  (¬ ∃ k m : ℕ, n = k ^ 2 * m ∧ m % 8 = 7 ∧ (m % 5 = 1 ∨ m % 5 = 4) ∧
    (m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 4) ∧ ∃ r : ZMod m, r ^ 2 = -70) → 0 < a n


lemma no_sq7 (n : ℤ) (h : n ^ 2 % 8 = 7) : False := by
  have : ((n ^ 2 : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) := by
    rw [← ZMod.intCast_mod (n ^ 2) 8]; push_cast; rw [h]; rfl
  push_cast at this
  generalize (n : ZMod 8) = a at this
  revert a; decide

lemma thue (p : ℕ) (h : p % 8 = 7) (r : ZMod p) (hr : r ^ 2 = -70) :
    ∃ x y : ℤ, 0 < x ^ 2 + 70 * y ^ 2 ∧ x ^ 2 + 70 * y ^ 2 < 71 * p ∧
      (p : ℤ) ∣ x ^ 2 + 70 * y ^ 2 := by
  have : NeZero p := ⟨by omega⟩
  set m := Nat.sqrt p with hmdef
  have hm1 : m * m ≤ p := Nat.sqrt_le p
  have hm2 : p < (m + 1) * (m + 1) := Nat.lt_succ_sqrt p
  have hm3 : m * m ≠ p := by
    intro he
    have hz : ((m : ℤ)) ^ 2 = (p : ℤ) := by rw [sq]; exact_mod_cast he
    apply no_sq7 (m : ℤ)
    rw [hz]; omega
  have hmp : ((m : ℤ)) * m < p := by
    have : m * m < p := lt_of_le_of_ne hm1 hm3
    exact_mod_cast this
  let s : Finset (ℕ × ℕ) := (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))
  let t : Finset (ZMod p) := Finset.univ
  have hc : t.card < s.card := by
    simp only [t, s, Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]
    exact hm2
  obtain ⟨⟨a, b⟩, hab, ⟨a', b'⟩, hab', hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
      (f := fun q : ℕ × ℕ => ((q.1 : ZMod p) - r * q.2)) (by intro _ _; simp [t])
  simp only [s, Finset.mem_product, Finset.mem_range] at hab hab'
  simp only at heq
  refine ⟨(a : ℤ) - a', (b : ℤ) - b', ?_, ?_, ?_⟩
  · by_contra hc0
    push Not at hc0
    have hx : ((a : ℤ) - a') ^ 2 = 0 := by nlinarith [sq_nonneg ((a : ℤ) - a'), sq_nonneg ((b : ℤ) - b')]
    have hy : ((b : ℤ) - b') ^ 2 = 0 := by nlinarith [sq_nonneg ((a : ℤ) - a'), sq_nonneg ((b : ℤ) - b')]
    have hx' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx
    have hy' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy
    apply hne
    have : a = a' := by omega
    have : b = b' := by omega
    simp_all
  · have ha1 : (a : ℤ) ≤ m := by omega
    have ha2 : (a' : ℤ) ≤ m := by omega
    have hb1 : (b : ℤ) ≤ m := by omega
    have hb2 : (b' : ℤ) ≤ m := by omega
    have hx : ((a : ℤ) - a') ^ 2 ≤ (m : ℤ) * m := by
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ m - (a - a')) (by omega : (0 : ℤ) ≤ m + (a - a'))]
    have hy : ((b : ℤ) - b') ^ 2 ≤ (m : ℤ) * m := by
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ m - (b - b')) (by omega : (0 : ℤ) ≤ m + (b - b'))]
    nlinarith
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have hxr : (((a : ℤ) - a' : ℤ) : ZMod p) = r * (((b : ℤ) - b' : ℤ) : ZMod p) := by
      push_cast; linear_combination heq
    push_cast at hxr ⊢
    rw [hxr]
    linear_combination ((b : ZMod p) - b') ^ 2 * hr

lemma finish (p : ℕ) (h : p % 8 = 7) (u v : ℤ) (huv : (p : ℤ) = u ^ 2 + 70 * v ^ 2) :
    ∃ w e : ℕ, 0 < e ∧ p = w ^ 2 + 70 * e ^ 2 := by
  refine ⟨u.natAbs, v.natAbs, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos v.natAbs with h0 | h0
    · exfalso
      have : v = 0 := Int.natAbs_eq_zero.mp h0
      subst this
      apply no_sq7 u
      omega
    · exact h0
  · have h1 : ((u.natAbs ^ 2 + 70 * v.natAbs ^ 2 : ℕ) : ℤ) = u ^ 2 + 70 * v ^ 2 := by
      push_cast
      rw [sq_abs, sq_abs]
    exact_mod_cast huv.trans h1.symm

lemma castZ (n : ℕ) (x y : ℤ) (p : ℕ) (k : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = p * k)
    (hp : (p : ZMod n) = ((p % n : ℕ) : ZMod n)) :
    (x : ZMod n) ^ 2 + 70 * (y : ZMod n) ^ 2 = ((p % n : ℕ) : ZMod n) * (k : ZMod n) := by
  have := congrArg (Int.cast : ℤ → ZMod n) hk
  push_cast at this
  rw [this, hp]


lemma nondvd (n q : ℕ) (r : ZMod n) (hr : r ^ 2 = -70) (hq : q ∣ n)
    (hns : ∀ s : ZMod q, s ^ 2 ≠ -70) : False := by
  apply hns (ZMod.castHom hq (ZMod q) r)
  rw [← map_pow, hr, map_neg, map_ofNat]

lemma pd (q c : ℤ) (hq : Prime q) (hqc : ¬ q ∣ c) (hc : (70 : ℤ) = q * c) (x y m : ℤ)
    (h : x ^ 2 + 70 * y ^ 2 = q ^ 2 * m) : ∃ a b : ℤ, x = q * a ∧ y = q * b ∧ a ^ 2 + 70 * b ^ 2 = m := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hx : q ∣ x := hq.dvd_of_dvd_pow (n := 2) ⟨q * m - c * y ^ 2, by rw [hc] at h; linear_combination h⟩
  obtain ⟨a, rfl⟩ := hx
  have hy2 : q ∣ c * y ^ 2 := ⟨m - a ^ 2, by
    apply mul_left_cancel₀ hq0; rw [hc] at h; linear_combination h⟩
  have hy : q ∣ y := by
    rcases hq.dvd_or_dvd hy2 with h1 | h1
    · exact absurd h1 hqc
    · exact hq.dvd_of_dvd_pow h1
  obtain ⟨b, rfl⟩ := hy
  refine ⟨a, b, rfl, rfl, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hq0); linear_combination h

lemma p2 (x y m : ℤ) (h : x ^ 2 + 70 * y ^ 2 = 4 * m) : ∃ a b : ℤ, a ^ 2 + 70 * b ^ 2 = m := by
  obtain ⟨a, b, -, -, h⟩ := pd 2 35 Int.prime_two (by norm_num) (by norm_num) x y m (by linear_combination h)
  exact ⟨a, b, h⟩

lemma p5 (x y m : ℤ) (h : x ^ 2 + 70 * y ^ 2 = 25 * m) : ∃ a b : ℤ, a ^ 2 + 70 * b ^ 2 = m := by
  obtain ⟨a, b, -, -, h⟩ := pd 5 14 (by norm_num) (by norm_num) (by norm_num) x y m (by linear_combination h)
  exact ⟨a, b, h⟩

lemma p7 (x y m : ℤ) (h : x ^ 2 + 70 * y ^ 2 = 49 * m) : ∃ a b : ℤ, a ^ 2 + 70 * b ^ 2 = m := by
  obtain ⟨a, b, -, -, h⟩ := pd 7 10 (by norm_num) (by norm_num) (by norm_num) x y m (by linear_combination h)
  exact ⟨a, b, h⟩

lemma p3 (x y m : ℤ) (h : x ^ 2 + 70 * y ^ 2 = 9 * m) : ∃ a b : ℤ, a ^ 2 + 70 * b ^ 2 = m := by
  have e := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at e
  have key : ∀ a b : ZMod 3, a ^ 2 + 70 * b ^ 2 = 9 * 0 → a = 0 ∧ b = 0 := by decide
  have e2 : (x : ZMod 3) ^ 2 + 70 * (y : ZMod 3) ^ 2 = 9 * 0 := by
    rw [e]; ring_nf; rfl
  obtain ⟨hx, hy⟩ := key _ _ e2
  obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx
  obtain ⟨b, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hy
  exact ⟨a, b, by push_cast at h; linarith⟩

lemma modF (n m : ℕ) (A B C a b : ℤ) (h : A * a ^ 2 + B * b ^ 2 = C * n) :
    (A : ZMod m) * (a : ZMod m) ^ 2 + (B : ZMod m) * (b : ZMod m) ^ 2 = (C : ZMod m) * ((n % m : ℕ) : ZMod m) := by
  have := congrArg (Int.cast : ℤ → ZMod m) h
  push_cast at this
  rw [this, ZMod.natCast_mod]

lemma g4 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 4) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  obtain ⟨a, b, h⟩ := p2 x y n (by linarith)
  exact finish n h8 a b (by linarith)

lemma g9 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 9) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  obtain ⟨a, b, h⟩ := p3 x y n (by linarith)
  exact finish n h8 a b (by linarith)

lemma g16 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 16) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  obtain ⟨a, b, h⟩ := p2 x y (n * 4) (by linarith)
  exact g4 n h8 h5 h7 a b h

lemma g64 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 64) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  obtain ⟨a, b, h⟩ := p2 x y (n * 16) (by linarith)
  exact g16 n h8 h5 h7 a b h

lemma g36 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 36) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  obtain ⟨a, b, h⟩ := p2 x y (n * 9) (by linarith)
  exact g9 n h8 h5 h7 a b h

lemma g25 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 25) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  obtain ⟨a, b, h⟩ := p5 x y n (by linarith)
  exact finish n h8 a b (by linarith)

lemma g49 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 49) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  obtain ⟨a, b, h⟩ := p7 x y n (by linarith)
  exact finish n h8 a b (by linarith)

lemma g44 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (h11 : n % 11 ≠ 0) (hk : x ^ 2 + 70 * y ^ 2 = n * 44) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  obtain ⟨a, b, h⟩ := p2 x y (n * 11) (by linarith)
  exfalso
  have e := congrArg (Int.cast : ℤ → ZMod 11) h
  push_cast at e
  have key : ∀ u v : ZMod 11, u ^ 2 + 70 * v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
  have e2 : (a : ZMod 11) ^ 2 + 70 * (b : ZMod 11) ^ 2 = 0 := by
    rw [e, show (11 : ZMod 11) = 0 from rfl, mul_zero]
  obtain ⟨ha, hb⟩ := key _ _ e2
  obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp ha
  obtain ⟨d, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 11).mp hb
  have hn : (n : ℤ) = 11 * (c ^ 2 + 70 * d ^ 2) := by push_cast at h; linarith
  apply h11
  have : (11 : ℤ) ∣ n := ⟨_, hn⟩
  omega

lemma g14 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 14) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  exfalso
  have hx : (7 : ℤ) ∣ x := (by norm_num : Prime (7 : ℤ)).dvd_of_dvd_pow (n := 2) ⟨2 * n - 10 * y ^ 2, by linarith⟩
  obtain ⟨a, rfl⟩ := hx
  have h' : 7 * a ^ 2 + 10 * y ^ 2 = 2 * n :=
    mul_left_cancel₀ (by norm_num : (7 : ℤ) ≠ 0) (by linear_combination hk)
  have e := modF n 7 7 10 2 a y h'
  rcases h7 with hh | hh | hh <;> rw [hh] at e <;> push_cast at e <;>
    generalize (a : ZMod 7) = u at e <;> generalize (y : ZMod 7) = v at e <;> revert u v <;> decide

lemma g50 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 50) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  exfalso
  obtain ⟨a, b, -, -, h⟩ := pd 5 14 (by norm_num) (by norm_num) (by norm_num) x y (2 * n) (by linear_combination hk)
  have e := modF n 5 1 70 2 a b (by linarith)
  rcases h5 with hh | hh <;> rw [hh] at e <;> push_cast at e <;>
    generalize (a : ZMod 5) = u at e <;> generalize (b : ZMod 5) = v at e <;> revert u v <;> decide

lemma g56 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 56) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  obtain ⟨a, b, h⟩ := p2 x y (n * 14) (by linarith)
  exact g14 n h8 h5 h7 a b h

lemma g65 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 65) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  exfalso
  have hx : (5 : ℤ) ∣ x := (by norm_num : Prime (5 : ℤ)).dvd_of_dvd_pow (n := 2) ⟨13 * n - 14 * y ^ 2, by linarith⟩
  obtain ⟨a, rfl⟩ := hx
  have h' : 5 * a ^ 2 + 14 * y ^ 2 = 13 * n :=
    mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) (by linear_combination hk)
  have e := modF n 5 5 14 13 a y h'
  rcases h5 with hh | hh <;> rw [hh] at e <;> push_cast at e <;>
    generalize (a : ZMod 5) = u at e <;> generalize (y : ZMod 5) = v at e <;> revert u v <;> decide

lemma g70 (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (x y : ℤ) (hk : x ^ 2 + 70 * y ^ 2 = n * 70) : ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  have h2 : (2 : ℤ) ∣ x := Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨35 * (n - y ^ 2), by linarith⟩
  have h5' : (5 : ℤ) ∣ x := (by norm_num : Prime (5 : ℤ)).dvd_of_dvd_pow (n := 2) ⟨14 * (n - y ^ 2), by linarith⟩
  have h7' : (7 : ℤ) ∣ x := (by norm_num : Prime (7 : ℤ)).dvd_of_dvd_pow (n := 2) ⟨10 * (n - y ^ 2), by linarith⟩
  have h10 : (10 : ℤ) ∣ x := by
    have := (show IsCoprime (2 : ℤ) 5 by norm_num).mul_dvd h2 h5'
    simpa using this
  have h70 : (70 : ℤ) ∣ x := by
    have := (show IsCoprime (10 : ℤ) 7 by norm_num).mul_dvd h10 h7'
    simpa using this
  obtain ⟨a, rfl⟩ := h70
  exact finish n h8 y a (by linarith)

theorem seventy (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4)
    (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (r : ZMod n) (hr : r ^ 2 = -70) :
    ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 70 * e ^ 2 := by
  obtain ⟨x, y, hpos, hlt, k, hk⟩ := thue n h8 r hr
  have hp0 : (0 : ℤ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hk0 : 0 < k := by
    by_contra hc; push Not at hc; nlinarith
  have hk7 : k < 71 := by
    by_contra hc; push Not at hc; nlinarith
  have h3 : n % 3 = 1 ∨ n % 3 = 2 := by
    have : n % 3 ≠ 0 := fun h0 => nondvd n 3 r hr (Nat.dvd_of_mod_eq_zero h0) (by decide)
    omega
  have h16 : n % 16 = 7 ∨ n % 16 = 15 := by omega
  have h9 : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  have h11 : n % 11 = 1 ∨ n % 11 = 2 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨ n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by
    have : n % 11 ≠ 0 := fun h0 => nondvd n 11 r hr (Nat.dvd_of_mod_eq_zero h0) (by decide)
    omega
  have h13 : n % 13 = 1 ∨ n % 13 = 2 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨ n % 13 = 8 ∨ n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 11 ∨ n % 13 = 12 := by
    have : n % 13 ≠ 0 := fun h0 => nondvd n 13 r hr (Nat.dvd_of_mod_eq_zero h0) (by decide)
    omega
  interval_cases k
  · exact finish n h8 x y (by linarith)
  all_goals first
    | (exfalso; have e := castZ 8 x y n _ hk (ZMod.natCast_mod n 8).symm; push_cast at e; generalize (x : ZMod 8) = a at e; generalize (y : ZMod 8) = b at e; rcases (show n % 8 = 7 from h8) with hh <;> rw [hh] at e <;> revert a b <;> decide)
    | (exfalso; have e := castZ 5 x y n _ hk (ZMod.natCast_mod n 5).symm; push_cast at e; generalize (x : ZMod 5) = a at e; generalize (y : ZMod 5) = b at e; rcases h5 with hh | hh <;> rw [hh] at e <;> revert a b <;> decide)
    | (exfalso; have e := castZ 7 x y n _ hk (ZMod.natCast_mod n 7).symm; push_cast at e; generalize (x : ZMod 7) = a at e; generalize (y : ZMod 7) = b at e; rcases h7 with hh | hh | hh <;> rw [hh] at e <;> revert a b <;> decide)
    | (exfalso; have e := castZ 3 x y n _ hk (ZMod.natCast_mod n 3).symm; push_cast at e; generalize (x : ZMod 3) = a at e; generalize (y : ZMod 3) = b at e; rcases h3 with hh | hh <;> rw [hh] at e <;> revert a b <;> decide)
    | (exfalso; have e := castZ 16 x y n _ hk (ZMod.natCast_mod n 16).symm; push_cast at e; generalize (x : ZMod 16) = a at e; generalize (y : ZMod 16) = b at e; rcases h16 with hh | hh <;> rw [hh] at e <;> revert a b <;> decide)
    | (exfalso; have e := castZ 9 x y n _ hk (ZMod.natCast_mod n 9).symm; push_cast at e; generalize (x : ZMod 9) = a at e; generalize (y : ZMod 9) = b at e; rcases h9 with hh | hh | hh | hh | hh | hh <;> rw [hh] at e <;> revert a b <;> decide)
    | (exfalso; have e := castZ 11 x y n _ hk (ZMod.natCast_mod n 11).symm; push_cast at e; generalize (x : ZMod 11) = a at e; generalize (y : ZMod 11) = b at e; rcases h11 with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> rw [hh] at e <;> revert a b <;> decide)
    | (exfalso; have e := castZ 13 x y n _ hk (ZMod.natCast_mod n 13).symm; push_cast at e; generalize (x : ZMod 13) = a at e; generalize (y : ZMod 13) = b at e; rcases h13 with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> rw [hh] at e <;> revert a b <;> decide)
    | (exact g4 n h8 h5 h7 x y hk) | (exact g9 n h8 h5 h7 x y hk) | (exact g14 n h8 h5 h7 x y hk) | (exact g16 n h8 h5 h7 x y hk) | (exact g25 n h8 h5 h7 x y hk) | (exact g36 n h8 h5 h7 x y hk) | (exact g49 n h8 h5 h7 x y hk) | (exact g50 n h8 h5 h7 x y hk) | (exact g56 n h8 h5 h7 x y hk) | (exact g64 n h8 h5 h7 x y hk) | (exact g65 n h8 h5 h7 x y hk) | (exact g70 n h8 h5 h7 x y hk)
    | (exact g44 n h8 h5 h7 x y (by omega) hk)


theorem pos_of_seventy (n : ℕ) (h8 : n % 8 = 7) (h5 : n % 5 = 1 ∨ n % 5 = 4)
    (h7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) (r : ZMod n) (hr : r ^ 2 = -70) : 0 < a n := by
  obtain ⟨w, e, he, hne⟩ := seventy n h8 h5 h7 r hr
  exact OMA.R_OeisA261876_conjecture_1_R1_H2_R2.pos_of_family 5 3 6 96 70 n w e
    (by norm_num) he (by norm_num) (by norm_num) hne

theorem main : H1 → H2 → H3 → OMA.R_OeisA261876_conjecture_1_R1_H2_R2.H3 := by
  intro h1 h2 h3 n hn h6
  by_cases hc : ∃ k m : ℕ, n = k ^ 2 * m ∧ m % 8 = 7 ∧ (m % 5 = 1 ∨ m % 5 = 4) ∧
      (m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 4) ∧ ∃ r : ZMod m, r ^ 2 = -70
  · obtain ⟨k, m, rfl, hm8, hm5, hm7, r, hr⟩ := hc
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hn
      · exact h0
    exact OMA.R_OeisA261876_conjecture_1_R1_H2_R2.pos_mul_sq m k hk
      (pos_of_seventy m hm8 hm5 hm7 r hr)
  · have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4 ∨ n % 5 = 2 ∨ n % 5 = 3 := by omega
    have h7 : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 ∨
        n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
    rcases h5 with h5 | h5 | h5 | h5 | h5
    rotate_left 3
    · exact h1 n hn h6 (Or.inl h5)
    · exact h1 n hn h6 (Or.inr h5)
    all_goals rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
    all_goals first
      | exact h2 n hn h6 (by omega) (by omega)
      | exact h3 n hn h6 (by omega) (by omega) hc

end OMA.R_OeisA261876_conjecture_1_R1_H2_R2_H3_R1
