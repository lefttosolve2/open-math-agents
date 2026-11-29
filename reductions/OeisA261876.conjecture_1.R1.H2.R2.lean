import OMAReductions.R_OeisA261876_conjecture_1_R1
import Mathlib

/-!
# A261876, conjecture (i), the class n ≡ 7 (mod 8): what Thue's lemma settles

main proves every n = k² m (k > 0) with m ≡ 7 (mod 24) and -6 a square modulo m: Thue's
pigeonhole lemma writes such m as w² + 6 e² with e > 0, the surface point (2, 1, 1) of norm 6
scaled by e gives a representation of m, and scaling by k gives one of k² m. In particular
every prime p ≡ 7 (mod 24) is covered.

H1, H2, H3 are the remaining hard cases; main proves the list above. They are the n ≡ 7 (mod 8)
outside that list, split by n mod 24 (n mod 3):
* H1: n ≡ 23 (mod 24). No n of this class is of the form above (k² m with m ≡ 7 (mod 24) is
  7 or 15 mod 24), so H1 is the whole class.
* H2: n ≡ 15 (mod 24), not of the form above.
* H3: n ≡ 7 (mod 24), not of the form above (for example -6 is not a square mod n and n has
  no square factor k² with -6 a square mod n / k²).

Tested range: a n > 0 for every n ≡ 7 (mod 8) with n ≤ 4·10⁹ (surf2.c on the research branch
oma/OeisA261876.conjecture_1.R1.H2-research; 500 million values), which covers all three classes
over the same range as the step itself.
-/

namespace OMA.R_OeisA261876_conjecture_1_R1_H2_R2

open OeisA261876

/-- The class n ≡ 23 (mod 24). -/
def H1 : Prop := ∀ n : ℕ, n % 24 = 23 → 0 < a n

/-- The class n ≡ 15 (mod 24), outside the scaled Thue family. -/
def H2 : Prop := ∀ n : ℕ, n % 24 = 15 →
  (¬ ∃ k m : ℕ, n = k ^ 2 * m ∧ m % 24 = 7 ∧ ∃ r : ZMod m, r ^ 2 = -6) → 0 < a n

/-- The class n ≡ 7 (mod 24), outside the scaled Thue family. -/
def H3 : Prop := ∀ n : ℕ, n % 24 = 7 →
  (¬ ∃ k m : ℕ, n = k ^ 2 * m ∧ m % 24 = 7 ∧ ∃ r : ZMod m, r ^ 2 = -6) → 0 < a n

/-- Any admissible representation makes `a n` positive. -/
theorem pos_of_rep (n x y z w s : ℕ) (hz : 0 < z) (hn : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n)
    (hs : (5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z = s ^ 2) : 0 < a n := by
  have hx : x ≤ n := le_trans (Nat.le_self_pow (n := 2) two_ne_zero x) (by omega)
  have hy : y ≤ n := le_trans (Nat.le_self_pow (n := 2) two_ne_zero y) (by omega)
  have hz' : z ≤ n := le_trans (Nat.le_self_pow (n := 2) two_ne_zero z) (by omega)
  have hw : w ≤ n := le_trans (Nat.le_self_pow (n := 2) two_ne_zero w) (by omega)
  unfold a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_range.2 (by omega), ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_range.2 (by omega), ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨z, Finset.mem_Ico.2 ⟨hz, by omega⟩, ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨w, Finset.mem_range.2 (by omega), ?_⟩
  simp [isSquare, hn, hs, Nat.sqrt_eq']

/-- Scaling family: a surface point `(x0, y0, z0)` of norm `c` covers every `n = w^2 + c e^2`. -/
theorem pos_of_family (x0 y0 z0 s0 c n w e : ℕ) (hz0 : 0 < z0) (he : 0 < e)
    (hc : x0 ^ 2 + y0 ^ 2 + z0 ^ 2 = c)
    (hs0 : (5 * x0 ^ 2 + 7 * y0 ^ 2 + 9 * z0 ^ 2) * y0 * z0 = s0 ^ 2)
    (hn : n = w ^ 2 + c * e ^ 2) : 0 < a n := by
  refine pos_of_rep n (x0 * e) (y0 * e) (z0 * e) w (s0 * e ^ 2) (Nat.mul_pos hz0 he) ?_ ?_
  · rw [hn, ← hc]; ring
  · have : (5 * (x0 * e) ^ 2 + 7 * (y0 * e) ^ 2 + 9 * (z0 * e) ^ 2) * (y0 * e) * (z0 * e)
        = ((5 * x0 ^ 2 + 7 * y0 ^ 2 + 9 * z0 ^ 2) * y0 * z0) * (e ^ 2) ^ 2 := by ring
    rw [this, hs0]; ring

/-- `n = w^2 + 6 e^2` with `e > 0`: the point `(2, 1, 1)`. -/
theorem pos_of_six (n w e : ℕ) (he : 0 < e) (hn : n = w ^ 2 + 6 * e ^ 2) : 0 < a n :=
  pos_of_family 2 1 1 6 6 n w e (by norm_num) he (by norm_num) (by norm_num) hn

/-- `n = w^2 + 14 e^2` with `e > 0`: the point `(2, 1, 3)`. -/
theorem pos_of_fourteen (n w e : ℕ) (he : 0 < e) (hn : n = w ^ 2 + 14 * e ^ 2) : 0 < a n :=
  pos_of_family 2 1 3 18 14 n w e (by norm_num) he (by norm_num) (by norm_num) hn



lemma intCast_ne_zero_small (p : ℕ) (a : ℤ) (ha : a ≠ 0) (hlt : |a| < p) :
    ((a : ℤ) : ZMod p) ≠ 0 := by
  intro h0
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0
  have := Int.le_of_dvd (abs_pos.mpr ha) ((dvd_abs _ _).mpr hd)
  omega

lemma neg_six_sq (p : ℕ) (hp : p.Prime) (h : p % 24 = 7) :
    ∃ r : ZMod p, r ^ 2 = -6 := by
  have := Fact.mk hp
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : p ≠ 2 := by omega
  have h1 : ¬ IsSquare (((-1 : ℤ) : ZMod p)) := by
    push_cast
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have h2 : IsSquare (((2 : ℤ) : ZMod p)) := by
    push_cast
    exact (ZMod.exists_sq_eq_two_iff hp2).mpr (by omega)
  have hp3 : (p : ZMod 3) = 1 := by
    rw [← ZMod.natCast_mod p 3]
    have : p % 3 = 1 := by omega
    rw [this]; rfl
  have h3 : ¬ IsSquare (((3 : ℤ) : ZMod p)) := by
    have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3)
      (by omega) (by norm_num) (by omega)
    intro hs
    apply key.mp (by simpa using hs)
    rw [hp3]; exact ⟨1, by ring⟩
  have l1 : legendreSym p (-1) = -1 := (legendreSym.eq_neg_one_iff p).mpr h1
  have l3 : legendreSym p 3 = -1 := (legendreSym.eq_neg_one_iff p).mpr h3
  have l2 : legendreSym p 2 = 1 :=
    (legendreSym.eq_one_iff p (intCast_ne_zero_small p 2 (by norm_num) (by
      rw [abs_of_pos (by norm_num)]; omega))).mpr h2
  have l6 : legendreSym p (-6) = 1 := by
    have : (-6 : ℤ) = (-1) * 2 * 3 := by norm_num
    rw [this, legendreSym.mul, legendreSym.mul, l1, l2, l3]; norm_num
  have hs := (legendreSym.eq_one_iff p (intCast_ne_zero_small p (-6) (by norm_num) (by
      rw [abs_of_neg (by norm_num)]; omega))).mp l6
  obtain ⟨r, hr⟩ := hs
  exact ⟨r, by rw [sq, ← hr]; push_cast; ring⟩

lemma no_sq7 (n : ℤ) (h : n ^ 2 % 8 = 7) : False := by
  have : ((n ^ 2 : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) := by
    rw [← ZMod.intCast_mod (n ^ 2) 8]; push_cast; rw [h]; rfl
  push_cast at this
  generalize (n : ZMod 8) = a at this
  revert a; decide

lemma thue (p : ℕ) (h : p % 24 = 7) (r : ZMod p) (hr : r ^ 2 = -6) :
    ∃ x y : ℤ, 0 < x ^ 2 + 6 * y ^ 2 ∧ x ^ 2 + 6 * y ^ 2 < 7 * p ∧
      (p : ℤ) ∣ x ^ 2 + 6 * y ^ 2 := by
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

lemma finish (p : ℕ) (h : p % 24 = 7) (u v : ℤ) (huv : (p : ℤ) = u ^ 2 + 6 * v ^ 2) :
    ∃ w e : ℕ, 0 < e ∧ p = w ^ 2 + 6 * e ^ 2 := by
  refine ⟨u.natAbs, v.natAbs, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos v.natAbs with h0 | h0
    · exfalso
      have : v = 0 := Int.natAbs_eq_zero.mp h0
      subst this
      apply no_sq7 u
      omega
    · exact h0
  · have h1 : ((u.natAbs ^ 2 + 6 * v.natAbs ^ 2 : ℕ) : ℤ) = u ^ 2 + 6 * v ^ 2 := by
      push_cast
      rw [sq_abs, sq_abs]
    exact_mod_cast huv.trans h1.symm

lemma castZ (n : ℕ) (x y : ℤ) (p : ℕ) (k : ℤ) (hk : x ^ 2 + 6 * y ^ 2 = p * k)
    (hp : (p : ZMod n) = ((p % n : ℕ) : ZMod n)) :
    (x : ZMod n) ^ 2 + 6 * (y : ZMod n) ^ 2 = ((p % n : ℕ) : ZMod n) * (k : ZMod n) := by
  have := congrArg (Int.cast : ℤ → ZMod n) hk
  push_cast at this
  rw [this, hp]

theorem seven_mod_24_of_sq (n : ℕ) (h : n % 24 = 7) (r : ZMod n) (hr : r ^ 2 = -6) :
    ∃ w e : ℕ, 0 < e ∧ n = w ^ 2 + 6 * e ^ 2 := by
  obtain ⟨x, y, hpos, hlt, k, hk⟩ := thue n h r hr
  have hp0 : (0 : ℤ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hk0 : 0 < k := by
    by_contra hc; push Not at hc; nlinarith
  have hk7 : k < 7 := by
    by_contra hc; push Not at hc; nlinarith
  have h3 : n % 3 = 1 := by omega
  have h9 : n % 9 = 1 ∨ n % 9 = 4 ∨ n % 9 = 7 := by omega
  interval_cases k
  · exact finish n h x y (by linarith)
  · exfalso
    have e := castZ 3 x y n 2 hk (ZMod.natCast_mod n 3).symm
    rw [h3] at e
    push_cast at e
    generalize (x : ZMod 3) = a at e
    generalize (y : ZMod 3) = b at e
    revert a b; decide
  · exfalso
    have e := castZ 9 x y n 3 hk (ZMod.natCast_mod n 9).symm
    push_cast at e
    generalize (x : ZMod 9) = a at e
    generalize (y : ZMod 9) = b at e
    rcases h9 with h9 | h9 | h9 <;> rw [h9] at e <;> revert a b <;> decide
  · have h2x : (2 : ℤ) ∣ x := Int.prime_two.dvd_of_dvd_pow (n := 2)
      ⟨2 * n - 3 * y ^ 2, by linarith⟩
    obtain ⟨a, rfl⟩ := h2x
    have h2y : (2 : ℤ) ∣ y := by
      have hd : (2 : ℤ) ∣ 3 * y ^ 2 := ⟨n - a ^ 2, by linarith⟩
      rcases Int.prime_two.dvd_or_dvd hd with h23 | h2y
      · norm_num at h23
      · exact Int.prime_two.dvd_of_dvd_pow h2y
    obtain ⟨b, rfl⟩ := h2y
    exact finish n h a b (by linarith)
  · exfalso
    have e := castZ 3 x y n 5 hk (ZMod.natCast_mod n 3).symm
    rw [h3] at e
    push_cast at e
    generalize (x : ZMod 3) = a at e
    generalize (y : ZMod 3) = b at e
    revert a b; decide
  · have h2x : (2 : ℤ) ∣ x := Int.prime_two.dvd_of_dvd_pow (n := 2)
      ⟨3 * n - 3 * y ^ 2, by linarith⟩
    have h3x : (3 : ℤ) ∣ x := Int.prime_three.dvd_of_dvd_pow (n := 2)
      ⟨2 * n - 2 * y ^ 2, by linarith⟩
    have h6x : (6 : ℤ) ∣ x := by
      have := (show IsCoprime (2 : ℤ) 3 by norm_num).mul_dvd h2x h3x
      simpa using this
    obtain ⟨a, rfl⟩ := h6x
    exact finish n h y a (by linarith)

theorem prime_seven_mod_24 (p : ℕ) (hp : p.Prime) (h : p % 24 = 7) :
    ∃ w e : ℕ, 0 < e ∧ p = w ^ 2 + 6 * e ^ 2 := by
  obtain ⟨r, hr⟩ := neg_six_sq p hp h
  exact seven_mod_24_of_sq p h r hr


/-- Partial result: `0 < a p` for every prime `p ≡ 7 (mod 24)`. -/
theorem pos_of_prime_seven_mod_24 (p : ℕ) (hp : p.Prime) (h : p % 24 = 7) : 0 < a p := by
  obtain ⟨w, e, he, hpe⟩ := prime_seven_mod_24 p hp h
  exact pos_of_six p w e he hpe

/-- Partial result: `0 < a n` for every `n ≡ 7 (mod 24)` modulo which `-6` is a square. -/
theorem pos_of_seven_mod_24_of_sq (n : ℕ) (h : n % 24 = 7) (r : ZMod n) (hr : r ^ 2 = -6) :
    0 < a n := by
  obtain ⟨w, e, he, hne⟩ := seven_mod_24_of_sq n h r hr
  exact pos_of_six n w e he hne

/-- Converse of `pos_of_rep`: a positive count yields a representation. -/
theorem rep_of_pos (n : ℕ) (h : 0 < a n) : ∃ x y z w s : ℕ, 0 < z ∧
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ (5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z = s ^ 2 := by
  unfold a at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨z, hz, hz'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz'
  simp only [isSquare, ne_eq, ite_eq_right_iff, Bool.and_eq_true, beq_iff_eq, and_imp,
    Classical.not_imp] at hw
  exact ⟨x, y, z, w, _, (Finset.mem_Ico.1 hz).1, hw.1, hw.2.1.symm⟩

/-- Scaling: `0 < a m` gives `0 < a (k^2 m)` for `k > 0`. -/
theorem pos_mul_sq (m k : ℕ) (hk : 0 < k) (h : 0 < a m) : 0 < a (k ^ 2 * m) := by
  obtain ⟨x, y, z, w, s, hz, hn, hs⟩ := rep_of_pos m h
  refine pos_of_rep _ (k * x) (k * y) (k * z) (k * w) (k ^ 2 * s) (Nat.mul_pos hk hz) ?_ ?_
  · rw [← hn]; ring
  · have : (5 * (k * x) ^ 2 + 7 * (k * y) ^ 2 + 9 * (k * z) ^ 2) * (k * y) * (k * z)
        = (k ^ 2) ^ 2 * ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z) := by ring
    rw [this, hs]; ring


theorem main : H1 → H2 → H3 → OMA.R_OeisA261876_conjecture_1_R1.H2 := by
  intro h1 h2 h3 n hn
  by_cases hc : ∃ k m : ℕ, n = k ^ 2 * m ∧ m % 24 = 7 ∧ ∃ r : ZMod m, r ^ 2 = -6
  · obtain ⟨k, m, rfl, hm, r, hr⟩ := hc
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hn
      · exact h0
    exact pos_mul_sq m k hk (pos_of_seven_mod_24_of_sq m hm r hr)
  · have : n % 24 = 7 ∨ n % 24 = 15 ∨ n % 24 = 23 := by omega
    rcases this with h | h | h
    · exact h3 n h hc
    · exact h2 n h hc
    · exact h1 n h

end OMA.R_OeisA261876_conjecture_1_R1_H2_R2
