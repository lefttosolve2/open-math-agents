import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-! The four-prime core with the odd exponent at `5`: primes `p < r < s` with `7 ≤ p ≤ 19`.
Write `ρ(x, e) = σ (x ^ e) / (x ^ e + 1)`; it increases with `e` and stays below `x / (x - 1)`,
and the equation says `ρ(p, 2a) * ρ(r, 2b) * ρ(s, 2c) * ρ(5, n) = 10 / 7`. Two facts are used.

* Sizes. As `n ≥ 31`, the last ratio lies between `ρ(5, 31)` and `5 / 4`, so the three others
  multiply to `8 / 7` up to a factor `1 + 10 ^ (-21)`. Each even exponent is split into its
  first few exact values and a tail squeezed between `ρ(x, k)` and `x / (x - 1)`; the bounds
  are linear in the prime that is still unknown, which confines it to a short window.
* A residue obstruction. A prime `l` that is `11` or `19` mod `20` divides neither `x ^ 2 + 1`
  (as `l` is `3` mod `4`) nor `5 ^ n + 1` with `n` odd (as `5` is a square mod `l`), so it
  cannot divide `σ (x ^ (2k))` for any of the three primes; for instance `19` divides
  `σ (7 ^ 2)` and `σ (11 ^ 2)`.

The case tree below (about sixty leaves) was found by an exact search and is checked here. -/

namespace OMA
open scoped ArithmeticFunction.sigma

/-- Closed form of the divisor sum of a prime power. -/
private theorem t63880_geo {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) + 1 = p * p ^ a := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    ring

/-- The ratio `ρ(p, a)` is at least `ρ(p, k)` when `k ≤ a`; here `T` stands for `σ (p ^ k)`. -/
private theorem t63880_lower {p : ℕ} (hp : p.Prime) {k a T : ℕ} (hk : k ≤ a)
    (hT : (p - 1) * T + 1 = p * p ^ k) : T * (p ^ a + 1) ≤ σ 1 (p ^ a) * (p ^ k + 1) := by
  have hS := t63880_geo hp a
  have htx : p ^ k ≤ p ^ a := Nat.pow_le_pow_right hp.pos hk
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel] at hS hT
  have hm : 0 < m := by
    have := hp.two_le
    omega
  generalize σ 1 ((m + 1) ^ a) = S at hS ⊢
  generalize (m + 1) ^ a = x at hS htx ⊢
  generalize (m + 1) ^ k = t at hT htx ⊢
  refine Nat.le_of_mul_le_mul_left ?_ hm
  have e1 : m * (T * (x + 1)) + (x + 1) = (m + 1) * t * (x + 1) := by
    rw [← hT]
    ring
  have e2 : m * (S * (t + 1)) + (t + 1) = (m + 1) * x * (t + 1) := by
    rw [← hS]
    ring
  nlinarith [Nat.mul_le_mul_left m htx]

/-- The exact value of the ratio, as an upper bound. -/
private theorem t63880_exu {p : ℕ} (hp : p.Prime) (k : ℕ) {T : ℕ}
    (hT : (p - 1) * T + 1 = p * p ^ k) : (p ^ k + 1) * σ 1 (p ^ k) ≤ T * (p ^ k + 1) := by
  have h := t63880_geo hp k
  have hp1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hST : σ 1 (p ^ k) = T :=
    Nat.eq_of_mul_eq_mul_left hp1 (Nat.add_right_cancel (h.trans hT.symm))
  exact le_of_eq (by rw [hST, Nat.mul_comm])

/-- The ratio `ρ(p, a)` is below `(c + 1) / c` as soon as `c + 1 ≤ p`. -/
private theorem t63880_upc {p : ℕ} (hp : p.Prime) (a : ℕ) {c : ℕ} (hc : c + 1 ≤ p) :
    c * σ 1 (p ^ a) ≤ (c + 1) * (p ^ a + 1) := by
  have h := t63880_geo hp a
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel] at h
  have hm : 0 < m := by
    have := hp.two_le
    omega
  have hcm : c ≤ m := by omega
  generalize σ 1 ((m + 1) ^ a) = S at h ⊢
  generalize (m + 1) ^ a = x at h ⊢
  refine Nat.le_of_mul_le_mul_left (?_ : m * (c * S) ≤ m * ((c + 1) * (x + 1))) hm
  have e1 : m * (c * S) + c = c * ((m + 1) * x) := by
    rw [← h]
    ring
  nlinarith [Nat.mul_le_mul_right x hcm]

/-- The ratio `ρ(p, a)` is below `p / (p - 1)`. -/
private theorem t63880_upper {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) ≤ p * (p ^ a + 1) := by
  have h := t63880_geo hp a
  have hpos := hp.pos
  rw [mul_add, mul_one]
  omega

/-- A lower bound for the ratio that is linear in the prime: `ρ(p, e) ≥ (p + 2) / (p + 1)`
once `e ≥ 2`. -/
private theorem t63880_low2 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p + 2) * (p ^ e + 1) ≤ σ 1 (p ^ e) * (p + 1) := by
  have h := t63880_geo hp e
  have hx : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel] at h
  have hm : 0 < m := by
    have := hp.two_le
    omega
  generalize σ 1 ((m + 1) ^ e) = S at h ⊢
  generalize (m + 1) ^ e = x at h hx ⊢
  refine Nat.le_of_mul_le_mul_left ?_ hm
  have e1 : m * (S * (m + 1 + 1)) + (m + 2) = (m + 1) * x * (m + 2) := by
    rw [← h]
    ring
  nlinarith [hx, Nat.zero_le (m * m)]

/-- The ratio is at least one. -/
private theorem t63880_low1 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    1 * (p ^ e + 1) ≤ σ 1 (p ^ e) * 1 := by
  have h := t63880_low2 hp he
  rw [one_mul, mul_one]
  refine Nat.le_of_mul_le_mul_right (le_trans ?_ h) (Nat.succ_pos p)
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Four lower bounds on the ratios multiply to at most `10 / 7`. -/
private theorem t63880_lo {A B C D X Y Z W T U V K t u v k : ℕ}
    (h : 7 * (A * B * C * D) = 10 * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)))
    (h1 : T * (X + 1) ≤ A * t) (h2 : U * (Y + 1) ≤ B * u) (h3 : V * (Z + 1) ≤ C * v)
    (h4 : K * (W + 1) ≤ D * k) :
    7 * (T * U * V * K) ≤ 10 * (t * u * v * k) := by
  have key : 7 * (T * U * V * K) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) ≤
      10 * (t * u * v * k) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) :=
    calc 7 * (T * U * V * K) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1))
        = 7 * (T * (X + 1) * (U * (Y + 1)) * (V * (Z + 1)) * (K * (W + 1))) := by ring
      _ ≤ 7 * (A * t * (B * u) * (C * v) * (D * k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
      _ = 7 * (A * B * C * D) * (t * u * v * k) := by ring
      _ = 10 * (t * u * v * k) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) := by
        rw [h]
        ring
  exact Nat.le_of_mul_le_mul_right key
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
      (Nat.succ_pos _))

/-- Four upper bounds on the ratios multiply to at least `10 / 7`. -/
private theorem t63880_up {A B C D X Y Z W m n k j P Q R S : ℕ}
    (h : 7 * (A * B * C * D) = 10 * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)))
    (h1 : m * A ≤ P * (X + 1)) (h2 : n * B ≤ Q * (Y + 1)) (h3 : k * C ≤ R * (Z + 1))
    (h4 : j * D ≤ S * (W + 1)) :
    10 * (m * n * k * j) ≤ 7 * (P * Q * R * S) := by
  have key : 10 * (m * n * k * j) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) ≤
      7 * (P * Q * R * S) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) :=
    calc 10 * (m * n * k * j) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1))
        = m * n * k * j * (10 * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1))) := by ring
      _ = 7 * (m * A * (n * B) * (k * C) * (j * D)) := by
        rw [← h]
        ring
      _ ≤ 7 * (P * (X + 1) * (Q * (Y + 1)) * (R * (Z + 1)) * (S * (W + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
      _ = 7 * (P * Q * R * S) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) := by ring
  exact Nat.le_of_mul_le_mul_right key
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
      (Nat.succ_pos _))

/-- Minus one is not a square modulo a prime that is `3` mod `4`. -/
private theorem t63880_ev {l : ℕ} (hl : l.Prime) (h4 : l % 4 = 3) (x : ℕ) {e : ℕ}
    (he : e % 2 = 0) : ¬ l ∣ x ^ e + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m * 2 := ⟨e / 2, by omega⟩
  intro hd
  have := Fact.mk hl
  have h0 : ((x ^ (m * 2) + 1 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [pow_mul] at h0
  push_cast at h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left h0) h4

/-- A prime that is `11` or `19` mod `20` never divides `5 ^ n + 1` with `n` odd: `5` is a
square modulo such a prime and minus one is not. -/
private theorem t63880_five {l : ℕ} (hl : l.Prime) (h20 : l % 20 = 11 ∨ l % 20 = 19) {n : ℕ}
    (hn : n % 2 = 1) : ¬ l ∣ 5 ^ n + 1 := by
  intro hd
  have := Fact.mk hl
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hl2 : l ≠ 2 := by omega
  have hsq5 : IsSquare ((l : ℕ) : ZMod 5) := by
    rw [← ZMod.natCast_mod l 5]
    rcases (show l % 5 = 1 ∨ l % 5 = 4 by omega) with h | h <;> rw [h]
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by norm_num) hl2).1 hsq5
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have h0 : ((5 ^ (2 * m + 1) + 1 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at h0 hz
  have h1 : (z * (5 : ZMod l) ^ m) ^ 2 = -1 := by
    have e1 : (z * (5 : ZMod l) ^ m) ^ 2 = 5 ^ (2 * m + 1) := by
      rw [mul_pow, pow_two z, ← hz]
      ring
    rw [e1]
    exact eq_neg_of_add_eq_zero_left h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one h1 (by omega)

/-- A prime `l` that is `11` or `19` mod `20` cannot divide one of the three divisor sums. -/
private theorem t63880_qr {l A B C D x y z e f g n : ℕ} (hl : l.Prime)
    (h20 : l % 20 = 11 ∨ l % 20 = 19) (he : e % 2 = 0) (hf : f % 2 = 0) (hg : g % 2 = 0)
    (hn : n % 2 = 1)
    (h : 7 * (A * B * C * D) = 10 * ((x ^ e + 1) * (y ^ f + 1) * (z ^ g + 1) * (5 ^ n + 1)))
    (hd : l ∣ A * B * C) : False := by
  have h1 : l ∣ 10 * ((x ^ e + 1) * (y ^ f + 1) * (z ^ g + 1) * (5 ^ n + 1)) := by
    rw [← h]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hd D) 7
  have h4 : l % 4 = 3 := by omega
  rcases hl.dvd_mul.1 h1 with h2 | h2
  · have := Nat.le_of_dvd (by norm_num) h2
    omega
  · rcases hl.dvd_mul.1 h2 with h3 | h3
    · rcases hl.dvd_mul.1 h3 with h5 | h5
      · rcases hl.dvd_mul.1 h5 with h6 | h6
        · exact t63880_ev hl h4 x he h6
        · exact t63880_ev hl h4 y hf h6
      · exact t63880_ev hl h4 z hg h5
    · exact t63880_five hl h20 hn h3

/-- The exact value of a divisor sum inherits the divisors of its closed form. -/
private theorem t63880_dv {p : ℕ} (hp : p.Prime) {k T l : ℕ}
    (hT : (p - 1) * T + 1 = p * p ^ k) (hd : l ∣ T) : l ∣ σ 1 (p ^ k) := by
  have h := t63880_geo hp k
  have hp1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hST : σ 1 (p ^ k) = T :=
    Nat.eq_of_mul_eq_mul_left hp1 (Nat.add_right_cancel (h.trans hT.symm))
  rw [hST]
  exact hd

/-- The obstruction at the first, second and third prime: `T` is the divisor sum and `l` a
prime factor of it that is `11` or `19` mod `20`. -/
private theorem t63880_q1 {p B C D y z k f g n : ℕ} (hp : p.Prime) (l T : ℕ) (hl : l.Prime)
    (h20 : l % 20 = 11 ∨ l % 20 = 19) (hT : (p - 1) * T + 1 = p * p ^ k) (hd : l ∣ T)
    (he : k % 2 = 0) (hf : f % 2 = 0) (hg : g % 2 = 0) (hn : n % 2 = 1)
    (h : 7 * (σ 1 (p ^ k) * B * C * D) =
      10 * ((p ^ k + 1) * (y ^ f + 1) * (z ^ g + 1) * (5 ^ n + 1))) : False :=
  t63880_qr hl h20 he hf hg hn h
    (Dvd.dvd.mul_right (Dvd.dvd.mul_right (t63880_dv hp hT hd) _) _)

private theorem t63880_q2 {p A C D x z k e g n : ℕ} (hp : p.Prime) (l T : ℕ) (hl : l.Prime)
    (h20 : l % 20 = 11 ∨ l % 20 = 19) (hT : (p - 1) * T + 1 = p * p ^ k) (hd : l ∣ T)
    (he : e % 2 = 0) (hf : k % 2 = 0) (hg : g % 2 = 0) (hn : n % 2 = 1)
    (h : 7 * (A * σ 1 (p ^ k) * C * D) =
      10 * ((x ^ e + 1) * (p ^ k + 1) * (z ^ g + 1) * (5 ^ n + 1))) : False :=
  t63880_qr hl h20 he hf hg hn h
    (Dvd.dvd.mul_right (Dvd.dvd.mul_left (t63880_dv hp hT hd) _) _)

private theorem t63880_q3 {p A B D x y k e f n : ℕ} (hp : p.Prime) (l T : ℕ) (hl : l.Prime)
    (h20 : l % 20 = 11 ∨ l % 20 = 19) (hT : (p - 1) * T + 1 = p * p ^ k) (hd : l ∣ T)
    (he : e % 2 = 0) (hf : f % 2 = 0) (hg : k % 2 = 0) (hn : n % 2 = 1)
    (h : 7 * (A * B * σ 1 (p ^ k) * D) =
      10 * ((x ^ e + 1) * (y ^ f + 1) * (p ^ k + 1) * (5 ^ n + 1))) : False :=
  t63880_qr hl h20 he hf hg hn h (Dvd.dvd.mul_left (t63880_dv hp hT hd) _)

private theorem t63880_c11_T4_29 {s e f g n : ℕ} (hs : s.Prime) (hrs : 29 < s) (he : 4 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (11 ^ e) * σ 1 (29 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((11 ^ e + 1) * (29 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 11 := by norm_num
  have hr : Nat.Prime 29 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 10) (by norm_num)
  have Ur := t63880_upc hr f (c := 28) (by norm_num)
  rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
  · have Lr := t63880_lower hr (le_refl 2) (T := 871) (by norm_num)
    have Ur := t63880_exu hr 2 (T := 871) (by norm_num)
    rcases (show e = 4 ∨ 6 ≤ e by omega) with rfl | he
    · have Lp := t63880_lower hp (le_refl 4) (T := 16105) (by norm_num)
      have Up := t63880_exu hp 4 (T := 16105) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 225 ≤ s ∧ s ≤ 226 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      interval_cases s <;> exact absurd hs (by norm_num)
    · have Lp := t63880_lower hp he (T := 1948717) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 228 ≤ s ∧ s ≤ 229 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      obtain rfl : s = 229 := by
        interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
      rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg
      · have Us := t63880_exu hs 2 (T := 52671) (by norm_num)
        exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
      · have Ls := t63880_lower hs hg (T := 2762120141) (by norm_num)
        exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
  · have Lr := t63880_lower hr hf (T := 732541) (by norm_num)
    rcases (show e = 4 ∨ 6 ≤ e by omega) with rfl | he
    · have Lp := t63880_lower hp (le_refl 4) (T := 16105) (by norm_num)
      have Up := t63880_exu hp 4 (T := 16105) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 311 ≤ s ∧ s ≤ 312 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      obtain rfl : s = 311 := by
        interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
      have Ls := t63880_lower hs hg (T := 97033) (by norm_num)
      exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
    · have Lp := t63880_lower hp he (T := 1948717) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 318 ≤ s ∧ s ≤ 320 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      interval_cases s <;> exact absurd hs (by norm_num)

private theorem t63880_c11_T4_31 {s e f g n : ℕ} (hs : s.Prime) (hrs : 31 < s) (he : 4 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (11 ^ e) * σ 1 (31 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((11 ^ e + 1) * (31 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 11 := by norm_num
  have hr : Nat.Prime 31 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Lp := t63880_lower hp he (T := 16105) (by norm_num)
  have Up := t63880_upc hp e (c := 10) (by norm_num)
  have Ur := t63880_upc hr f (c := 30) (by norm_num)
  rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
  · exact t63880_q2 hr 331 993 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
  · have Lr := t63880_lower hr hf (T := 954305) (by norm_num)
    obtain ⟨hlo, hhi⟩ : 181 ≤ s ∧ s ≤ 184 := by
      have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
      have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
      omega
    obtain rfl : s = 181 := by
      interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
    have Ls := t63880_lower hs hg (T := 32943) (by norm_num)
    exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)

private theorem t63880_c11_T4_37 {s e f g n : ℕ} (hs : s.Prime) (hrs : 37 < s) (he : 4 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (11 ^ e) * σ 1 (37 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((11 ^ e + 1) * (37 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 11 := by norm_num
  have hr : Nat.Prime 37 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Lp := t63880_lower hp he (T := 16105) (by norm_num)
  have Up := t63880_upc hp e (c := 10) (by norm_num)
  have Lr := t63880_lower hr hf (T := 1407) (by norm_num)
  have Ur := t63880_upc hr f (c := 36) (by norm_num)
  obtain ⟨hlo, hhi⟩ : 85 ≤ s ∧ s ≤ 92 := by
    have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
    have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
    omega
  obtain rfl : s = 89 := by
    interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
  have Ls := t63880_lower hs hg (T := 8011) (by norm_num)
  have Us := t63880_upc hs g (c := 88) (by norm_num)
  rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
  · have Ur := t63880_exu hr 2 (T := 1407) (by norm_num)
    exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
  · have Lr := t63880_lower hr hf (T := 1926221) (by norm_num)
    exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)

private theorem t63880_c11_T4_41 {s e f g n : ℕ} (hs : s.Prime) (hrs : 41 < s) (he : 4 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (11 ^ e) * σ 1 (41 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((11 ^ e + 1) * (41 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 11 := by norm_num
  have hr : Nat.Prime 41 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Lp := t63880_lower hp he (T := 16105) (by norm_num)
  have Up := t63880_upc hp e (c := 10) (by norm_num)
  have Lr := t63880_lower hr hf (T := 1723) (by norm_num)
  have Ur := t63880_upc hr f (c := 40) (by norm_num)
  obtain ⟨hlo, hhi⟩ : 69 ≤ s ∧ s ≤ 74 := by
    have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
    have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
    omega
  have hw : s = 71 ∨ s = 73 := by
    interval_cases s <;> first | omega | exact absurd hs (by norm_num)
  rcases hw with rfl | rfl
  · have Ls := t63880_lower hs hg (T := 5113) (by norm_num)
    have Us := t63880_upc hs g (c := 70) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · have Lr := t63880_lower hr (le_refl 2) (T := 1723) (by norm_num)
      have Ur := t63880_exu hr 2 (T := 1723) (by norm_num)
      rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg
      · have Us := t63880_exu hs 2 (T := 5113) (by norm_num)
        exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
      · have Ls := t63880_lower hs hg (T := 25774705) (by norm_num)
        rcases (show e = 4 ∨ 6 ≤ e by omega) with rfl | he
        · have Up := t63880_exu hp 4 (T := 16105) (by norm_num)
          exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
        · have Lp := t63880_lower hp he (T := 1948717) (by norm_num)
          exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
    · have Lr := t63880_lower hr hf (T := 2896405) (by norm_num)
      exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
  · have Us := t63880_upc hs g (c := 72) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · have Ur := t63880_exu hr 2 (T := 1723) (by norm_num)
      exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
    · have Lr := t63880_lower hr hf (T := 2896405) (by norm_num)
      rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg
      · have Ls := t63880_lower hs (le_refl 2) (T := 5403) (by norm_num)
        have Us := t63880_exu hs 2 (T := 5403) (by norm_num)
        rcases (show e = 4 ∨ 6 ≤ e by omega) with rfl | he
        · have Lp := t63880_lower hp (le_refl 4) (T := 16105) (by norm_num)
          have Up := t63880_exu hp 4 (T := 16105) (by norm_num)
          rcases (show f = 4 ∨ 6 ≤ f by omega) with rfl | hf
          · have Ur := t63880_exu hr 4 (T := 2896405) (by norm_num)
            exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
          · have Lr := t63880_lower hr hf (T := 4868856847) (by norm_num)
            exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
        · have Lp := t63880_lower hp he (T := 1948717) (by norm_num)
          exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
      · have Ls := t63880_lower hs hg (T := 28792661) (by norm_num)
        exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)

private theorem t63880_c11_T4_43 {s e f g n : ℕ} (hs : s.Prime) (hrs : 43 < s) (he : 4 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (11 ^ e) * σ 1 (43 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((11 ^ e + 1) * (43 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 11 := by norm_num
  have hr : Nat.Prime 43 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Lp := t63880_lower hp he (T := 16105) (by norm_num)
  have Up := t63880_upc hp e (c := 10) (by norm_num)
  have Lr := t63880_lower hr hf (T := 1893) (by norm_num)
  have Ur := t63880_upc hr f (c := 42) (by norm_num)
  obtain ⟨hlo, hhi⟩ : 64 ≤ s ∧ s ≤ 68 := by
    have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
    have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
    omega
  obtain rfl : s = 67 := by
    interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
  have Ls := t63880_lower hs hg (T := 4557) (by norm_num)
  rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
  · exact t63880_q2 hr 631 1893 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
  · have Lr := t63880_lower hr hf (T := 3500201) (by norm_num)
    exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)

private theorem t63880_c11_T4_47 {s e f g n : ℕ} (hs : s.Prime) (hrs : 47 < s) (he : 4 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (11 ^ e) * σ 1 (47 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((11 ^ e + 1) * (47 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 11 := by norm_num
  have hr : Nat.Prime 47 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Lp := t63880_lower hp he (T := 16105) (by norm_num)
  have Up := t63880_upc hp e (c := 10) (by norm_num)
  have Lr := t63880_lower hr hf (T := 2257) (by norm_num)
  have Ur := t63880_upc hr f (c := 46) (by norm_num)
  obtain ⟨hlo, hhi⟩ : 57 ≤ s ∧ s ≤ 60 := by
    have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
    have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
    omega
  obtain rfl : s = 59 := by
    interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
  have Ls := t63880_lower hs hg (T := 3541) (by norm_num)
  have Us := t63880_upc hs g (c := 58) (by norm_num)
  rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
  · have Ur := t63880_exu hr 2 (T := 2257) (by norm_num)
    exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
  · have Lr := t63880_lower hr hf (T := 4985761) (by norm_num)
    exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)

private theorem t63880_c13_T2_17 {s e f g n : ℕ} (hs : s.Prime) (hrs : 17 < s) (he : 2 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (13 ^ e) * σ 1 (17 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((13 ^ e + 1) * (17 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 13 := by norm_num
  have hr : Nat.Prime 17 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Lr := t63880_lower hr hf (T := 307) (by norm_num)
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he
  · have Lp := t63880_lower hp (le_refl 2) (T := 183) (by norm_num)
    have Up := t63880_exu hp 2 (T := 183) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · have Lr := t63880_lower hr (le_refl 2) (T := 307) (by norm_num)
      have Ur := t63880_exu hr 2 (T := 307) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 347 ≤ s ∧ s ≤ 348 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      obtain rfl : s = 347 := by
        interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
      have Ls := t63880_lower hs hg (T := 120757) (by norm_num)
      exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
    · have Lr := t63880_lower hr hf (T := 88741) (by norm_num)
      have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
      omega
  · have Lp := t63880_lower hp he (T := 30941) (by norm_num)
    have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
    omega

private theorem t63880_c13_T2_19 {s e f g n : ℕ} (hs : s.Prime) (hrs : 19 < s) (he : 2 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (13 ^ e) * σ 1 (19 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((13 ^ e + 1) * (19 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 13 := by norm_num
  have hr : Nat.Prime 19 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 12) (by norm_num)
  have Ur := t63880_upc hr f (c := 18) (by norm_num)
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he
  · have Lp := t63880_lower hp (le_refl 2) (T := 183) (by norm_num)
    have Up := t63880_exu hp 2 (T := 183) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · have Lr := t63880_lower hr (le_refl 2) (T := 381) (by norm_num)
      have Ur := t63880_exu hr 2 (T := 381) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 114 ≤ s ∧ s ≤ 115 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      interval_cases s <;> exact absurd hs (by norm_num)
    · have Lr := t63880_lower hr hf (T := 137561) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 172 ≤ s ∧ s ≤ 173 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      obtain rfl : s = 173 := by
        interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
      rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg
      · have Us := t63880_exu hs 2 (T := 30103) (by norm_num)
        exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
      · have Ls := t63880_lower hs hg (T := 900952861) (by norm_num)
        exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
  · have Lp := t63880_lower hp he (T := 30941) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · have Lr := t63880_lower hr (le_refl 2) (T := 381) (by norm_num)
      have Ur := t63880_exu hr 2 (T := 381) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 421 ≤ s ∧ s ≤ 429 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      obtain rfl : s = 421 := by
        interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
      have Ls := t63880_lower hs hg (T := 177663) (by norm_num)
      exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
    · have Lr := t63880_lower hr hf (T := 137561) (by norm_num)
      have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
      omega

private theorem t63880_c13_T2_23 {s e f g n : ℕ} (hs : s.Prime) (hrs : 23 < s) (he : 2 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (13 ^ e) * σ 1 (23 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((13 ^ e + 1) * (23 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 13 := by norm_num
  have hr : Nat.Prime 23 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 12) (by norm_num)
  have Ur := t63880_upc hr f (c := 22) (by norm_num)
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he
  · have Lp := t63880_lower hp (le_refl 2) (T := 183) (by norm_num)
    have Up := t63880_exu hp 2 (T := 183) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · exact t63880_q2 hr 79 553 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
    · have Lr := t63880_lower hr hf (T := 292561) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 64 ≤ s ∧ s ≤ 65 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      interval_cases s <;> exact absurd hs (by norm_num)
  · have Lp := t63880_lower hp he (T := 30941) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · exact t63880_q2 hr 79 553 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
    · have Lr := t63880_lower hr hf (T := 292561) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 109 ≤ s ∧ s ≤ 111 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      obtain rfl : s = 109 := by
        interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
      have Ls := t63880_lower hs hg (T := 11991) (by norm_num)
      exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)

private theorem t63880_c13_T2_29 {s e f g n : ℕ} (hs : s.Prime) (hrs : 29 < s) (he : 2 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (13 ^ e) * σ 1 (29 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((13 ^ e + 1) * (29 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 13 := by norm_num
  have hr : Nat.Prime 29 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 12) (by norm_num)
  have Lr := t63880_lower hr hf (T := 871) (by norm_num)
  have Ur := t63880_upc hr f (c := 28) (by norm_num)
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he
  · have Lp := t63880_lower hp (le_refl 2) (T := 183) (by norm_num)
    have Up := t63880_exu hp 2 (T := 183) (by norm_num)
    obtain ⟨hlo, hhi⟩ : 37 ≤ s ∧ s ≤ 40 := by
      have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
      have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
      omega
    obtain rfl : s = 37 := by
      interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
    have Ls := t63880_lower hs hg (T := 1407) (by norm_num)
    exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
  · have Lp := t63880_lower hp he (T := 30941) (by norm_num)
    obtain ⟨hlo, hhi⟩ : 50 ≤ s ∧ s ≤ 54 := by
      have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
      have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
      omega
    obtain rfl : s = 53 := by
      interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
    have Ls := t63880_lower hs hg (T := 2863) (by norm_num)
    have Us := t63880_upc hs g (c := 52) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · have Ur := t63880_exu hr 2 (T := 871) (by norm_num)
      exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
    · have Lr := t63880_lower hr hf (T := 732541) (by norm_num)
      exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)

private theorem t63880_c13_T2_31 {s e f g n : ℕ} (hs : s.Prime) (hrs : 31 < s) (he : 2 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (13 ^ e) * σ 1 (31 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((13 ^ e + 1) * (31 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 13 := by norm_num
  have hr : Nat.Prime 31 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 12) (by norm_num)
  have Lr := t63880_lower hr hf (T := 993) (by norm_num)
  have Ur := t63880_upc hr f (c := 30) (by norm_num)
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he
  · have Lp := t63880_lower hp (le_refl 2) (T := 183) (by norm_num)
    have Up := t63880_exu hp 2 (T := 183) (by norm_num)
    obtain ⟨hlo, hhi⟩ : 35 ≤ s ∧ s ≤ 37 := by
      have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
      have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
      omega
    obtain rfl : s = 37 := by
      interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · exact t63880_q2 hr 331 993 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
    · have Lr := t63880_lower hr hf (T := 954305) (by norm_num)
      rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg
      · have Us := t63880_exu hs 2 (T := 1407) (by norm_num)
        exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
      · have Ls := t63880_lower hs hg (T := 1926221) (by norm_num)
        exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
  · have Lp := t63880_lower hp he (T := 30941) (by norm_num)
    obtain ⟨hlo, hhi⟩ : 45 ≤ s ∧ s ≤ 48 := by
      have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
      have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
      omega
    obtain rfl : s = 47 := by
      interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
    have Ls := t63880_lower hs hg (T := 2257) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · exact t63880_q2 hr 331 993 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
    · have Lr := t63880_lower hr hf (T := 954305) (by norm_num)
      exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)

private theorem t63880_c13_T2_37 {s e f g n : ℕ} (hs : s.Prime) (hrs : 37 < s) (he : 2 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (13 ^ e) * σ 1 (37 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((13 ^ e + 1) * (37 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 13 := by norm_num
  have hr : Nat.Prime 37 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 12) (by norm_num)
  have Ur := t63880_upc hr f (c := 36) (by norm_num)
  obtain ⟨hlo, hhi⟩ : 38 ≤ s ∧ s ≤ 38 := by
    have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
    omega
  interval_cases s <;> exact absurd hs (by norm_num)

private theorem t63880_c17_T2_19 {s e f g n : ℕ} (hs : s.Prime) (hrs : 19 < s) (he : 2 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (17 ^ e) * σ 1 (19 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((17 ^ e + 1) * (19 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 17 := by norm_num
  have hr : Nat.Prime 19 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 16) (by norm_num)
  have Ur := t63880_upc hr f (c := 18) (by norm_num)
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he
  · have Lp := t63880_lower hp (le_refl 2) (T := 307) (by norm_num)
    have Up := t63880_exu hp 2 (T := 307) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · have Lr := t63880_lower hr (le_refl 2) (T := 381) (by norm_num)
      have Ur := t63880_exu hr 2 (T := 381) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 38 ≤ s ∧ s ≤ 39 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      interval_cases s <;> exact absurd hs (by norm_num)
    · have Lr := t63880_lower hr hf (T := 137561) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 43 ≤ s ∧ s ≤ 44 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      obtain rfl : s = 43 := by
        interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
      have Ls := t63880_lower hs hg (T := 1893) (by norm_num)
      exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
  · have Lp := t63880_lower hp he (T := 88741) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · have Lr := t63880_lower hr (le_refl 2) (T := 381) (by norm_num)
      have Ur := t63880_exu hr 2 (T := 381) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 45 ≤ s ∧ s ≤ 46 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      interval_cases s <;> exact absurd hs (by norm_num)
    · have Lr := t63880_lower hr hf (T := 137561) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 52 ≤ s ∧ s ≤ 53 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      obtain rfl : s = 53 := by
        interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
      rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg
      · have Us := t63880_exu hs 2 (T := 2863) (by norm_num)
        exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
      · have Ls := t63880_lower hs hg (T := 8042221) (by norm_num)
        exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)

private theorem t63880_c17_T2_23 {s e f g n : ℕ} (hs : s.Prime) (hrs : 23 < s) (he : 2 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (17 ^ e) * σ 1 (23 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((17 ^ e + 1) * (23 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 17 := by norm_num
  have hr : Nat.Prime 23 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 16) (by norm_num)
  have Lr := t63880_lower hr hf (T := 553) (by norm_num)
  have Ur := t63880_upc hr f (c := 22) (by norm_num)
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he
  · have Lp := t63880_lower hp (le_refl 2) (T := 307) (by norm_num)
    have Up := t63880_exu hp 2 (T := 307) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · exact t63880_q2 hr 79 553 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
    · have Lr := t63880_lower hr hf (T := 292561) (by norm_num)
      obtain ⟨hlo, hhi⟩ : 30 ≤ s ∧ s ≤ 31 := by
        have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
        have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
        omega
      obtain rfl : s = 31 := by
        interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
      rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg
      · exact t63880_q3 hs 331 993 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
      · have Ls := t63880_lower hs hg (T := 954305) (by norm_num)
        exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)
  · have Lp := t63880_lower hp he (T := 88741) (by norm_num)
    obtain ⟨hlo, hhi⟩ : 32 ≤ s ∧ s ≤ 35 := by
      have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
      have h2 := t63880_lo h Lp Lr (t63880_low2 hs hg) L5
      omega
    interval_cases s <;> exact absurd hs (by norm_num)

private theorem t63880_c19_T2_23 {s e f g n : ℕ} (hs : s.Prime) (hrs : 23 < s) (he : 2 ≤ e) (he2 : e % 2 = 0)
    (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0) (hn : 31 ≤ n)
    (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (19 ^ e) * σ 1 (23 ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((19 ^ e + 1) * (23 ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 19 := by norm_num
  have hr : Nat.Prime 23 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 18) (by norm_num)
  have Ur := t63880_upc hr f (c := 22) (by norm_num)
  obtain ⟨hlo, hhi⟩ : 24 ≤ s ∧ s ≤ 29 := by
    have h1 := t63880_up h Up Ur (t63880_upper hs g) U5
    omega
  obtain rfl : s = 29 := by
    interval_cases s <;> first | rfl | exact absurd hs (by norm_num)
  have Us := t63880_upc hs g (c := 28) (by norm_num)
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he
  · have Up := t63880_exu hp 2 (T := 381) (by norm_num)
    exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
  · have Lp := t63880_lower hp he (T := 137561) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf
    · exact t63880_q2 hr 79 553 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
    · have Lr := t63880_lower hr hf (T := 292561) (by norm_num)
      rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg
      · have Us := t63880_exu hs 2 (T := 871) (by norm_num)
        exact absurd (t63880_up h Up Ur Us U5) (by norm_num)
      · have Ls := t63880_lower hs hg (T := 732541) (by norm_num)
        exact absurd (t63880_lo h Lp Lr Ls L5) (by norm_num)

private theorem t63880_p7 {r s e f g n : ℕ} (hr : r.Prime) (hs : s.Prime) (hpr : 7 < r)
    (hrs : r < s) (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g)
    (hg2 : g % 2 = 0) (hn : 31 ≤ n) (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (r ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((7 ^ e + 1) * (r ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 7 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he
  · exact t63880_q1 hp 19 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
  · have Lp := t63880_lower hp he (T := 2801) (by norm_num)
    have h2 := t63880_lo h Lp (t63880_low2 hr hf) (t63880_low1 hs hg) L5
    omega

private theorem t63880_p11 {r s e f g n : ℕ} (hr : r.Prime) (hs : s.Prime) (hpr : 11 < r)
    (hrs : r < s) (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g)
    (hg2 : g % 2 = 0) (hn : 31 ≤ n) (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (11 ^ e) * σ 1 (r ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((11 ^ e + 1) * (r ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 11 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 10) (by norm_num)
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he
  · exact t63880_q1 hp 19 133 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he2 hf2 hg2 hn2 h
  · have Lp := t63880_lower hp he (T := 16105) (by norm_num)
    have hrB : r ≤ 52 := by
      by_contra hc
      exact absurd (t63880_up h Up (t63880_upc hr f (c := 52) (by omega))
        (t63880_upc hs g (c := 53) (by omega)) U5) (by norm_num)
    have h2 := t63880_lo h Lp (t63880_low2 hr hf) (t63880_low1 hs hg) L5
    have hrA : 25 ≤ r := by omega
    have hw : r = 29 ∨ r = 31 ∨ r = 37 ∨ r = 41 ∨ r = 43 ∨ r = 47 := by
      interval_cases r <;> first | omega | exact absurd hr (by norm_num)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact t63880_c11_T4_29 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
    · exact t63880_c11_T4_31 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
    · exact t63880_c11_T4_37 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
    · exact t63880_c11_T4_41 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
    · exact t63880_c11_T4_43 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
    · exact t63880_c11_T4_47 hs hrs he he2 hf hf2 hg hg2 hn hn2 h

private theorem t63880_p13 {r s e f g n : ℕ} (hr : r.Prime) (hs : s.Prime) (hpr : 13 < r)
    (hrs : r < s) (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g)
    (hg2 : g % 2 = 0) (hn : 31 ≤ n) (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (13 ^ e) * σ 1 (r ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((13 ^ e + 1) * (r ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 13 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Lp := t63880_lower hp he (T := 183) (by norm_num)
  have Up := t63880_upc hp e (c := 12) (by norm_num)
  have hrB : r ≤ 37 := by
    by_contra hc
    exact absurd (t63880_up h Up (t63880_upc hr f (c := 37) (by omega))
      (t63880_upc hs g (c := 38) (by omega)) U5) (by norm_num)
  have h2 := t63880_lo h Lp (t63880_low2 hr hf) (t63880_low1 hs hg) L5
  have hrA : 16 ≤ r := by omega
  have hw : r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ r = 31 ∨ r = 37 := by
    interval_cases r <;> first | omega | exact absurd hr (by norm_num)
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact t63880_c13_T2_17 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
  · exact t63880_c13_T2_19 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
  · exact t63880_c13_T2_23 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
  · exact t63880_c13_T2_29 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
  · exact t63880_c13_T2_31 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
  · exact t63880_c13_T2_37 hs hrs he he2 hf hf2 hg hg2 hn hn2 h

private theorem t63880_p17 {r s e f g n : ℕ} (hr : r.Prime) (hs : s.Prime) (hpr : 17 < r)
    (hrs : r < s) (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g)
    (hg2 : g % 2 = 0) (hn : 31 ≤ n) (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (17 ^ e) * σ 1 (r ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((17 ^ e + 1) * (r ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 17 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 16) (by norm_num)
  have hrB : r ≤ 27 := by
    by_contra hc
    exact absurd (t63880_up h Up (t63880_upc hr f (c := 27) (by omega))
      (t63880_upc hs g (c := 28) (by omega)) U5) (by norm_num)
  have hrA : 18 ≤ r := by omega
  have hw : r = 19 ∨ r = 23 := by
    interval_cases r <;> first | omega | exact absurd hr (by norm_num)
  rcases hw with rfl | rfl
  · exact t63880_c17_T2_19 hs hrs he he2 hf hf2 hg hg2 hn hn2 h
  · exact t63880_c17_T2_23 hs hrs he he2 hf hf2 hg hg2 hn hn2 h

private theorem t63880_p19 {r s e f g n : ℕ} (hr : r.Prime) (hs : s.Prime) (hpr : 19 < r)
    (hrs : r < s) (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g)
    (hg2 : g % 2 = 0) (hn : 31 ≤ n) (hn2 : n % 2 = 1)
    (h : 7 * (σ 1 (19 ^ e) * σ 1 (r ^ f) * σ 1 (s ^ g) * σ 1 (5 ^ n)) =
      10 * ((19 ^ e + 1) * (r ^ f + 1) * (s ^ g + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have hp : Nat.Prime 19 := by norm_num
  have L5 := t63880_lower p5 hn (T := 5820766091346740722656) (by norm_num)
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have Up := t63880_upc hp e (c := 18) (by norm_num)
  have hrB : r ≤ 25 := by
    by_contra hc
    exact absurd (t63880_up h Up (t63880_upc hr f (c := 25) (by omega))
      (t63880_upc hs g (c := 26) (by omega)) U5) (by norm_num)
  have hrA : 20 ≤ r := by omega
  obtain rfl : r = 23 := by
    interval_cases r <;> first | rfl | exact absurd hr (by norm_num)
  exact t63880_c19_T2_23 hs hrs he he2 hf hf2 hg hg2 hn hn2 h

private theorem t63880_core : R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro p r s a b c n hp hr hs h7 h19 hpr hrs ha hb hc hn h
  have hw : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    interval_cases p <;> first | omega | exact absurd hp (by norm_num)
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact t63880_p7 hr hs hpr hrs (e := 2 * a) (f := 2 * b) (g := 2 * c) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact t63880_p11 hr hs hpr hrs (e := 2 * a) (f := 2 * b) (g := 2 * c) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact t63880_p13 hr hs hpr hrs (e := 2 * a) (f := 2 * b) (g := 2 * c) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact t63880_p17 hr hs hpr hrs (e := 2 * a) (f := 2 * b) (g := 2 * c) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact t63880_p19 hr hs hpr hrs (e := 2 * a) (f := 2 * b) (g := 2 * c) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h

end OMA

theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.t63880_core
