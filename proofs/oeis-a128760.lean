import OMAStatements.S_oeis_a128760

namespace OMA.A128760

open Nat (pow_le_pow_right pow_lt_pow_right mod_add_mod add_mod mod_mod twoStepInduction
  strong_induction_on dvd_iff_mod_eq_zero le_induction)
open Int (prime_two prime_three dvd_of_mul_dvd_mul_left le_of_dvd)

lemma deq {p x y : ℤ} (h : p ∣ y) (e : x = y) : p ∣ x := e ▸ h
lemma d3p {a : ℤ} {k : ℕ} (h : (3 : ℤ) ∣ a ^ k) : (3 : ℤ) ∣ a := prime_three.dvd_of_dvd_pow h
lemma mlt (x : ℕ) {p : ℕ} (h : 0 < p := by decide) : x % p < p := Nat.mod_lt x h

lemma cdvd {p a b : ℤ} {n : ℕ} (hp : Prime p) (ha : ¬ p ∣ a) (h : p ^ n ∣ a * b) : p ^ n ∣ b :=
  (IsCoprime.pow_left (hp.coprime_iff_not_dvd.2 ha)).dvd_of_dvd_mul_left h

lemma dvd_or {p x y : ℤ} {n : ℕ} (hp : Prime p) (h : p ^ n ∣ x * y)
    (hxy : ¬ (p ∣ x ∧ p ∣ y)) : p ^ n ∣ x ∨ p ^ n ∣ y :=
  if hx : p ∣ x then .inl (cdvd hp (fun hy => hxy ⟨hx, hy⟩) (mul_comm x y ▸ h)) else .inr (cdvd hp hx h)

lemma sq_dvd {c p u1 u2 : ℤ} (hc : c ≠ 0) (h : (c * p * u1) ^ 2 = (c * u2) ^ 2) : p ∣ u2 := by
  have : (p * u1) ^ 2 = u2 ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hc) (by linear_combination h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h' | h'
  · exact ⟨u1, h'.symm⟩
  · exact ⟨-u1, by linarith⟩

/-! Equal-norm comparison -/

lemma sq_eq {P M a1 a2 b1 b2 : ℤ} (hP : P ≠ 0) (hM : 2 ≤ M)
    (ha : a1 ^ 2 + M * a2 ^ 2 = P) (hb : b1 ^ 2 + M * b2 ^ 2 = P)
    (hd : P ∣ a2 * b1 + a1 * b2 ∨ P ∣ a2 * b1 - a1 * b2) : a2 ^ 2 = b2 ^ 2 := by
  have h0 {y z : ℤ} (h : M * y ^ 2 + z ^ 2 = P ^ 2) : P ∣ y → y = 0 := by
    rintro ⟨t, rfl⟩
    have : M * t ^ 2 ≤ 1 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg z]) (sq_pos_of_ne_zero hP)
    by_contra hy; have : t ≠ 0 := by rintro rfl; simp at hy
    nlinarith [sq_pos_of_ne_zero this]
  have hp : (a2 * b1 + a1 * b2) * (a2 * b1 - a1 * b2) = 0 := by
    rcases hd with h | h
    · rw [h0 (z := a1 * b1 - M * a2 * b2) (by linear_combination ha * (b1 ^ 2 + M * b2 ^ 2) + P * hb) h, zero_mul]
    · rw [h0 (z := a1 * b1 + M * a2 * b2) (by linear_combination ha * (b1 ^ 2 + M * b2 ^ 2) + P * hb) h, mul_zero]
  exact sub_eq_zero.1 (mul_left_cancel₀ hP (by linear_combination b2 ^ 2 * ha - a2 ^ 2 * hb + hp))

lemma cmp3 {M a1 a2 b1 b2 : ℤ} {N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    (ha : a1 ^ 2 + M * a2 ^ 2 = 3 ^ N) (hb : b1 ^ 2 + M * b2 ^ 2 = 3 ^ N)
    (h3a : ¬ (3 : ℤ) ∣ a1) (h3b : ¬ (3 : ℤ) ∣ b1) : a2 ^ 2 = b2 ^ 2 := by
  have h3a2 : ¬ (3 : ℤ) ∣ a2 := fun h => h3a (d3p (k := 2)
    (deq (dvd_sub (dvd_pow_self (3 : ℤ) (show N ≠ 0 by omega)) ((dvd_pow h two_ne_zero).mul_left M)) (by linarith)))
  refine sq_eq (by positivity) hM ha hb (dvd_or prime_three ⟨a2 ^ 2 - b2 ^ 2, by
    linear_combination a2 ^ 2 * hb - b2 ^ 2 * ha⟩ ?_)
  rintro ⟨h1, h2⟩
  rcases prime_three.dvd_or_dvd (deq (dvd_add h1 h2) (by ring) : (3 : ℤ) ∣ 2 * (a2 * b1)) with h | h
  · omega
  · rcases prime_three.dvd_or_dvd h with h | h <;> [exact h3a2 h; exact h3b h]

lemma cmp2 {M a1 a2 b1 b2 : ℤ} {N : ℕ} (hM : 2 ≤ M)
    (ha : a1 ^ 2 + M * a2 ^ 2 = 2 ^ (N + 2)) (hb : b1 ^ 2 + M * b2 ^ 2 = 2 ^ (N + 2))
    (oa1 : Odd a1) (oa2 : Odd a2) (ob1 : Odd b1) (ob2 : Odd b2) : a2 ^ 2 = b2 ^ 2 := by
  obtain ⟨p, hp⟩ := oa2.mul ob1; obtain ⟨q, hq⟩ := oa1.mul ob2
  obtain ⟨r, hr⟩ := oa2; obtain ⟨t, ht⟩ := ob2
  have hx : a2 * b1 + a1 * b2 = 2 * (p + q + 1) := by linarith
  have hy : a2 * b1 - a1 * b2 = 2 * (p - q) := by linarith
  have hxy : (p + q + 1) * (p - q) = 2 ^ (N + 2) * (r ^ 2 + r - t ^ 2 - t) := by
    have h0 : (a2 * b1 + a1 * b2) * (a2 * b1 - a1 * b2) = 2 ^ (N + 2) * (a2 ^ 2 - b2 ^ 2) := by
      linear_combination a2 ^ 2 * hb - b2 ^ 2 * ha
    rw [hx, hy, hr, ht] at h0
    exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) (by linear_combination h0)
  refine sq_eq (by positivity) hM ha hb ?_
  rcases dvd_or prime_two ⟨_, hxy⟩ (by omega) with h | h
  · exact .inl (hx ▸ h.mul_left 2)
  · exact .inr (hy ▸ h.mul_left 2)

/-! Lucas sequence `U` -/

def U (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * U P Q (n + 1) - Q * U P Q n

lemma Unorm (P Q : ℤ) (m : ℕ) :
    U P Q (m + 1) ^ 2 - P * U P Q (m + 1) * U P Q m + Q * U P Q m ^ 2 = Q ^ m := by
  induction m with
  | zero => simp [U]
  | succ m ih => simp only [U, pow_succ]; linear_combination Q * ih

lemma U2 (P Q : ℤ) (m : ℕ) : U P Q (2 * m) = P * U (P ^ 2 - 2 * Q) (Q ^ 2) m := by
  have s (n : ℕ) : U P Q (n + 4) = (P ^ 2 - 2 * Q) * U P Q (n + 2) - Q ^ 2 * U P Q n := by simp only [U]; ring
  induction m using twoStepInduction with
  | zero | one => simp [U]
  | more m a b =>
    rw [show 2 * (m + 1 + 1) = 2 * m + 4 by ring, s, show 2 * m + 2 = 2 * (m + 1) by ring, a, b]; simp only [U]; ring

lemma U3 (P Q : ℤ) (m : ℕ) : U P Q (3 * m) = (P ^ 2 - Q) * U (P ^ 3 - 3 * P * Q) (Q ^ 3) m := by
  have s (n : ℕ) : U P Q (n + 6) = (P ^ 3 - 3 * P * Q) * U P Q (n + 3) - Q ^ 3 * U P Q n := by simp only [U]; ring
  induction m using twoStepInduction with
  | zero => simp [U]
  | one => simp [U]; ring
  | more m a b =>
    rw [show 3 * (m + 1 + 1) = 3 * m + 6 by ring, s, show 3 * m + 3 = 3 * (m + 1) by ring, a, b]; simp only [U]; ring

lemma Uodd {P Q : ℤ} (hP : Odd P) (hQ : Even Q) (m : ℕ) : Odd (U P Q (m + 1)) := by
  induction m using twoStepInduction with
  | zero => exact odd_one
  | one => simpa [U] using hP
  | more _ _ b => simp only [U]; exact (hP.mul b).sub_even (hQ.mul_right _)

lemma Uval2 {P Q : ℤ} (hP2 : (2 : ℤ) ∣ P) (hP4 : ¬ (4 : ℤ) ∣ P) (hQ : ¬ (2 : ℤ) ∣ Q)
    (m t : ℕ) (hd : (2 : ℤ) ^ t ∣ U P Q m) : (2 : ℤ) ^ t ∣ m := by
  have hpar {P Q : ℤ} (hP : (2 : ℤ) ∣ P) (hQ : ¬ (2 : ℤ) ∣ Q) (m : ℕ) : (2 : ℤ) ∣ U P Q m ↔ 2 ∣ m := by
    induction m using twoStepInduction with
    | zero | one => simp [U]
    | more m ih _ =>
      rw [U, dvd_sub_right (hP.mul_right _), prime_two.dvd_mul, or_iff_right hQ, ih]
      simp only [dvd_iff_mod_eq_zero]; omega
  induction m using strong_induction_on generalizing P Q t with
  | _ m ih =>
    rcases t with _ | s; · simp
    obtain ⟨c, rfl⟩ := (hpar hP2 hQ m).1 ((dvd_pow_self _ (by omega)).trans hd)
    rcases Nat.eq_zero_or_pos c with rfl | hc; · simp
    rw [U2, pow_succ'] at hd; obtain ⟨r, rfl⟩ := hP2; rw [mul_assoc] at hd
    push_cast; rw [pow_succ']
    exact mul_dvd_mul_left 2 (ih c (by omega) ⟨2 * r ^ 2 - Q, by ring⟩
      (fun ⟨k, hk⟩ => hQ ⟨r ^ 2 - k, by ring_nf at hk; linarith⟩) (fun h => hQ (prime_two.dvd_of_dvd_pow h)) s
      (cdvd prime_two (a := r) (fun ⟨k, hk⟩ => hP4 ⟨k, by linarith⟩) (dvd_of_mul_dvd_mul_left (by norm_num) hd)))

lemma Uval3 {P Q : ℤ} (hP : ¬ (3 : ℤ) ∣ P) (hΔ : (3 : ℤ) ∣ P ^ 2 - 4 * Q)
    {m f : ℕ} (hm : 0 < m) (hf : 1 ≤ f) (hg0 : P ^ 2 - Q ≠ 0) (hd : (3 : ℤ) ^ f ∣ U P Q m) :
    3 * (3 : ℤ) ^ f ≤ |P ^ 2 - Q| * m := by
  have hQ {P Q : ℤ} (hP : ¬ (3 : ℤ) ∣ P) (hΔ : (3 : ℤ) ∣ P ^ 2 - 4 * Q) : ¬ (3 : ℤ) ∣ Q :=
    fun h => hP (d3p (k := 2) (deq (dvd_add hΔ (h.mul_left 4)) (by ring)))
  have hP3 {P Q : ℤ} (hP : ¬ (3 : ℤ) ∣ P) : ¬ (3 : ℤ) ∣ P ^ 3 - 3 * P * Q :=
    fun h => hP (d3p (k := 3) (deq (dvd_add h (dvd_mul_right 3 (P * Q))) (by ring)))
  have hdvd3 {P Q : ℤ} (hP : ¬ (3 : ℤ) ∣ P) (hΔ : (3 : ℤ) ∣ P ^ 2 - 4 * Q) (m : ℕ) : (3 : ℤ) ∣ U P Q m ↔ 3 ∣ m := by
    have hPQ : (3 : ℤ) ∣ P ^ 2 - Q := deq (dvd_add hΔ (dvd_mul_right 3 Q)) (by ring)
    induction m using strong_induction_on with
    | _ m ih =>
      match m with
      | 0 | 1 => simp [U]
      | 2 => simpa [U] using hP
      | m + 3 =>
        have hih : (3 : ℤ) ∣ U P Q m ↔ 3 ∣ m := ih m (by omega)
        rw [show U P Q (m + 3) = (P ^ 2 - Q) * U P Q (m + 1) - P * Q * U P Q m by simp only [U]; ring,
          dvd_sub_right (hPQ.mul_right _), prime_three.dvd_mul, prime_three.dvd_mul,
          or_iff_right hP, or_iff_right (hQ hP hΔ), hih]
        simp only [dvd_iff_mod_eq_zero]; omega
  have hval9 {P Q : ℤ} (hP : ¬ (3 : ℤ) ∣ P) (hΔ : (9 : ℤ) ∣ P ^ 2 - 4 * Q)
      (m t : ℕ) (hd : (3 : ℤ) ^ t ∣ U P Q m) : (3 : ℤ) ^ t ∣ m := by
    induction m using strong_induction_on generalizing P Q t with
    | _ m ih =>
      rcases t with _ | s; · simp
      have hΔ3 : (3 : ℤ) ∣ P ^ 2 - 4 * Q := (by norm_num : (3 : ℤ) ∣ 9).trans hΔ
      obtain ⟨c, rfl⟩ := (hdvd3 hP hΔ3 m).1 ((dvd_pow_self _ (by omega)).trans hd)
      rcases Nat.eq_zero_or_pos c with rfl | hc; · simp
      rw [U3, pow_succ'] at hd; obtain ⟨g, hg⟩ := hΔ
      rw [show P ^ 2 - Q = 3 * (3 * g + Q) by linarith, mul_assoc] at hd
      push_cast; rw [pow_succ']
      exact mul_dvd_mul_left 3 (ih c (by omega) (hP3 hP) ⟨g * (P ^ 2 - Q) ^ 2, by linear_combination (P ^ 2 - Q) ^ 2 * hg⟩ s
        (cdvd prime_three (fun ⟨k, hk⟩ => hQ hP hΔ3 ⟨k - g, by linarith⟩) (dvd_of_mul_dvd_mul_left (by norm_num) hd)))
  have hsz {g w : ℤ} {c f : ℕ} (hg : g ≠ 0) (hc : 0 < c)
      (hw : ∀ t, (3 : ℤ) ^ t ∣ w → (3 : ℤ) ^ t ∣ c) (h : (3 : ℤ) ^ f ∣ g * w) : (3 : ℤ) ^ f ≤ |g| * c := by
    induction f generalizing g with
    | zero => nlinarith [Int.add_one_le_of_lt (abs_pos.2 hg), show (1 : ℤ) ≤ c by exact_mod_cast hc]
    | succ f ih =>
      by_cases h3 : (3 : ℤ) ∣ g
      · obtain ⟨g', rfl⟩ := h3; rw [pow_succ', mul_assoc] at h
        have := ih (by rintro rfl; simp at hg) (dvd_of_mul_dvd_mul_left (by norm_num) h)
        rw [pow_succ', abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]; nlinarith
      · have : (3 : ℤ) ^ (f + 1) ≤ c := le_of_dvd (by omega) (hw _ (cdvd prime_three h3 h))
        nlinarith [Int.add_one_le_of_lt (abs_pos.2 hg)]
  have hPQ3 : (3 : ℤ) ∣ P ^ 2 - Q := deq (dvd_add hΔ (dvd_mul_right 3 Q)) (by ring)
  obtain ⟨c, rfl⟩ := (hdvd3 hP hΔ m).1 ((dvd_pow_self _ (by omega)).trans hd)
  rw [U3] at hd
  have hΔ' : (9 : ℤ) ∣ (P ^ 3 - 3 * P * Q) ^ 2 - 4 * Q ^ 3 := by
    obtain ⟨u, hu⟩ := hΔ; obtain ⟨v, hv⟩ := hPQ3
    exact ⟨3 * u * v ^ 2, by linear_combination (P ^ 2 - Q) ^ 2 * hu + (3 * u) * (P ^ 2 - Q + 3 * v) * hv⟩
  have := hsz hg0 (show 0 < c by omega) (hval9 (hP3 hP) hΔ' c) hd
  push_cast; linarith

/-! Modular and growth helpers -/

lemma pmp (b m p t : ℕ) (h : b ^ p % m = 1 % m := by norm_num) : b ^ t % m = b ^ (t % p) % m := by
  conv_lhs => rw [← Nat.div_add_mod t p, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
  rw [← Nat.pow_mod, one_pow, ← Nat.mul_mod, one_mul]

lemma dpm {b k t : ℕ} (h : k ≤ t) : b ^ t % b ^ k = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h; rw [pow_add, Nat.mul_mod_right]

lemma pow3_gt (t : ℕ) (ht : 11 ≤ t) : 72 * t ^ 3 < 3 ^ t := by
  induction t, ht using le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ 3 t]
    nlinarith [mul_le_mul ht ht (by norm_num) (by omega), Nat.mul_le_mul_left (t ^ 2) ht]

/-! Same sign, `3 ^ Y - 2 ^ X = 3 ^ l - 2 ^ k = n` -/

lemma caseB {k l X Y n : ℕ} (h1 : 2 ^ X + n = 3 ^ Y) (h2 : 2 ^ k + n = 3 ^ l) (hkX : k < X) (hn : 256 ≤ n) : False := by
  have hlY : l < Y := by
    by_contra h; have := pow_lt_pow_right (by norm_num : 1 < 2) hkX
    have := pow_le_pow_right (show 1 ≤ 3 by norm_num) (show Y ≤ l by omega); omega
  have hl1 : 1 ≤ l := by by_contra h; obtain rfl : l = 0 := (by omega); have := Nat.zero_le (2 ^ k); omega
  have hk1 : 1 ≤ k := by
    by_contra h; obtain rfl : k = 0 := (by omega)
    have := dpm (b := 2) (k := 1) (show 1 ≤ X by omega)
    have o3 (t : ℕ) : 3 ^ t % 2 = 1 := by rw [pmp 3 2 1 t, Nat.mod_one]; rfl
    have := o3 Y; have := o3 l; omega
  have hpar : X % 2 = k % 2 := by
    have := pmp 2 3 2 X; have := pmp 2 3 2 k; have := dpm (b := 3) hl1; have := dpm (b := 3) (show 1 ≤ Y by omega)
    have f : ∀ a < 2, ∀ b < 2, 2 ^ a % 3 = 2 ^ b % 3 → a = b := by decide
    exact f _ (mlt X) _ (mlt k) (by omega)
  set δ := k % 2; set κ := k / 2; set f := X / 2 - k / 2
  have z1 : (2 : ℤ) ^ X + n = 3 ^ Y := by exact_mod_cast h1
  have z2 : (2 : ℤ) ^ k + n = 3 ^ l := by exact_mod_cast h2
  have hM : (2 : ℤ) ≤ n * 2 ^ δ := by have : (1 : ℤ) ≤ 2 ^ δ := one_le_pow₀ (by norm_num); nlinarith
  have mk {x y r m : ℕ} (hz : (2 : ℤ) ^ x + n = 3 ^ y) (hx : x = 2 * r + δ) (hy : 1 ≤ y) :
      ∃ a : ℤ, a ^ 2 + n * 2 ^ δ * (2 * 2 ^ r * U (2 * ((2 : ℤ) ^ x - n)) (3 ^ (2 * y)) m) ^ 2 =
        3 ^ (2 * y * m) ∧ ¬ (3 : ℤ) ∣ a := by
    set u : ℤ := 2 ^ x - n; set Q : ℤ := 3 ^ (2 * y)
    have hQ : u ^ 2 - Q = -(n * 2 ^ δ) * (2 * 2 ^ r) ^ 2 := by
      simp only [u, Q]; rw [show (3 : ℤ) ^ (2 * y) = (3 ^ y) ^ 2 by rw [← pow_mul, mul_comm], ← hz, hx]; ring
    have hu : ¬ (3 : ℤ) ∣ u := fun h3 => by
      have := d3p (a := 2) (k := x + 1) (deq (dvd_add h3 (dvd_pow_self (3 : ℤ) (show y ≠ 0 by omega)))
        (by simp only [u]; rw [← hz, pow_succ]; ring))
      omega
    have hQ3 : (3 : ℤ) ∣ Q := dvd_pow_self _ (by omega)
    let a t := U (2 * u) Q (t + 1) - u * U (2 * u) Q t
    refine ⟨a m, ?_, ?_⟩
    · have := Unorm (2 * u) Q m
      rw [show Q ^ m = (3 : ℤ) ^ (2 * y * m) by simp only [Q]; rw [← pow_mul]] at this
      linear_combination this + U (2 * u) Q m ^ 2 * hQ
    · induction m using twoStepInduction with
      | zero => simp [a, U]
      | one => simpa [a, U, show 2 * u - u = u by ring] using hu
      | more t _ ih2 =>
        intro h3
        have hrec : a (t + 2) = 2 * u * a (t + 1) - Q * a t := by simp only [a, U]; ring
        rw [hrec, dvd_sub_left (hQ3.mul_right _), prime_three.dvd_mul, prime_three.dvd_mul] at h3
        rcases h3 with (h' | h') | h' <;> [omega; exact hu h'; exact ih2 h']
  obtain ⟨a1, nA, ha1⟩ := mk (m := l) z1 (show X = 2 * (κ + f) + δ by omega) (by omega)
  obtain ⟨b1, nB, hb1⟩ := mk (m := Y) z2 (show k = 2 * κ + δ by omega) hl1
  rw [show 2 * l * Y = 2 * Y * l by ring] at nB
  have hcmp := cmp3 hM (Nat.mul_pos (by omega) hl1) nA nB ha1 hb1
  rw [pow_add, ← mul_assoc] at hcmp
  have h2u2 : ¬ (4 : ℤ) ∣ 2 * ((2 : ℤ) ^ k - n) := fun ⟨r, hr⟩ => by
    have := prime_two.dvd_of_dvd_pow (⟨2 ^ k - r, by linarith⟩ : (2 : ℤ) ∣ 3 ^ l); omega
  have hfY : 2 ^ f ≤ Y := by
    exact_mod_cast le_of_dvd (by omega) (Uval2 (dvd_mul_right 2 _) h2u2
      (fun h => by have := prime_two.dvd_of_dvd_pow h; omega) Y f (sq_dvd (by positivity) hcmp))
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt hlY
  have key : (3 : ℤ) ^ l * (3 ^ (e + 1) - 1) = 2 ^ k * (2 ^ (2 * f) - 1) := by
    rw [show (2 : ℤ) ^ X = 2 ^ k * 2 ^ (2 * f) by rw [← pow_add]; congr 1; omega,
      show (3 : ℤ) ^ Y = 3 ^ l * 3 ^ (e + 1) by rw [← pow_add]; congr 1] at z1
    linear_combination z2 - z1
  have hl2 : (3 : ℤ) ^ l < 2 ^ (2 * f) := by
    have : (1 : ℤ) < 2 ^ (2 * f) := one_lt_pow₀ (by norm_num) (by omega)
    have := le_of_dvd (by omega) ((IsCoprime.pow (by norm_num : IsCoprime (3 : ℤ) 2)).dvd_of_dvd_mul_left ⟨_, key.symm⟩)
    omega
  have he2 : (3 : ℤ) ^ (e + 1) ≤ 2 ^ (2 * f) := by
    by_contra h; push Not at h
    have := mul_lt_mul'' (show (2 : ℤ) ^ k < 3 ^ l by omega) (sub_lt_sub_right h 1) (by positivity)
      (by linarith [one_le_pow₀ (show (1 : ℤ) ≤ 2 by norm_num) (n := 2 * f)])
    linarith
  have hY4 : Y < 4 * f := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 3)).1 <| calc
    (3 : ℤ) ^ Y = 3 ^ l * 3 ^ (e + 1) := by rw [← pow_add]; congr 1
    _ < 2 ^ (2 * f) * 2 ^ (2 * f) := mul_lt_mul hl2 he2 (by positivity) (by positivity)
    _ = 2 ^ (4 * f) := by rw [← pow_add]; congr 1; ring
    _ ≤ 3 ^ (4 * f) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hf4 : f ≤ 4 := by
    by_contra h
    have h4 : ∀ t, 5 ≤ t → 4 * t < 2 ^ t := fun t ht => by
      induction t, ht using le_induction with | base => norm_num | succ t _ ih => rw [pow_succ]; omega
    have := h4 f (by omega); omega
  linarith [pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (show 2 * f ≤ 8 by omega), show (0 : ℤ) < 2 ^ k by positivity]

/-! Same sign, `2 ^ X - 3 ^ Y = 2 ^ k - 3 ^ l = n` -/

lemma caseC {k l X Y n : ℕ} (h1 : 3 ^ Y + n = 2 ^ X) (h2 : 3 ^ l + n = 2 ^ k) (hkX : k < X) (hn : 256 ≤ n) : False := by
  have hlY : l < Y := by
    by_contra h; have := pow_lt_pow_right (by norm_num : 1 < 2) hkX
    have := pow_le_pow_right (show 1 ≤ 3 by norm_num) (show Y ≤ l by omega); omega
  have hk9 : 9 ≤ k := by
    by_contra h; have : 2 ^ k ≤ 2 ^ 8 := pow_le_pow_right (by norm_num) (by omega)
    have := Nat.one_le_pow l 3 (by norm_num); omega
  set e := Y - l; set d := X - k
  have z1 : (3 : ℤ) ^ Y + n = 2 ^ X := by exact_mod_cast h1
  have z2 : (3 : ℤ) ^ l + n = 2 ^ k := by exact_mod_cast h2
  have key : (3 : ℤ) ^ l * (3 ^ e - 1) = 2 ^ k * (2 ^ d - 1) := by
    rw [show Y = l + e by omega, pow_add, show X = k + d by omega, pow_add] at z1; linear_combination z1 - z2
  have hdk : (2 : ℤ) ^ k ∣ 3 ^ e - 1 :=
    (IsCoprime.pow (by norm_num : IsCoprime (2 : ℤ) 3)).dvd_of_dvd_mul_left ⟨_, key⟩
  have h9 : ∀ t : ℕ, (9 : ℤ) ^ t - 1 = 8 * U 10 9 t := fun t => by
    induction t using twoStepInduction with
    | zero | one => simp [U]
    | more t a b => simp only [U]; linear_combination 10 * b - 9 * a
  rcases Nat.even_or_odd' e with ⟨f, hf | hf⟩
  swap
  · have h4 : (4 : ℤ) ∣ 3 ^ e - 1 := (pow_dvd_pow (2 : ℤ) (show 2 ≤ k by omega)).trans hdk
    have : (3 : ℤ) ^ e - 1 = 24 * U 10 9 f + 2 := by have := h9 f; rw [hf, pow_succ, pow_mul]; norm_num; linarith
    omega
  have hke : 2 ^ k ≤ 8 * f := by
    have h0 : (2 : ℤ) ^ k ∣ 8 * U 10 9 f := by
      rw [← h9 f, show (9 : ℤ) ^ f = 3 ^ e by rw [hf, pow_mul]; norm_num]; exact hdk
    rw [show k = 3 + (k - 3) by omega, pow_add] at h0 ⊢
    have hkf : 2 ^ (k - 3) ≤ f := by
      exact_mod_cast le_of_dvd (by omega)
        (Uval2 (by norm_num) (by norm_num) (by norm_num) f (k - 3) (dvd_of_mul_dvd_mul_left (by norm_num) h0))
    omega
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have hXe : X % 2 = 0 := by
      have := pmp 2 3 2 X; have := pmp 2 3 2 k; have := dpm (b := 3) (show 1 ≤ Y by omega)
      rw [pow_zero] at h2
      have f0 : ∀ a < 2, ∀ b < 2, (2 ^ a + 1) % 3 = 2 ^ b % 3 → a = 0 := by decide
      exact f0 _ (mlt X) _ (mlt k) (by omega)
    obtain ⟨x, hx⟩ : ∃ x, X = x + x := ⟨X / 2, by omega⟩
    rw [hx, show Y = f + f by omega, pow_add, pow_add] at h1; rw [pow_zero] at h2
    have hlt' : 3 ^ f < 2 ^ x := by by_contra h; push Not at h; have := Nat.mul_le_mul h h; omega
    have := Nat.mul_le_mul hlt' hlt'
    have := pow3_gt f (by omega); have : f ≤ f ^ 3 := Nat.le_self_pow (by norm_num) f; nlinarith
  · set ε := l % 2; set lam := l / 2; set A := X - 2; set B := k - 2
    have hM : (2 : ℤ) ≤ n * 3 ^ ε := by have : (1 : ℤ) ≤ 3 ^ ε := one_le_pow₀ (by norm_num); nlinarith
    have o3 (t : ℕ) : Odd ((3 : ℤ) ^ t) := Odd.pow (by decide)
    have p4 (t : ℕ) : (4 : ℤ) ^ t = (2 ^ t) ^ 2 := by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have mk {x y r m : ℕ} (hz : (3 : ℤ) ^ y + n = 2 ^ x) (hy : y = 2 * r + ε) (hx : 3 ≤ x) (hm : 1 ≤ m) :
        let a := x - 2; let P : ℤ := 3 ^ y - 2 * 2 ^ a; let Q : ℤ := 4 ^ a; let u0 := U P Q m
        ∃ v : ℤ, v ^ 2 + n * 3 ^ ε * (3 ^ r * u0) ^ 2 = 2 ^ (2 * (a * m) + 2) ∧ Odd v ∧ Odd (3 ^ r * u0) := by
      intro a P Q u0
      have hD : P ^ 2 - 4 * Q = -(n * 3 ^ ε) * (3 ^ r) ^ 2 := by
        have e1 : (n : ℤ) = 4 * 2 ^ a - 3 ^ y := by rw [show x = a + 2 by omega] at hz; linear_combination hz
        have e3 : (3 : ℤ) ^ ε * (3 ^ r) ^ 2 = 3 ^ y := by rw [hy]; ring
        rw [show Q = (2 ^ a) ^ 2 from p4 a]; linear_combination n * e3 + 3 ^ y * e1
      have oP : Odd P := (o3 y).sub_even (even_two_mul _)
      have oU : Odd u0 := by
        rw [show u0 = U P Q ((m - 1) + 1) by simp [u0]; congr 1; omega]
        exact Uodd oP (Even.pow_of_ne_zero (by decide) (by omega)) _
      refine ⟨2 * U P Q (m + 1) - P * u0, ?_, (even_two_mul _).sub_odd (oP.mul oU), (o3 r).mul oU⟩
      have h4 : (4 : ℤ) * Q ^ m = 2 ^ (2 * (a * m) + 2) := by
        simp only [Q]; rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, pow_add]; ring
      linear_combination 4 * Unorm P Q m + u0 ^ 2 * hD + h4
    obtain ⟨V1, cA, oV1, oU1'⟩ := mk z1 (show Y = 2 * (lam + f) + ε by omega) (by omega) (by omega : 1 ≤ B)
    obtain ⟨V2, cB, oV2, oU2'⟩ := mk z2 (show l = 2 * lam + ε by omega) (by omega) (by omega : 1 ≤ A)
    rw [show B * A = A * B by ring] at cB
    have hcmp := cmp2 hM cA cB oV1 oU1' oV2 oU2'; rw [pow_add] at hcmp
    set P2 : ℤ := 3 ^ l - 2 * 2 ^ B; set Q2 : ℤ := 4 ^ B; set q : ℤ := 2 ^ B
    have hP2n3 : ¬ (3 : ℤ) ∣ P2 := fun h => by
      have := d3p (a := 2) (k := B + 1) (deq (dvd_sub (dvd_pow_self (3 : ℤ) (show l ≠ 0 by omega)) h)
        (by simp only [P2]; rw [pow_succ']; ring))
      omega
    have hqk : (2 : ℤ) ^ k = 4 * q := by simp only [q]; rw [show k = B + 2 by omega]; ring
    have hD23 : (3 : ℤ) ∣ P2 ^ 2 - 4 * Q2 := by
      have : P2 ^ 2 - 4 * Q2 = -(n : ℤ) * 3 ^ l := by rw [show Q2 = q ^ 2 from p4 B]; linear_combination 3 ^ l * (z2 + hqk)
      rw [this]; exact (dvd_pow_self (3 : ℤ) (show l ≠ 0 by omega)).mul_left _
    have hg0 : P2 ^ 2 - Q2 ≠ 0 := fun h => absurd
      (h ▸ ((o3 l).sub_even (even_two_mul _)).pow.sub_even (Even.pow_of_ne_zero (by decide) (by omega))) (by decide)
    have hsize := Uval3 hP2n3 hD23 (show 0 < A by omega) (by omega) hg0 (sq_dvd (by positivity) hcmp)
    have hB2 : 2 ^ B ≤ 2 * f := by rw [show k = B + 2 by omega, pow_add] at hke; omega
    have hqf : q ≤ 2 * (f : ℤ) := by simp only [q]; exact_mod_cast hB2
    have hde : d < 4 * f := by
      by_contra h
      have h1 : (3 : ℤ) ^ e ≤ 2 ^ d := calc (3 : ℤ) ^ e ≤ 4 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
        _ = 2 ^ (4 * f) := by rw [hf, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1e : (1 : ℤ) < 3 ^ e := one_lt_pow₀ (by norm_num) (by omega)
      have := mul_lt_mul (show (3 : ℤ) ^ l < 2 ^ k by linarith) (sub_le_sub_right h1 1) (by linarith) (by positivity)
      linarith
    have hA6 : (A : ℤ) ≤ 6 * f := by have := Nat.lt_two_pow_self (n := B); exact_mod_cast (show A ≤ 6 * f by omega)
    have hfin : 3 * (3 : ℤ) ^ f ≤ 216 * f ^ 3 := by
      have : (0 : ℤ) < 3 ^ l := by positivity
      have : (3 : ℤ) ^ l < 4 * q := by linarith
      have : 0 ≤ q := by positivity
      have c1 : |P2 ^ 2 - Q2| ≤ 36 * (f : ℤ) ^ 2 := by
        rw [show P2 ^ 2 - Q2 = (3 ^ l - 3 * q) * (3 ^ l - q) by rw [show Q2 = q ^ 2 from p4 B]; ring, abs_mul]
        calc |(3 : ℤ) ^ l - 3 * q| * |(3 : ℤ) ^ l - q| ≤ (6 * f) * (6 * f) := mul_le_mul
              (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
          _ = 36 * (f : ℤ) ^ 2 := by ring
      calc 3 * (3 : ℤ) ^ f ≤ |P2 ^ 2 - Q2| * A := hsize
        _ ≤ 36 * (f : ℤ) ^ 2 * (6 * f) := mul_le_mul c1 hA6 (by positivity) (by positivity)
        _ = 216 * f ^ 3 := by ring
    have : 2 ^ 9 ≤ 2 ^ k := pow_le_pow_right (by norm_num) hk9
    have g2 : ((72 * f ^ 3 : ℕ) : ℤ) < ((3 ^ f : ℕ) : ℤ) := by exact_mod_cast pow3_gt f (by omega)
    push_cast at g2; linarith

/-! Mixed sign, `2 ^ a + 2 ^ b = 3 ^ c + 3 ^ d` -/

lemma caseD {a b c d n : ℕ} (h1 : 3 ^ c + n = 2 ^ a) (h2 : 2 ^ b + n = 3 ^ d) (hn : 256 ≤ n) : False := by
  have ha6 : 6 ≤ a := by by_contra h; have : 2 ^ a ≤ 2 ^ 5 := pow_le_pow_right (by norm_num) (by omega); have := Nat.zero_le (3 ^ c); omega
  have hd3 : 3 ≤ d := by by_contra h; have : 3 ^ d ≤ 3 ^ 2 := pow_le_pow_right (by norm_num) (by omega); have := Nat.zero_le (2 ^ b); omega
  have hs : 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ d := by omega
  have hd27 : 3 ^ d % 27 = 0 := dpm (b := 3) (k := 3) hd3
  have hb : b = 1 ∨ b = 2 := by
    have := dpm (b := 2) (k := 3) (show 3 ≤ a by omega); have := pmp 3 8 2 c; have := pmp 3 8 2 d
    have f0 : ∀ x < 2, ∀ y < 2, (3 ^ x + 3 ^ y) % 8 ≠ 0 ∧ (3 ^ x + 3 ^ y) % 8 ≠ 1 := by decide
    have := f0 _ (mlt c) _ (mlt d)
    by_contra h; rcases (show b = 0 ∨ 3 ≤ b by omega) with rfl | h'
    · omega
    · have := dpm (b := 2) (k := 3) h'; omega
  by_cases hc : 3 ≤ c
  · have hc27 : 3 ^ c % 27 = 0 := dpm (b := 3) (k := 3) hc
    have f1 : ∀ b < 3, 1 ≤ b → ∀ s < 18, (2 ^ s % 27 + 2 ^ b) % 27 = 0 →
        (2 ^ s % 19 + 2 ^ b) % 19 = 0 ∧ (2 ^ s % 7 + 2 ^ b) % 7 ≠ 0 := by decide +kernel
    have f2 : ∀ s < 18, ∀ t < 18, (3 ^ s % 19 + 3 ^ t % 19) % 19 = 0 →
        (3 ^ s % 7 + 3 ^ t % 7) % 7 = 0 := by decide +kernel
    have g1 := f1 b (by omega) (by omega) _ (mlt a)
    rw [← pmp 2 27 18 a, ← pmp 2 19 18 a, ← pmp 2 7 18 a] at g1
    obtain ⟨h19, h7⟩ := g1 (by rw [mod_add_mod, hs, add_mod, hc27, hd27])
    have g2 := f2 _ (mlt c) _ (mlt d)
    rw [← pmp 3 19 18 c, ← pmp 3 7 18 c, ← pmp 3 19 18 d, ← pmp 3 7 18 d, ← add_mod, ← add_mod, ← hs] at g2
    exact h7 (by rw [mod_add_mod]; exact g2 (by rw [← mod_add_mod]; exact h19))
  · by_cases h5 : b = 2 ∧ c = 2
    · rcases h5 with ⟨rfl, rfl⟩
      have := dpm (b := 2) (k := 6) ha6
      have f5 : ∀ t < 16, 3 ^ t % 64 = 59 → ∀ s < 8, 2 ^ s % 17 ≠ (3 ^ t % 17 + 5) % 17 := by decide +kernel
      have g := f5 _ (mlt d) (by rw [← pmp 3 64 16 d]; omega) _ (mlt a)
      rw [← pmp 2 17 8 a, ← pmp 3 17 16 d] at g
      exact g (by rw [mod_add_mod]; congr 1; omega)
    · have f73 : ∀ p ∈ ([(2, 1), (2, 3), (2, 9), (4, 1), (4, 3)] : List (ℕ × ℕ)),
          ∀ s < 18, (2 ^ s % 27 + p.1) % 27 = p.2 % 27 →
          ∀ t < 12, (2 ^ s % 73 + p.1) % 73 ≠ (3 ^ t % 73 + p.2) % 73 := by decide +kernel
      have g := f73 (2 ^ b, 3 ^ c)
        (by rcases hb with rfl | rfl <;> rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> simp_all)
        _ (mlt a)
      rw [← pmp 2 27 18 a] at g
      have g' := g (by rw [mod_add_mod, hs, add_mod, hd27, add_zero, mod_mod]) _ (mlt d)
      rw [← pmp 2 73 18 a, ← pmp 3 73 12 d] at g'
      exact g' (by rw [mod_add_mod, mod_add_mod, hs, add_comm])

end OMA.A128760

open OMA.A128760 in
theorem OMA.solution : type_of% @OMA.S_oeis_a128760.main := by
  refine ⟨256, by norm_num, fun n hn => ?_⟩
  unfold OMA.S_oeis_a128760.a
  set S := {t : ℕ × ℕ | Int.natAbs ((2 : ℤ) ^ t.1 - 3 ^ t.2) = n}
  by_cases hfin : S.Finite
  · rw [Nat.lt_succ_iff, Set.ncard_le_one hfin]
    have rep {x y : ℕ} (h : Int.natAbs ((2 : ℤ) ^ x - 3 ^ y) = n) : 3 ^ y + n = 2 ^ x ∨ 2 ^ x + n = 3 ^ y := by
      rcases Int.natAbs_eq ((2 : ℤ) ^ x - 3 ^ y) with h' | h' <;> rw [h] at h'
      · exact .inl (by exact_mod_cast (by linarith : (3 : ℤ) ^ y + n = 2 ^ x))
      · exact .inr (by exact_mod_cast (by linarith : (2 : ℤ) ^ x + n = 3 ^ y))
    have inj3 {s t : ℕ} (h : 3 ^ s = 3 ^ t) : s = t := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h
    rintro ⟨i, j⟩ ha ⟨k, l⟩ hb; dsimp [S] at ha hb
    rcases rep ha with a | a <;> rcases rep hb with b | b
    · rcases lt_trichotomy i k with h | rfl | h
      · exact (caseC b a h hn.le).elim
      · exact Prod.ext rfl (inj3 (show 3 ^ j = 3 ^ l by omega))
      · exact (caseC a b h hn.le).elim
    · exact (caseD a b hn.le).elim
    · exact (caseD b a hn.le).elim
    · rcases lt_trichotomy i k with h | rfl | h
      · exact (caseB b a h hn.le).elim
      · exact Prod.ext rfl (inj3 (show 3 ^ j = 3 ^ l by omega))
      · exact (caseB a b h hn.le).elim
  · rw [Set.Infinite.ncard hfin]; norm_num
