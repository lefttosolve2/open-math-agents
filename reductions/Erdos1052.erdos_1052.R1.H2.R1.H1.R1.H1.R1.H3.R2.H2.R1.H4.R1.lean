import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R1.H4.R1:
splits the 8 | a branch into its three dyadic subcases while establishing genuine new
cross-collisions, prime non-divisibilities, and Fermat-number self-collisions:
- H1 (a % 16 = 8): 257 | 2^a + 1 with 257 -> 43 -> 11 forces W 11 (2^a + 1) >= 1,
  eliminating e % 38 = 19 (101917), e % 48 = 24 (769), e % 54 = 27 (19441),
  e % 60 = 30 (1181), and e % 84 = 42 (2857), while 8 * 19 = 152 in the a-sieve
  eliminates 19 | a.
- H2 (a % 32 = 16): 65537 | 2^a + 1 forces W 7 (2^a + 1) >= 1 and W 11 (2^a + 1) >= 1,
  eliminating e % 22 = 11 (661), e % 26 = 13 (398581), e % 38 = 19 (101917),
  e % 48 = 24 (97), e % 60 = 30 (1181), e % 80 = 40 (193), and e % 84 = 42 (2857).
- H3 (128 | a): Fermat self-collisions eliminate a % 4096 = 2048 (974849 | 2^2048 + 1 with
  5 * 5 | 974850 giving W 5 >= 2) and a % 8192 = 4096 (114689 | 2^4096 + 1 with
  5 * 3823 | 114690 and 3823 -> 239 -> 5 giving W 5 >= 2), while 12289 | 3^256 + 1 and
  97 | 3^24 + 1 eliminate e % 512 = 256 and e % 48 = 24.
Credit: @rterzini
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H4_R1

open Erdos1052R2H2R1Helpers

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel fuel b (e / 2) m
      if e % 2 = 0 then (h * h) % m else ((h * h) % m * (b % m)) % m

private lemma powModFuel_eq (b m : ℕ) : ∀ fuel e : ℕ, e < 2 ^ fuel → powModFuel fuel b e m = b ^ e % m
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powModFuel]
  | fuel + 1, e, he => by
    unfold powModFuel
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      rw [powModFuel_eq b m fuel (e / 2) hlt]
      by_cases hpar : e % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have heq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [heq, pow_add]
        exact (Nat.mul_mod _ _ _).symm
      · simp only [hpar, ↓reduceIte]
        have heq : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [heq, pow_add, pow_add, pow_one]
        rw [Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)) b, Nat.mul_mod (b ^ (e / 2))]

private lemma dvd_pow_add_one_of_powMod {b e p : ℕ} (hp : 1 < p) (he : e < 2 ^ 20)
    (h : powModFuel 20 b e p = p - 1) : p ∣ b ^ e + 1 := by
  rw [powModFuel_eq b p 20 e he] at h
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h, Nat.mod_eq_of_lt hp]
  have h1 : p - 1 + 1 = p := by omega
  rw [h1, Nat.mod_self]

private lemma W11_of_e_mod38 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 38 = 19) : 1 ≤ W 11 (3 ^ e + 1) := by
  have hd : 101917 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 19 101917 = 101916)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 19) (by decide) he)
  have h11 : 1 ≤ W 11 11 := W_prime_ge_one shift (by norm_num) (by decide)
  have h131 : 1 ≤ W 11 131 := h11.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 11 ∣ 131 + 1))
  have h101917 : 1 ≤ W 11 101917 := h131.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 131 ∣ 101917 + 1))
  exact h101917.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W11_of_e_mod54 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 54 = 27) : 1 ≤ W 11 (3 ^ e + 1) := by
  have hd : 19441 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 27 19441 = 19440)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 27) (by decide) he)
  have h11 : 1 ≤ W 11 11 := W_prime_ge_one shift (by norm_num) (by decide)
  have h4861 : 1 ≤ W 11 4861 := h11.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 11 ∣ 4861 + 1))
  have h9721 : 1 ≤ W 11 9721 := h4861.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 4861 ∣ 9721 + 1))
  have h19441 : 1 ≤ W 11 19441 := h9721.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 9721 ∣ 19441 + 1))
  exact h19441.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W11_of_e_mod60 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 60 = 30) : 1 ≤ W 11 (3 ^ e + 1) := by
  have hd : 1181 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 30 1181 = 1180)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 30) (by decide) he)
  have h11 : 1 ≤ W 11 11 := W_prime_ge_one shift (by norm_num) (by decide)
  have h197 : 1 ≤ W 11 197 := h11.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 11 ∣ 197 + 1))
  have h1181 : 1 ≤ W 11 1181 := h197.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 197 ∣ 1181 + 1))
  exact h1181.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W11_of_e_mod84 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 84 = 42) : 1 ≤ W 11 (3 ^ e + 1) := by
  have hd : 2857 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 42 2857 = 2856)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 42) (by decide) he)
  have h11 : 1 ≤ W 11 11 := W_prime_ge_one shift (by norm_num) (by decide)
  have h1429 : 1 ≤ W 11 1429 := h11.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 11 ∣ 1429 + 1))
  have h2857 : 1 ≤ W 11 2857 := h1429.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 1429 ∣ 2857 + 1))
  exact h2857.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W7_of_e_mod22 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 22 = 11) : 1 ≤ W 7 (3 ^ e + 1) := by
  have hd : 661 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 11 661 = 660)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 11) (by decide) he)
  have h7 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h83 : 1 ≤ W 7 83 := h7.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 83 + 1))
  have h331 : 1 ≤ W 7 331 := h83.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 83 ∣ 331 + 1))
  have h661 : 1 ≤ W 7 661 := h331.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 331 ∣ 661 + 1))
  exact h661.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W7_of_e_mod26 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 26 = 13) : 1 ≤ W 7 (3 ^ e + 1) := by
  have hd : 398581 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 13 398581 = 398580)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 13) (by decide) he)
  have h7 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h13 : 1 ≤ W 7 13 := h7.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 13 + 1))
  have h103 : 1 ≤ W 7 103 := h13.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 13 ∣ 103 + 1))
  have h617 : 1 ≤ W 7 617 := h103.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 103 ∣ 617 + 1))
  have h398581 : 1 ≤ W 7 398581 := h617.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 617 ∣ 398581 + 1))
  exact h398581.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W7_ge2_of_e_mod48 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 48 = 24) : 2 ≤ W 7 (3 ^ e + 1) := by
  have hd : 97 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 24 97 = 96)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 24) (by decide) he)
  have h7 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h7sq : 2 ≤ W 7 (7 * 7) := by rw [mult 7 7 7 (by decide) (by decide)]; omega
  have h97 : 2 ≤ W 7 97 := h7sq.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 * 7 ∣ 97 + 1))
  exact h97.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W7_ge2_of_e_mod80 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 80 = 40) : 2 ≤ W 7 (3 ^ e + 1) := by
  have hd : 193 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 40 193 = 192)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 40) (by decide) he)
  have h7 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h7sq : 2 ≤ W 7 (7 * 7) := by rw [mult 7 7 7 (by decide) (by decide)]; omega
  have h97 : 2 ≤ W 7 97 := h7sq.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 * 7 ∣ 97 + 1))
  have h193 : 2 ≤ W 7 193 := h97.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 97 ∣ 193 + 1))
  exact h193.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W5_ge2_of_e_mod512 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 512 = 256) : 2 ≤ W 5 (3 ^ e + 1) := by
  have hd : 12289 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 256 12289 = 12288)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 256) (by decide) he)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h1229 : 1 ≤ W 5 1229 := h5.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 1229 + 1))
  have hprod : 2 ≤ W 5 (5 * 1229) := by rw [mult 5 5 1229 (by decide) (by decide)]; omega
  have h12289 : 2 ≤ W 5 12289 := hprod.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 * 1229 ∣ 12289 + 1))
  exact h12289.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W5_ge2_of_a_mod4096 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 4096 = 2048) : 2 ≤ W 5 (2 ^ a + 1) := by
  have hd : 974849 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 2048 974849 = 974848)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 2048) (by decide) ha)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h5sq : 2 ≤ W 5 (5 * 5) := by rw [mult 5 5 5 (by decide) (by decide)]; omega
  have h974849 : 2 ≤ W 5 974849 := h5sq.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 * 5 ∣ 974849 + 1))
  exact h974849.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W5_ge2_of_a_mod8192 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 8192 = 4096) : 2 ≤ W 5 (2 ^ a + 1) := by
  have hd : 114689 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 4096 114689 = 114688)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 4096) (by decide) ha)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h239 : 1 ≤ W 5 239 := h5.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 239 + 1))
  have h3823 : 1 ≤ W 5 3823 := h239.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 239 ∣ 3823 + 1))
  have hprod : 2 ≤ W 5 (5 * 3823) := by rw [mult 5 5 3823 (by decide) (by decide)]; omega
  have h114689 : 2 ≤ W 5 114689 := hprod.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 * 3823 ∣ 114689 + 1))
  exact h114689.trans (weight_mono_dvd mult (by positivity) hd)

/-- Dyadic branch a % 16 = 8 with 257 | 2^a + 1, W11 cross-collisions on e, and 3, 7, 19 not dividing a. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → a % 16 = 8 → 257 ∣ 2 ^ a + 1 →
    ¬ 3 ∣ a → ¬ 7 ∣ a → ¬ 19 ∣ a →
    e % 38 ≠ 19 → e % 48 ≠ 24 → e % 54 ≠ 27 → e % 60 ≠ 30 → e % 80 ≠ 40 → e % 84 ≠ 42 → e % 512 ≠ 256 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

/-- Dyadic branch a % 32 = 16 with 65537 | 2^a + 1, W7/W11 cross-collisions on e, and 3, 5, 7 not dividing a. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → a % 32 = 16 → 65537 ∣ 2 ^ a + 1 →
    ¬ 3 ∣ a → ¬ 5 ∣ a → ¬ 7 ∣ a →
    e % 6 ≠ 3 → e % 8 ≠ 4 → e % 22 ≠ 11 → e % 26 ≠ 13 → e % 38 ≠ 19 →
    e % 48 ≠ 24 → e % 60 ≠ 30 → e % 80 ≠ 40 → e % 84 ≠ 42 → e % 512 ≠ 256 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

/-- Dyadic branch 128 | a with Fermat self-collisions a % 4096 != 2048 and a % 8192 != 4096. -/
def H3 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → 128 ∣ a →
    a % 4096 ≠ 2048 → a % 8192 ≠ 4096 →
    e % 48 ≠ 24 → e % 80 ≠ 40 → e % 512 ≠ 256 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H4 := by
  intro f1 f2 f3 W mult two three shift e
  obtain ⟨B1, hB1⟩ := f1 W mult two three shift e
  obtain ⟨B2, hB2⟩ := f2 W mult two three shift e
  obtain ⟨B3, hB3⟩ := f3 W mult two three shift e
  refine ⟨max (max B1 B2) B3, ?_⟩
  intro a he200 _ htri h16case h32case _ hasieve h2w h3w hbound
  have hw5le := hbound 5 (by norm_num) (by decide)
  have hw7le := hbound 7 (by norm_num) (by decide)
  have hw11le := hbound 11 (by norm_num) (by decide)
  have he48 : e % 48 ≠ 24 := fun h => by have := W7_ge2_of_e_mod48 mult shift h; omega
  have he80 : e % 80 ≠ 40 := fun h => by have := W7_ge2_of_e_mod80 mult shift h; omega
  have he512 : e % 512 ≠ 256 := fun h => by have := W5_ge2_of_e_mod512 mult shift h; omega
  rcases htri with h16 | h32 | h128
  · obtain ⟨hn3, hn7⟩ := h16case h16
    have hd257 : 257 ∣ 2 ^ a + 1 := pow_add_one_dvd_of_mod (x := 2) (d := 8) (by decide) h16
    have h11a : 1 ≤ W 11 (2 ^ a + 1) := by
      have s1 : 1 ≤ W 11 11 := W_prime_ge_one shift (by norm_num) (by decide)
      have s2 : 1 ≤ W 11 43 := s1.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 11 ∣ 43 + 1))
      have s3 : 1 ≤ W 11 257 := s2.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 43 ∣ 257 + 1))
      exact s3.trans (weight_mono_dvd mult (by positivity) hd257)
    have he38 : e % 38 ≠ 19 := fun h => by have := W11_of_e_mod38 mult shift h; omega
    have he54 : e % 54 ≠ 27 := fun h => by have := W11_of_e_mod54 mult shift h; omega
    have he60 : e % 60 ≠ 30 := fun h => by have := W11_of_e_mod60 mult shift h; omega
    have he84 : e % 84 ≠ 42 := fun h => by have := W11_of_e_mod84 mult shift h; omega
    have hn19 : ¬ 19 ∣ a := not_dvd_of_mod_forbid (t := 8) (by decide) (by decide) (by decide) h16
      (hasieve 152 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    exact (hB1 a he200 h16 hd257 hn3 hn7 hn19 he38 he48 he54 he60 he80 he84 he512 hasieve h2w h3w hbound).trans
      ((le_max_left B1 B2).trans (le_max_left _ _))
  · obtain ⟨he6, he8, hn3, hn5, hn7⟩ := h32case h32
    have hd65537 : 65537 ∣ 2 ^ a + 1 := pow_add_one_dvd_of_mod (x := 2) (d := 16) (by decide) h32
    have h7a : 1 ≤ W 7 (2 ^ a + 1) := by
      have s1 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
      have s2 : 1 ≤ W 7 83 := s1.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 83 + 1))
      have s3 : 1 ≤ W 7 331 := s2.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 83 ∣ 331 + 1))
      have s4 : 1 ≤ W 7 65537 := s3.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 331 ∣ 65537 + 1))
      exact s4.trans (weight_mono_dvd mult (by positivity) hd65537)
    have h11a : 1 ≤ W 11 (2 ^ a + 1) := by
      have s1 : 1 ≤ W 11 11 := W_prime_ge_one shift (by norm_num) (by decide)
      have s2 : 1 ≤ W 11 65537 := s1.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 11 ∣ 65537 + 1))
      exact s2.trans (weight_mono_dvd mult (by positivity) hd65537)
    have he22 : e % 22 ≠ 11 := fun h => by have := W7_of_e_mod22 mult shift h; omega
    have he26 : e % 26 ≠ 13 := fun h => by have := W7_of_e_mod26 mult shift h; omega
    have he38 : e % 38 ≠ 19 := fun h => by have := W11_of_e_mod38 mult shift h; omega
    have he60 : e % 60 ≠ 30 := fun h => by have := W11_of_e_mod60 mult shift h; omega
    have he84 : e % 84 ≠ 42 := fun h => by have := W11_of_e_mod84 mult shift h; omega
    exact (hB2 a he200 h32 hd65537 hn3 hn5 hn7 he6 he8 he22 he26 he38 he48 he60 he80 he84 he512 hasieve h2w h3w hbound).trans
      ((le_max_right B1 B2).trans (le_max_left _ _))
  · have ha4096 : a % 4096 ≠ 2048 := fun h => by have := W5_ge2_of_a_mod4096 mult shift h; omega
    have ha8192 : a % 8192 ≠ 4096 := fun h => by have := W5_ge2_of_a_mod8192 mult shift h; omega
    exact (hB3 a he200 h128 ha4096 ha8192 he48 he80 he512 hasieve h2w h3w hbound).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H4_R1
