import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R1.H1.R1:
for the odd binary-exponent branch a % 2 = 1:
1. Combining a % 2 = 1 with the a-sieve eliminates all nine odd primes in
   {29, 37, 59, 67, 83, 97, 131, 149, 157} as divisors of a.
2. Self-collisions eliminate e % 48 = 24 (97 | 3^24 + 1), e % 80 = 40 (193 | 3^40 + 1),
   and e % 512 = 256 (12289 | 3^256 + 1).
3. Splitting on e % 4 = 2:
   - In H1 (e % 4 = 2), 5 | 3^e + 1 gives W 5 (3^e + 1) >= 1, which via W 5 cross-collisions
     (19 | 2^9 + 1, 683 | 2^11 + 1, 2731 | 2^13 + 1, 5419 | 2^21 + 1) eliminates 9, 11, 13,
     and 21 as divisors of a.
   - In H2 (e % 4 != 2), W 7 cross-collisions further show that a % 34 = 17 (43691),
     a % 38 = 19 (174763), and a % 82 = 41 (83) each force e % 6 != 3 and e % 8 != 4.
Credit: @rterzini
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1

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

private lemma W5_of_a_mod26 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 26 = 13) : 1 ≤ W 5 (2 ^ a + 1) := by
  have hd : 2731 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 13 2731 = 2730)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 13) (by decide) ha)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h19 : 1 ≤ W 5 19 := h5.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 19 + 1))
  have h683 : 1 ≤ W 5 683 := h19.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 19 ∣ 683 + 1))
  have h2731 : 1 ≤ W 5 2731 := h683.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 683 ∣ 2731 + 1))
  exact h2731.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W5_of_a_mod42 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 42 = 21) : 1 ≤ W 5 (2 ^ a + 1) := by
  have hd : 5419 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 21 5419 = 5418)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 21) (by decide) ha)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h5419 : 1 ≤ W 5 5419 := h5.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 5419 + 1))
  exact h5419.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W7_of_a_mod34 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 34 = 17) : 1 ≤ W 7 (2 ^ a + 1) := by
  have hd : 43691 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 17 43691 = 43690)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 17) (by decide) ha)
  have h7 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h83 : 1 ≤ W 7 83 := h7.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 83 + 1))
  have h331 : 1 ≤ W 7 331 := h83.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 83 ∣ 331 + 1))
  have h43691 : 1 ≤ W 7 43691 := h331.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 331 ∣ 43691 + 1))
  exact h43691.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W7_of_a_mod38 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 38 = 19) : 1 ≤ W 7 (2 ^ a + 1) := by
  have hd : 174763 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 19 174763 = 174762)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 19) (by decide) ha)
  have h7 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h83 : 1 ≤ W 7 83 := h7.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 83 + 1))
  have h331 : 1 ≤ W 7 331 := h83.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 83 ∣ 331 + 1))
  have h43691 : 1 ≤ W 7 43691 := h331.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 331 ∣ 43691 + 1))
  have h174763 : 1 ≤ W 7 174763 := h43691.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 43691 ∣ 174763 + 1))
  exact h174763.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W7_of_a_mod82 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 82 = 41) : 1 ≤ W 7 (2 ^ a + 1) := by
  have hd : 83 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 41 83 = 82)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 41) (by decide) ha)
  have h7 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h83 : 1 ≤ W 7 83 := h7.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 83 + 1))
  exact h83.trans (weight_mono_dvd mult (by positivity) hd)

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

private lemma not_dvd_of_odd_mod_forbid {a k : ℕ} (ha : a % 2 = 1)
    (hforb : a % (2 * k) ≠ k) : ¬ k ∣ a := by
  rintro ⟨m, rfl⟩
  have hm_odd : m % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2km : 2 ∣ k * m := dvd_mul_of_dvd_right h2 k
    have := Nat.mod_eq_zero_of_dvd h2km
    omega
  have hres : (k * m) % (2 * k) = k := by
    rw [mul_comm 2 k, Nat.mul_mod_mul_left, hm_odd, mul_one]
  exact hforb hres

/-- Odd a branch with e % 4 = 2, forcing 9, 11, 13, 21 and {29, 37, 59, 67, 83, 97, 131, 149, 157} not to divide a. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → e % 4 = 2 → a % 2 = 1 →
    3 ∣ 2 ^ a + 1 → 1 ≤ W 3 (2 ^ a + 1) → W 3 (3 ^ e + 1) < e →
    ¬ 9 ∣ a → ¬ 11 ∣ a → ¬ 13 ∣ a → ¬ 21 ∣ a →
    (∀ p ∈ ({29, 37, 59, 67, 83, 97, 131, 149, 157} : Finset ℕ), ¬ p ∣ a) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

/-- Odd a branch with e % 4 != 2, self-collisions on e, nine odd primes not dividing a, and conditional W7 cross-collisions. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → e % 4 ≠ 2 → a % 2 = 1 →
    3 ∣ 2 ^ a + 1 → 1 ≤ W 3 (2 ^ a + 1) → W 3 (3 ^ e + 1) < e →
    e % 48 ≠ 24 → e % 80 ≠ 40 → e % 512 ≠ 256 →
    (a % 30 = 15 → e % 6 ≠ 3 ∧ e % 8 ≠ 4) →
    (a % 34 = 17 → e % 6 ≠ 3 ∧ e % 8 ≠ 4) →
    (a % 38 = 19 → e % 6 ≠ 3 ∧ e % 8 ≠ 4) →
    (a % 82 = 41 → e % 6 ≠ 3 ∧ e % 8 ≠ 4) →
    (∀ p ∈ ({29, 37, 59, 67, 83, 97, 131, 149, 157} : Finset ℕ), ¬ p ∣ a) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

set_option maxRecDepth 2000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro f1 f2 W mult two three shift e
  obtain ⟨B1, hB1⟩ := f1 W mult two three shift e
  obtain ⟨B2, hB2⟩ := f2 W mult two three shift e
  refine ⟨max B1 B2, ?_⟩
  intro a he200 haodd hd3 hw3a hw3lt ha18 ha22 ha30 _ hasieve h2w h3w hbound
  have hw5le := hbound 5 (by norm_num) (by decide)
  have hw7le := hbound 7 (by norm_num) (by decide)
  have hno9p : ∀ p ∈ ({29, 37, 59, 67, 83, 97, 131, 149, 157} : Finset ℕ), ¬ p ∣ a := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_dvd_of_odd_mod_forbid haodd (hasieve 29 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    · exact not_dvd_of_odd_mod_forbid haodd (hasieve 37 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    · exact not_dvd_of_odd_mod_forbid haodd (hasieve 59 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    · exact not_dvd_of_odd_mod_forbid haodd (hasieve 67 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    · exact not_dvd_of_odd_mod_forbid haodd (hasieve 83 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    · exact not_dvd_of_odd_mod_forbid haodd (hasieve 97 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    · exact not_dvd_of_odd_mod_forbid haodd (hasieve 131 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    · exact not_dvd_of_odd_mod_forbid haodd (hasieve 149 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    · exact not_dvd_of_odd_mod_forbid haodd (hasieve 157 (by repeat (first | exact Finset.mem_singleton_self _ | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
  by_cases he4 : e % 4 = 2
  · have hw5e := W5_of_e_mod4 mult shift he4
    have hne18 : a % 18 ≠ 9 := fun h => ha18 h he4
    have hne22 : a % 22 ≠ 11 := fun h => ha22 h he4
    have hne26 : a % 26 ≠ 13 := fun h => by have := W5_of_a_mod26 mult shift h; omega
    have hne42 : a % 42 ≠ 21 := fun h => by have := W5_of_a_mod42 mult shift h; omega
    have hn9 : ¬ 9 ∣ a := not_dvd_of_odd_mod_forbid haodd hne18
    have hn11 : ¬ 11 ∣ a := not_dvd_of_odd_mod_forbid haodd hne22
    have hn13 : ¬ 13 ∣ a := not_dvd_of_odd_mod_forbid haodd hne26
    have hn21 : ¬ 21 ∣ a := not_dvd_of_odd_mod_forbid haodd hne42
    exact (hB1 a he200 he4 haodd hd3 hw3a hw3lt hn9 hn11 hn13 hn21 hno9p hasieve h2w h3w hbound).trans
      (le_max_left B1 B2)
  · have he48 : e % 48 ≠ 24 := fun h => by have := W7_ge2_of_e_mod48 mult shift h; omega
    have he80 : e % 80 ≠ 40 := fun h => by have := W7_ge2_of_e_mod80 mult shift h; omega
    have he512 : e % 512 ≠ 256 := fun h => by have := W5_ge2_of_e_mod512 mult shift h; omega
    have ha34 : a % 34 = 17 → e % 6 ≠ 3 ∧ e % 8 ≠ 4 := fun h =>
      ⟨fun h6 => by have := W7_of_a_mod34 mult shift h; have := W7_of_e_mod6 mult shift h6; omega,
       fun h8 => by have := W7_of_a_mod34 mult shift h; have := W7_of_e_mod8 mult shift h8; omega⟩
    have ha38 : a % 38 = 19 → e % 6 ≠ 3 ∧ e % 8 ≠ 4 := fun h =>
      ⟨fun h6 => by have := W7_of_a_mod38 mult shift h; have := W7_of_e_mod6 mult shift h6; omega,
       fun h8 => by have := W7_of_a_mod38 mult shift h; have := W7_of_e_mod8 mult shift h8; omega⟩
    have ha82 : a % 82 = 41 → e % 6 ≠ 3 ∧ e % 8 ≠ 4 := fun h =>
      ⟨fun h6 => by have := W7_of_a_mod82 mult shift h; have := W7_of_e_mod6 mult shift h6; omega,
       fun h8 => by have := W7_of_a_mod82 mult shift h; have := W7_of_e_mod8 mult shift h8; omega⟩
    exact (hB2 a he200 he4 haodd hd3 hw3a hw3lt he48 he80 he512 ha30 ha34 ha38 ha82 hno9p hasieve h2w h3w hbound).trans
      (le_max_right B1 B2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1
