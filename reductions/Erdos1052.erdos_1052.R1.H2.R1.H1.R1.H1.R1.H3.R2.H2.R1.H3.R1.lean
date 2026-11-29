import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R1.H3.R1:
for the branch a % 8 = 4 with 17 | 2^a + 1 (so W 17 (2^a + 1) >= 1):
1. Cross-collisions in W 17 and self-collisions in W 5/W 7 eliminate e % 26 = 13 (398581),
   e % 48 = 24 (17), e % 54 = 27 (19441), e % 80 = 40 (17), e % 90 = 45 (271),
   and e % 512 = 256 (12289).
2. Combining a % 8 = 4 with a-sieve entries {68, 76, 116, 124} eliminates 17 | a, 19 | a,
   29 | a, and 31 | a (in addition to 3, 5, 7, 13 not dividing a).
3. Splitting on e % 2:
   - H1 (e % 2 = 1) promotes e % 22 != 11, e % 26 != 13, e % 54 != 27, e % 90 != 45 into
     11, 13, 27, 45 not dividing e;
   - H2 (e % 2 = 0) carries e % 48 != 24, e % 80 != 40, e % 512 != 256 together with all
     eight prime non-divisibilities on a.
Credit: @rterzini
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1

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

private lemma W17_of_e_mod26 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 26 = 13) : 1 ≤ W 17 (3 ^ e + 1) := by
  have hd : 398581 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 13 398581 = 398580)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 13) (by decide) he)
  have h17 : 1 ≤ W 17 17 := W_prime_ge_one shift (by norm_num) (by decide)
  have h398581 : 1 ≤ W 17 398581 := h17.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 17 ∣ 398581 + 1))
  exact h398581.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W17_of_e_mod48 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 48 = 24) : 1 ≤ W 17 (3 ^ e + 1) := by
  have hd : 17 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 24 17 = 16)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 24) (by decide) he)
  exact (W_prime_ge_one shift (by norm_num) (by decide)).trans (weight_mono_dvd mult (by positivity) hd)

private lemma W17_of_e_mod54 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 54 = 27) : 1 ≤ W 17 (3 ^ e + 1) := by
  have hd : 19441 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 27 19441 = 19440)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 27) (by decide) he)
  have h17 : 1 ≤ W 17 17 := W_prime_ge_one shift (by norm_num) (by decide)
  have h4861 : 1 ≤ W 17 4861 := h17.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 17 ∣ 4861 + 1))
  have h9721 : 1 ≤ W 17 9721 := h4861.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 4861 ∣ 9721 + 1))
  have h19441 : 1 ≤ W 17 19441 := h9721.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 9721 ∣ 19441 + 1))
  exact h19441.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W17_of_e_mod80 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 80 = 40) : 1 ≤ W 17 (3 ^ e + 1) := by
  have hd : 17 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 40 17 = 16)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 40) (by decide) he)
  exact (W_prime_ge_one shift (by norm_num) (by decide)).trans (weight_mono_dvd mult (by positivity) hd)

private lemma W17_of_e_mod90 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 90 = 45) : 1 ≤ W 17 (3 ^ e + 1) := by
  have hd : 271 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 45 271 = 270)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 45) (by decide) he)
  have h17 : 1 ≤ W 17 17 := W_prime_ge_one shift (by norm_num) (by decide)
  have h271 : 1 ≤ W 17 271 := h17.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 17 ∣ 271 + 1))
  exact h271.trans (weight_mono_dvd mult (by positivity) hd)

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

private lemma not_dvd_of_odd_mod_forbid {e k : ℕ} (he : e % 2 = 1)
    (hforb : e % (2 * k) ≠ k) : ¬ k ∣ e := by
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

/-- Branch a % 8 = 4 with odd e, 17 | 2^a + 1, 11, 13, 27, 45 not dividing e, and 3, 5, 7, 13, 17, 19, 29, 31 not dividing a. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → e % 2 = 1 → a % 8 = 4 → 17 ∣ 2 ^ a + 1 →
    ¬ 11 ∣ e → ¬ 13 ∣ e → ¬ 27 ∣ e → ¬ 45 ∣ e →
    ¬ 3 ∣ a → ¬ 5 ∣ a → ¬ 7 ∣ a → ¬ 13 ∣ a → ¬ 17 ∣ a → ¬ 19 ∣ a → ¬ 29 ∣ a → ¬ 31 ∣ a →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

/-- Branch a % 8 = 4 with even e, 17 | 2^a + 1, e % 48 != 24, e % 80 != 40, e % 512 != 256, and eight primes not dividing a. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → e % 2 = 0 → a % 8 = 4 → 17 ∣ 2 ^ a + 1 →
    e % 48 ≠ 24 → e % 80 ≠ 40 → e % 512 ≠ 256 →
    ¬ 3 ∣ a → ¬ 5 ∣ a → ¬ 7 ∣ a → ¬ 13 ∣ a → ¬ 17 ∣ a → ¬ 19 ∣ a → ¬ 29 ∣ a → ¬ 31 ∣ a →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H3 := by
  intro f1 f2 W mult two three shift e
  obtain ⟨B1, hB1⟩ := f1 W mult two three shift e
  obtain ⟨B2, hB2⟩ := f2 W mult two three shift e
  refine ⟨max B1 B2, ?_⟩
  intro a he200 ha8 h17a he22 hn3 hn5 hn7 hn13 _ hasieve h2w h3w hbound
  have hw17a : 1 ≤ W 17 (2 ^ a + 1) :=
    (W_prime_ge_one shift (by norm_num) (by decide)).trans (weight_mono_dvd mult (by positivity) h17a)
  have hw17le := hbound 17 (by norm_num) (by decide)
  have hw5le := hbound 5 (by norm_num) (by decide)
  have hn17 : ¬ 17 ∣ a := not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) ha8
    (hasieve 68 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
  have hn19 : ¬ 19 ∣ a := not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) ha8
    (hasieve 76 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
  have hn29 : ¬ 29 ∣ a := not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) ha8
    (hasieve 116 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
  have hn31 : ¬ 31 ∣ a := not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) ha8
    (hasieve 124 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
  by_cases heodd : e % 2 = 1
  · have he26 : e % 26 ≠ 13 := fun h => by have := W17_of_e_mod26 mult shift h; omega
    have he54 : e % 54 ≠ 27 := fun h => by have := W17_of_e_mod54 mult shift h; omega
    have he90 : e % 90 ≠ 45 := fun h => by have := W17_of_e_mod90 mult shift h; omega
    have hne11 : ¬ 11 ∣ e := not_dvd_of_odd_mod_forbid heodd he22
    have hne13 : ¬ 13 ∣ e := not_dvd_of_odd_mod_forbid heodd he26
    have hne27 : ¬ 27 ∣ e := not_dvd_of_odd_mod_forbid heodd he54
    have hne45 : ¬ 45 ∣ e := not_dvd_of_odd_mod_forbid heodd he90
    exact (hB1 a he200 heodd ha8 h17a hne11 hne13 hne27 hne45 hn3 hn5 hn7 hn13 hn17 hn19 hn29 hn31
      hasieve h2w h3w hbound).trans (le_max_left B1 B2)
  · have heeven : e % 2 = 0 := by omega
    have he48 : e % 48 ≠ 24 := fun h => by have := W17_of_e_mod48 mult shift h; omega
    have he80 : e % 80 ≠ 40 := fun h => by have := W17_of_e_mod80 mult shift h; omega
    have he512 : e % 512 ≠ 256 := fun h => by have := W5_ge2_of_e_mod512 mult shift h; omega
    exact (hB2 a he200 heeven ha8 h17a he48 he80 he512 hn3 hn5 hn7 hn13 hn17 hn19 hn29 hn31
      hasieve h2w h3w hbound).trans (le_max_right B1 B2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1
