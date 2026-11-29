import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1:
for the odd exponent branch e % 2 = 1:
1. Combining e % 2 = 1 with the existing e-sieve eliminates every prime divisor p < 200
   of e outside {3, 5, 7, 11, 13, 19}.
2. Self-collision of 97 | 2^72 + 1 (97 + 1 = 2 * 7 * 7 gives W 7 >= 2) unconditionally
   eliminates a % 144 = 72.
3. Splitting on 3 | e:
   - In H1 (e % 6 = 3), 7 | 3^3 + 1 | 3^e + 1 gives W 7 (3^e + 1) >= 1, which via W 7
     cross-collisions eliminates a % 34 = 17 (43691), a % 38 = 19 (174763), a % 72 = 36 (433),
     and a % 82 = 41 (83), while e-sieve entries {9, 15, 21, 33, 39} force 9, 5, 7, 11, 13
     not to divide e.
   - In H2 (not 3 | e), every prime p < 200 dividing e lies in {5, 7, 11, 13, 19}, and
     a % 144 != 72.
Credit: @rterzini
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1

open Erdos1052R2H1R1Helpers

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

private lemma W7_of_a_mod72 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 72 = 36) : 1 ≤ W 7 (2 ^ a + 1) := by
  have hd : 433 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 36 433 = 432)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 36) (by decide) ha)
  have h7 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h433 : 1 ≤ W 7 433 := h7.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 433 + 1))
  exact h433.trans (weight_mono_dvd mult (by positivity) hd)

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

private lemma W7_of_a_mod144 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 144 = 72) : 2 ≤ W 7 (2 ^ a + 1) := by
  have hd : 97 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 72 97 = 96)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 72) (by decide) ha)
  have h7 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h7sq : 2 ≤ W 7 (7 * 7) := by
    rw [mult 7 7 7 (by decide) (by decide)]; omega
  have h97 : 2 ≤ W 7 97 := h7sq.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 * 7 ∣ 97 + 1))
  exact h97.trans (weight_mono_dvd mult (by positivity) hd)

private lemma not_dvd_of_odd_mod_forbid {e k : ℕ} (he : e % 2 = 1) (_hk : 0 < k)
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

private def hasDiv15 (p : ℕ) : Bool :=
  (List.range 15).any (fun d => decide (2 ≤ d ∧ d < p ∧ p % d = 0))

private lemma not_prime_of_hasDiv15 {p : ℕ} (h : hasDiv15 p = true) : ¬ p.Prime := by
  simp only [hasDiv15, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨d, _, hd2, hdp, hmod⟩
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private def eSieveFin : Finset ℕ :=
  {6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
   38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
   74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
   118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
   158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199}

private def eSieveList : List ℕ :=
  [6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
   38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
   74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
   118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
   158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199]

private lemma mem_insert_of_sub {a : ℕ} {l : List ℕ} {s : Finset ℕ}
    (h : ∀ x ∈ l, x ∈ s) : ∀ x ∈ a :: l, x ∈ insert a s := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | ht
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (h x ht)

set_option maxRecDepth 4096 in
private lemma eSieveList_sub : ∀ x ∈ eSieveList, x ∈ eSieveFin := by
  unfold eSieveList eSieveFin
  repeat (first | exact fun x hx => Finset.mem_singleton.mpr (List.mem_singleton.mp hx) | apply mem_insert_of_sub)

private def inESieve (x : ℕ) : Bool :=
  eSieveList.any (fun y => decide (y = x))

private lemma mem_eSieveFin_of_elem {x : ℕ} (h : inESieve x = true) : x ∈ eSieveFin := by
  simp only [inESieve, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨y, hy, rfl⟩
  exact eSieveList_sub y hy

set_option maxRecDepth 4096 in
private lemma check_h1_primes :
    (List.range 200).all (fun p => decide (p ≤ 2) || hasDiv15 p ||
      decide (p ∈ ({3, 5, 7, 11, 13, 19} : Finset ℕ)) || inESieve p) = true := by decide

private lemma no_other_prime_lt200_dvd_e {e : ℕ} (heodd : e % 2 = 1)
    (hesieve : ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d)
    {p : ℕ} (hp : p.Prime) (hp200 : p < 200)
    (hnot : p ∉ ({3, 5, 7, 11, 13, 19} : Finset ℕ)) : ¬ p ∣ e := by
  by_cases hp2 : p = 2
  · subst hp2
    intro h2
    have := Nat.mod_eq_zero_of_dvd h2
    omega
  · have hmem : p ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ) := by
      have hall := List.all_eq_true.mp check_h1_primes p (List.mem_range.mpr hp200)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
      rcases hall with ((hle | hdiv) | hexcl) | helem
      · have := hp.two_le; omega
      · exact absurd hp (not_prime_of_hasDiv15 hdiv)
      · exact absurd hexcl hnot
      · exact mem_eSieveFin_of_elem helem
    exact not_dvd_of_odd_mod_forbid heodd hp.pos (hesieve p hmem)

/-- Odd branch e % 6 = 3 with 7 | 3^e + 1, W7 cross-collisions on a, and 9, 5, 7, 11, 13 not dividing e. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 200 < e → e % 6 = 3 → 1 ≤ a → 7 ∣ 3 ^ e + 1 →
    2 ≤ W 2 (3 ^ e + 1) →
    ¬ 9 ∣ e → ¬ 5 ∣ e → ¬ 7 ∣ e → ¬ 11 ∣ e → ¬ 13 ∣ e →
    (∀ p : ℕ, p.Prime → p < 200 → p ≠ 3 → p ≠ 19 → ¬ p ∣ e) →
    a % 12 ≠ 6 → a % 30 ≠ 15 → a % 32 ≠ 16 →
    a % 34 ≠ 17 → a % 38 ≠ 19 → a % 72 ≠ 36 → a % 82 ≠ 41 → a % 144 ≠ 72 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → e ≤ K

/-- Odd branch e % 2 = 1 with not 3 | e, prime divisors < 200 restricted to {5, 7, 11, 13, 19}, and a % 144 != 72. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 200 < e → e % 2 = 1 → ¬ 3 ∣ e → 1 ≤ a →
    2 ≤ W 2 (3 ^ e + 1) → a % 144 ≠ 72 →
    (e % 22 = 11 → a % 8 ≠ 4 ∧ a % 12 ≠ 6) →
    (∀ p : ℕ, p.Prime → p < 200 → p ∉ ({5, 7, 11, 13, 19} : Finset ℕ) → ¬ p ∣ e) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → e ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2 W mult two three shift
  obtain ⟨K1, hK1⟩ := h1 W mult two three shift
  obtain ⟨K2, hK2⟩ := h2 W mult two three shift
  refine ⟨max K1 K2, ?_⟩
  intro e a he200 heodd ha1 he18 hw2 h3case h11case hesieve hasieve h2w h3w hbound
  have hw7le := hbound 7 (by norm_num) (by decide)
  have ha144 : a % 144 ≠ 72 := fun h => by have := W7_of_a_mod144 mult shift h; omega
  have hno_other : ∀ p : ℕ, p.Prime → p < 200 → p ∉ ({3, 5, 7, 11, 13, 19} : Finset ℕ) → ¬ p ∣ e :=
    fun p hp hp200 hnot => no_other_prime_lt200_dvd_e heodd hesieve hp hp200 hnot
  by_cases h3e : 3 ∣ e
  · have he6 : e % 6 = 3 := by
      have h3m : e % 3 = 0 := Nat.mod_eq_zero_of_dvd h3e
      omega
    obtain ⟨ha12, ha30, ha32⟩ := h3case he6
    have h7e : 7 ∣ 3 ^ e + 1 :=
      (by decide : 7 ∣ 3 ^ 3 + 1).trans (pow_add_one_dvd_of_mod (x := 3) (d := 3) (by decide) he6)
    have hw7e : 1 ≤ W 7 (3 ^ e + 1) :=
      (W_prime_ge_one shift (by norm_num) (by decide)).trans (weight_mono_dvd mult (by positivity) h7e)
    have ha34 : a % 34 ≠ 17 := fun h => by have := W7_of_a_mod34 mult shift h; omega
    have ha38 : a % 38 ≠ 19 := fun h => by have := W7_of_a_mod38 mult shift h; omega
    have ha72 : a % 72 ≠ 36 := fun h => by have := W7_of_a_mod72 mult shift h; omega
    have ha82 : a % 82 ≠ 41 := fun h => by have := W7_of_a_mod82 mult shift h; omega
    have hn9 : ¬ 9 ∣ e := not_dvd_of_odd_mod_forbid heodd (by decide) he18
    have hn5 : ¬ 5 ∣ e := fun h5 =>
      not_dvd_of_odd_mod_forbid heodd (by decide) (hesieve 15 (mem_eSieveFin_of_elem (by decide)))
        ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3e h5)
    have hn7 : ¬ 7 ∣ e := fun h7 =>
      not_dvd_of_odd_mod_forbid heodd (by decide) (hesieve 21 (mem_eSieveFin_of_elem (by decide)))
        ((by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3e h7)
    have hn11 : ¬ 11 ∣ e := fun h11 =>
      not_dvd_of_odd_mod_forbid heodd (by decide) (hesieve 33 (mem_eSieveFin_of_elem (by decide)))
        ((by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3e h11)
    have hn13 : ¬ 13 ∣ e := fun h13 =>
      not_dvd_of_odd_mod_forbid heodd (by decide) (hesieve 39 (mem_eSieveFin_of_elem (by decide)))
        ((by decide : Nat.Coprime 3 13).mul_dvd_of_dvd_of_dvd h3e h13)
    have hno_p : ∀ p : ℕ, p.Prime → p < 200 → p ≠ 3 → p ≠ 19 → ¬ p ∣ e := by
      intro p hp hp200 hp3 hp19
      by_cases hmem : p ∈ ({3, 5, 7, 11, 13, 19} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hp3
        · exact hn5
        · exact hn7
        · exact hn11
        · exact hn13
        · exact absurd rfl hp19
      · exact hno_other p hp hp200 hmem
    exact (hK1 e a he200 he6 ha1 h7e hw2 hn9 hn5 hn7 hn11 hn13 hno_p ha12 ha30 ha32 ha34 ha38 ha72 ha82 ha144
      hasieve h2w h3w hbound).trans (le_max_left K1 K2)
  · have hno_p : ∀ p : ℕ, p.Prime → p < 200 → p ∉ ({5, 7, 11, 13, 19} : Finset ℕ) → ¬ p ∣ e := by
      intro p hp hp200 hnot
      by_cases hp3 : p = 3
      · exact hp3 ▸ h3e
      · apply hno_other p hp hp200
        intro hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | hrest
        · exact hp3 rfl
        · exact hnot (by simpa [Finset.mem_insert, Finset.mem_singleton] using hrest)
    exact (hK2 e a he200 heodd h3e ha1 hw2 ha144 h11case hno_p hasieve h2w h3w hbound).trans
      (le_max_right K1 K2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1
