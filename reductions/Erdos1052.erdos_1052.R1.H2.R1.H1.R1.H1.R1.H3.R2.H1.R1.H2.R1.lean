import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R1:
for the branch e % 4 = 2 with 5 | 3^e + 1 (so W 5 (3^e + 1) >= 1), four additional
cross-collisions in W 5 eliminate further congruence classes of a:
- a % 26 = 13: 2731 | 2^13 + 1 with 2731 -> 683 -> 19 -> 5 gives W 5 (2^a + 1) >= 1;
- a % 42 = 21: 5419 | 2^21 + 1 with 5 | 5420 gives W 5 (2^a + 1) >= 1;
- a % 72 = 36: 38737 | 2^36 + 1 with 38737 -> 2767 -> 173 -> 29 -> 5 gives W 5 (2^a + 1) >= 1;
- a % 88 = 44: 353 | 2^44 + 1 with 353 -> 59 -> 5 gives W 5 (2^a + 1) >= 1.
In addition, combining e % 4 = 2 with the existing e-sieve proves that no odd prime
p < 100 divides e. Since a % 4 != 2, the reduction splits cleanly into H1 (a % 2 = 1,
forcing 9, 11, 13, 21 not to divide a) and H2 (4 | a, with a % 72 != 36 and a % 88 != 44).
Credit: @rterzini
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1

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

private lemma W5_of_a_mod72 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 72 = 36) : 1 ≤ W 5 (2 ^ a + 1) := by
  have hd : 38737 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 36 38737 = 38736)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 36) (by decide) ha)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h29 : 1 ≤ W 5 29 := h5.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 29 + 1))
  have h173 : 1 ≤ W 5 173 := h29.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 29 ∣ 173 + 1))
  have h2767 : 1 ≤ W 5 2767 := h173.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 173 ∣ 2767 + 1))
  have h38737 : 1 ≤ W 5 38737 := h2767.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 2767 ∣ 38737 + 1))
  exact h38737.trans (weight_mono_dvd mult (by positivity) hd)

private lemma W5_of_a_mod88 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 88 = 44) : 1 ≤ W 5 (2 ^ a + 1) := by
  have hd : 353 ∣ 2 ^ a + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 44 353 = 352)).trans
      (pow_add_one_dvd_of_mod (x := 2) (d := 44) (by decide) ha)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h59 : 1 ≤ W 5 59 := h5.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 59 + 1))
  have h353 : 1 ≤ W 5 353 := h59.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 59 ∣ 353 + 1))
  exact h353.trans (weight_mono_dvd mult (by positivity) hd)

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

private lemma check_h2_primes :
    (List.range 100).all (fun p => decide (p < 3) || hasDiv15 p || inESieve (2 * p)) = true := by decide

private lemma no_odd_prime_lt100_dvd_e {e : ℕ} (he4 : e % 4 = 2)
    (hesieve : ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp100 : p < 100) : ¬ p ∣ e := by
  have hmem : 2 * p ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ) := by
    have hall := List.all_eq_true.mp check_h2_primes p (List.mem_range.mpr hp100)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
    rcases hall with (hlt | hdiv) | helem
    · omega
    · exact absurd hp (not_prime_of_hasDiv15 hdiv)
    · exact mem_eSieveFin_of_elem helem
  have hcop2 : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega)
  have hcop4 : Nat.Coprime p 4 := by
    simpa only [show (4 : ℕ) = 2 * 2 by decide] using hcop2.mul_right hcop2
  exact not_dvd_of_mod_forbid (t := 2) (k := p) (by decide) (by omega) hcop2 hcop4 he4 (hesieve (2 * p) hmem)

private lemma not_dvd_of_odd_mod_forbid {a k : ℕ} (ha : a % 2 = 1) (_hk : 0 < k)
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

/-- Branch e % 4 = 2 with odd a, 5 | 3^e + 1, no odd prime < 100 dividing e, and 9, 11, 13, 21 not dividing a. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 200 < e → e % 4 = 2 → 5 ∣ 3 ^ e + 1 →
    a % 2 = 1 → ¬ 9 ∣ a → ¬ 11 ∣ a → ¬ 13 ∣ a → ¬ 21 ∣ a →
    (∀ p : ℕ, p.Prime → 3 ≤ p → p < 100 → ¬ p ∣ e) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → e ≤ K

/-- Branch e % 4 = 2 with 4 | a, 5 | 3^e + 1, no odd prime < 100 dividing e, and a % 72 != 36, a % 88 != 44. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 200 < e → e % 4 = 2 → 5 ∣ 3 ^ e + 1 →
    4 ∣ a → a % 72 ≠ 36 → a % 88 ≠ 44 →
    (∀ p : ℕ, p.Prime → 3 ≤ p → p < 100 → ¬ p ∣ e) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → e ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 W mult two three shift
  obtain ⟨K1, hK1⟩ := h1 W mult two three shift
  obtain ⟨K2, hK2⟩ := h2 W mult two three shift
  refine ⟨max K1 K2, ?_⟩
  intro e a he200 he4 h5e ha4 ha18 ha22 _ _ _ _ _ hesieve hasieve h2w h3w hbound
  have hw5e : 1 ≤ W 5 (3 ^ e + 1) :=
    (W_prime_ge_one shift (by norm_num) (by decide)).trans (weight_mono_dvd mult (by positivity) h5e)
  have hw5le := hbound 5 (by norm_num) (by decide)
  have hno_p : ∀ p : ℕ, p.Prime → 3 ≤ p → p < 100 → ¬ p ∣ e :=
    fun p hp hp3 hp100 => no_odd_prime_lt100_dvd_e he4 hesieve hp hp3 hp100
  by_cases haodd : a % 2 = 1
  · have ha26 : a % 26 ≠ 13 := fun h => by have := W5_of_a_mod26 mult shift h; omega
    have ha42 : a % 42 ≠ 21 := fun h => by have := W5_of_a_mod42 mult shift h; omega
    have hn9 : ¬ 9 ∣ a := not_dvd_of_odd_mod_forbid haodd (by decide) ha18
    have hn11 : ¬ 11 ∣ a := not_dvd_of_odd_mod_forbid haodd (by decide) ha22
    have hn13 : ¬ 13 ∣ a := not_dvd_of_odd_mod_forbid haodd (by decide) ha26
    have hn21 : ¬ 21 ∣ a := not_dvd_of_odd_mod_forbid haodd (by decide) ha42
    exact (hK1 e a he200 he4 h5e haodd hn9 hn11 hn13 hn21 hno_p hasieve h2w h3w hbound).trans
      (le_max_left K1 K2)
  · have hd4 : 4 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    have ha72 : a % 72 ≠ 36 := fun h => by have := W5_of_a_mod72 mult shift h; omega
    have ha88 : a % 88 ≠ 44 := fun h => by have := W5_of_a_mod88 mult shift h; omega
    exact (hK2 e a he200 he4 h5e hd4 ha72 ha88 hno_p hasieve h2w h3w hbound).trans
      (le_max_right K1 K2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1
