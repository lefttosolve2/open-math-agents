import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R1.H3.R1.H1

Write `m = a / 4` (odd, prime to 5), `A = 2 ^ a + 1 = 16 ^ m + 1` and
`cv n = 2 ^ W 2 n * 3 ^ W 3 n`, the smooth number that `n` grows into along its closure.

1. `cv n ≥ n`, and the two exact budgets give `cv A < 2 ^ (a + 1) < 2 * A`, so every factor
   `G` of `A` has `cv G < 2 * G`.
2. A layer `G = (y ^ t + 1) / (y + 1)`, `y = 16 ^ D`, lies in `(y ^ (t - 1) / 2, y ^ (t - 1))`.
   If no 3 occurs in its closure then `cv G` is a power of two in `[G, 2 * G)`: `cv G = y ^ (t - 1)`.
3. Every prime `b` of the closure costs a factor `(b + 1) / b` (`low`), hence `b > y`.
4. Graham's telescoping (`tree_bound`): the growth of a 3-free closure is at most the product of
   `(q + 1) / (q - 1)` over its leaves `q`, which are primes `2 ^ k - 1`, distinct by hypothesis.
5. So `k ≥ 4 * D + 1`. For `D = 1 mod 5`, `D > 1`, the number `2 ^ (4 * D + 1) - 1` is divisible
   by 31 and `2 ^ (4 * D + 2) - 1` by 3, so `k ≥ 4 * D + 3`, and the leaf product is at most
   `2 * y / (2 * y - 1)`: too small for step 2. Such a layer contains a 3 (`layer_three`).
6. Among any four prime factors of `m` some consecutive product is `1 mod 5` (`exists_block`), so
   `m` has a chain of divisors `1 mod 5` gaining at most four prime factors per step; each step
   after the first costs a 3 (`chain`), and `17 ∣ 16 ^ u + 1` costs `W 3 17 = 2`.

The strategy (blocks of prime factors that are `1 mod 5`, then the Mersenne tail) is the one
sketched in the header of the reduction. Its author filed a proof of this step earlier, in pull
request 66161, before the reduction was merged; the lint rejected that pull request for this
reason alone and it was never compiled. This file was written independently of it.
-/

namespace OMA1052W

/-- The four structural hypotheses on the occurrence weights. -/
structure Ax (W : ℕ → ℕ → ℕ) : Prop where
  mul : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y
  two : ∀ b, W b 2 = if b = 2 then 1 else 0
  three : ∀ b, W b 3 = if b = 3 then 1 else 0
  shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0

variable {W : ℕ → ℕ → ℕ}

/-! ### Induction along the closure: 1, 2, 3, a prime `p ≥ 5` from `(p + 1) / 2`, products. -/

theorem closure_induction {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (hp : ∀ p h : ℕ, p.Prime → 5 ≤ p → p + 1 = 2 * h → P h → P p)
    (hmul : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → P x → P y → P (x * y)) :
    ∀ n : ℕ, 1 ≤ n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hpr : n.Prime
    · rcases Nat.lt_or_ge n 5 with h5 | h5
      · have h23 : n = 2 ∨ n = 3 := by
          have h2le := hpr.two_le
          have h4 : n ≠ 4 := by
            rintro rfl
            exact absurd hpr (by norm_num)
          omega
        rcases h23 with rfl | rfl
        · exact h2
        · exact h3
      · have hodd : n % 2 = 1 := by
          rcases hpr.eq_two_or_odd with h | h
          · omega
          · exact h
        have hh : n + 1 = 2 * ((n + 1) / 2) := by omega
        exact hp n ((n + 1) / 2) hpr h5 hh (ih _ (by omega) (by omega))
    · rcases Nat.lt_or_ge n 2 with hlt | hge
      · have h1' : n = 1 := by omega
        subst h1'
        exact h1
      · have hq := Nat.minFac_prime (by omega : n ≠ 1)
        obtain ⟨k, hk⟩ := Nat.minFac_dvd n
        have hqlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt hge).mp hpr
        have hq2 := hq.two_le
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl
          · omega
          · omega
        have hklt : k < n := by nlinarith
        have key := hmul n.minFac k hq2 hk2 (ih _ hqlt (by omega)) (ih _ hklt (by omega))
        rwa [← hk] at key

/-! ### Basic facts about the weights. -/

theorem W_one (ax : Ax W) (b : ℕ) : W b 1 = 0 := by
  have h := ax.mul b 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

theorem W_two_ne (ax : Ax W) {b : ℕ} (hb : b ≠ 2) : W b 2 = 0 := by
  rw [ax.two b, if_neg hb]

theorem W_three_ne (ax : Ax W) {b : ℕ} (hb : b ≠ 3) : W b 3 = 0 := by
  rw [ax.three b, if_neg hb]

theorem W_prime_ne (ax : Ax W) {b p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hb : b ≠ p) :
    W b p = W b (p + 1) := by
  rw [ax.shift b p hp h5, if_neg hb, add_zero]

theorem W_prime_self (ax : Ax W) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    W p p = W p (p + 1) + 1 := by
  rw [ax.shift p p hp h5, if_pos rfl]

theorem W_mono (ax : Ax W) (b : ℕ) {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) : W b d ≤ W b n := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hn
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hn
  rw [ax.mul b d k hd0 hk0]
  omega

theorem W_half_le (ax : Ax W) {p h : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hh : p + 1 = 2 * h)
    (b : ℕ) : W b h ≤ W b p := by
  have e := ax.shift b p hp h5
  rw [hh, ax.mul b 2 h (by norm_num) (by omega)] at e
  omega

/-- A weight at a base that is not a prime vanishes. -/
theorem W_nonprime (ax : Ax W) {b : ℕ} (hb5 : 5 ≤ b) (hb : ¬ b.Prime) :
    ∀ n : ℕ, 1 ≤ n → W b n = 0 := by
  apply closure_induction
  · exact W_one ax b
  · exact W_two_ne ax (by omega)
  · exact W_three_ne ax (by omega)
  · intro p h hp h5 hh ih
    have hbp : b ≠ p := by
      rintro rfl
      exact hb hp
    rw [W_prime_ne ax hp h5 hbp, hh, ax.mul b 2 h (by norm_num) (by omega),
      W_two_ne ax (by omega), ih]
  · intro x y hx hy ihx ihy
    rw [ax.mul b x y (by omega) (by omega), ihx, ihy]

/-! ### The smooth value `cv n = 2 ^ W 2 n * 3 ^ W 3 n`. -/

def cv (W : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 2 ^ W 2 n * 3 ^ W 3 n

theorem cv_mul (ax : Ax W) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    cv W (x * y) = cv W x * cv W y := by
  unfold cv
  rw [ax.mul 2 x y hx hy, ax.mul 3 x y hx hy, pow_add, pow_add]
  ring

theorem cv_one (ax : Ax W) : cv W 1 = 1 := by
  unfold cv
  rw [W_one ax, W_one ax]
  norm_num

theorem cv_two (ax : Ax W) : cv W 2 = 2 := by
  unfold cv
  rw [ax.two 2, W_two_ne ax (by norm_num : (3:ℕ) ≠ 2)]
  norm_num

theorem cv_three (ax : Ax W) : cv W 3 = 3 := by
  unfold cv
  rw [ax.three 3, W_three_ne ax (by norm_num : (2:ℕ) ≠ 3)]
  norm_num

theorem cv_prime (ax : Ax W) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : cv W p = cv W (p + 1) := by
  unfold cv
  rw [W_prime_ne ax hp h5 (by omega : (2:ℕ) ≠ p), W_prime_ne ax hp h5 (by omega : (3:ℕ) ≠ p)]

theorem cv_half (ax : Ax W) {p h : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hh : p + 1 = 2 * h) :
    cv W p = 2 * cv W h := by
  rw [cv_prime ax hp h5, hh, cv_mul ax (by norm_num) (by omega), cv_two ax]

theorem cv_two_pow (ax : Ax W) (i : ℕ) : cv W (2 ^ i) = 2 ^ i := by
  induction i with
  | zero => simpa using cv_one ax
  | succ i ih => rw [pow_succ, cv_mul ax (by positivity) (by norm_num), ih, cv_two ax]

theorem cv_ge (ax : Ax W) : ∀ n : ℕ, 1 ≤ n → n ≤ cv W n := by
  apply closure_induction
  · rw [cv_one ax]
  · rw [cv_two ax]
  · rw [cv_three ax]
  · intro p h hp h5 hh ih
    rw [cv_half ax hp h5 hh]
    omega
  · intro x y hx hy ihx ihy
    rw [cv_mul ax (by omega) (by omega)]
    exact Nat.mul_le_mul ihx ihy

/-- A prime of the closure costs at least its own factor `(b + 1) / b`. -/
theorem low (ax : Ax W) {b : ℕ} (hb5 : 5 ≤ b) :
    ∀ n : ℕ, 1 ≤ n → 1 ≤ W b n → n * (b + 1) ≤ cv W n * b := by
  apply closure_induction
  · intro h
    rw [W_one ax] at h
    omega
  · intro h
    rw [W_two_ne ax (by omega)] at h
    omega
  · intro h
    rw [W_three_ne ax (by omega)] at h
    omega
  · intro p h hp h5 hh ih hW
    have hc := cv_half ax hp h5 hh
    by_cases hbp : b = p
    · subst hbp
      have hge := cv_ge ax (b + 1) (by omega)
      rw [← cv_prime ax hp h5] at hge
      nlinarith
    · rw [W_prime_ne ax hp h5 hbp, hh, ax.mul b 2 h (by norm_num) (by omega),
        W_two_ne ax (by omega), zero_add] at hW
      have hi := ih hW
      rw [hc]
      nlinarith
  · intro x y hx hy ihx ihy hW
    rw [ax.mul b x y (by omega) (by omega)] at hW
    rw [cv_mul ax (by omega) (by omega)]
    have hcx := cv_ge ax x (by omega)
    have hcy := cv_ge ax y (by omega)
    rcases Nat.eq_zero_or_pos (W b x) with h0 | hpos
    · have hi := ihy (by omega)
      calc x * y * (b + 1) = x * (y * (b + 1)) := by ring
        _ ≤ cv W x * (cv W y * b) := Nat.mul_le_mul hcx hi
        _ = cv W x * cv W y * b := by ring
    · have hi := ihx hpos
      calc x * y * (b + 1) = (x * (b + 1)) * y := by ring
        _ ≤ (cv W x * b) * cv W y := Nat.mul_le_mul hi hcy
        _ = cv W x * cv W y * b := by ring

/-! ### The leaf product. -/

/-- The factor of a Mersenne leaf `2 ^ (j + 1) - 1`. -/
def gq (j : ℕ) : ℚ := (2:ℚ) ^ j / ((2:ℚ) ^ j - 1)

theorem two_le_two_pow {j : ℕ} (hj : 1 ≤ j) : (2:ℚ) ≤ 2 ^ j := by
  calc (2:ℚ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj

theorem gq_ge_one {j : ℕ} (hj : 1 ≤ j) : 1 ≤ gq j := by
  unfold gq
  have h2 := two_le_two_pow hj
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem gq_sq_le {j : ℕ} (hj : 1 ≤ j) : gq (j + 1) * gq (j + 1) ≤ gq j := by
  unfold gq
  have h2 := two_le_two_pow hj
  have e : (2:ℚ) ^ (j + 1) = 2 * 2 ^ j := by ring
  rw [e]
  generalize (2:ℚ) ^ j = t at h2 ⊢
  rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

/-- Product over the admissible leaves `2 ^ (j + 1) - 1`, `I < j ≤ M`, with multiplicity. -/
def LL (W : ℕ → ℕ → ℕ) (I M n : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc (I + 1) M, gq j ^ W (2 ^ (j + 1) - 1) n

theorem prod_ge_one {s : Finset ℕ} {f : ℕ → ℚ} (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  calc (1:ℚ) = ∏ _i ∈ s, (1:ℚ) := by simp
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod (fun i _ => zero_le_one) h

theorem mem_Icc_ge_one {I M j : ℕ} (hj : j ∈ Finset.Icc (I + 1) M) : 1 ≤ j := by
  have := (Finset.mem_Icc.mp hj).1
  omega

theorem LL_ge_one (W : ℕ → ℕ → ℕ) (I M n : ℕ) : 1 ≤ LL W I M n := by
  unfold LL
  exact prod_ge_one (fun j hj => one_le_pow₀ (gq_ge_one (mem_Icc_ge_one hj)))

theorem LL_nonneg (W : ℕ → ℕ → ℕ) (I M n : ℕ) : 0 ≤ LL W I M n :=
  le_trans zero_le_one (LL_ge_one W I M n)

theorem LL_mul (ax : Ax W) (I M : ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    LL W I M (x * y) = LL W I M x * LL W I M y := by
  unfold LL
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [ax.mul _ x y hx hy, pow_add]

theorem LL_one (ax : Ax W) (I M : ℕ) : LL W I M 1 = 1 := by
  unfold LL
  refine Finset.prod_eq_one (fun j _ => ?_)
  rw [W_one ax, pow_zero]

theorem LL_two (ax : Ax W) (I M : ℕ) : LL W I M 2 = 1 := by
  unfold LL
  refine Finset.prod_eq_one (fun j _ => ?_)
  have hne : 2 ^ (j + 1) - 1 ≠ 2 := by
    have e : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    omega
  rw [W_two_ne ax hne, pow_zero]

theorem LL_half_le (ax : Ax W) (I M : ℕ) {p h : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hh : p + 1 = 2 * h) : LL W I M h ≤ LL W I M p := by
  unfold LL
  refine Finset.prod_le_prod
    (fun j hj => pow_nonneg (le_trans zero_le_one (gq_ge_one (mem_Icc_ge_one hj))) _)
    (fun j hj => ?_)
  exact pow_le_pow_right₀ (gq_ge_one (mem_Icc_ge_one hj)) (W_half_le ax hp h5 hh _)

theorem LL_leaf (ax : Ax W) {I M : ℕ} {p i : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hp1 : p + 1 = 2 ^ (i + 1)) (hmem : i ∈ Finset.Icc (I + 1) M) : gq i ≤ LL W I M p := by
  unfold LL
  rw [← Finset.mul_prod_erase _ _ hmem]
  have hg1 := gq_ge_one (mem_Icc_ge_one hmem)
  have hb : 2 ^ (i + 1) - 1 = p := by omega
  have hW : 1 ≤ W (2 ^ (i + 1) - 1) p := by
    rw [hb, W_prime_self ax hp h5]
    omega
  have h1 : gq i ≤ gq i ^ W (2 ^ (i + 1) - 1) p := by
    calc gq i = gq i ^ 1 := (pow_one _).symm
      _ ≤ gq i ^ W (2 ^ (i + 1) - 1) p := pow_le_pow_right₀ hg1 hW
  have h2 : 1 ≤ ∏ j ∈ (Finset.Icc (I + 1) M).erase i, gq j ^ W (2 ^ (j + 1) - 1) p :=
    prod_ge_one (fun j hj =>
      one_le_pow₀ (gq_ge_one (mem_Icc_ge_one (Finset.mem_of_mem_erase hj))))
  calc gq i = gq i * 1 := (mul_one _).symm
    _ ≤ gq i ^ W (2 ^ (i + 1) - 1) p *
          ∏ j ∈ (Finset.Icc (I + 1) M).erase i, gq j ^ W (2 ^ (j + 1) - 1) p :=
      mul_le_mul h1 h2 zero_le_one (le_trans (le_trans zero_le_one hg1) h1)

/-- Telescoping bound for the product of all leaf factors above `I`. -/
theorem prod_gq_le {I : ℕ} (hI : 1 ≤ I) (M : ℕ) : ∏ j ∈ Finset.Icc (I + 1) M, gq j ≤ gq I := by
  have hnn : ∀ d : ℕ, 0 ≤ ∏ j ∈ Finset.Icc (I + 1) (I + d), gq j := fun d =>
    Finset.prod_nonneg (fun j hj => le_trans zero_le_one (gq_ge_one (mem_Icc_ge_one hj)))
  have key : ∀ d : ℕ, (∏ j ∈ Finset.Icc (I + 1) (I + d), gq j) * gq (I + d) ≤ gq I := by
    intro d
    induction d with
    | zero =>
      rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, one_mul]
      exact le_refl _
    | succ d ih =>
      rw [← add_assoc, Finset.prod_Icc_succ_top (by omega)]
      have h1 := gq_sq_le (j := I + d) (by omega)
      calc (∏ j ∈ Finset.Icc (I + 1) (I + d), gq j) * gq (I + d + 1) * gq (I + d + 1)
          = (∏ j ∈ Finset.Icc (I + 1) (I + d), gq j) * (gq (I + d + 1) * gq (I + d + 1)) := by
            ring
        _ ≤ (∏ j ∈ Finset.Icc (I + 1) (I + d), gq j) * gq (I + d) :=
            mul_le_mul_of_nonneg_left h1 (hnn d)
        _ ≤ gq I := ih
  rcases Nat.lt_or_ge M (I + 1) with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
    exact gq_ge_one hI
  · obtain ⟨d, rfl⟩ : ∃ d, M = I + d := ⟨M - I, by omega⟩
    calc ∏ j ∈ Finset.Icc (I + 1) (I + d), gq j
        = (∏ j ∈ Finset.Icc (I + 1) (I + d), gq j) * 1 := (mul_one _).symm
      _ ≤ (∏ j ∈ Finset.Icc (I + 1) (I + d), gq j) * gq (I + d) :=
          mul_le_mul_of_nonneg_left (gq_ge_one (by omega)) (hnn d)
      _ ≤ gq I := key d

/-- Graham's telescoping along the closure of a number without factor 3 in its closure and
without leaves below `2 ^ (I + 2) - 1`: the growth is at most the leaf product, and each prime
factor `r` saves a factor `1 - 1 / r`. -/
theorem tree_bound (ax : Ax W) {I M : ℕ} :
    ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ (M + 1) → W 3 n = 0 →
      (∀ j, 2 ≤ j → j ≤ I → W (2 ^ (j + 1) - 1) n = 0) →
      ((cv W n : ℚ) ≤ n * LL W I M n ∧
        ∀ r : ℕ, r.Prime → 5 ≤ r → r ∣ n →
          (cv W n : ℚ) * r ≤ n * ((r:ℚ) - 1) * LL W I M n) := by
  apply closure_induction
  · intro _ _ _
    refine ⟨?_, ?_⟩
    · rw [cv_one ax, LL_one ax]
      norm_num
    · intro r hr h5 hd
      have := Nat.le_of_dvd one_pos hd
      omega
  · intro _ _ _
    refine ⟨?_, ?_⟩
    · rw [cv_two ax, LL_two ax]
      norm_num
    · intro r hr h5 hd
      have := Nat.le_of_dvd two_pos hd
      omega
  · intro _ h3 _
    rw [ax.three 3, if_pos rfl] at h3
    omega
  · intro p h hp h5 hh ih hrange hW3 hsmall
    have hh0 : h ≠ 0 := by omega
    have hW3h : W 3 h = 0 := by
      have := W_half_le ax hp h5 hh 3
      omega
    have hsmall_h : ∀ j, 2 ≤ j → j ≤ I → W (2 ^ (j + 1) - 1) h = 0 := by
      intro j hj2 hjI
      have h0 := hsmall j hj2 hjI
      have hle := W_half_le ax hp h5 hh (2 ^ (j + 1) - 1)
      omega
    obtain ⟨_, ih2⟩ := ih (by omega) hW3h hsmall_h
    have hLL := LL_half_le ax I M hp h5 hh
    have hLLh0 := LL_nonneg W I M h
    have hLLp0 := LL_nonneg W I M p
    have hc := cv_half ax hp h5 hh
    have hp5q : (5:ℚ) ≤ p := by exact_mod_cast h5
    have hpq : (p:ℚ) + 1 = 2 * h := by exact_mod_cast hh
    have key : (cv W p : ℚ) ≤ ((p:ℚ) - 1) * LL W I M p := by
      by_cases hex : ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ∣ h
      · obtain ⟨r, hr, hr5, hrd⟩ := hex
        have h2 := ih2 r hr hr5 hrd
        have hrle : r ≤ h := Nat.le_of_dvd (by omega) hrd
        have hr0 : (0:ℚ) < r := by exact_mod_cast hr.pos
        have hrq : (2:ℚ) * r ≤ p + 1 := by
          rw [hpq]
          have : (r:ℚ) ≤ h := by exact_mod_cast hrle
          linarith
        have hcq : (cv W p : ℚ) = 2 * cv W h := by exact_mod_cast hc
        have step2 : ((p:ℚ) + 1) * ((r:ℚ) - 1) ≤ ((p:ℚ) - 1) * r := by nlinarith
        have step3 : ((p:ℚ) + 1) * ((r:ℚ) - 1) * LL W I M h ≤ ((p:ℚ) - 1) * r * LL W I M p := by
          calc ((p:ℚ) + 1) * ((r:ℚ) - 1) * LL W I M h ≤ ((p:ℚ) - 1) * r * LL W I M h :=
                mul_le_mul_of_nonneg_right step2 hLLh0
            _ ≤ ((p:ℚ) - 1) * r * LL W I M p :=
                mul_le_mul_of_nonneg_left hLL (mul_nonneg (by linarith) hr0.le)
        have hfin : (cv W p : ℚ) * r ≤ ((p:ℚ) - 1) * LL W I M p * r := by
          rw [hcq]
          calc 2 * (cv W h : ℚ) * r = 2 * ((cv W h : ℚ) * r) := by ring
            _ ≤ 2 * (h * ((r:ℚ) - 1) * LL W I M h) := by linarith
            _ = ((p:ℚ) + 1) * ((r:ℚ) - 1) * LL W I M h := by rw [hpq]; ring
            _ ≤ ((p:ℚ) - 1) * r * LL W I M p := step3
            _ = ((p:ℚ) - 1) * LL W I M p * r := by ring
        exact le_of_mul_le_mul_right hfin hr0
      · have hpow : ∃ i, h = 2 ^ i := by
          refine ⟨h.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hh0 ?_⟩
          intro d hd hdvd
          by_contra hne
          have hd2 := hd.two_le
          have hd3 : d ≠ 3 := by
            rintro rfl
            have hm := W_mono ax 3 hh0 hdvd
            rw [ax.three 3, if_pos rfl] at hm
            omega
          have hd4 : d ≠ 4 := by
            rintro rfl
            exact absurd hd (by norm_num)
          exact hex ⟨d, hd, by omega, hdvd⟩
        obtain ⟨i, hi⟩ := hpow
        have hp1 : p + 1 = 2 ^ (i + 1) := by
          rw [hh, hi]
          ring
        have hi2 : 2 ≤ i := by
          by_contra hlt
          have hi01 : i = 0 ∨ i = 1 := by omega
          rcases hi01 with rfl | rfl
          · norm_num at hp1
            omega
          · norm_num at hp1
            omega
        have hb : 2 ^ (i + 1) - 1 = p := by omega
        have hiI : I + 1 ≤ i := by
          by_contra hlt
          have h0 := hsmall i hi2 (by omega)
          rw [hb, W_prime_self ax hp h5] at h0
          omega
        have hiM : i ≤ M := by
          have hle : 2 ^ (i + 1) ≤ 2 ^ (M + 1) := by omega
          have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
          omega
        have hleaf := LL_leaf ax hp h5 hp1 (Finset.mem_Icc.mpr ⟨hiI, hiM⟩)
        have hcp : cv W p = p + 1 := by
          rw [cv_prime ax hp h5, hp1, cv_two_pow ax]
        have hpq2 : (p:ℚ) + 1 = 2 * 2 ^ i := by
          have e : ((p + 1 : ℕ) : ℚ) = ((2 ^ (i + 1) : ℕ) : ℚ) := by rw [hp1]
          push_cast at e
          rw [e]
          ring
        have h2i : (4:ℚ) ≤ 2 ^ i := by
          calc (4:ℚ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi2
        have hg : ((p:ℚ) - 1) * gq i = p + 1 := by
          unfold gq
          have e1 : (p:ℚ) - 1 = 2 * (2 ^ i - 1) := by linarith
          have hne : (2:ℚ) ^ i - 1 ≠ 0 := by linarith
          rw [e1, hpq2]
          field_simp
        have hcq : (cv W p : ℚ) = p + 1 := by exact_mod_cast hcp
        rw [hcq]
        calc (p:ℚ) + 1 = ((p:ℚ) - 1) * gq i := hg.symm
          _ ≤ ((p:ℚ) - 1) * LL W I M p := mul_le_mul_of_nonneg_left hleaf (by linarith)
    refine ⟨?_, ?_⟩
    · calc (cv W p : ℚ) ≤ ((p:ℚ) - 1) * LL W I M p := key
        _ ≤ p * LL W I M p := by nlinarith
    · intro r hr hr5 hrd
      have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrd
      subst hrp
      calc (cv W r : ℚ) * r ≤ ((r:ℚ) - 1) * LL W I M r * r :=
            mul_le_mul_of_nonneg_right key (by linarith)
        _ = r * ((r:ℚ) - 1) * LL W I M r := by ring
  · intro x y hx hy ihx ihy hrange hW3 hsmall
    have hx0 : x ≠ 0 := by omega
    have hy0 : y ≠ 0 := by omega
    rw [ax.mul 3 x y hx0 hy0] at hW3
    have hxy : x ≤ x * y := Nat.le_mul_of_pos_right x (by omega)
    have hyx : y ≤ x * y := Nat.le_mul_of_pos_left y (by omega)
    have hsx : ∀ j, 2 ≤ j → j ≤ I → W (2 ^ (j + 1) - 1) x = 0 := by
      intro j h1 h2
      have h0 := hsmall j h1 h2
      rw [ax.mul _ x y hx0 hy0] at h0
      omega
    have hsy : ∀ j, 2 ≤ j → j ≤ I → W (2 ^ (j + 1) - 1) y = 0 := by
      intro j h1 h2
      have h0 := hsmall j h1 h2
      rw [ax.mul _ x y hx0 hy0] at h0
      omega
    obtain ⟨ix1, ix2⟩ := ihx (by omega) (by omega) hsx
    obtain ⟨iy1, iy2⟩ := ihy (by omega) (by omega) hsy
    have hLx := LL_nonneg W I M x
    have hLy := LL_nonneg W I M y
    have hcx : (0:ℚ) ≤ cv W x := Nat.cast_nonneg _
    have hcy : (0:ℚ) ≤ cv W y := Nat.cast_nonneg _
    have hxq : (0:ℚ) ≤ x := Nat.cast_nonneg _
    have hyq : (0:ℚ) ≤ y := Nat.cast_nonneg _
    rw [cv_mul ax hx0 hy0, LL_mul ax I M hx0 hy0]
    push_cast
    refine ⟨?_, ?_⟩
    · calc (cv W x : ℚ) * cv W y ≤ (x * LL W I M x) * (y * LL W I M y) :=
            mul_le_mul ix1 iy1 hcy (mul_nonneg hxq hLx)
        _ = x * y * (LL W I M x * LL W I M y) := by ring
    · intro r hr hr5 hrd
      have hr5q : (5:ℚ) ≤ r := by exact_mod_cast hr5
      rcases (Nat.Prime.dvd_mul hr).mp hrd with hd | hd
      · have hi := ix2 r hr hr5 hd
        calc (cv W x : ℚ) * cv W y * r = ((cv W x : ℚ) * r) * cv W y := by ring
          _ ≤ (x * ((r:ℚ) - 1) * LL W I M x) * (y * LL W I M y) :=
              mul_le_mul hi iy1 hcy (mul_nonneg (mul_nonneg hxq (by linarith)) hLx)
          _ = x * y * ((r:ℚ) - 1) * (LL W I M x * LL W I M y) := by ring
      · have hi := iy2 r hr hr5 hd
        calc (cv W x : ℚ) * cv W y * r = (cv W x : ℚ) * ((cv W y : ℚ) * r) := by ring
          _ ≤ (x * LL W I M x) * (y * ((r:ℚ) - 1) * LL W I M y) :=
              mul_le_mul ix1 hi (mul_nonneg hcy (by linarith)) (mul_nonneg hxq hLx)
          _ = x * y * ((r:ℚ) - 1) * (LL W I M x * LL W I M y) := by ring

/-! ### Arithmetic of one layer `G = (y ^ (s + 1) + 1) / (y + 1)`, `T = y ^ s`. -/

theorem not_prime_mersenne_five {s : ℕ} (hs : 2 ≤ s) : ¬ (2 ^ (5 * s) - 1).Prime := by
  intro hp
  have hd : 31 ∣ 2 ^ (5 * s) - 1 := by
    have h := Nat.sub_dvd_pow_sub_pow 32 1 s
    rw [one_pow] at h
    have e : (2:ℕ) ^ (5 * s) = 32 ^ s := by
      rw [pow_mul]
      norm_num
    rw [e]
    simpa using h
  have h31 : (31:ℕ).Prime := by norm_num
  have heq := (Nat.prime_dvd_prime_iff_eq h31 hp).mp hd
  have hbig : 1024 ≤ 2 ^ (5 * s) := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (5 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem not_prime_mersenne_even {s : ℕ} (hs : 2 ≤ s) : ¬ (2 ^ (2 * s) - 1).Prime := by
  intro hp
  have hd : 3 ∣ 2 ^ (2 * s) - 1 := by
    have h := Nat.sub_dvd_pow_sub_pow 4 1 s
    rw [one_pow] at h
    have e : (2:ℕ) ^ (2 * s) = 4 ^ s := by
      rw [pow_mul]
      norm_num
    rw [e]
    simpa using h
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  have hbig : 16 ≤ 2 ^ (2 * s) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem layer_size {y T G : ℕ} (hy : 2 ≤ y) (hT : 2 ≤ T) (hG : G * (y + 1) = y * T + 1) :
    G < T ∧ T < 2 * G := by
  constructor
  · by_contra h
    have h' : T ≤ G := by omega
    have h1 := Nat.mul_le_mul_right (y + 1) h'
    nlinarith
  · by_contra h
    have h' : 2 * G ≤ T := by omega
    have h1 := Nat.mul_le_mul_right (y + 1) h'
    have h2 := Nat.mul_le_mul_right T hy
    nlinarith

theorem pow_two_pinch {x E G : ℕ} (h1 : G ≤ 2 ^ x) (h2 : 2 ^ x < 2 * G) (h3 : G < 2 ^ E)
    (h4 : 2 ^ E < 2 * G) : x = E := by
  have a : 2 ^ E < 2 ^ (x + 1) := by
    rw [pow_succ]
    omega
  have b : 2 ^ x < 2 ^ (E + 1) := by
    rw [pow_succ]
    omega
  have a' := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a
  have b' := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp b
  omega

theorem leaf_large {y T G b : ℕ} (hG : G * (y + 1) = y * T + 1) (hlow : G * (b + 1) ≤ T * b) :
    y < b := by
  by_contra hle
  have hle' : b ≤ y := by omega
  have h1 := Nat.mul_le_mul_right (y + 1) hlow
  have h2 : G * (y + 1) * b = (y * T + 1) * b := by rw [hG]
  have h3 := Nat.mul_le_mul_left T hle'
  nlinarith

theorem layer_contra {y T G : ℕ} (hy : 16 ≤ y) (hT : y * y ≤ T) (hG : G * (y + 1) = y * T + 1)
    (h : (T : ℚ) ≤ G * (2 * y / (2 * y - 1))) : False := by
  have hyq : (16:ℚ) ≤ y := by exact_mod_cast hy
  have hTq : (y:ℚ) * y ≤ T := by exact_mod_cast hT
  have hGq : (G:ℚ) * (y + 1) = y * T + 1 := by exact_mod_cast hG
  have hden : (0:ℚ) < 2 * y - 1 := by linarith
  rw [← mul_div_assoc, le_div_iff₀ hden] at h
  have h2 : (T:ℚ) * (2 * y - 1) * (y + 1) ≤ 2 * y * (y * T + 1) := by
    calc (T:ℚ) * (2 * y - 1) * (y + 1) ≤ G * (2 * y) * (y + 1) :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = 2 * y * (G * (y + 1)) := by ring
      _ = 2 * y * (y * T + 1) := by rw [hGq]
  have e1 : (T:ℚ) * (y - 1) ≤ 2 * y := by nlinarith
  have e2 : (y:ℚ) * y * (y - 1) ≤ T * (y - 1) := mul_le_mul_of_nonneg_right hTq (by linarith)
  have e3 : (15:ℚ) * (y * y) ≤ y * y * (y - 1) := by
    have hyy : (0:ℚ) ≤ y * y := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hyy (by linarith : (0:ℚ) ≤ y - 16)]
  have e4 : (16:ℚ) * y ≤ y * y := by nlinarith
  linarith

/-- A layer whose base `D` is `1 mod 5` cannot be free of 3: its smallest leaf would be the
Mersenne number `2 ^ (4 * D + 1) - 1`, which is divisible by 31. -/
theorem layer_three (ax : Ax W) {a : ℕ} (hbud : cv W (2 ^ a + 1) < 2 ^ (a + 1))
    (hsimple : ∀ p : ℕ, p.Prime → 5 ≤ p → W p (2 ^ a + 1) ≤ 1)
    {D t : ℕ} (hD5 : D % 5 = 1) (hD1 : 1 < D) (ht : t % 2 = 1) (ht3 : 3 ≤ t)
    (hdvd : 16 ^ (D * t) + 1 ∣ 2 ^ a + 1) :
    1 ≤ W 3 ((16 ^ (D * t) + 1) / (16 ^ D + 1)) := by
  by_contra hcon
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs2 : 2 ≤ s := by omega
  have hy16 : 16 ≤ 16 ^ D := by
    calc 16 = 16 ^ 1 := by norm_num
      _ ≤ 16 ^ D := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiv : 16 ^ D + 1 ∣ 16 ^ (D * (s + 1)) + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (16 ^ D) 1 (Nat.odd_iff.mpr ht)
    rw [one_pow, ← pow_mul] at h
    exact h
  obtain ⟨G, hGdef⟩ : ∃ G, G = (16 ^ (D * (s + 1)) + 1) / (16 ^ D + 1) := ⟨_, rfl⟩
  rw [← hGdef] at hcon
  have hG : G * (16 ^ D + 1) = 16 ^ D * (16 ^ D) ^ s + 1 := by
    rw [hGdef, Nat.div_mul_cancel hdiv, pow_mul, pow_succ]
    ring
  have hTy : 16 ^ D * 16 ^ D ≤ (16 ^ D) ^ s := by
    calc 16 ^ D * 16 ^ D = (16 ^ D) ^ 2 := by ring
      _ ≤ (16 ^ D) ^ s := Nat.pow_le_pow_right (by omega) hs2
  have hT2 : 2 ≤ (16 ^ D) ^ s := by nlinarith
  obtain ⟨hGT, hTG⟩ := layer_size (by omega : 2 ≤ 16 ^ D) hT2 hG
  have hG1 : 1 ≤ G := by omega
  have hW3 : W 3 G = 0 := by omega
  have hcG : cv W G = 2 ^ W 2 G := by
    unfold cv
    rw [hW3, pow_zero, mul_one]
  have hge := cv_ge ax G hG1
  obtain ⟨R, hR⟩ := hdvd
  have hR0 : R ≠ 0 := by
    rintro rfl
    simp at hR
  have hA : 2 ^ a + 1 = G * ((16 ^ D + 1) * R) := by
    calc 2 ^ a + 1 = (16 ^ (D * (s + 1)) + 1) * R := hR
      _ = G * (16 ^ D + 1) * R := by rw [hGdef, Nat.div_mul_cancel hdiv]
      _ = G * ((16 ^ D + 1) * R) := by ring
  have hK0 : (16 ^ D + 1) * R ≠ 0 := Nat.mul_ne_zero (by omega) hR0
  have hlt : cv W G < 2 * G := by
    have hc1 : cv W (2 ^ a + 1) = cv W G * cv W ((16 ^ D + 1) * R) := by
      rw [hA, cv_mul ax (by omega) hK0]
    have hc2 := cv_ge ax ((16 ^ D + 1) * R) (Nat.pos_of_ne_zero hK0)
    have h2a : 2 ^ (a + 1) < 2 * (G * ((16 ^ D + 1) * R)) := by
      rw [← hA, pow_succ]
      omega
    by_contra hnot
    have hnot' : 2 * G ≤ cv W G := by omega
    have hmul := Nat.mul_le_mul hnot' hc2
    rw [← hc1] at hmul
    nlinarith
  have hTpow : (16 ^ D) ^ s = 2 ^ (4 * D * s) := by
    calc (16 ^ D) ^ s = 16 ^ (D * s) := (pow_mul 16 D s).symm
      _ = (2 ^ 4) ^ (D * s) := by norm_num
      _ = 2 ^ (4 * (D * s)) := (pow_mul 2 4 (D * s)).symm
      _ = 2 ^ (4 * D * s) := by rw [mul_assoc]
  have hx : W 2 G = 4 * D * s := by
    rw [hcG] at hge hlt
    rw [hTpow] at hGT hTG
    exact pow_two_pinch hge hlt hGT hTG
  have hcT : cv W G = (16 ^ D) ^ s := by rw [hcG, hx, hTpow]
  have hpow16 : 16 ^ D = 2 ^ (4 * D) := by
    calc 16 ^ D = (2 ^ 4) ^ D := by norm_num
      _ = 2 ^ (4 * D) := (pow_mul 2 4 D).symm
  have hsmallG : ∀ j, 2 ≤ j → j ≤ 4 * D + 1 → W (2 ^ (j + 1) - 1) G = 0 := by
    intro j hj2 hjI
    by_contra hne
    have hWpos : 1 ≤ W (2 ^ (j + 1) - 1) G := by omega
    have hb8 : 8 ≤ 2 ^ (j + 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb5 : 5 ≤ 2 ^ (j + 1) - 1 := by omega
    have hbp : (2 ^ (j + 1) - 1).Prime := by
      by_contra hnp
      have h0 := W_nonprime ax hb5 hnp G hG1
      omega
    have hlow := low ax hb5 G hG1 hWpos
    rw [hcT] at hlow
    have hby := leaf_large hG hlow
    have hlt2 : 2 ^ (4 * D) < 2 ^ (j + 1) := by omega
    have hj4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    have hjcase : j = 4 * D ∨ j = 4 * D + 1 := by omega
    rcases hjcase with rfl | rfl
    · have e5 : 4 * D + 1 = 5 * ((4 * D + 1) / 5) := by omega
      rw [e5] at hbp
      exact not_prime_mersenne_five (by omega) hbp
    · have e2 : 4 * D + 1 + 1 = 2 * (2 * D + 1) := by ring
      rw [e2] at hbp
      exact not_prime_mersenne_even (by omega) hbp
  have hrange : G + 1 ≤ 2 ^ (G + 1) := Nat.lt_two_pow_self.le
  obtain ⟨htb, _⟩ := tree_bound ax (I := 4 * D + 1) (M := G) G hG1 hrange hW3 hsmallG
  have hGA : G ∣ 2 ^ a + 1 := ⟨(16 ^ D + 1) * R, hA⟩
  have hLLle : LL W (4 * D + 1) G G ≤ gq (4 * D + 1) := by
    refine le_trans ?_ (prod_gq_le (by omega) G)
    unfold LL
    refine Finset.prod_le_prod
      (fun j hj => pow_nonneg (le_trans zero_le_one (gq_ge_one (mem_Icc_ge_one hj))) _)
      (fun j hj => ?_)
    have hg1 := gq_ge_one (mem_Icc_ge_one hj)
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hb8 : 8 ≤ 2 ^ (j + 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb5 : 5 ≤ 2 ^ (j + 1) - 1 := by omega
    have hW1 : W (2 ^ (j + 1) - 1) G ≤ 1 := by
      by_cases hbp : (2 ^ (j + 1) - 1).Prime
      · exact le_trans (W_mono ax _ (by omega) hGA) (hsimple _ hbp hb5)
      · have h0 := W_nonprime ax hb5 hbp G hG1
        omega
    calc gq j ^ W (2 ^ (j + 1) - 1) G ≤ gq j ^ 1 := pow_le_pow_right₀ hg1 hW1
      _ = gq j := pow_one _
  have hgq : gq (4 * D + 1) = 2 * ((16 ^ D : ℕ) : ℚ) / (2 * ((16 ^ D : ℕ) : ℚ) - 1) := by
    unfold gq
    have e : (2:ℚ) ^ (4 * D + 1) = 2 * ((16 ^ D : ℕ) : ℚ) := by
      push_cast
      rw [pow_succ, pow_mul, mul_comm]
      norm_num
    rw [e]
  have hfinal : (((16 ^ D) ^ s : ℕ) : ℚ) ≤
      (G:ℚ) * (2 * ((16 ^ D : ℕ) : ℚ) / (2 * ((16 ^ D : ℕ) : ℚ) - 1)) := by
    rw [← hgq, ← hcT]
    exact le_trans htb (mul_le_mul_of_nonneg_left hLLle (Nat.cast_nonneg _))
  exact layer_contra hy16 hTy hG hfinal

/-! ### Blocks of prime factors with product `1 mod 5`. -/

set_option maxRecDepth 8000 in
theorem res_block : ∀ r1 r2 r3 r4 : ZMod 5, r1 ≠ 0 → r2 ≠ 0 → r3 ≠ 0 → r4 ≠ 0 →
    r1 = 1 ∨ r1 * r2 = 1 ∨ r1 * r2 * r3 = 1 ∨ r1 * r2 * r3 * r4 = 1 ∨ r2 = 1 ∨ r2 * r3 = 1 ∨
      r2 * r3 * r4 = 1 ∨ r3 = 1 ∨ r3 * r4 = 1 ∨ r4 = 1 := by
  decide

theorem omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

theorem omega_prime {p : ℕ} (hp : p.Prime) : p.primeFactorsList.length = 1 := by
  rw [Nat.primeFactorsList_prime hp]
  rfl

theorem mod5_of_cast {u : ℕ} (h : ((u : ℕ) : ZMod 5) = 1) : u % 5 = 1 := by
  have h' : ((u : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) := by
    rw [h]
    norm_num
  exact (ZMod.natCast_eq_natCast_iff' u 1 5).mp h'

theorem two_le_mul {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : 2 ≤ x * y := by nlinarith

/-- Among four prime factors of an integer prime to 5 some consecutive product is `1 mod 5`. -/
theorem exists_block {k : ℕ} (hk5 : ¬ 5 ∣ k) (hlen : 4 ≤ k.primeFactorsList.length) :
    ∃ u v : ℕ, k = u * v ∧ 1 < u ∧ u % 5 = 1 ∧ u.primeFactorsList.length ≤ 4 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hk5 (dvd_zero 5)
  rcases hL : k.primeFactorsList with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, rest⟩⟩⟩⟩
  · rw [hL] at hlen
    simp at hlen
  · rw [hL] at hlen
    simp at hlen
  · rw [hL] at hlen
    simp at hlen
  · rw [hL] at hlen
    simp at hlen
  · have hprod : k = p1 * (p2 * (p3 * (p4 * rest.prod))) := by
      have h := Nat.prod_primeFactorsList hk0
      rw [hL] at h
      simpa using h.symm
    have hpr : ∀ q ∈ [p1, p2, p3, p4], q.Prime ∧ ((q : ℕ) : ZMod 5) ≠ 0 := by
      intro q hq
      have hmem : q ∈ k.primeFactorsList := by
        rw [hL]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        tauto
      refine ⟨Nat.prime_of_mem_primeFactorsList hmem, fun h0 => ?_⟩
      have h5q : 5 ∣ q := (ZMod.natCast_eq_zero_iff q 5).mp h0
      exact hk5 (dvd_trans h5q (Nat.dvd_of_mem_primeFactorsList hmem))
    obtain ⟨hp1, hz1⟩ := hpr p1 (by simp)
    obtain ⟨hp2, hz2⟩ := hpr p2 (by simp)
    obtain ⟨hp3, hz3⟩ := hpr p3 (by simp)
    obtain ⟨hp4, hz4⟩ := hpr p4 (by simp)
    have l1 := omega_prime hp1
    have l2 := omega_prime hp2
    have l3 := omega_prime hp3
    have l4 := omega_prime hp4
    have n1 := hp1.ne_zero
    have n2 := hp2.ne_zero
    have n3 := hp3.ne_zero
    have n4 := hp4.ne_zero
    have t1 := hp1.two_le
    have t2 := hp2.two_le
    have t3 := hp3.two_le
    have t4 := hp4.two_le
    have l12 : (p1 * p2).primeFactorsList.length = 2 := by rw [omega_mul n1 n2, l1, l2]
    have l23 : (p2 * p3).primeFactorsList.length = 2 := by rw [omega_mul n2 n3, l2, l3]
    have l34 : (p3 * p4).primeFactorsList.length = 2 := by rw [omega_mul n3 n4, l3, l4]
    have l123 : (p1 * p2 * p3).primeFactorsList.length = 3 := by
      rw [omega_mul (Nat.mul_ne_zero n1 n2) n3, l12, l3]
    have l234 : (p2 * p3 * p4).primeFactorsList.length = 3 := by
      rw [omega_mul (Nat.mul_ne_zero n2 n3) n4, l23, l4]
    have l1234 : (p1 * p2 * p3 * p4).primeFactorsList.length = 4 := by
      rw [omega_mul (Nat.mul_ne_zero (Nat.mul_ne_zero n1 n2) n3) n4, l123, l4]
    have g12 := two_le_mul t1 t2
    have g23 := two_le_mul t2 t3
    have g34 := two_le_mul t3 t4
    have g123 := two_le_mul g12 t3
    have g234 := two_le_mul g23 t4
    have g1234 := two_le_mul g123 t4
    rcases res_block p1 p2 p3 p4 hz1 hz2 hz3 hz4 with
      h | h | h | h | h | h | h | h | h | h
    · exact ⟨p1, p2 * (p3 * (p4 * rest.prod)), hprod, by omega, mod5_of_cast h, by omega⟩
    · refine ⟨p1 * p2, p3 * (p4 * rest.prod), ?_, by omega, mod5_of_cast ?_, by omega⟩
      · rw [hprod]
        ring
      · push_cast
        exact h
    · refine ⟨p1 * p2 * p3, p4 * rest.prod, ?_, by omega, mod5_of_cast ?_, by omega⟩
      · rw [hprod]
        ring
      · push_cast
        exact h
    · refine ⟨p1 * p2 * p3 * p4, rest.prod, ?_, by omega, mod5_of_cast ?_, by omega⟩
      · rw [hprod]
        ring
      · push_cast
        exact h
    · refine ⟨p2, p1 * (p3 * (p4 * rest.prod)), ?_, by omega, mod5_of_cast h, by omega⟩
      rw [hprod]
      ring
    · refine ⟨p2 * p3, p1 * (p4 * rest.prod), ?_, by omega, mod5_of_cast ?_, by omega⟩
      · rw [hprod]
        ring
      · push_cast
        exact h
    · refine ⟨p2 * p3 * p4, p1 * rest.prod, ?_, by omega, mod5_of_cast ?_, by omega⟩
      · rw [hprod]
        ring
      · push_cast
        exact h
    · refine ⟨p3, p1 * (p2 * (p4 * rest.prod)), ?_, by omega, mod5_of_cast h, by omega⟩
      rw [hprod]
      ring
    · refine ⟨p3 * p4, p1 * (p2 * rest.prod), ?_, by omega, mod5_of_cast ?_, by omega⟩
      · rw [hprod]
        ring
      · push_cast
        exact h
    · refine ⟨p4, p1 * (p2 * (p3 * rest.prod)), ?_, by omega, mod5_of_cast h, by omega⟩
      rw [hprod]
      ring

/-! ### Chains of layers. -/

theorem quot_split {A B C : ℕ} (hB : 0 < B) (hC : 0 < C) (hBC : B ∣ C) (hCA : C ∣ A) :
    A / B = (C / B) * (A / C) := by
  obtain ⟨c, rfl⟩ := hBC
  obtain ⟨a', rfl⟩ := hCA
  rw [Nat.mul_div_cancel_left _ hB, Nat.mul_div_cancel_left _ hC, mul_assoc,
    Nat.mul_div_cancel_left _ hB]

theorem pow_add_one_dvd (x : ℕ) {v : ℕ} (hv : v % 2 = 1) (n : ℕ) :
    x ^ n + 1 ∣ x ^ (n * v) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (x ^ n) 1 (Nat.odd_iff.mpr hv)
  rw [one_pow, ← pow_mul] at h
  exact h

theorem odd_factors {u v : ℕ} (h : (u * v) % 2 = 1) : u % 2 = 1 ∧ v % 2 = 1 := by
  have ho : Odd (u * v) := Nat.odd_iff.mpr h
  rw [Nat.odd_mul] at ho
  exact ⟨Nat.odd_iff.mp ho.1, Nat.odd_iff.mp ho.2⟩

/-- Above a base `D` that is `1 mod 5`, every four prime factors of the cofactor cost a 3. -/
theorem chain (ax : Ax W) {a : ℕ} (hbud : cv W (2 ^ a + 1) < 2 ^ (a + 1))
    (hsimple : ∀ p : ℕ, p.Prime → 5 ≤ p → W p (2 ^ a + 1) ≤ 1) :
    ∀ k : ℕ, ∀ D : ℕ, D % 5 = 1 → 1 < D → k % 2 = 1 → ¬ 5 ∣ k →
      16 ^ (D * k) + 1 ∣ 2 ^ a + 1 →
      k.primeFactorsList.length ≤ 4 * W 3 ((16 ^ (D * k) + 1) / (16 ^ D + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro D hD5 hD1 hk2 hk5 hdvd
    rcases Nat.lt_or_ge k.primeFactorsList.length 5 with hsmall | hbig
    · rcases Nat.lt_or_ge k 3 with hk3 | hk3
      · have hk1 : k = 1 := by omega
        subst hk1
        simp
      · have h := layer_three ax hbud hsimple hD5 hD1 hk2 hk3 hdvd
        omega
    · obtain ⟨u, v, hkuv, hu1, hu5, hulen⟩ := exists_block hk5 (by omega)
      subst hkuv
      obtain ⟨hu2, hv2⟩ := odd_factors hk2
      have hu0 : u ≠ 0 := by omega
      have hv0 : v ≠ 0 := by omega
      have hlen := omega_mul hu0 hv0
      have hv5 : ¬ 5 ∣ v := fun h => hk5 (Dvd.dvd.mul_left h u)
      have hvlt : v < u * v := by
        have h2v := Nat.mul_le_mul_right v (show 2 ≤ u by omega)
        omega
      have hDu5 : (D * u) % 5 = 1 := by rw [Nat.mul_mod, hD5, hu5]
      have hDu1 : 1 < D * u := by nlinarith
      have hassoc : D * (u * v) = D * u * v := by ring
      have hdvd1 : 16 ^ (D * u) + 1 ∣ 16 ^ (D * (u * v)) + 1 := by
        rw [hassoc]
        exact pow_add_one_dvd 16 hv2 (D * u)
      have hdvd0 : 16 ^ D + 1 ∣ 16 ^ (D * u) + 1 := pow_add_one_dvd 16 hu2 D
      have hl := layer_three ax hbud hsimple hD5 hD1 hu2 (by omega) (dvd_trans hdvd1 hdvd)
      have hdvd' : 16 ^ (D * u * v) + 1 ∣ 2 ^ a + 1 := by
        rw [← hassoc]
        exact hdvd
      have hi := ih v hvlt (D * u) hDu5 hDu1 hv2 hv5 hdvd'
      have hsplit := quot_split (A := 16 ^ (D * (u * v)) + 1) (B := 16 ^ D + 1)
        (C := 16 ^ (D * u) + 1) (by positivity) (by positivity) hdvd0 hdvd1
      have hq1 : (16 ^ (D * u) + 1) / (16 ^ D + 1) ≠ 0 :=
        Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd0) (by positivity))
      have hq2 : (16 ^ (D * (u * v)) + 1) / (16 ^ (D * u) + 1) ≠ 0 :=
        Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd1) (by positivity))
      rw [hsplit, ax.mul 3 _ _ hq1 hq2]
      rw [← hassoc] at hi
      omega

/-! ### The estimate. -/

theorem main_bound (ax : Ax W) (a e : ℕ) (ha : a % 8 = 4) (h5 : ¬ 5 ∣ a)
    (hB1 : W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1)
    (hB2 : W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e)
    (hB3 : ∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) :
    (a / 4).primeFactorsList.length + 4 ≤ 4 * W 3 (2 ^ a + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = 4 * m := ⟨a / 4, by omega⟩
  have hm2 : m % 2 = 1 := by omega
  have hm5 : ¬ 5 ∣ m := fun h => h5 (Dvd.dvd.mul_left h 4)
  have hdiv4 : 4 * m / 4 = m := by omega
  rw [hdiv4]
  have hpow : 2 ^ (4 * m) = 16 ^ m := by
    rw [pow_mul]
    norm_num
  have hbud : cv W (2 ^ (4 * m) + 1) < 2 ^ (4 * m + 1) := by
    have hE := cv_ge ax (3 ^ e + 1) (Nat.le_add_left 1 (3 ^ e))
    have hprod : cv W (2 ^ (4 * m) + 1) * cv W (3 ^ e + 1) = 2 ^ (4 * m + 1) * 3 ^ e := by
      unfold cv
      calc 2 ^ W 2 (2 ^ (4 * m) + 1) * 3 ^ W 3 (2 ^ (4 * m) + 1) *
            (2 ^ W 2 (3 ^ e + 1) * 3 ^ W 3 (3 ^ e + 1))
          = 2 ^ (W 2 (2 ^ (4 * m) + 1) + W 2 (3 ^ e + 1)) *
              3 ^ (W 3 (2 ^ (4 * m) + 1) + W 3 (3 ^ e + 1)) := by
            rw [pow_add, pow_add]
            ring
        _ = 2 ^ (4 * m + 1) * 3 ^ e := by rw [hB1, hB2]
    by_contra hnot
    have hge : 2 ^ (4 * m + 1) ≤ cv W (2 ^ (4 * m) + 1) := by omega
    have hmul := Nat.mul_le_mul hge hE
    rw [hprod] at hmul
    have hp : 0 < 2 ^ (4 * m + 1) := by positivity
    nlinarith
  have hsimple : ∀ p : ℕ, p.Prime → 5 ≤ p → W p (2 ^ (4 * m) + 1) ≤ 1 := by
    intro p hp hp5
    have h := hB3 p hp hp5
    omega
  have hW17 : W 3 17 = 2 := by
    have e18 : (17 + 1 : ℕ) = 2 * (3 * 3) := by norm_num
    rw [W_prime_ne ax (by norm_num) (by norm_num) (by norm_num : (3:ℕ) ≠ 17), e18,
      ax.mul 3 2 (3 * 3) (by norm_num) (by norm_num), ax.mul 3 3 3 (by norm_num) (by norm_num),
      W_two_ne ax (by norm_num : (3:ℕ) ≠ 2), ax.three 3, if_pos rfl]
  have h17 : ∀ u : ℕ, u % 2 = 1 → 2 ≤ W 3 (16 ^ u + 1) := by
    intro u hu
    have hd : 17 ∣ 16 ^ u + 1 := by
      have h := Odd.nat_add_dvd_pow_add_pow 16 1 (Nat.odd_iff.mpr hu)
      simpa using h
    have hmono := W_mono ax 3 (by positivity : 16 ^ u + 1 ≠ 0) hd
    omega
  rcases Nat.lt_or_ge m.primeFactorsList.length 5 with hsmall | hbig
  · have h := h17 m hm2
    rw [← hpow] at h
    omega
  · obtain ⟨u, v, hmuv, hu1, hu5, hulen⟩ := exists_block hm5 (by omega)
    subst hmuv
    obtain ⟨hu2, hv2⟩ := odd_factors hm2
    have hu0 : u ≠ 0 := by omega
    have hv0 : v ≠ 0 := by omega
    have hlen := omega_mul hu0 hv0
    have hv5 : ¬ 5 ∣ v := fun h => hm5 (Dvd.dvd.mul_left h u)
    have hdvd0 : 16 ^ u + 1 ∣ 16 ^ (u * v) + 1 := pow_add_one_dvd 16 hv2 u
    have hself : 16 ^ (u * v) + 1 ∣ 2 ^ (4 * (u * v)) + 1 := by rw [hpow]
    have hc := chain ax hbud hsimple v u hu5 hu1 hv2 hv5 hself
    have hq : (16 ^ (u * v) + 1) / (16 ^ u + 1) ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd0) (by positivity))
    have hfac : 2 ^ (4 * (u * v)) + 1 = (16 ^ u + 1) * ((16 ^ (u * v) + 1) / (16 ^ u + 1)) := by
      rw [hpow, Nat.mul_div_cancel' hdvd0]
    have hW : W 3 (2 ^ (4 * (u * v)) + 1) =
        W 3 (16 ^ u + 1) + W 3 ((16 ^ (u * v) + 1) / (16 ^ u + 1)) := by
      rw [hfac, ax.mul 3 _ _ (by positivity) hq]
    have h2 := h17 u hu2
    omega

end OMA1052W

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.H1 := by
  intro W mul two three shift a e ha h5 hB1 hB2 hB3
  exact OMA1052W.main_bound ⟨mul, two, three, shift⟩ a e ha h5 hB1 hB2 hB3
