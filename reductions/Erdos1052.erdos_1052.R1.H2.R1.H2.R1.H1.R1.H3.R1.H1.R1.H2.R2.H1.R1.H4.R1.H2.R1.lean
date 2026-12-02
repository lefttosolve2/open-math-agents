import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1

/-!
# Seven nonsupplier primes in Erdős problem 1052

In the mixed support of three repeated odd primes, suppose the 2-mod-3
seed supplies 7933. For an exponent of 2 above 64, the seed exceeds
2^32, the exponent of 2 is divisible by 2^14, and the other prime has
seven possible values. The two subgoals retain their valuation bounds.
For the five primes congruent to 3 modulo 4, simple shifts supply the entire power.

Built on proxical's upstream reduction and Neon's forest argument in
#70834. KimiK contributed the seed-order observation. Codex supplied
the Fermat divisor sieve, valuation certificates and recursive chain bound, with the shared
checks of Fable, Neon and Kevin on the Homie Board.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1_H2_R1
namespace MixedSupplierPacking
lemma prime_3 : Nat.Prime 3 := by norm_num
lemma prime_5 : Nat.Prime 5 := by norm_num
lemma prime_7 : Nat.Prime 7 := by norm_num
lemma prime_19 : Nat.Prime 19 := by norm_num
lemma prime_31 : Nat.Prime 31 := by norm_num
lemma prime_223 : Nat.Prime 223 := by norm_num
lemma prime_607 : Nat.Prime 607 := by norm_num
lemma prime_3967 : Nat.Prime 3967 := by norm_num
lemma prime_7933 : Nat.Prime 7933 := by norm_num
lemma prime_8191 : Nat.Prime 8191 := by norm_num
lemma prime_19423 : Nat.Prime 19423 := by norm_num
lemma prime_63487 : Nat.Prime 63487 := by norm_num
lemma prime_126943 : Nat.Prime 126943 := by norm_num
lemma prime_131071 : Nat.Prime 131071 := by norm_num
lemma prime_155383 : Nat.Prime 155383 := by norm_num

lemma not_prime_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    ¬ n.Prime :=
  Nat.not_prime_of_dvd_of_lt ⟨b, h.symm⟩ ha (by nlinarith)

lemma nat_cases_3 (t : ℕ) : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
lemma nat_cases_4 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
lemma nat_cases_5 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t := by omega
lemma nat_cases_6 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t := by omega
lemma nat_cases_7 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ 6 ≤ t := by omega
lemma nat_cases_9 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ 8 ≤ t := by omega
lemma nat_cases_16 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
    t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ 15 ≤ t := by omega

lemma mod_three_eq_one_of_not_dvd {p : ℕ} (h0 : ¬ 3 ∣ p) (h1 : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  omega

lemma solve_prod_eq {P D c k : ℚ} (hD : D ≠ 0) (hc : c ≠ 0)
    (h : P * (D * c) = k) : P = (k / c) / D := by
  field_simp [hD, hc]
  linarith

lemma mul_inv_le_div {c D M : ℚ} (hc : 0 ≤ c) (hD0 : 0 < D) (_hM0 : 0 < M)
    (hDM : D ≤ M) : c / M ≤ c / D :=
  div_le_div_of_nonneg_left hc hD0 hDM

lemma prime_16381 : Nat.Prime 16381 := by norm_num
lemma prime_524287 : Nat.Prime 524287 := by norm_num
lemma prime_1048573 : Nat.Prime 1048573 := by norm_num

lemma chunkA_1 :
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)) *
      ((63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)) ≤ (100007378 / 100000000 : ℚ) := by
  norm_num

lemma chunkA_2a :
    (1769282 / 1769280 : ℚ) * ((16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ)) ≤
      (100006246 / 100000000 : ℚ) := by
  norm_num

lemma chunk_m_both :
    ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (((524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)) *
        (3221225472 / 3221225468 : ℚ)) ≤ (100001100 / 100000000 : ℚ) := by
  norm_num

lemma chunkA_2 :
    (100006246 / 100000000 : ℚ) * (100001100 / 100000000 : ℚ) ≤ (100007348 / 100000000 : ℚ) := by
  norm_num

lemma chunkA_3 :
    ((126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)) *
      ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)) ≤
      (100000900 / 100000000 : ℚ) := by
  norm_num

lemma chunkA_base :
    (100007378 / 100000000 : ℚ) * (100007348 / 100000000 : ℚ) *
      (100000900 / 100000000 : ℚ) ≤ (100015630 / 100000000 : ℚ) := by
  norm_num

lemma chunkB_1 :
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)) * (1 : ℚ) ≤
      (100005820 / 100000000 : ℚ) := by
  norm_num

lemma chunkB_2a :
    (1769282 / 1769280 : ℚ) * ((16382 / 16381 : ℚ) * (1015622 / 1015620 : ℚ)) ≤
      (100006420 / 100000000 : ℚ) := by
  norm_num

lemma chunkB_2 :
    (100006420 / 100000000 : ℚ) * (100001100 / 100000000 : ℚ) ≤ (100007521 / 100000000 : ℚ) := by
  norm_num

lemma chunkB_3 :
    ((126944 / 126943 : ℚ) * (7870466 / 7870464 : ℚ)) *
      ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)) ≤
      (100000915 / 100000000 : ℚ) := by
  norm_num

lemma chunkB_base :
    (100005820 / 100000000 : ℚ) * (100007521 / 100000000 : ℚ) *
      (100000915 / 100000000 : ℚ) ≤ (100015630 / 100000000 : ℚ) := by
  norm_num

lemma chunk_base_hi :
    (100015630 / 100000000 : ℚ) * (100000050 / 100000000 : ℚ) ≤ (100015685 / 100000000 : ℚ) := by
  norm_num

lemma ratio_anti {a b : ℚ} (hb : 0 < b) (hab : b ≤ a) :
    (a + 2) / (a + 1) ≤ (b + 2) / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma prod_ratio_le_aux (n : ℕ) {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤
      (2 : ℚ) ^ n * (y0 + 2) / ((2 : ℚ) ^ n * y0 + 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, one_mul]
    rw [div_self (by linarith)]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn : (2 : ℚ) ^ n * y0 ≤ f n := hf n (Nat.lt_succ_self n)
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 := by positivity
    have hstep : (f n + 2) / (f n + 1) ≤ ((2 : ℚ) ^ n * y0 + 2) / ((2 : ℚ) ^ n * y0 + 1) :=
      ratio_anti hpos2 hfn
    have hnonneg : (0 : ℚ) ≤ (f n + 2) / (f n + 1) := by
      have : (0 : ℚ) < f n := lt_of_lt_of_le hpos2 hfn
      positivity
    have hmul := mul_le_mul hih hstep hnonneg (by positivity)
    refine hmul.trans ?_
    have h1 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 2 := by linarith
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 1 := by linarith
    have h3 : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 + 2 := by
      have : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 := by positivity
      linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
    apply le_of_eq
    rw [pow_succ]
    ring

lemma prod_ratio_le_of_doubling {n : ℕ} {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤ (y0 + 2) / y0 := by
  refine (prod_ratio_le_aux n hy0 hf).trans ?_
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_div_iff₀ (by nlinarith) hy0]
  nlinarith

lemma prod_four_aux (m : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) =
      (3 * (4 : ℚ) ^ m * z - 1) / ((4 : ℚ) ^ m * (3 * z - 4)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have h4m : (1 : ℚ) ≤ (4 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    have h4m1 : (1 : ℚ) ≤ (4 : ℚ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    have h1 : (0 : ℚ) < (4 : ℚ) ^ m * (3 * z - 4) := by nlinarith
    have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ (m + 1) * z - 4 := by nlinarith
    have h3 : (0 : ℚ) < (4 : ℚ) ^ (m + 1) * (3 * z - 4) := by nlinarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos h1 h2).ne' h3.ne']
    rw [pow_succ]
    ring

lemma prod_four_le (n : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range n, ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
      (3 * z) / (3 * z - 4) := by
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [one_le_div (by linarith)]
    linarith
  | succ m =>
    have hle1 : ∏ j ∈ Finset.range (m + 1), ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
        ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) := by
      refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        positivity
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have h1 : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ j * z - 4 := by nlinarith
        rw [div_le_div_iff₀ h1 h2]
        nlinarith
    refine hle1.trans ?_
    rw [prod_four_aux m hz]
    have h4m : (0 : ℚ) < (4 : ℚ) ^ m := by positivity
    have h3z : (0 : ℚ) < 3 * z - 4 := by linarith
    rw [div_le_div_iff₀ (mul_pos h4m h3z) h3z]
    nlinarith

lemma one_le_prod_rat {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht1 := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

lemma prod_le_prod_of_subset_ge_one {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hge : 1 ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod_rat (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  have hnn : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg (fun x hx => by linarith [h1 x (hst hx)])
  nlinarith

lemma prod_le_prod_range_of_inj {α : Type*} [DecidableEq α]
    {s : Finset α} {N : ℕ} {g : α → ℕ} {u : α → ℚ} {v : ℕ → ℚ}
    (hg_lt : ∀ x ∈ s, g x < N)
    (hg_inj : Set.InjOn g s)
    (huv : ∀ x ∈ s, u x ≤ v (g x))
    (hu0 : ∀ x ∈ s, 0 ≤ u x)
    (hv1 : ∀ i < N, 1 ≤ v i) :
    ∏ x ∈ s, u x ≤ ∏ i ∈ Finset.range N, v i := by
  calc ∏ x ∈ s, u x
      ≤ ∏ x ∈ s, v (g x) := Finset.prod_le_prod hu0 huv
    _ = ∏ i ∈ s.image g, v i := (Finset.prod_image (by simpa [Set.InjOn] using hg_inj)).symm
    _ ≤ ∏ i ∈ Finset.range N, v i :=
        prod_le_prod_of_subset_ge_one
          (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            exact Finset.mem_range.mpr (hg_lt x hx))
          (fun i hi => hv1 i (Finset.mem_range.mp hi))

lemma prod_one_add_le_inv_one_sub_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℚ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, x i < 1) :
    ∏ i ∈ s, (1 + x i) ≤ 1 / (1 - ∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have htsum_nn : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg ht0
    have hsum_ins : x a + ∑ i ∈ t, x i < 1 := by rwa [Finset.sum_insert ha] at hsum
    have htsum : ∑ i ∈ t, x i < 1 := by linarith
    have hih := ih ht0 htsum
    have hmul : (1 + x a) * ∏ i ∈ t, (1 + x i) ≤ (1 + x a) * (1 / (1 - ∑ i ∈ t, x i)) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    refine hmul.trans ?_
    have hd1 : 0 < 1 - ∑ i ∈ t, x i := by linarith
    have hd2 : 0 < 1 - (x a + ∑ i ∈ t, x i) := by linarith
    rw [mul_one_div, div_le_div_iff₀ hd1 hd2]
    nlinarith

/- ### 3. Refined 1-step forest-to-starts peeling -/

lemma two_mul_le_succ_of_dvd {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private noncomputable def buildChain (A : Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x =>
    if h : ∃ p ∈ A, x ∣ p + 1 then
      x :: buildChain A k (Classical.choose h)
    else [x]

lemma buildChain_spec (A : Finset ℕ)
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p) :
    ∀ k x, x ∈ A → (A.filter (· > x)).card ≤ k →
      let L := buildChain A k x
      ∃ hL : L ≠ [],
        L[0]'(List.length_pos_of_ne_nil hL) = x ∧
        (∀ y ∈ L, y ∈ A) ∧
        (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) ∧
        (∀ p ∈ A, ¬ L.getLast hL ∣ p + 1) := by
  intro k
  induction k with
  | zero =>
    intro x hx hcard
    have hno : ∀ p ∈ A, ¬ x ∣ p + 1 := by
      intro p hp hd
      have h2 := two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
        (hA_prime p hp).1 (hA_prime p hp).2 hd
      have hgt : p > x := by have := (hA_prime x hx).2; omega
      have hmem : p ∈ A.filter (· > x) := Finset.mem_filter.mpr ⟨hp, hgt⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    refine ⟨by simp [buildChain], rfl, ?_, ?_, ?_⟩
    · intro y hy
      simp only [buildChain, List.mem_singleton] at hy
      exact hy ▸ hx
    · intro i hi
      simp [buildChain] at hi
    · simpa [buildChain] using hno
  | succ k ih =>
    intro x hx hcard
    by_cases h : ∃ p ∈ A, x ∣ p + 1
    · set y := Classical.choose h
      have hyA : y ∈ A := (Classical.choose_spec h).1
      have hxy : x ∣ y + 1 := (Classical.choose_spec h).2
      have h2xy : 2 * x ≤ y + 1 :=
        two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
          (hA_prime y hyA).1 (hA_prime y hyA).2 hxy
      have hlt : x < y := by have := (hA_prime x hx).2; omega
      have hsub : A.filter (· > y) ⊂ A.filter (· > x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyA, hlt⟩, by simp⟩
        · intro z hz
          have ⟨hzA, hzy⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzA, lt_trans hlt hzy⟩
      have hcard' : (A.filter (· > y)).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨hL', hhead', hmem', hstep', hlast'⟩ := ih y hyA hcard'
      have hdef : buildChain A (k + 1) x = x :: buildChain A k y := by
        simp [buildChain, h, y]
      refine ⟨by rw [hdef]; simp, ?_, ?_, ?_, ?_⟩
      · simp [hdef]
      · intro z hz
        rw [hdef] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx
        · exact hmem' z hz'
      · intro i hi
        cases i with
        | zero =>
          simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ, hhead']
          exact ⟨hxy, h2xy⟩
        | succ j =>
          simp only [hdef, List.getElem_cons_succ]
          exact hstep' j (by simpa [hdef] using hi)
      · intro p hp
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) =
            (buildChain A k y).getLast hL' := by
          simp [hdef, List.getLast_cons hL']
        rw [hgl]
        exact hlast' p hp
    · have hdef : buildChain A (k + 1) x = [x] := by simp [buildChain, h]
      refine ⟨by rw [hdef]; simp, by simp [hdef], ?_, ?_, ?_⟩
      · intro z hz
        rw [hdef, List.mem_singleton] at hz
        exact hz ▸ hx
      · intro i hi
        simp [hdef] at hi
      · intro p hp hd
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) = x := by
          simp [hdef]
        rw [hgl] at hd
        exact h ⟨p, hp, hd⟩

lemma chain_doubling {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i, (hi : i < L.length) →
      2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1) ≤ L[i] - 1 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < L.length := Nat.lt_of_succ_lt hi
    have hprev := ih hi'
    have hs := hstep i hi
    have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi')
    have hli1 : 3 ≤ L[i + 1] := hge3 _ (List.getElem_mem hi)
    have h2 : 2 * (L[i] - 1) ≤ L[i + 1] - 1 := by omega
    calc 2 ^ (i + 1) * (L[0]'(List.length_pos_of_ne_nil hL) - 1)
        = 2 * (2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1)) := by ring
      _ ≤ 2 * (L[i] - 1) := Nat.mul_le_mul_left 2 hprev
      _ ≤ L[i + 1] - 1 := h2

lemma chain_strictMono {L : List ℕ}
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j] := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < L.length := Nat.lt_of_succ_lt hj
    have hs := hstep j hj
    have hlj : 3 ≤ L[j] := hge3 _ (List.getElem_mem hj')
    have hlt1 : L[j] < L[j + 1] := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih hj' hlt) hlt1
    · exact hlt1

lemma chain_prod_le {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) /
        ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) - 1) := by
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    dsimp only at heq ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (chain_strictMono hge3 hstep i j hi hj hlt) heq
    · exact ne_of_gt (chain_strictMono hge3 hstep j i hj hi hgt) heq
  have hfin_eq : ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p =
      ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) := by
    rw [List.prod_toFinset _ hnodup]
    clear hnodup hge3 hstep hL hLpos
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [Finset.prod_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, mul_comm]
      rw [ih]
  rw [hfin_eq]
  have hx0_ge3 : 3 ≤ L[0]'hLpos := hge3 _ (List.getElem_mem hLpos)
  have hy0 : (0 : ℚ) < (L[0]'hLpos : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (L[0]'hLpos : ℚ) := by exact_mod_cast hx0_ge3
    linarith
  have hcongr : ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) =
      ∏ i ∈ Finset.range L.length, (((L.getD i 0 : ℚ) - 1) + 2) / (((L.getD i 0 : ℚ) - 1) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hcongr]
  have hdbl := chain_doubling hL hge3 hstep
  have hle := prod_ratio_le_of_doubling (n := L.length)
    (f := fun i => (L.getD i 0 : ℚ) - 1) (y0 := (L[0]'hLpos : ℚ) - 1) hy0 (fun i hi => by
      have hget : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
      rw [hget]
      have h1 := hdbl i hi
      have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi)
      have h1q : ((2 ^ i * (L[0]'hLpos - 1) : ℕ) : ℚ) ≤ ((L[i] - 1 : ℕ) : ℚ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ L[0]'hLpos), Nat.cast_sub (by omega : 1 ≤ L[i]),
        Nat.cast_one] at h1q
      exact h1q)
  refine hle.trans_eq ?_
  ring

lemma chain_prod_le_refined {L : List ℕ} (hL : L ≠ []) {c_lb : ℕ} (hc3 : 3 ≤ c_lb)
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1)
    (hnext : ∀ (h1 : 1 < L.length), c_lb ≤ L[1]'h1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) / (L[0]'(List.length_pos_of_ne_nil hL) : ℚ)) *
        (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
        Finset.prod_empty, mul_one, List.getElem_cons_zero]
      have hx3 : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
      have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
      have hge1 : (1 : ℚ) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        rw [one_le_div (by linarith)]; linarith
      have hnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by positivity
      calc ((x : ℚ) + 1) / (x : ℚ)
          = (((x : ℚ) + 1) / (x : ℚ)) * 1 := (mul_one _).symm
        _ ≤ (((x : ℚ) + 1) / (x : ℚ)) * (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hge1 hnn
    | cons y rest' =>
      have hy_ge : c_lb ≤ y := by
        have h1 : 1 < (x :: y :: rest').length := by simp
        have := hnext h1
        simpa using this
      set R := y :: rest'
      have hRne : R ≠ [] := List.cons_ne_nil _ _
      have hx_not_R : x ∉ R.toFinset := by
        intro hxR
        have hxR' : x ∈ R := List.mem_toFinset.mp hxR
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxR'
        have hj' : j + 1 < (x :: y :: rest').length := by
          dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
        have hlt := chain_strictMono hge3 hstep 0 (j + 1) (by simp) hj' (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
        exact ne_of_lt hlt hj_eq.symm
      rw [List.toFinset_cons, Finset.prod_insert hx_not_R]
      have hR_prod : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤ ((y : ℚ) + 1) / ((y : ℚ) - 1) := by
        have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem x hu))
          (fun i hi => by
            have := hstep (i + 1) (by simp [R] at hi ⊢; omega)
            simpa [R] using this)
        simpa [R] using hcp
      have hy_le : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
        have hyq : (c_lb : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy_ge
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hxnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by
        have : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
        positivity
      simp only [List.getElem_cons_zero]
      exact mul_le_mul_of_nonneg_left (hR_prod.trans hy_le) hxnn

lemma forest_prod_le_refined {A : Finset ℕ} {cap : ℕ → ℚ}
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p)
    (hA_uniq : ∀ q ∈ A, ∀ p₁ ∈ A, ∀ p₂ ∈ A, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hcap1 : ∀ s ∈ A, 1 ≤ cap s)
    (hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ y ∈ L, y ∈ A) →
      (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL))) :
    ∏ p ∈ A, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ A.filter (fun s => ∀ r ∈ A, ¬ r ∣ s + 1), cap s := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · set s := A.min' hne
      have hsA : s ∈ A := Finset.min'_mem A hne
      have hsStart : s ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1) := by
        refine Finset.mem_filter.mpr ⟨hsA, fun r hr hd => ?_⟩
        have h2 := two_mul_le_succ_of_dvd (hA_prime r hr).1 (hA_prime r hr).2
          (hA_prime s hsA).1 (hA_prime s hsA).2 hd
        have hle := Finset.min'_le A r hr
        have hr3 := (hA_prime r hr).2
        omega
      obtain ⟨hL, hhead, hmemL, hstepL, hlastL⟩ :=
        buildChain_spec A hA_prime (A.filter (· > s)).card s hsA le_rfl
      set L := buildChain A (A.filter (· > s)).card s
      set C := L.toFinset
      have hCA : C ⊆ A := fun y hy => hmemL y (List.mem_toFinset.mp hy)
      have hsC : s ∈ C := by
        rw [List.mem_toFinset, ← hhead]
        exact List.getElem_mem (List.length_pos_of_ne_nil hL)
      set A' := A \ C
      have hA'sub : A' ⊆ A := Finset.sdiff_subset
      have hcard' : A'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hCA ⟨s, hsC⟩)
      have hIH := ih A'.card hcard'
        (fun p hp => hA_prime p (hA'sub hp))
        (fun q hq p₁ hp₁ p₂ hp₂ => hA_uniq q (hA'sub hq) p₁ (hA'sub hp₁) p₂ (hA'sub hp₂))
        (fun u hu => hcap1 u (hA'sub hu))
        (fun L' hL' hmem' hstep' => hcap_chain L' hL' (fun y hy => hA'sub (hmem' y hy)) hstep')
        rfl
      have hchain : ∏ p ∈ C, ((p : ℚ) + 1) / p ≤ cap s := by
        have := hcap_chain L hL hmemL hstepL
        rwa [hhead] at this
      have hstarts_sub : A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1) ⊆
          (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s := by
        intro u hu
        have ⟨huA', huNo⟩ := Finset.mem_filter.mp hu
        have ⟨huA, huNC⟩ := Finset.mem_sdiff.mp huA'
        refine Finset.mem_erase.mpr ⟨fun h => huNC (h ▸ hsC), Finset.mem_filter.mpr ⟨huA, ?_⟩⟩
        intro r hrA hdru
        by_cases hrC : r ∈ C
        · have hrL : r ∈ L := List.mem_toFinset.mp hrC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
          by_cases hi1 : i + 1 < L.length
          · have hd1 : L[i] ∣ L[i + 1] + 1 := (hstepL i hi1).1
            have hLi1A : L[i + 1] ∈ A := hmemL _ (List.getElem_mem hi1)
            have heq := hA_uniq L[i] hrA u huA L[i + 1] hLi1A hdru hd1
            exact huNC (List.mem_toFinset.mpr (heq ▸ List.getElem_mem hi1))
          · have hilast : i = L.length - 1 := by omega
            have hgl : L[i] = L.getLast hL := by
              rw [List.getLast_eq_getElem]
              congr 1
            exact hlastL u huA (hgl ▸ hdru)
        · exact huNo r (Finset.mem_sdiff.mpr ⟨hrA, hrC⟩) hdru
      have hst_ge1 : ∀ t ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, 1 ≤ cap t := by
        intro t ht
        exact hcap1 t (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).1
      have hprod_st := prod_le_prod_of_subset_ge_one hstarts_sub hst_ge1
      have hprod_split : ∏ p ∈ A, ((p : ℚ) + 1) / p =
          (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p) := by
        rw [mul_comm, Finset.prod_sdiff hCA]
      rw [hprod_split]
      have hnnA' : 0 ≤ ∏ p ∈ A', ((p : ℚ) + 1) / p :=
        Finset.prod_nonneg (fun p _ => by positivity)
      have hnnS : 0 ≤ cap s := le_trans zero_le_one (hcap1 s hsA)
      calc (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p)
          ≤ cap s * (∏ u ∈ A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1), cap u) :=
            mul_le_mul hchain hIH hnnA' hnnS
        _ ≤ cap s * (∏ u ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, cap u) :=
            mul_le_mul_of_nonneg_left hprod_st hnnS
        _ = ∏ u ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1), cap u :=
            Finset.mul_prod_erase _ cap hsStart

/- ### 4. Factor-4 fiber bounds, `S`-weight bounds, and finite smooth Euler sum -/

lemma odd_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 1)
    (heq : x + 1 = 2 ^ e * m) : Odd e := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (t + t) % 3 = 1 := by
    have : 2 ^ (t + t) = 4 ^ t := by rw [← two_mul, pow_mul]; norm_num
    rw [this, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (t + t) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

lemma even_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 2)
    (heq : x + 1 = 2 ^ e * m) : Even e := by
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (2 * t + 1) % 3 = 2 := by
    have : 2 ^ (2 * t + 1) = 4 ^ t * 2 := by rw [pow_succ, pow_mul]; norm_num
    rw [this, Nat.mul_mod, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (2 * t + 1) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

lemma factor4_fiber_bound {F : Finset ℕ} {z0 : ℕ} (hz0 : 2 ≤ z0)
    (hF : ∀ s ∈ F, ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 4) := by
  classical
  let idx : ℕ → ℕ := fun s => if h : ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0 then Classical.choose h else 0
  have hidx_spec : ∀ s ∈ F, s + 1 = 2 * 4 ^ (idx s) * z0 := fun s hs => by
    have hex := hF s hs
    simpa [idx, hex] using Classical.choose_spec hex
  let N := F.sup idx + 1
  let v : ℕ → ℚ := fun j => ((4 : ℚ) ^ j * (z0 : ℚ)) / ((4 : ℚ) ^ j * (z0 : ℚ) - 1)
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ j ∈ Finset.range N, v j := by
    refine prod_le_prod_range_of_inj (g := idx) (u := fun s => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : idx s ≤ F.sup idx := Finset.le_sup (f := idx) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := hidx_spec s₁ hs₁
      have h2 := hidx_spec s₂ hs₂
      rw [heq] at h1
      omega
    · intro s hs
      have hnat := hidx_spec s hs
      have hq : (s : ℚ) + 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ)) := by
        have : ((s + 1 : ℕ) : ℚ) = ((2 * 4 ^ (idx s) * z0 : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      have hsub : (s : ℚ) - 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [hq, hsub]
      apply le_of_eq
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ (idx s) := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      have hpos : (0 : ℚ) < (4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1 := by nlinarith
      rw [div_eq_div_iff (by linarith) hpos.ne']
      ring
    · intro s hs
      have hnat := hidx_spec s hs
      have h4j : 1 ≤ 4 ^ (idx s) := Nat.one_le_pow _ _ (by norm_num)
      have hs3 : 3 ≤ s := by nlinarith
      have : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro j _
      dsimp only [v]
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      rw [one_le_div (by nlinarith)]
      linarith
  refine hle_range.trans ?_
  exact prod_four_le N (by exact_mod_cast hz0)

lemma qr_fiber_bound {F : Finset ℕ} {M : ℕ} (hM : 8 ≤ M)
    (hF : ∀ s ∈ F, s + 1 = 2 ^ ((s + 1).factorization 2) * M ∧ 1 ≤ (s + 1).factorization 2) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (M : ℚ) / ((M : ℚ) - 2) := by
  let N := F.sup (fun s : ℕ => (s + 1).factorization 2) + 1
  let v : ℕ → ℚ := fun i => (((2 ^ i * M - 2 : ℕ) : ℚ) + 2) / (((2 ^ i * M - 2 : ℕ) : ℚ) + 1)
  have hge8 : ∀ i : ℕ, 8 ≤ 2 ^ i * M := fun i => by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    nlinarith
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ i ∈ Finset.range N, v i := by
    refine prod_le_prod_range_of_inj
      (g := fun s : ℕ => (s + 1).factorization 2 - 1)
      (u := fun s : ℕ => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : (s + 1).factorization 2 ≤ F.sup (fun x : ℕ => (x + 1).factorization 2) :=
        Finset.le_sup (f := fun x : ℕ => (x + 1).factorization 2) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 := hF s₁ hs₁
      have h2 := hF s₂ hs₂
      have hf : (s₁ + 1).factorization 2 = (s₂ + 1).factorization 2 := by omega
      have : s₁ + 1 = s₂ + 1 := by rw [h1.1, h2.1, hf]
      omega
    · intro s hs
      obtain ⟨hpow, hge1⟩ := hF s hs
      set i := (s + 1).factorization 2 - 1
      have hs_eq : (s : ℚ) + 1 = 2 * ((2 ^ i * M : ℕ) : ℚ) := by
        have hnat : s + 1 = 2 * (2 ^ i * M) := by
          rw [hpow, ← mul_assoc, ← pow_succ']
          congr 2; omega
        exact_mod_cast hnat
      have hs_sub : (s : ℚ) - 1 = 2 * (((2 ^ i * M : ℕ) : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [Nat.cast_sub (by have := hge8 i; omega : 2 ≤ 2 ^ i * M), Nat.cast_ofNat]
      rw [hs_eq, hs_sub]
      apply le_of_eq
      have h8q : (8 : ℚ) ≤ ((2 ^ i * M : ℕ) : ℚ) := by exact_mod_cast hge8 i
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · intro s hs
      obtain ⟨hpow, _⟩ := hF s hs
      have h8s : 8 ≤ s + 1 := by
        rw [hpow]
        have : 1 ≤ 2 ^ (s + 1).factorization 2 := Nat.one_le_two_pow
        nlinarith
      have hs7 : (7 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 7 ≤ s by omega)
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro i _
      dsimp only [v]
      have : (0 : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by positivity
      rw [one_le_div (by linarith)]
      linarith
  refine hle_range.trans ?_
  have hy0 : (0 : ℚ) < (M : ℚ) - 2 := by
    have : (8 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    linarith
  have hres := prod_ratio_le_of_doubling (n := N)
    (f := fun i => ((2 ^ i * M - 2 : ℕ) : ℚ))
    (y0 := (M : ℚ) - 2) hy0 (fun i _ => by
      have hnat : 2 ^ i * (M - 2) ≤ 2 ^ i * M - 2 := by
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        have hmul : 2 ^ i * (M - 2) + 2 ^ i * 2 = 2 ^ i * M := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ M)]
        omega
      have hq : ((2 ^ i * (M - 2) : ℕ) : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_ofNat] at hq
      exact hq)
  refine hres.trans_eq ?_
  ring

lemma geom_sum_inv_le (w N : ℕ) (hw : 2 ≤ w) :
    ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) ≤ (w : ℚ) / ((w : ℚ) - 1) := by
  have hwq : (2 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  have hne : (1 / (w : ℚ)) ≠ 1 := by
    intro h
    have : (1 : ℚ) = (w : ℚ) := by
      have := (div_eq_iff (by linarith : (w : ℚ) ≠ 0)).mp h
      linarith
    linarith
  have hcongr : ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) =
      ∑ k ∈ Finset.range N, (1 / (w : ℚ)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div_pow]
  rw [hcongr, geom_sum_eq hne]
  have hnn : (0 : ℚ) ≤ (1 / (w : ℚ)) ^ N := by positivity
  have hden : 1 / (w : ℚ) - 1 = -(((w : ℚ) - 1) / (w : ℚ)) := by
    field_simp [show (w : ℚ) ≠ 0 by linarith]
    ring
  have hnum : (1 / (w : ℚ)) ^ N - 1 ≥ -1 := by linarith
  have hpos : (0 : ℚ) < ((w : ℚ) - 1) / (w : ℚ) := by
    apply div_pos <;> linarith
  rw [hden, div_neg]
  have hle : (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) ≤
      1 / (((w : ℚ) - 1) / (w : ℚ)) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have hneg : -(((1 / (w : ℚ)) ^ N - 1) / (((w : ℚ) - 1) / (w : ℚ))) =
      (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) := by ring
  rw [hneg]
  refine hle.trans_eq ?_
  rw [one_div_div]

lemma smooth_sum_le (T : Finset ℕ) (hT : ∀ w ∈ T, w.Prime) (N : ℕ) :
    ∀ K : Finset ℕ,
      (∀ M ∈ K, 0 < M ∧ (∀ r, r.Prime → r ∣ M → r ∈ T) ∧ ∀ w ∈ T, M.factorization w < N) →
      ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ ∏ w ∈ T, ((w : ℚ) / ((w : ℚ) - 1)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro K hK
    have hKsub : K ⊆ ({1} : Finset ℕ) := by
      intro M hM
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne
      have := (hK M hM).2.1 r hrp hrdvd
      simp at this
    calc ∑ M ∈ K, (1 : ℚ) / (M : ℚ)
        ≤ ∑ M ∈ ({1} : Finset ℕ), (1 : ℚ) / (M : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hKsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ w ∈ (∅ : Finset ℕ), ((w : ℚ) / ((w : ℚ) - 1)) := by simp
  | insert w T hw ih =>
    intro K hK
    have hwp : w.Prime := hT w (Finset.mem_insert_self w T)
    have hT' : ∀ u ∈ T, u.Prime := fun u hu => hT u (Finset.mem_insert_of_mem hu)
    have hmaps : ∀ M ∈ K, M.factorization w ∈ Finset.range N := fun M hM =>
      Finset.mem_range.mpr ((hK M hM).2.2 w (Finset.mem_insert_self w T))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.prod_insert hw]
    have hstep : ∀ k ∈ Finset.range N,
        ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ) ≤
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
      intro k _
      set Fk := K.filter (fun M => M.factorization w = k)
      set Kk := Fk.image (fun M => M / w ^ k)
      have hinj : Set.InjOn (fun M => M / w ^ k) Fk := by
        intro M₁ hM₁ M₂ hM₂ heq
        dsimp only at heq
        have ⟨_, h1f⟩ := Finset.mem_filter.mp hM₁
        have ⟨_, h2f⟩ := Finset.mem_filter.mp hM₂
        have hd1 : w ^ k ∣ M₁ := h1f ▸ Nat.ordProj_dvd M₁ w
        have hd2 : w ^ k ∣ M₂ := h2f ▸ Nat.ordProj_dvd M₂ w
        calc M₁ = w ^ k * (M₁ / w ^ k) := (Nat.mul_div_cancel' hd1).symm
          _ = w ^ k * (M₂ / w ^ k) := by rw [heq]
          _ = M₂ := Nat.mul_div_cancel' hd2
      have hsum_eq : ∑ M ∈ Fk, (1 : ℚ) / (M : ℚ) =
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∑ M' ∈ Kk, (1 : ℚ) / (M' : ℚ) := by
        rw [Finset.mul_sum, Finset.sum_image (by simpa [Set.InjOn] using hinj)]
        refine Finset.sum_congr rfl fun M hM => ?_
        have ⟨_, hMf⟩ := Finset.mem_filter.mp hM
        have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        have hq : ((w : ℚ) ^ k) * ((M / w ^ k : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hnat
        rw [← hq]
        ring
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left (ih hT' Kk ?_) (by positivity)
      intro M' hM'
      rcases Finset.mem_image.mp hM' with ⟨M, hMF, rfl⟩
      have ⟨hMK, hMf⟩ := Finset.mem_filter.mp hMF
      have hMI := hK M hMK
      have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
      have hM'dvd : M / w ^ k ∣ M := Nat.div_dvd_of_dvd hd
      have hM'pos : 0 < M / w ^ k := by
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        by_contra h0
        have : M / w ^ k = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hnat
        linarith only [hnat, hMI.1]
      refine ⟨hM'pos, ?_, ?_⟩
      · intro r hrp hrdvd
        have hrM : r ∣ M := hrdvd.trans hM'dvd
        have hrIn := hMI.2.1 r hrp hrM
        rcases Finset.mem_insert.mp hrIn with hrw | hrT
        · exfalso
          have hord : M / w ^ k = ordCompl[w] M := by rw [← hMf]
          rw [hrw, hord] at hrdvd
          exact Nat.not_dvd_ordCompl hwp (by omega) hrdvd
        · exact hrT
      · intro u hu
        have hle := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hM'dvd u
        exact lt_of_le_of_lt hle (hMI.2.2 u (Finset.mem_insert_of_mem hu))
    calc ∑ k ∈ Finset.range N, ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ)
        ≤ ∑ k ∈ Finset.range N, ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((w : ℚ) / ((w : ℚ) - 1)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
          refine mul_le_mul_of_nonneg_right (geom_sum_inv_le w N hwp.two_le) ?_
          refine Finset.prod_nonneg fun u hu => ?_
          have hu2 : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast (hT' u hu).two_le
          have : (0 : ℚ) < (u : ℚ) - 1 := by linarith
          positivity

lemma prod_one_add_sub_sum_le {α : Type*} [DecidableEq α]
    (s : Finset α) (b : α → ℚ) (c : ℚ)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbc : ∀ i ∈ s, b i ≤ c) :
    (∏ i ∈ s, (1 + b i)) - 1 - ∑ i ∈ s, b i ≤ (1 + c) ^ s.card - 1 - (s.card : ℚ) * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha0 : 0 ≤ b a := hb0 a (Finset.mem_insert_self a t)
    have hac : b a ≤ c := hbc a (Finset.mem_insert_self a t)
    have hc0 : 0 ≤ c := le_trans ha0 hac
    have ht0 : ∀ i ∈ t, 0 ≤ b i := fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
    have htc : ∀ i ∈ t, b i ≤ c := fun i hi => hbc i (Finset.mem_insert_of_mem hi)
    have hih := ih ht0 htc
    have hPge1 : 1 ≤ ∏ i ∈ t, (1 + b i) := one_le_prod_rat (fun i hi => by linarith [ht0 i hi])
    have hP_le : ∏ i ∈ t, (1 + b i) ≤ (1 + c) ^ t.card := by
      calc ∏ i ∈ t, (1 + b i)
          ≤ ∏ _i ∈ t, (1 + c) := Finset.prod_le_prod (fun i hi => by linarith [ht0 i hi]) (fun i hi => by linarith [htc i hi])
        _ = (1 + c) ^ t.card := by simp
    have hCge1 : (1 : ℚ) ≤ (1 + c) ^ t.card := one_le_pow₀ (by linarith)
    have h1 : b a * ((∏ i ∈ t, (1 + b i)) - 1) ≤ c * ((1 + c) ^ t.card - 1) :=
      mul_le_mul hac (by linarith) (by linarith) hc0
    push_cast [pow_succ']
    linarith


lemma higher_S_bound_gen {S F : Finset ℕ} {wlb : ℕ} {eps B : ℚ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4) (hwlb : 3967 ≤ wlb)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, wlb ≤ w)
    (heps : ∀ k : ℕ, k ≤ 3 →
      (3967 / 3966 : ℚ) * ((1 + 1 / ((wlb : ℚ) - 1)) ^ k - 1 - (k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      (1 / 3966 : ℚ) * ((k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      ((3967 / 3966 : ℚ) - 1 - (1 / 3967 : ℚ)) +
      (k : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) ≤ eps)
    (heps3 : 3 * eps < 1) (hB : 1 / (1 - 3 * eps) ≤ B)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ B := by
  classical
  set K : Finset ℕ := F.image (fun s => ordCompl[2] (s + 1))
  have hmaps : ∀ s ∈ F, ordCompl[2] (s + 1) ∈ K := fun s hs => Finset.mem_image_of_mem _ hs
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hK_prop : ∀ M ∈ K, 8 ≤ M ∧ M ≠ 1 ∧ (∀ w ∈ S, M ≠ w) ∧
      (∀ r : ℕ, r.Prime → r ∣ M → r ∈ S) := by
    intro M hM
    obtain ⟨s, hsF, rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨_, _, hdivS, hne1, hneS⟩ := hF s hsF
    have hM_divS : ∀ r : ℕ, r.Prime → r ∣ ordCompl[2] (s + 1) → r ∈ S := by
      intro r hrp hrM
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hrM
      exact hdivS r hrp hr2 (hrM.trans (Nat.ordCompl_dvd (s + 1) 2))
    obtain ⟨p, hpp, hpM⟩ := Nat.exists_prime_and_dvd hne1
    have hpS : p ∈ S := hM_divS p hpp hpM
    have hM_ge8 : 8 ≤ ordCompl[2] (s + 1) := by
      have hp_ge : 3967 ≤ p := (hS_prime p hpS).2
      have hp_le : p ≤ ordCompl[2] (s + 1) := by
        have hpos : 0 < ordCompl[2] (s + 1) := by
          rcases Nat.eq_zero_or_pos (ordCompl[2] (s + 1)) with h0 | hpos
          · exfalso
            have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
            rw [h0, mul_zero] at this
            omega
          · exact hpos
        exact Nat.le_of_dvd hpos hpM
      omega
    exact ⟨hM_ge8, hne1, hneS, hM_divS⟩
  have hfib_prod : ∏ M ∈ K, ∏ s ∈ F.filter (fun s => ordCompl[2] (s + 1) = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ∏ M ∈ K, (1 + (3 : ℚ) / (M : ℚ)) := by
    refine Finset.prod_le_prod (fun M _ => Finset.prod_nonneg (fun s hs => ?_)) (fun M hM => ?_)
    · have hs3 := (hF s (Finset.mem_filter.mp hs).1).2.1
      have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · have hM8 := (hK_prop M hM).1
      have hqr : ∏ s ∈ F.filter (fun s => ordCompl[2] (s + 1) = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
          (M : ℚ) / ((M : ℚ) - 2) := by
        refine qr_fiber_bound hM8 (fun s hs => ?_)
        have ⟨hsF, hks⟩ := Finset.mem_filter.mp hs
        have hsI := hF s hsF
        have h2s : 2 ∣ s + 1 := by
          obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
          exact ⟨k + 1, by omega⟩
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * M := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          rw [hks] at this
          exact this.symm
        exact ⟨hpow, Nat.prime_two.factorization_pos_of_dvd (by omega) h2s⟩
      refine hqr.trans ?_
      have hM6 : (6 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show 6 ≤ M by omega)
      have h1 : (0 : ℚ) < (M : ℚ) - 2 := by linarith
      have h2 : (0 : ℚ) < (M : ℚ) := by linarith
      rw [show (1 : ℚ) + 3 / (M : ℚ) = ((M : ℚ) + 3) / (M : ℚ) by field_simp [h2.ne']]
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
  refine hfib_prod.trans ?_
  have hsum_K : ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ eps := by
    have hK_max : ∃ N : ℕ, ∀ M ∈ K, M ≤ N := by
      rcases K.eq_empty_or_nonempty with hE | hNE
      · exact ⟨1, fun M hM => by simp [hE] at hM⟩
      · exact ⟨K.max' hNE, fun M hM => Finset.le_max' K M hM⟩
    obtain ⟨N, hN⟩ := hK_max
    set N' := max N (S.sup id + 1)
    have hK_sub : K ⊆ (Finset.Icc 1 N').filter (fun m => ∀ r : ℕ, r.Prime → r ∣ m → r ∈ S) := by
      intro M hM
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hMp := hK_prop M hM
      exact ⟨⟨by omega, le_trans (hN M hM) (le_max_left _ _)⟩, hMp.2.2.2⟩
    set K' := insert 1 (S ∪ K)
    have h1_not_S : (1 : ℕ) ∉ S := fun h => by have := (hS_prime 1 h).2; omega
    have h1_not_K : (1 : ℕ) ∉ K := fun h => (hK_prop 1 h).2.1 rfl
    have hdisj_SK : Disjoint S K := by
      rw [Finset.disjoint_left]
      intro w hwS hwK
      exact (hK_prop w hwK).2.2.1 w hwS rfl
    have hK'_sub : K' ⊆ (Finset.Icc 1 N').filter (fun m => ∀ r : ℕ, r.Prime → r ∣ m → r ∈ S) := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨le_rfl, le_trans (by omega : 1 ≤ S.sup id + 1) (le_max_right _ _)⟩, ?_⟩
        intro r hrp hr1
        exact absurd (Nat.le_of_dvd (by norm_num) hr1) (by have := hrp.two_le; omega)
      · rcases Finset.mem_union.mp hm' with hmS | hmK
        · rw [Finset.mem_filter, Finset.mem_Icc]
          have hmle : m ≤ S.sup id := Finset.le_sup (f := id) hmS
          have hmpos : 1 ≤ m := by have := (hS_prime m hmS).2; omega
          refine ⟨⟨hmpos, le_trans (by omega) (le_max_right _ _)⟩, ?_⟩
          intro r hrp hrm
          have := (Nat.prime_dvd_prime_iff_eq hrp (hS_prime m hmS).1).mp hrm
          rwa [this]
        · exact hK_sub hmK
    have hK'_sum : ∑ m ∈ K', (1 : ℚ) / (m : ℚ) ≤ ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) := by
      refine smooth_sum_le S (fun w hw => (hS_prime w hw).1) (N'+1) K' ?_
      intro m hm
      obtain ⟨inI,divs⟩ := Finset.mem_filter.mp (hK'_sub hm)
      obtain ⟨ml,mh⟩ := Finset.mem_Icc.mp inI
      exact ⟨ml,divs,fun q _ => (Nat.factorization_lt q (by omega : m≠0)).trans (Nat.lt_succ_of_le mh)⟩
    have h1_not_SK : (1 : ℕ) ∉ S ∪ K := by
      intro h; rcases Finset.mem_union.mp h with hS | hK
      · exact h1_not_S hS
      · exact h1_not_K hK
    have hsum_split : ∑ m ∈ K', (1 : ℚ) / (m : ℚ) =
        1 + (∑ w ∈ S, (1 : ℚ) / (w : ℚ)) + (∑ M ∈ K, (1 : ℚ) / (M : ℚ)) := by
      dsimp only [K']
      rw [Finset.sum_insert h1_not_SK, Finset.sum_union hdisj_SK]
      norm_num; ring
    set S' := S.erase 3967
    let b : ℕ → ℚ := fun w => 1 / ((w : ℚ) - 1)
    have hw_eq : ∀ w ∈ S, (w : ℚ) / ((w : ℚ) - 1) = 1 + b w := by
      intro w hw
      have hwq : (3967 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hS_prime w hw).2
      have h1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
      dsimp only [b]
      field_simp [h1.ne']; ring
    have hprod_split : ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) =
        (3967 / 3966 : ℚ) * ∏ w ∈ S', (1 + b w) := by
      have h1 := Finset.mul_prod_erase S (fun w : ℕ => (w : ℚ) / ((w : ℚ) - 1)) h3967
      rw [← h1]
      have h3967v : ((3967 : ℕ) : ℚ) / (((3967 : ℕ) : ℚ) - 1) = 3967 / 3966 := by norm_num
      rw [h3967v]
      congr 1
      exact Finset.prod_congr rfl fun w hw => hw_eq w (Finset.mem_erase.mp hw).2
    have hsum_S_split : ∑ w ∈ S, (1 : ℚ) / (w : ℚ) =
        (1 / 3967 : ℚ) + ∑ w ∈ S', (1 : ℚ) / (w : ℚ) := by
      have h1 := Finset.add_sum_erase S (fun w : ℕ => (1 : ℚ) / (w : ℚ)) h3967
      rw [← h1]
      dsimp only [S']
      norm_num
    have hcardS' : S'.card ≤ 3 := by
      have hce : S'.card = S.card - 1 := Finset.card_erase_of_mem h3967
      omega
    have hwlb_q : (3967 : ℚ) ≤ (wlb : ℚ) := by exact_mod_cast hwlb
    have hmono := prod_one_add_sub_sum_le S' b (1 / ((wlb : ℚ) - 1))
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have : (0 : ℚ) < (w : ℚ) - 1 := by linarith
        dsimp only [b]; positivity)
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        dsimp only [b]
        exact one_div_le_one_div_of_le (by linarith) (by linarith))
    have hsum_b_le : ∑ w ∈ S', b w ≤ (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by
      calc ∑ w ∈ S', b w ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) - 1)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by simp
    have hdiff_sum : ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ)) ≤
        (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
      calc ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ))
          ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            have h1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
            have h2 : (0 : ℚ) < (w : ℚ) := by linarith
            have heq : 1 / ((w : ℚ) - 1) - 1 / (w : ℚ) = 1 / ((w : ℚ) * ((w : ℚ) - 1)) := by
              field_simp [h1.ne', h2.ne']; ring
            rw [heq]
            have hpos_d : (0 : ℚ) < (wlb : ℚ) * ((wlb : ℚ) - 1) := by nlinarith
            exact one_div_le_one_div_of_le hpos_d (by nlinarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by simp
    have hcard_bound := heps S'.card hcardS'
    rw [Finset.sum_sub_distrib] at hdiff_sum
    linarith [hK'_sum, hsum_split, hprod_split, hsum_S_split, hmono, hsum_b_le, hdiff_sum, hcard_bound]
  have hsum3 : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) ≤ 3 * eps := by
    have heq : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) = 3 * ∑ M ∈ K, (1 : ℚ) / (M : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by ring
    rw [heq]
    linarith
  have hprod_inv := prod_one_add_le_inv_one_sub_sum K (fun M => (3 : ℚ) / (M : ℚ))
    (fun M _ => by positivity) (by linarith)
  refine hprod_inv.trans ?_
  have hden : 1 - 3 * eps ≤ 1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ) := by linarith
  have h1 : 1 / (1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ)) ≤ 1 / (1 - 3 * eps) :=
    one_div_le_one_div_of_le (by linarith) hden
  exact h1.trans hB

lemma higher_S_bound_15292 {S F : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000050 / 100000000 : ℚ) :=
  higher_S_bound_gen (wlb := 15292) (eps := 15 / 10 ^ 8) (B := 100000050 / 100000000)
    h3967 hcard4 (by norm_num) hS_prime hother
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) hF

lemma S_other_ge_7756 {S : Finset ℕ} (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {w : ℕ} (hw : w ∈ S.erase 3967) : 7756 ≤ w := by
  have ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
  have hsub : ({3967, w} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h3967 (Finset.singleton_subset_iff.mpr hwS)
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
    rw [one_le_div (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hpair := (prod_le_prod_of_subset_ge_one hsub hge1).trans hwt
  rw [Finset.prod_pair (Ne.symm hwne)] at hpair
  have hcard2 : 2 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (Ne.symm hwne)] at this
  have h3967_le : (3968 / 3963 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) := by
    have hc2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard2
    have hc4 : (S.card : ℚ) ≤ 4 := by exact_mod_cast hcard4
    have hcast : ((3967 : ℕ) : ℚ) = 3967 := by norm_num
    rw [hcast, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hw_le : ((w : ℚ) + 1) / ((w : ℚ) - 4) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    have hc2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard2
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have hwc : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).2
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hnn : (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 4) := by
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have : (0 : ℚ) < (w : ℚ) - 4 := by linarith
    positivity
  have hnn3967 : (0 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) :=
    le_trans (by norm_num) h3967_le
  have hprod_le : (3968 / 3963 : ℚ) * (((w : ℚ) + 1) / ((w : ℚ) - 4)) ≤ 2101 / 2097 :=
    (mul_le_mul h3967_le hw_le hnn hnn3967).trans hpair
  have hw_div : ((w : ℚ) + 1) / ((w : ℚ) - 4) ≤ (2101 / 2097 : ℚ) / (3968 / 3963 : ℚ) :=
    (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3963)).mpr hprod_le
  have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < (w : ℚ) - 4)] at hw_div
  norm_num at hw_div
  have hwq : (7755 : ℚ) < (w : ℚ) := by linarith only [hw_div]
  exact Nat.succ_le_of_lt (by exact_mod_cast hwq)

lemma odd_pow_mul_ge {s q : ℕ} (hs_mod3 : s % 3 = 1) (hq_mod3 : q % 3 = 1)
    (hpure : ordCompl[2] (s + 1) = q) :
    ∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * q := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * q := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hpure] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hq_mod3 hpow
  exact ⟨t, by rw [← ht]; exact hpow⟩

lemma two_mul_three_primes_le {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hq_p : q.Prime) (hq3 : 3 ≤ q) (hr_p : r.Prime) (hr2 : r ≠ 2) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1) : 2 * q * r ≤ s + 1 := by
  have h2s : 2 ∣ s + 1 := by
    obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr hr2.symm
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
  have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
  exact Nat.le_of_dvd (by omega) ((hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd)

lemma exists_other_odd_prime {s q : ℕ} (hq_p : q.Prime) (hq3 : 3 ≤ q)
    (hq_dvd : q ∣ s + 1) (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hne : ordCompl[2] (s + 1) ≠ q) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ s + 1 := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  obtain ⟨m, hm⟩ := hqoc
  have hm1 : m ≠ 1 := by
    intro h1; rw [h1, mul_one] at hm; exact hne hm
  obtain ⟨r, hrp, hrm⟩ := Nat.exists_prime_and_dvd hm1
  have hroc : r ∣ oc := hrm.trans (hm ▸ dvd_mul_left m q)
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hroc
  have hrdvd : r ∣ s + 1 := hroc.trans (Nat.ordCompl_dvd (s + 1) 2)
  have hrneq : r ≠ q := by
    intro hrq
    have hq2 : q ^ 2 ∣ oc := by rw [hm, pow_two]; exact mul_dvd_mul_left q (hrq ▸ hrm)
    exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
  exact ⟨r, hrp, hr2, hrneq, hrdvd⟩

lemma two_prime_odd_pow_or_third {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hs_mod3 : s % 3 = 1) (hq_p : q.Prime) (_hq3 : 3 ≤ q) (hq_mod3 : q % 3 = 1)
    (hr_p : r.Prime) (_hr3 : 3 ≤ r) (hr_mod3 : r % 3 = 1) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1)
    (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hr_sqf : ¬ r ^ 2 ∣ s + 1) :
    (∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * (q * r)) ∨
    (∃ w : ℕ, w.Prime ∧ w ≠ 2 ∧ w ≠ q ∧ w ≠ r ∧ w ∣ s + 1 ∧ 2 * q * r * w ≤ s + 1) := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  have hroc : r ∣ oc :=
    ((Nat.coprime_primes hr_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hr_dvd)
  have hqroc : q * r ∣ oc :=
    ((Nat.coprime_primes hq_p hr_p).mpr hqr.symm).mul_dvd_of_dvd_of_dvd hqoc hroc
  obtain ⟨m, hm⟩ := hqroc
  by_cases hm1 : m = 1
  · left
    have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * (q * r) := by
      conv_lhs => rw [← hoc_eq]
      rw [hm, hm1, mul_one]
    have hqrm3 : (q * r) % 3 = 1 := by rw [Nat.mul_mod, hq_mod3, hr_mod3]
    obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hqrm3 hpow
    exact ⟨t, by rw [← ht]; exact hpow⟩
  · right
    obtain ⟨w, hwp, hwm⟩ := Nat.exists_prime_and_dvd hm1
    have hwoc : w ∣ oc := hwm.trans (hm ▸ dvd_mul_left m (q * r))
    have hw2 : w ≠ 2 := by
      intro h2; subst h2
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hwoc
    have hwdvd : w ∣ s + 1 := hwoc.trans (Nat.ordCompl_dvd (s + 1) 2)
    have hwq : w ≠ q := by
      intro hwq'
      have hq2 : q ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc q * q ∣ q * m := mul_dvd_mul_left q (hwq' ▸ hwm)
          _ ∣ (q * m) * r := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
    have hwr : w ≠ r := by
      intro hwr'
      have hr2' : r ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc r * r ∣ r * m := mul_dvd_mul_left r (hwr' ▸ hwm)
          _ ∣ (r * m) * q := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hr_sqf (hr2'.trans (Nat.ordCompl_dvd (s + 1) 2))
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
    have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr (by omega)
    have hcop2w : Nat.Coprime 2 w := (Nat.coprime_primes Nat.prime_two hwp).mpr hw2.symm
    have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
    have hcopqw : Nat.Coprime q w := (Nat.coprime_primes hq_p hwp).mpr hwq.symm
    have hcoprw : Nat.Coprime r w := (Nat.coprime_primes hr_p hwp).mpr hwr.symm
    have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
    have h2qr : 2 * q * r ∣ s + 1 := (hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd
    have h2qrw : 2 * q * r * w ∣ s + 1 :=
      ((hcop2w.mul_left hcopqw).mul_left hcoprw).mul_dvd_of_dvd_of_dvd h2qr hwdvd
    exact ⟨w, hwp, hw2, hwq, hwr, hwdvd, Nat.le_of_dvd (by omega) h2qrw⟩

lemma child_cases_19423 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 19423 ∣ c + 1) (hsqf : ¬ 19423 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 155383 ∨ 1204225 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 19423
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 7769) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 124307) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 19423 h128
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_19423 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_19423 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 19423) hr31
    linarith only [h2qr, hm]


lemma child_lb_16381 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 1015621 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 16381 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 16381) hr31
    linarith only [h2qr, hm]

lemma child_lb_16381_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 7305925 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_6 t with rfl | rfl | rfl | rfl | rfl | ht5
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 233) (b := 8999) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h2048 : 2048 ≤ 2 ^ (2 * t + 1) := by
        calc 2048 = 2 ^ 11 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht5])
      have hm := Nat.mul_le_mul_right 16381 h2048
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 16381) hr223
    linarith only [h2qr, hm]

lemma child_lb_155383 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 9633745 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 155383 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 155383) hr31
    linarith only [h2qr, hm]

lemma child_lb_155383_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 69300817 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 2841289) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
      have hm := Nat.mul_le_mul_right 155383 h512
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 155383) hr223
    linarith only [h2qr, hm]

lemma child_lb_63487 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63487 ∣ c + 1) (hsqf : ¬ 63487 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 3936193 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63487
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18139) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101579) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 1051) (b := 1933) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 63487 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63487 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63487 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63487) hr31
    linarith only [h2qr, hm]

lemma child_lb_63487_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63487 ∣ c + 1) (hsqf : ¬ 63487 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 28315201 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63487
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18139) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101579) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 1051) (b := 1933) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 1625267) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
      have hm := Nat.mul_le_mul_right 63487 h512
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63487 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63487 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63487) hr223
    linarith only [h2qr, hm]

lemma child_lb_126943 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 7870465 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 126943 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 126943) hr31
    linarith only [h2qr, hm]

lemma child_lb_126943_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 16248703 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 126943 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 126943) hr223
    linarith only [h2qr, hm]

lemma child_lb_131071 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 131071 ∣ c + 1) (hsqf : ¬ 131071 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 4194271 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 131071
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · norm_num at ht
      exact (not_prime_of_mul (a := 11) (b := 23831) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 13) (b := 80659) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 131071 h32
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_131071 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_131071 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 131071) hr31
    linarith only [h2qr, hm]

lemma child_cases_524287 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 524287 ∣ c + 1) (hsqf : ¬ 524287 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 1048573 ∨ 16777183 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 524287
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 838859) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 524287 h32
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_524287 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_524287 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 524287) hr31
    linarith only [h2qr, hm]

lemma child_lb_1048573 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 1048573 ∣ c + 1) (hsqf : ¬ 1048573 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 65011525 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 1048573
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 419429) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198369) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 6710867) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 1048573 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_1048573 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_1048573 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 1048573) hr31
    linarith only [h2qr, hm]

private def capFn (no31 : Bool) (s : ℕ) : ℚ :=
  if s = 16381 then
    if no31 then (16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ)
    else (16382 / 16381 : ℚ) * (1015622 / 1015620 : ℚ)
  else if s = 19423 then
    if no31 then (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)
    else (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)
  else if s = 63487 then
    if no31 then (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)
    else (63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ)
  else if s = 126943 then
    if no31 then (126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)
    else (126944 / 126943 : ℚ) * (7870466 / 7870464 : ℚ)
  else if s = 131071 then (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)
  else if s = 524287 then (524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)
  else ((s : ℚ) + 1) / ((s : ℚ) - 1)

lemma capFn_ge_one (no31 : Bool) {s : ℕ} (hs3 : 3 ≤ s) : (1 : ℚ) ≤ capFn no31 s := by
  dsimp only [capFn]
  split_ifs <;> try norm_num
  have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
  rw [one_le_div (by linarith)]; linarith

lemma capFn_eq_std (no31 : Bool) {s : ℕ}
    (h0 : s ≠ 16381) (h1 : s ≠ 19423) (h2 : s ≠ 63487) (h3 : s ≠ 126943)
    (h4 : s ≠ 131071) (h5 : s ≠ 524287) : capFn no31 s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
  simp [capFn, h0, h1, h2, h3, h4, h5]

lemma capFn_le_of_ge (no31 : Bool) {s B : ℕ} (hB : 524288 ≤ B) (hsB : B ≤ s) :
    capFn no31 s ≤ ((B : ℚ) + 1) / ((B : ℚ) - 1) := by
  rw [capFn_eq_std no31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hBq : (524288 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
  have hsq : (B : ℚ) ≤ (s : ℚ) := by exact_mod_cast hsB
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma start_607_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 607 ∣ s + 1) (hsqf : ¬ 607 ^ 2 ∣ s + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → 31 ≤ r) :
    capFn no31 s ≤ capFn no31 19423 := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases h19 : s = 19423
  · rw [h19]
  · have h37633 : 37633 ≤ s := by
      by_cases hoc : ordCompl[2] (s + 1) = 607
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
        rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; exact (h19 (by linarith only [ht])).elim
        · norm_num at ht
          exact (not_prime_of_mul (a := 5) (b := 15539) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
            calc 512 = 2 ^ 9 := by norm_num
              _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
          have hm := Nat.mul_le_mul_right 607 h512
          linarith only [ht, hm]
      · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_607 (by norm_num) hdvd hsqf hoc
        have h2qr := two_mul_three_primes_le hs_p hs3 prime_607 (by norm_num) hrp hr2 hrne hdvd hrdvd
        have hr31 := hodd_ge31 r hrp hr2 hrdvd
        have hm := Nat.mul_le_mul_left (2 * 607) hr31
        linarith only [h2qr, hm]
    have hne16 : s ≠ 16381 := by omega
    have hsq : (37633 : ℚ) ≤ (s : ℚ) := by exact_mod_cast h37633
    have h1 : ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ 37634/37632 := by
      rw [div_le_div_iff₀ (by linarith only [hsq]) (by norm_num)]
      linarith only [hsq]
    by_cases h63 : s=63487
    · subst s; cases no31 <;> norm_num [capFn]
    by_cases h126 : s=126943
    · subst s; cases no31 <;> norm_num [capFn]
    by_cases h131 : s=131071
    · subst s; cases no31 <;> norm_num [capFn]
    by_cases h524 : s=524287
    · subst s; cases no31 <;> norm_num [capFn]
    rw [capFn_eq_std no31 hne16 h19 h63 h126 h131 h524]
    apply h1.trans
    cases no31 <;> norm_num [capFn]

lemma start_31_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 31 ∣ s + 1) (hsqf : ¬ 31 ^ 2 ∣ s + 1) (hsqf223 : ¬ 223 ^ 2 ∣ s + 1)
    (_hno607 : ¬ 607 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 31 ∨ r = 223 ∨ 3967 ≤ r) :
    capFn no31 s ≤ capFn no31 63487 := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases h63 : s = 63487
  · rw [h63]
  · have h245 : 245953 ≤ s := by
      by_cases hoc : ordCompl[2] (s + 1) = 31
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
        rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht
          exact (not_prime_of_mul (a := 59) (b := 269) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · norm_num at ht; exact (h63 (by linarith only [ht])).elim
        · have h8192 : 8192 ≤ 2 ^ (2 * t + 1) := by
            calc 8192 = 2 ^ 13 := by norm_num
              _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht6])
          have hm := Nat.mul_le_mul_right 31 h8192
          linarith only [ht, hm]
      · obtain ⟨r, hrp, hr2, hr31, hrdvd⟩ := exists_other_odd_prime prime_31 (by norm_num) hdvd hsqf hoc
        have h2qr := two_mul_three_primes_le hs_p hs3 prime_31 (by norm_num) hrp hr2 hr31 hdvd hrdvd
        rcases hdiv r hrp hr2 hrdvd with rfl | rfl | hr3967
        · exact (hr31 rfl).elim
        · rcases two_prime_odd_pow_or_third hs_p hs3 hs_mod3
              prime_31 (by norm_num) (by norm_num) prime_223 (by norm_num) (by norm_num)
              (by norm_num : (223 : ℕ) ≠ 31) hdvd hrdvd hsqf hsqf223 with
            ⟨t, ht⟩ | ⟨w, hwp, hw2, hw31, hw223, hwdvd, hwle⟩
          · rcases nat_cases_4 t with rfl | rfl | rfl | ht3
            · norm_num at ht
              exact (not_prime_of_mul (a := 5) (b := 2765) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · norm_num at ht
              exact (not_prime_of_mul (a := 29) (b := 1907) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · norm_num at ht
              exact (not_prime_of_mul (a := 5) (b := 44243) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
                calc 128 = 2 ^ 7 := by norm_num
                  _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
              have hm := Nat.mul_le_mul_right (31 * 223) h128
              linarith only [ht, hm]
          · have hw3967 : 3967 ≤ w := by
              rcases hdiv w hwp hw2 hwdvd with rfl | rfl | hge
              · exact (hw31 rfl).elim
              · exact (hw223 rfl).elim
              · exact hge
            have hm := Nat.mul_le_mul_left (2 * 31 * 223) hw3967
            linarith only [hwle, hm]
        · have hm := Nat.mul_le_mul_left (2 * 31) hr3967
          linarith only [h2qr, hm]
    have hne16 : s ≠ 16381 := by omega
    have hne19 : s ≠ 19423 := by omega
    have hne126 : s ≠ 126943 := by omega
    have hne131 : s ≠ 131071 := by omega
    by_cases h524 : s = 524287
    · rw [h524]; cases no31 <;> (simp [capFn]; norm_num)
    · rw [capFn_eq_std no31 hne16 hne19 h63 hne126 hne131 h524]
      have hsq : (245953 : ℚ) ≤ (s : ℚ) := by exact_mod_cast h245
      have h1 : ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (245954 / 245952 : ℚ) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hsq]
      cases no31
      · have hcap63 : capFn false 63487 = (63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ) := by simp [capFn]
        rw [hcap63]; exact h1.trans (by norm_num)
      · have hcap63 : capFn true 63487 = (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ) := by simp [capFn]
        rw [hcap63]; exact h1.trans (by norm_num)

lemma start_223_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 223 ∣ s + 1) (hsqf : ¬ 223 ^ 2 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 223 ∨ 3967 ≤ r) :
    capFn no31 s ≤ (1769282 / 1769280 : ℚ) := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  have h1769 : 1769281 ≤ s := by
    by_cases hoc : ordCompl[2] (s + 1) = 223
    · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
      rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
      · norm_num at ht; linarith only [ht, hs_lo]
      · norm_num at ht; linarith only [ht, hs_lo]
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 1427) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 17) (b := 1679) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 22835) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 13) (b := 35131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · have h8192 : 8192 ≤ 2 ^ (2 * t + 1) := by
          calc 8192 = 2 ^ 13 := by norm_num
            _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht6])
        have hm := Nat.mul_le_mul_right 223 h8192
        linarith only [ht, hm]
    · obtain ⟨r, hrp, hr2, hr223, hrdvd⟩ := exists_other_odd_prime prime_223 (by norm_num) hdvd hsqf hoc
      have h2qr := two_mul_three_primes_le hs_p hs3 prime_223 (by norm_num) hrp hr2 hr223 hdvd hrdvd
      rcases hdiv r hrp hr2 hrdvd with rfl | hr3967
      · exact (hr223 rfl).elim
      · have hm := Nat.mul_le_mul_left (2 * 223) hr3967
        linarith only [h2qr, hm]
  exact (capFn_le_of_ge no31 (by norm_num : 524288 ≤ 1769281) h1769).trans_eq (by norm_num)

lemma mersenne_cases {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne8191 : s ≠ 8191) (hoc1 : ordCompl[2] (s + 1) = 1) :
    s = 131071 ∨ s = 524287 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (2 ^ 30) := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hoc1, mul_one] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three (m := 1) hs_mod3 (by norm_num) (by rw [mul_one]; exact hpow)
  rcases nat_cases_16 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht15
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; exact (hs_ne8191 (by linarith only [hpow])).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 4681) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · left; norm_num [ht] at hpow; linarith only [hpow]
  · right; left; norm_num [ht] at hpow; linarith only [hpow]
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 299593) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 47) (b := 178481) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 31) (b := 1082401) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 19173961) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 233) (b := 2304167) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · right; right
    refine ⟨t - 15, ?_⟩
    rw [hpow, ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 15) + 30 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num

lemma pure_3967_cases {s : ℕ} (hs_p : s.Prime) (_hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne7933 : s ≠ 7933) (hoc : ordCompl[2] (s + 1) = 3967) :
    s = 126943 ∨ s = 2031103 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (65536 * 3967) := by
  obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
  rcases nat_cases_9 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht8
  · norm_num at ht; exact (hs_ne7933 (by linarith only [ht])).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 6347) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 101555) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 1624883) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 11) (b := 2954333) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 25998131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; right
    refine ⟨t - 8, ?_⟩
    rw [ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 8) + 16 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num; ring

/- ### 7. Unitary-perfect balance and supplier lemmas -/

lemma up_balance_nat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  exact ⟨hpos, hsum⟩

lemma up_prod_rat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p = 2 := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hpos.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden_ne : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [Finset.prod_div_distrib]
  have hnum_eq : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = (2 * n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by
      exact_mod_cast hbal
    simpa [Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_mul] using hq
  have hden_eq : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hn_prod
    simpa [Nat.cast_prod, Nat.cast_pow] using hq
  rw [hnum_eq, hden_eq]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hn0]

lemma simple_unique_supplier {n q p₁ p₂ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp₁ : p₁ ∈ n.primeFactors) (hp₂ : p₂ ∈ n.primeFactors)
    (hd₁ : q ∣ 1 + p₁ ^ n.factorization p₁) (hd₂ : q ∣ 1 + p₂ ^ n.factorization p₂) :
    p₁ = p₂ := by
  by_contra hne
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp₁ (Finset.singleton_subset_iff.mpr hp₂)
  have hprod_dvd : (1 + p₁ ^ n.factorization p₁) * (1 + p₂ ^ n.factorization p₂) ∣ 2 * n := by
    rw [← hbal]
    have h := Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    rwa [Finset.prod_pair hne] at h
  have hq2_dvd : q ^ 2 ∣ 2 * n :=
    (pow_two q ▸ mul_dvd_mul hd₁ hd₂).trans hprod_dvd
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

lemma simple_sqf_supplier {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) : ¬ q ^ 2 ∣ 1 + p ^ n.factorization p := by
  intro hd
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2_dvd : q ^ 2 ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

lemma dvd_n_of_dvd_shift {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2n : q ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact Nat.mem_primeFactors.mpr ⟨hq, hcop.dvd_of_dvd_mul_left hq2n, hpos.ne'⟩

lemma prod_singleton_cap_le (no31 : Bool) {F : Finset ℕ} {x : ℕ} {B : ℚ}
    (h1 : 1 ≤ B) (hF : ∀ s ∈ F, s = x ∧ capFn no31 s ≤ B) :
    ∏ s ∈ F, capFn no31 s ≤ B := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa using h1
  · have hEq : F = {x} := by
      ext s
      simp only [Finset.mem_singleton]
      constructor
      · intro hs; exact (hF s hs).1
      · rintro rfl; rw [← (hF y hy).1]; exact hy
    rw [hEq, Finset.prod_singleton]
    exact (hF x (hEq ▸ Finset.mem_singleton_self x)).2

lemma denom_bound {a : ℕ} {S : Finset ℕ} {v : ℕ → ℕ}
    (ha64 : 64 ≤ a) (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hother : ∀ w ∈ S.erase 3967, 7756 ≤ w)
    (hv2 : ∀ w ∈ S, 2 ≤ v w) :
    ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) *
      ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ (100000012 / 100000000 : ℚ) := by
  have h2le : (1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    rw [add_div, div_self (by positivity), add_comm]
    have hpow : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha64
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 64) hpow
    linarith
  have hw_bound : ∀ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ 1 + 1 / (w : ℚ) ^ 2 := by
    intro w hw
    have hwpos : (1 : ℚ) ≤ (w : ℚ) := by
      by_cases h : w = 3967
      · rw [h]; norm_num
      · exact_mod_cast le_trans (by norm_num) (hother w (Finset.mem_erase.mpr ⟨h, hw⟩))
    have hpos : (0 : ℚ) < (w : ℚ) ^ v w := by positivity
    rw [add_div, div_self hpos.ne', add_comm]
    have hpow : (w : ℚ) ^ 2 ≤ (w : ℚ) ^ v w := pow_le_pow_right₀ hwpos (hv2 w hw)
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (w : ℚ) ^ 2) hpow
    linarith
  have hS_split : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) =
      ((1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967) *
      ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    have h1 := Finset.mul_prod_erase S (fun w : ℕ => (1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) h3967
    simpa using h1.symm
  have h3967_le : (1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967 ≤ 1 + 1 / (3967 : ℚ) ^ 2 := by
    simpa using hw_bound 3967 h3967
  have hrest_le : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 := by
    have h1 : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
        ∏ _w ∈ S.erase 3967, (1 + 1 / (7756 : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
      · have : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
        positivity
      · refine (hw_bound w (Finset.mem_erase.mp hw).2).trans ?_
        have hwq : (7756 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have hsq : (7756 : ℚ) ^ 2 ≤ (w : ℚ) ^ 2 := by nlinarith
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < (7756 : ℚ) ^ 2) hsq
        linarith
    rw [Finset.prod_const] at h1
    refine h1.trans ?_
    have hcardE : (S.erase 3967).card ≤ 3 := by
      have := Finset.card_erase_of_mem h3967
      omega
    exact pow_le_pow_right₀ (by norm_num) hcardE
  have hnn_rest : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) :=
    Finset.prod_nonneg (fun w hw => by
      have : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
      positivity)
  have hS_le : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (3967 : ℚ) ^ 2) * (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 := by
    rw [hS_split]
    exact mul_le_mul h3967_le hrest_le hnn_rest (by norm_num)
  have hnn_S : (0 : ℚ) ≤ ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    rw [hS_split]
    exact mul_nonneg (by positivity) hnn_rest
  have hmul := mul_le_mul h2le hS_le hnn_S (by positivity)
  refine hmul.trans ?_
  have h2_64 : 1 + 1 / (2 : ℚ) ^ 64 ≤ 1000000001 / 1000000000 := by
    have : (10 ^ 12 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 10 ^ 12) this
    linarith
  have h3967_num : 1 + 1 / (3967 : ℚ) ^ 2 ≤ 1000000064 / 1000000000 := by norm_num
  have h7756_one : 1 + 1 / (7756 : ℚ) ^ 2 ≤ 1000000017 / 1000000000 := by norm_num
  have h7756_num : (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 ≤ (1000000017 / 1000000000 : ℚ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h7756_one 3
  have hS_num : (1 + 1 / (3967 : ℚ) ^ 2) * (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 ≤
      (1000000064 / 1000000000 : ℚ) * (1000000017 / 1000000000 : ℚ) ^ 3 :=
    mul_le_mul h3967_num h7756_num (by positivity) (by norm_num)
  have hS_num2 : (1000000064 / 1000000000 : ℚ) * (1000000017 / 1000000000 : ℚ) ^ 3 ≤
      1000000116 / 1000000000 := by norm_num
  have hmul2 := mul_le_mul h2_64 (hS_num.trans hS_num2) (by positivity) (by norm_num)
  refine hmul2.trans ?_
  norm_num


/- ### 8. Parameterized forest-starts packing engine for `H4.R1` -/


end MixedSupplierPacking


/- A finite seed bound in the nonsupplier child of Neon's reduction #70834,
building on proxical's upstream reduction and KimiK's 2-adic order observation.
The checker certifies the arithmetic for every residue in the interval. -/
namespace MixedSevenValuations

open Finset OMA.R_Erdos1052_erdos_1052_R1

theorem cast_minus_one {p e q : ℕ} :
    q ∣ 1+p^e ↔ (p : ZMod q)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

private def mpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, b, e =>
    let t := mpow m k (b*b%m) (e/2)
    if e%2=0 then t else b*t%m

theorem mpow_cast {m : ℕ} (k b e : ℕ) (bound : e<2^k) :
    ((mpow m k b e : ℕ) : ZMod m)=(b : ZMod m)^e := by
  induction k generalizing b e with
  | zero => simp_all [mpow]
  | succ k ih =>
    rw [pow_succ] at bound
    simp only [mpow]
    split_ifs with even
    · rw [ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      congr 1
      omega
    · rw [ZMod.natCast_mod,Nat.cast_mul,ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      rw [←pow_succ']
      congr 1
      omega

theorem component {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r∈n.primeFactors) : (1+r^n.factorization r)∣2*n :=
  (prod_eq_two_mul hn) ▸ Finset.dvd_prod_of_mem (fun i : ℕ => 1+i^n.factorization i) hr

theorem distinct_source {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (q2 : q≠2) (eq1 : n.factorization q=1) (ne : p≠r)
    (hp : p∈n.primeFactors) (hr : r∈n.primeFactors)
    (pays : q∣1+r^n.factorization r) : ¬q∣1+p^n.factorization p := by
  intro div
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1+i^n.factorization i) sub
  rw [Finset.prod_pair ne,prod_eq_two_mul hn] at both
  have square : q^2∣2*n := (pow_two q ▸ Nat.mul_dvd_mul div pays).trans both
  have paid := (((Nat.coprime_primes hq Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left square
  have := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp paid
  omega


theorem seed_divisor_128 {p a : ℕ} (hp : p.Prime) (p2 : p≠2) (ha : 64∣a)
    (seed : p∣2^a+1) : 128∣p-1 := by
  obtain ⟨j,rfl⟩ := ha
  let : Fact p.Prime := ⟨hp⟩
  let x := (2 : ZMod p)^j
  have half : x^64 = -1 := by
    have eq := cast_minus_one.mp (show p∣1+2^(64*j) by simpa [Nat.add_comm] using seed)
    simpa [x,←pow_mul,Nat.mul_comm] using eq
  have nz : (2 : ZMod p) ≠ 0 := fun eq => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp eq))
  have top : x^128=1 := by rw [show 128=64*2 by decide,pow_mul,half]; ring
  have ord := orderOf_eq_of_pow_and_pow_div_prime (by decide : 0<128) top (by
    intro r hr dr
    have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow (show r∣2^7 from dr))
    subst r
    change x^64 ≠ 1
    rw [half]
    intro h
    exact nz (by linear_combination -h))
  rw [←ord]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ nz)



private def primeTable : List (ℕ × ℕ × List ℕ) :=
  [(2,0,[]), (3,0,[]), (5,0,[]),
   (7,0,[]), (11,0,[]), (13,0,[]),
   (17,0,[]), (19,0,[]), (23,0,[]),
   (29,0,[]), (31,0,[]), (37,0,[]),
   (41,0,[]), (43,0,[]), (47,0,[]),
   (53,0,[]), (59,0,[]), (67,0,[]),
   (73,0,[]), (79,0,[]), (83,0,[]),
   (89,0,[]), (97,0,[]), (103,5,[2,3,17]),
   (107,2,[2,53]), (113,3,[2,2,2,2,7]), (137,3,[2,2,2,17]),
   (139,2,[2,3,23]), (149,2,[2,2,37]), (163,2,[2,3,3,3,3]),
   (179,2,[2,89]), (191,19,[2,5,19]), (193,5,[2,2,2,2,2,2,3]),
   (199,3,[2,3,3,11]), (223,3,[2,3,37]), (257,3,[2,2,2,2,2,2,2,2]),
   (269,2,[2,2,67]), (271,6,[2,3,3,3,5]), (331,3,[2,3,5,11]),
   (337,10,[2,2,2,2,3,7]), (359,7,[2,179]), (383,5,[2,191]),
   (443,2,[2,13,17]), (577,5,[2,2,2,2,2,2,3,3]), (593,3,[2,2,2,2,37]),
   (599,7,[2,13,23]), (631,3,[2,3,3,5,7]), (653,2,[2,2,163]),
   (709,2,[2,2,3,59]), (719,11,[2,359]), (769,11,[2,2,2,2,2,2,2,2,3]),
   (797,2,[2,2,199]), (821,2,[2,2,5,41]), (881,3,[2,2,2,2,5,11]),
   (997,7,[2,2,3,83]), (1153,5,[2,2,2,2,2,2,2,3,3]), (1327,3,[2,3,13,17]),
   (1373,2,[2,2,7,7,7]), (2293,2,[2,2,3,191]), (2687,5,[2,17,79]),
   (2689,19,[2,2,2,2,2,2,2,3,7]), (3137,3,[2,2,2,2,2,2,7,7]), (3329,3,[2,2,2,2,2,2,2,2,13]),
   (5297,3,[2,2,2,2,331]), (5309,2,[2,2,1327]), (5791,6,[2,3,5,193]),
   (7229,2,[2,2,13,139]), (7297,5,[2,2,2,2,2,2,2,3,19]), (7573,2,[2,2,3,631]),
   (7681,17,[2,2,2,2,2,2,2,2,2,3,5]), (12289,11,[2,2,2,2,2,2,2,2,2,2,2,2,3]), (13681,22,[2,2,2,2,3,3,5,19]),
   (14593,5,[2,2,2,2,2,2,2,2,3,19]), (19457,3,[2,2,2,2,2,2,2,2,2,2,19]), (19777,11,[2,2,2,2,2,2,3,103]),
   (24107,2,[2,17,709]), (34747,2,[2,3,5791]), (39937,5,[2,2,2,2,2,2,2,2,2,2,3,13]),
   (40591,13,[2,3,3,5,11,41]), (40961,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,5]), (45569,3,[2,2,2,2,2,2,2,2,2,89]),
   (59393,5,[2,2,2,2,2,2,2,2,2,2,2,29]), (79873,7,[2,2,2,2,2,2,2,2,2,2,2,3,13]), (93281,3,[2,2,2,2,2,5,11,53]),
   (121169,3,[2,2,2,2,7573]), (136811,2,[2,5,13681]), (151553,3,[2,2,2,2,2,2,2,2,2,2,2,2,37]),
   (345089,3,[2,2,2,2,2,2,2,2,2,2,337]), (417793,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,3,17]), (577537,5,[2,2,2,2,2,2,2,2,2,2,2,2,3,47]),
   (859841,3,[2,2,2,2,2,2,5,2687]), (938881,7,[2,2,2,2,2,2,2,3,3,5,163]), (974849,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,7,17]),
   (2108929,17,[2,2,2,2,2,2,2,2,2,3,1373]), (4886593,5,[2,2,2,2,2,2,3,31,821]), (9188353,5,[2,2,2,2,2,2,2,2,2,2,3,3,997]),
   (12312991,3,[2,3,3,5,136811]), (147593647,6,[2,3,3,79,271,383]), (763405441,11,[2,2,2,2,2,2,2,3,5,7,79,719]),
   (1526810881,11,[2,2,2,2,2,2,2,2,3,5,7,79,719]), (3053621761,19,[2,2,2,2,2,2,2,2,2,3,5,7,79,719]), (122207539717,2,[2,2,3,3,23,147593647]),
   (10194426321539,2,[2,29,599,7229,40591]), (90955385312569,11,[2,2,2,3,7,107,223,653,34747]), (2283551496024737,3,[2,2,2,2,2,7,10194426321539]),
   (2962780356874321,37,[2,2,2,2,3,3,3,5,41,53,269,443,5297]), (5821144660004417,3,[2,2,2,2,2,2,90955385312569]), (547054927227072258531947,2,[2,19,24107,4886593,122207539717]),
   (2788142024302585555724262358081,14,[2,2,2,2,2,2,3,5,5309,547054927227072258531947])]

private abbrev PrimeEntry := ℕ × ℕ × List ℕ
private def recordedPrimes := primeTable.map Prod.fst

private def primeEntryOK (row : PrimeEntry) : Prop :=
  let p := row.1
  let g := row.2.1
  let fs := row.2.2
  if p≤100 then p.Prime else
    p-1<2^102 ∧ fs.prod=p-1 ∧ mpow p 102 g (p-1)=1 ∧
    ∀ f ∈ fs, f<p ∧ f∈recordedPrimes ∧ mpow p 102 g ((p-1)/f)%p ≠ 1%p

private instance (row : PrimeEntry) : Decidable (primeEntryOK row) := by
  unfold primeEntryOK; dsimp only; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
private theorem primes_checked : ∀ t ∈ primeTable, primeEntryOK t := by decide +kernel

theorem prime_from_table (p : ℕ) (mem : p∈recordedPrimes) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨⟨x,g,fs⟩,row,eq⟩ := List.mem_map.mp mem
    change x=p at eq
    subst x
    have valid := primes_checked _ row
    unfold primeEntryOK at valid
    dsimp only at valid
    split_ifs at valid with small
    · exact valid
    obtain ⟨lim,fac,one,less⟩ := valid
    apply lucas_primality p (g : ZMod p)
    · have calc₁ := mpow_cast (m:=p) 102 g (p-1) lim
      rw [one] at calc₁
      simpa using calc₁.symm
    · intro f hf hd eq
      rw [←fac] at hd
      obtain ⟨v,hv,fv⟩ := hf.prime.dvd_prod_iff.mp hd
      obtain ⟨lt,member,ne⟩ := less v hv
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hf (ih v lt member)).mp fv
      have le := Nat.div_le_self (p-1) f
      have val := mpow_cast (m:=p) 102 g ((p-1)/f) (by omega)
      rw [eq] at val
      apply ne
      simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val val

private def terminal (x q : ℕ) : Prop :=
  (q<152 ∧ q∉([2,3,5,7,19,31] : List ℕ)) ∨ q=433 ∨
    (q=3 ∧ x≠5) ∨ (q=5 ∧ x≠19) ∨ (q=7 ∧ x≠223) ∨ (q=19 ∧ x≠607)

private def outside (w q : ℕ) : Prop :=
  q≠3967 ∧ q≠w ∧ (q%3≠2 ∨ q%128≠1 ∨ q≤1500000)

private instance (x q : ℕ) : Decidable (terminal x q) := by unfold terminal; infer_instance
private instance (w q : ℕ) : Decidable (outside w q) := by unfold outside; infer_instance

private def pathOK (w x q : ℕ) : List ℕ → Bool
  | [] => decide (terminal x q)
  | y::ys => decide (outside w q ∧ y∈recordedPrimes ∧ 2<y ∧ y∣1+q) && pathOK w q y ys

theorem chain_contradiction {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ q, q.Prime → q∣n → outside w q → 2<q → n.factorization q=1)
    (endcase : ∀ x q, x∈n.primeFactors → q.Prime → 2<q → q∣n →
      terminal x q → ¬q∣1+x^n.factorization x)
    {x q : ℕ} (xp : x∈n.primeFactors) (hq : q.Prime) (q2 : 2<q)
    (div : q∣1+x^n.factorization x) (pa : List ℕ) (ok : pathOK w x q pa=true) : False := by
  have qn : q∣n := ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
    (div.trans (component hn xp))
  induction pa generalizing x q with
  | nil =>
    have flag : terminal x q := of_decide_eq_true ok
    exact endcase x q xp hq q2 qn flag div
  | cons r rs ih =>
    simp only [pathOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨out,mem,r2,rd⟩,tailOK⟩ := ok
    have hr := prime_from_table r mem
    have qmem := Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩
    have pays : r∣1+q^n.factorization q := by rw [simple q hq qn out q2,pow_one]; exact rd
    have rn : r∣n := ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
      (pays.trans (component hn qmem))
    exact ih qmem hr r2 pays tailOK rn



private def evidence : List ((ℕ × ℕ) × List ℕ) :=
  [((15391,1),[13]), ((15391,2),[149]), ((15391,4),[337,13]),
   ((15391,8),[17]), ((15391,16),[93281,3]), ((15391,32),[5821144660004417,3]),
   ((15391,64),[257,3]), ((15391,128),[14593,7297,41]), ((15391,1024),[40961,3]),
   ((15619,1),[5]), ((15619,2),[17]), ((15619,4),[593,3]),
   ((15619,8),[2962780356874321,29]), ((15619,16),[193,97]), ((15619,32),[19777,11]),
   ((15619,64),[257,3]), ((15619,128),[769,5]), ((15619,1024),[151553,3]),
   ((15619,2048),[12289,5]), ((16651,1),[23]), ((16651,2),[2293,37]),
   ((16651,4),[17]), ((16651,8),[113]), ((16651,16),[2283551496024737,3]),
   ((16651,32),[3137,3]), ((16651,64),[938881,7]), ((16651,128),[257,3]),
   ((16651,256),[3053621761,1526810881,763405441,12312991,67]), ((16651,1024),[40961,3]), ((17029,1),[5]),
   ((17029,2),[269,3]), ((17029,4),[41]), ((17029,8),[17]),
   ((17029,16),[45569,3]), ((17029,32),[257,3]), ((17029,128),[769,5]),
   ((17029,256),[7681,23]), ((17029,512),[19457,3]), ((17029,1024),[79873,39937,19]),
   ((17029,2048),[974849,3]), ((17839,1),[5]), ((17839,2),[73]),
   ((17839,4),[881,3]), ((17839,8),[17]), ((17839,16),[2788142024302585555724262358081,7]),
   ((17839,64),[1153,577,17]), ((17839,128),[257,3]), ((17839,512),[59393,3]),
   ((18121,1),[13]), ((18121,2),[137]), ((18121,4),[121169,3]),
   ((18121,8),[97]), ((18121,16),[2108929,5]), ((18121,32),[3329,3]),
   ((18121,64),[2689,5]), ((18121,128),[257,3]), ((18121,256),[9188353,7]),
   ((18121,1024),[12289,5]), ((18121,2048),[40961,3]), ((22531,1),[43]),
   ((22531,2),[797,3]), ((22531,4),[113]), ((22531,8),[17]),
   ((22531,16),[859841,3]), ((22531,128),[257,3]), ((22531,256),[417793,13]),
   ((22531,512),[345089,3]), ((22531,1024),[577537,13])]

private def excluded : List (ℕ × ℕ) := evidence.map Prod.fst

private def valid (w d : ℕ) (path : List ℕ) : Prop :=
  match path with
  | [] => False
  | q::rest => q∈recordedPrimes ∧ 2<q ∧ d<4096 ∧ mpow q 12 w d=q-1 ∧ pathOK w w q rest=true

private instance (w d : ℕ) (path : List ℕ) : Decidable (valid w d path) := by
  cases path <;> unfold valid <;> infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem evidence_valid : ∀ t ∈ evidence, valid t.1.1 t.1.2 t.2 := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- Each listed d excludes every valuation of the form d times an odd number. -/
theorem valuation_exclusions {n a z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (zlo : 1500000<z) (z3 : z%3=2) (ha : 64∣a) (seed : z∣2^a+1)
    (wlo : 15292≤w) (three : 3∣n) (five : 5∣n) (seven : 7∣n) (nineteen : 19∣n)
    (d223 : 223∣n) (d607 : 607∣n) (no433 : ¬433∣n)
    (low : ∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) :
    ∀ d, (w,d)∈excluded → ∀ t, n.factorization w ≠ d*(2*t+1) := by
  obtain ⟨hz,z2,_⟩ := (supp z).mp (by simp)
  obtain ⟨hw,_,wsq⟩ := (supp w).mp (by simp)
  have wm := Nat.mem_primeFactors.mpr ⟨hw,(dvd_pow_self w (by decide : 2≠0)).trans wsq,hn.2.ne'⟩
  have z128 := seed_divisor_128 hz z2 ha seed
  have zmod : z%128=1 := by
    obtain ⟨u,hu⟩ := z128
    have ez : z=1+128*u := by clear * - hu zlo; omega
    rw [ez,Nat.add_mul_mod_self_left]
  have simpFact {r : ℕ} (hr : r.Prime) (r2 : r≠2) (rd : r∣n) (ne : r≠3967 ∧ r≠z ∧ r≠w) :
      n.factorization r = 1 := by
    have pos := hr.factorization_pos_of_dvd hn.2.ne' rd
    by_contra h
    have inside := (supp r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - pos h; omega)⟩
    simp [ne.1,ne.2.1,ne.2.2] at inside
  have simple (q : ℕ) (hq : q.Prime) (qn : q∣n) (out : outside w q) (q2 : 2<q) :
      n.factorization q=1 := by
    obtain ⟨base,ne,res⟩ := out
    apply simpFact hq (Ne.symm (ne_of_lt q2)) qn
    refine ⟨base,?_,ne⟩
    rintro rfl
    exact res.elim (fun h => h z3) (fun h => h.elim (fun a => a zmod) (Nat.not_le_of_gt zlo))
  have small {q : ℕ} (hq : q.Prime) (q2 : q≠2) (qn : q∣n) (bound : q<3967) :
      n.factorization q=1 := simpFact hq q2 qn (by clear * - bound wlo zlo; omega)
  have uniquePay {x q parent : ℕ} (xp : x∈n.primeFactors)
      (hq : q.Prime) (q2 : q≠2) (qn : q∣n) (ql : q<3967)
      (hp : parent.Prime) (p2 : parent≠2) (pn : parent∣n) (pl : parent<3967)
      (unlike : x≠parent) (pays : q∣1+parent) : ¬q∣1+x^n.factorization x := by
    apply distinct_source hn hq q2 (small hq q2 qn ql) unlike xp
      (Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩)
    simpa [small hp p2 pn pl] using pays
  have endcase (x q : ℕ) (xp : x∈n.primeFactors) (hq : q.Prime) (q2 : 2<q) (qn : q∣n)
      (terminalCase : terminal x q) : ¬q∣1+x^n.factorization x := by
    rcases terminalCase with ⟨lt,out⟩|rfl|⟨rfl,ne⟩|⟨rfl,ne⟩|⟨rfl,ne⟩|⟨rfl,ne⟩
    · rcases low q hq qn lt with h|h|h|h|h|h <;> simp [h] at out
    · exact (no433 qn).elim
    · exact uniquePay xp hq (by decide) three (by decide) (by norm_num) (by decide) five (by decide) ne (by decide)
    · exact uniquePay xp hq (by decide) five (by decide) (by norm_num) (by decide) nineteen (by decide) ne (by decide)
    · exact uniquePay xp hq (by decide) seven (by decide) (by norm_num) (by decide) d223 (by decide) ne (by decide)
    · exact uniquePay xp hq (by decide) nineteen (by decide) (by norm_num) (by decide) d607 (by decide) ne (by decide)
  intro d hrow t exp
  obtain ⟨⟨key,pa⟩,row,eq⟩ := List.mem_map.mp hrow
  change key=(w,d) at eq
  subst key
  have good := evidence_valid _ row
  cases pa with
  | nil => exact good
  | cons q rest =>
    obtain ⟨mem,q2,bound,mval,path⟩ := good
    have hq := prime_from_table q mem
    have modval := mpow_cast (m:=q) 12 w d bound
    rw [mval,Nat.cast_sub (Nat.le_of_lt hq.one_lt),ZMod.natCast_self,Nat.cast_one,zero_sub] at modval
    have pay : q∣1+w^n.factorization w := by
      apply cast_minus_one.mpr
      rw [exp,pow_mul,←modval]
      exact (show Odd (2*t+1) from ⟨t,by omega⟩).neg_one_pow
    exact chain_contradiction hn simple endcase wm hq q2 pay rest path

private theorem double_dvd {e d : ℕ} (div : d∣e) (forbidden : ∀ t, e≠d*(2*t+1)) : 2*d∣e := by
  obtain ⟨k,rfl⟩ := div
  have even : k%2=0 := by
    by_contra h
    exact forbidden (k/2) (congrArg (fun i => d*i) (by omega))
  refine ⟨k/2,?_⟩
  calc
    d*k = d*(2*(k/2)) := congrArg (fun i => d*i) (by omega)
    _ = (2*d)*(k/2) := by ring

private theorem power_dvd {w e : ℕ} (reject : ∀ d, (w,d)∈excluded → ∀ t, e≠d*(2*t+1))
    (k : ℕ) (covered : ∀ j<k, (w,2^j)∈excluded) : 2^k∣e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm]
    exact double_dvd (ih (fun j hj => covered j (by omega))) (reject _ (covered k (by omega)))

/-- Pairs of w and the guaranteed minimum exponent of 2 in its valuation. -/
private def bounds : List (ℕ × ℕ) :=
  [(15391,8), (15619,8), (16651,9), (17029,6), (17839,5), (18121,9), (22531,5)]

private theorem coverage : ∀ row ∈ bounds, ∀ j : Fin row.2, (row.1,2^j.val)∈excluded := by
  decide +kernel

/-- Apply this to valuation_exclusions for the original support at n. -/
theorem valuation_bound {w e k : ℕ} (row : (w,k)∈bounds)
    (reject : ∀ d, (w,d)∈excluded → ∀ t, e≠d*(2*t+1)) : 2^k∣e :=
  power_dvd reject k (fun j hj => coverage (w,k) row ⟨j,hj⟩)


private theorem pow_mod_six {R : Type*} [Monoid R] (x : R) (six : x^6=1) (e : ℕ) :
    x^e=x^(e%6) := by
  conv_lhs => rw [← Nat.mod_add_div e 6, pow_add, pow_mul, six, one_pow, mul_one]

private theorem base_shift_seven {w e : ℕ}
    (five : w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17839 ∨ w=22531)
    (pays : w∣1+3967^e) : 7∣1+3967^e := by
  have row : ∃ k r : ℕ, Odd k ∧ ((3967 : ℕ) : ZMod w)^k=(r : ZMod w) ∧ (r : ZMod w)^6=1 ∧
      ∀ i : Fin 6, (r : ZMod w)^i.val=-1 → i.val=3 := by
    rcases five with rfl|rfl|rfl|rfl|rfl
    · refine ⟨855,2965,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=15391) 14 3967 855 (by decide)
      rw [show mpow 15391 14 3967 855=2965 by decide +kernel] at h
      exact h.symm
    · refine ⟨2603,11274,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=15619) 14 3967 2603 (by decide)
      rw [show mpow 15619 14 3967 2603=11274 by decide +kernel] at h
      exact h.symm
    · refine ⟨8325,1,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=16651) 14 3967 8325 (by decide)
      rw [show mpow 16651 14 3967 8325=1 by decide +kernel] at h
      exact h.symm
    · refine ⟨8919,1,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=17839) 14 3967 8919 (by decide)
      rw [show mpow 17839 14 3967 8919=1 by decide +kernel] at h
      exact h.symm
    · refine ⟨3755,1,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=22531) 14 3967 3755 (by decide)
      rw [show mpow 22531 14 3967 3755=1 by decide +kernel] at h
      exact h.symm
  obtain ⟨k,r,odd,eq,six,only⟩ := row
  have neg : (r : ZMod w)^e=-1 := by
    rw [←eq,pow_right_comm,cast_minus_one.mp pays,odd.neg_one_pow]
  have rem := only ⟨e%6,Nat.mod_lt _ (by decide)⟩ ((pow_mod_six _ six e).symm.trans neg)
  apply cast_minus_one.mpr
  rw [pow_mod_six ((3967 : ℕ) : ZMod 7) (by decide) e,show e%6=3 from rem]
  decide

private theorem even_no_shift {w x e : ℕ} (pw : w.Prime) (res : w%4=3) (even : Even e) :
    ¬w∣1+x^e := by
  let : Fact w.Prime := ⟨pw⟩
  obtain ⟨k,rfl⟩ := even
  intro h
  have eq := cast_minus_one.mp h
  rw [pow_add] at eq
  exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨(x : ZMod w)^k,eq.symm⟩ res

/-- For the five primes congruent to 3 modulo 4, the entire repeated-prime
power divides the product of simple-prime shifts that supply w. -/
theorem power_from_simple_shifts {n z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (five : w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17839 ∨ w=22531)
    (zlo : 1500000<z) (even2 : Even (n.factorization 2)) (evenz : Even (n.factorization z))
    (s7 : 7∣n) (s223 : 223∣n) :
    w^n.factorization w ∣ ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1), (p+1) := by
  classical
  obtain ⟨pw,w2,wsq⟩ := (supp w).mp (by simp)
  have data : 15292≤w ∧ w%4=3 := by rcases five with rfl|rfl|rfl|rfl|rfl <;> decide
  have small (p : ℕ) (pr : p.Prime) (p2 : p≠2) (pd : p∣n) (lo : p<3967) :
      n.factorization p=1 := by
    have pos := pr.factorization_pos_of_dvd hn.2.ne' pd
    by_contra h
    have mem := (supp p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have h7 := small 7 (by norm_num) (by decide) s7 (by decide)
  have h223 := small 223 (by norm_num) (by decide) s223 (by decide)
  have no7 (p : ℕ) (hp : p∈n.primeFactors) (ne : p≠223) : ¬7∣1+p^n.factorization p := by
    apply distinct_source hn (by norm_num) (by decide) h7 ne hp
      (Nat.mem_primeFactors.mpr ⟨by norm_num,s223,hn.2.ne'⟩)
    rw [h223,pow_one]
    decide
  let select (p : ℕ) := n.factorization p=1 ∧ w∣p+1
  have notPay (p : ℕ) (hp : p∈n.primeFactors) (off : ¬select p) : ¬w∣1+p^n.factorization p := by
    intro pays
    by_cases h1 : n.factorization p=1
    · apply off
      exact ⟨h1,by simpa [h1,Nat.add_comm] using pays⟩
    by_cases h2 : p=2
    · subst p
      exact even_no_shift pw data.2 even2 pays
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have mem := (supp p).mpr ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl
    · exact no7 3967 hp (by decide) (base_shift_seven five pays)
    · exact even_no_shift pw data.2 evenz pays
    · have powD := dvd_pow_self p pos.ne'
      have one : p∣1 := (Nat.dvd_add_left powD).mp pays
      exact pw.not_dvd_one one
  let shift := fun p => 1+p^n.factorization p
  have cop : Nat.Coprime (w^n.factorization w) (∏ p ∈ n.primeFactors.filter (fun p => ¬select p), shift p) := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨mem,off⟩ := Finset.mem_filter.mp hp
    exact pw.coprime_iff_not_dvd.mpr (notPay p mem off)
  have div : w^n.factorization w ∣ ∏ p ∈ n.primeFactors, shift p := by
    rw [show (∏ p ∈ n.primeFactors, shift p) = 2*n from prod_eq_two_mul hn]
    exact ((pw.pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl).trans (dvd_mul_left _ _)
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors select shift] at div
  have take := cop.dvd_of_dvd_mul_right div
  convert take using 1
  apply Finset.prod_congr rfl
  intro p h
  obtain ⟨_,hpp⟩ := Finset.mem_filter.mp h
  simp only [shift,hpp.1,pow_one,Nat.add_comm]

/-- None of the four seeds in Neon's proposed small Fermat-index cases can
supply 7933 on the mixed nonsupplier branch. -/
theorem fermat_seed_exclusions {n z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (wlo : 15292≤w) (even : Even (n.factorization z)) (not4 : ¬4∣n.factorization z)
    (supply : 7933∣1+z^n.factorization z) (s5 : 5∣n) (s19 : 19∣n) :
    z ∉ ([67280421310721,59649589127497217,1238926361552897,45592577] : List ℕ) := by
  intro mem
  have twoCases : mpow 7933 12 z 3966=1 ∨ z%5=2 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> decide +kernel
  rcases twoCases with cycle|z5
  · have h := mpow_cast (m:=7933) 12 z 3966 (by decide)
    rw [cycle] at h
    have hz : (z : ZMod 7933)^3966=1 := by simpa using h.symm
    obtain ⟨j,hj⟩ := even
    have pr : (z : ZMod 7933)^(n.factorization z*1983)=1 := by
      rw [show n.factorization z*1983=3966*j by omega,pow_mul,hz,one_pow]
    rw [pow_mul,cast_minus_one.mp supply,show (-1 : ZMod 7933)^1983 = -1 by norm_num] at pr
    exact (by decide : (-1 : ZMod 7933) ≠ 1) pr
  · have large : 3967<z := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> decide
    have exp : n.factorization z=4*(n.factorization z/4)+2 := by
      obtain ⟨j,hj⟩ := even
      clear * - hj not4
      omega
    have zcast : (z : ZMod 5)=2 := by rw [←ZMod.natCast_mod z 5,z5]; decide
    have pays : 5∣1+z^n.factorization z := by
      apply cast_minus_one.mpr
      conv_lhs => rw [zcast,exp,pow_add,pow_mul,show (2 : ZMod 5)^4=1 by decide,one_pow,one_mul]
      decide
    obtain ⟨p,_,sq⟩ := (supp z).mp (by simp)
    have zm := Nat.mem_primeFactors.mpr ⟨p,(dvd_pow_self z (by decide : 2≠0)).trans sq,hn.2.ne'⟩
    have simple (q : ℕ) (pq : q.Prime) (q2 : q≠2) (qn : q∣n) (ql : q<3967) : n.factorization q=1 := by
      have pos := pq.factorization_pos_of_dvd hn.2.ne' qn
      by_contra h
      have inside := (supp q).mpr ⟨pq,q2,(pq.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - pos h; omega)⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at inside
      clear * - inside ql large wlo
      omega
    have v5 := simple 5 (by norm_num) (by decide) s5 (by decide)
    have v19 := simple 19 (by norm_num) (by decide) s19 (by decide)
    exact distinct_source hn (by norm_num) (by decide) v5 (by clear * - large; omega : z≠19) zm
      (Nat.mem_primeFactors.mpr ⟨by norm_num,s19,hn.2.ne'⟩) (by rw [v19,pow_one]; decide) pays

/-- The five values of w congruent to 3 modulo 4 must receive at least
the listed power from simple-prime shifts. -/
theorem guaranteed_simple_power {n a z w k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (fiveCases : w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17839 ∨ w=22531)
    (row : (w,k)∈bounds) (zlo : 1500000<z) (z3 : z%3=2) (ha : 64∣a) (seed : z∣2^a+1)
    (even2 : Even (n.factorization 2)) (evenz : Even (n.factorization z))
    (s3 : 3∣n) (s5 : 5∣n) (s7 : 7∣n) (s19 : 19∣n)
    (s223 : 223∣n) (s607 : 607∣n) (no433 : ¬433∣n)
    (low : ∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) :
    w^(2^k) ∣ ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1), (p+1) := by
  have wlo : 15292≤w := by rcases fiveCases with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨pr,_,sq⟩ := (supp w).mp (by simp)
  have pos := pr.factorization_pos_of_dvd hn.2.ne' ((dvd_pow_self w (by decide : 2≠0)).trans sq)
  have div := valuation_bound row (valuation_exclusions hn supp zlo z3 ha seed wlo s3 s5 s7 s19 s223 s607 no433 low)
  exact (pow_dvd_pow w (Nat.le_of_dvd pos div)).trans (power_from_simple_shifts hn supp fiveCases zlo even2 evenz s7 s223)

end MixedSevenValuations



namespace MixedSevenFermat

private def residue (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | s+1 => let t := residue q s; t*t%q

private theorem residue_cast (q s : ℕ) : (residue q s : ZMod q)=(2 : ZMod q)^(2^s) := by
  induction s with
  | zero => simp [residue]
  | succ s ih => rw [residue,ZMod.natCast_mod,Nat.cast_mul,ih,pow_succ (2 : ℕ),pow_mul,pow_two]

private def step (s : ℕ) := 2^(s+2)
private def first (s : ℕ) := if s%2=0 then 1 else 2
private def candidate (s i : ℕ) := (3*i+first s)*step s+1
private def blocks (s : ℕ) := 4294967296/(384*step s)+1
private def possible (q : ℕ) : Prop := q=13631489 ∨ q=167772161
private instance (q : ℕ) : Decidable (possible q) := by unfold possible; infer_instance
private def test (s i : ℕ) : Bool :=
  let q := candidate s i
  decide (4294967296<q ∨ residue q s ≠ q-1 ∨ possible q)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row14 : ∀ b : Fin (blocks 14), ∀ i : Fin 128, test 14 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row15 : ∀ b : Fin (blocks 15), ∀ i : Fin 128, test 15 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row16 : ∀ b : Fin (blocks 16), ∀ i : Fin 128, test 16 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row17 : ∀ b : Fin (blocks 17), ∀ i : Fin 128, test 17 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row18 : ∀ b : Fin (blocks 18), ∀ i : Fin 128, test 18 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row19 : ∀ b : Fin (blocks 19), ∀ i : Fin 128, test 19 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row20 : ∀ b : Fin (blocks 20), ∀ i : Fin 128, test 20 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row21 : ∀ b : Fin (blocks 21), ∀ i : Fin 128, test 21 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row22 : ∀ b : Fin (blocks 22), ∀ i : Fin 128, test 22 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row23 : ∀ b : Fin (blocks 23), ∀ i : Fin 128, test 23 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row24 : ∀ b : Fin (blocks 24), ∀ i : Fin 128, test 24 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row25 : ∀ b : Fin (blocks 25), ∀ i : Fin 128, test 25 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row26 : ∀ b : Fin (blocks 26), ∀ i : Fin 128, test 26 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row27 : ∀ b : Fin (blocks 27), ∀ i : Fin 128, test 27 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row28 : ∀ b : Fin (blocks 28), ∀ i : Fin 128, test 28 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row29 : ∀ b : Fin (blocks 29), ∀ i : Fin 128, test 29 (128*b.val+i.val)=true := by
  decide +kernel

private theorem row_checked {s : ℕ} (lo : 14 ≤ s) (hi : s < 30) :
    ∀ b : Fin (blocks s), ∀ i : Fin 128, test s (128*b.val+i.val)=true := by
  interval_cases s
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29

private theorem locate {s z k : ℕ} (lo : 14 ≤ s) (hi : s < 30) (bound : z≤4294967296)
    (mod3 : z%3=2) (eq : z=k*2^(s+2)+1) :
    z=candidate s (k/3) ∧ (k/3)/128<blocks s := by
  have tab : first s=step s%3 := by interval_cases s <;> decide
  have small (a b : Fin 3) : (a.val*b.val+1)%3=2 → a.val=b.val := by
    revert a b
    decide
  have f : (k%3*(step s%3)+1)%3=2 := by
    change z=k*step s+1 at eq
    calc
      _ = ((k*step s)%3+1)%3 := by rw [Nat.mul_mod k (step s) 3,Nat.mod_add_mod]
      _ = (k*step s+1)%3 := by simp [Nat.add_mod]
      _ = 2 := eq ▸ mod3
  have kr := small ⟨k%3,Nat.mod_lt _ (by decide)⟩ ⟨step s%3,Nat.mod_lt _ (by decide)⟩ f
  constructor
  · change z=(3*(k/3)+first s)*step s+1
    rw [tab,←show k%3=step s%3 from kr,Nat.add_comm (3*(k/3)),Nat.mod_add_div]
    exact eq
  · unfold blocks
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by unfold step; positivity)).mpr
    have lim := (Nat.mul_le_mul_right 3 (Nat.div_mul_le_self (k/3) 128)).trans (Nat.div_mul_le_self k 3)
    have maxk : k*step s≤4294967296 := by change z=k*step s+1 at eq; omega
    calc
      _ = ((k/3/128*128)*3)*step s := by ring
      _ ≤ k*step s := Nat.mul_le_mul_right _ lim
      _ ≤ _ := maxk

/-- A prime congruent to 2 modulo 3 that divides F_s for s ≥ 14 either
exceeds 2^32 or is one of two explicit exceptions. -/
theorem divisor_fork {s z : ℕ} (lo : 14 ≤ s) (pr : z.Prime) (mod3 : z%3=2)
    (div : z∣Nat.fermatNumber s) : 4294967296<z ∨ z=13631489 ∨ z=167772161 := by
  by_cases bound : 4294967296<z
  · exact Or.inl bound
  have small := Nat.le_of_not_gt bound
  obtain ⟨k,eq⟩ := Nat.fermat_primeFactors_one_lt s z (by omega) pr div
  have kpos : 0<k := by
    by_contra! h
    have t : k=0 := by omega
    simp [t] at eq
    exact pr.ne_one eq
  have hi : s < 30 := by
    by_contra! big
    have hstep : 2^32 ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have prod := Nat.le_mul_of_pos_left (2^(s+2)) kpos
    omega
  obtain ⟨form,boundI⟩ := locate lo hi small mod3 eq
  have flag := row_checked lo hi ⟨(k/3)/128,boundI⟩ ⟨(k/3)%128,Nat.mod_lt _ (by decide)⟩
  change test s (128*((k/3)/128)+(k/3)%128)=true at flag
  rw [Nat.add_comm, Nat.mod_add_div] at flag
  unfold test at flag
  rw [←form,decide_eq_true_eq] at flag
  apply Or.inr
  rcases flag with high|ne|result
  · omega
  · exfalso
    apply ne
    have odd := pr.two_le
    have cast : ((2 : ZMod z)^(2^s)) = -1 := by
      have h := (ZMod.natCast_eq_zero_iff _ z).mpr div
      unfold Nat.fermatNumber at h
      push_cast at h
      linear_combination h
    have nc := (residue_cast z s).trans cast
    have neg : (((z-1 : ℕ) : ZMod z)) = -1 := by
      rw [Nat.cast_sub pr.one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub]
    have vv := congrArg ZMod.val (nc.trans neg.symm)
    have less : residue z s<z := by cases s <;> exact Nat.mod_lt _ pr.pos
    have sub : z-1<z := Nat.sub_lt pr.pos (by decide)
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt less,Nat.mod_eq_of_lt sub] using vv
  · exact result

end MixedSevenFermat

namespace MixedSevenFermat

open MixedSevenValuations

private theorem mod_factor (xs : List ℕ) (h : xs.prod%3=2) : ∃ q∈xs, q%3=2 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x%3=2
    · exact ⟨x,List.mem_cons_self,hx⟩
    have small (i j : Fin 3) (eq : (i.val*j.val)%3=2) (ne : i.val≠2) : j.val=2 := by
      revert i j
      decide
    rw [List.prod_cons,Nat.mul_mod] at h
    obtain ⟨q,hq,hres⟩ := ih (small ⟨x%3,Nat.mod_lt _ (by decide)⟩
      ⟨xs.prod%3,Nat.mod_lt _ (by decide)⟩ h hx)
    exact ⟨q,List.mem_cons_of_mem _ hq,hres⟩

private theorem fermat_factor_two {s : ℕ} (large : 6 ≤ s) :
    ∃ q, q.Prime ∧ q ∣ Nat.fermatNumber s ∧ q%3=2 := by
  have exp : 2^s=2*2^(s-1) := by
    rw [←pow_succ']; congr 1; omega
  have cyc : (2^2 : ℕ) ≡ 1 [MOD 3] := by decide
  have mod : Nat.fermatNumber s%3=2 := by
    have t := cyc.pow (2^(s-1))
    change (2^2)^(2^(s-1))%3=1^(2^(s-1))%3 at t
    rw [Nat.fermatNumber,exp,pow_mul,Nat.add_mod,t,one_pow]
    decide
  have nz : Nat.fermatNumber s≠0 := by exact Nat.succ_ne_zero _
  have eq := Nat.prod_primeFactorsList nz
  obtain ⟨q,h,hmod⟩ := mod_factor (Nat.fermatNumber s).primeFactorsList (by rwa [eq])
  exact ⟨q,Nat.prime_of_mem_primeFactorsList h,Nat.dvd_of_mem_primeFactorsList h,hmod⟩

/-- For a positive multiple a of 64, write a as 2^s times an odd integer. The
2-mod-3 seed z is the only possible 2-mod-3 prime divisor of F_s. -/
theorem fermat_support {n a z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (base2 : a=n.factorization 2) (pos : 0<a) (ha : 64∣a) (w3 : w%3=1)
    (zlo : 5<z) (wlo : 15292≤w) (three : 3∣n) (five : 5∣n) :
    ∃ s, 6 ≤ s ∧ 2^s∣a ∧ z∣Nat.fermatNumber s ∧
      ∀ q, q.Prime → q∣Nat.fermatNumber s → q%3=2 → q=z := by
  obtain ⟨b,hb⟩ := ha
  have bn : b≠0 := by omega
  obtain ⟨u,m,odd,hm⟩ := Nat.exists_eq_two_pow_mul_odd bn
  let s := u+6
  have large : 6 ≤ s := by dsimp [s]; omega
  have exp : a=2^s*m := by rw [hb,hm]; dsimp [s]; rw [pow_add]; ring
  have div : Nat.fermatNumber s ∣ 1+2^a := by
    simpa only [Nat.fermatNumber,exp,pow_mul,one_pow,Nat.add_comm 1] using
      odd.nat_add_dvd_pow_add_pow (2^(2^s)) 1
  have pos2 : 0<n.factorization 2 := base2 ▸ pos
  have td : 2^1∣n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr pos2
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by simpa using td,hn.2.ne'⟩
  have fd : Nat.fermatNumber s∣2*n := div.trans (by simpa only [base2] using component hn two)
  have simple {r : ℕ} (hr : r.Prime) (rd : r∣n) (r2 : r≠2)
      (out : r∉({3967,z,w} : Finset ℕ)) : n.factorization r=1 := by
    have posr := hr.factorization_pos_of_dvd hn.2.ne' rd
    by_contra h
    exact out ((supp r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - h posr; omega)⟩)
  have v3 := simple (r:=3) (by norm_num) three (by decide)
    (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - wlo zlo; omega)
  have v5 := simple (r:=5) (by norm_num) five (by decide)
    (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - wlo zlo; omega)
  have unique (q : ℕ) (hq : q.Prime) (qd : q∣Nat.fermatNumber s) (q3 : q%3=2) : q=z := by
    obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt s q (by omega) hq qd
    have kp : 0<k := by
      by_contra! h
      have hzero : k=0 := by omega
      simp [hzero] at hk
      exact hq.ne_one hk
    have minpow : 2^8 ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have kbound := Nat.le_mul_of_pos_left (2^(s+2)) kp
    have qlarge : 256<q := by clear * - hk minpow kbound; omega
    have qn := ((Nat.coprime_primes hq Nat.prime_two).mpr (by clear * - qlarge; omega)).dvd_of_dvd_mul_left (qd.trans fd)
    by_contra ne
    have vq := simple hq qn (by clear * - qlarge; omega)
      (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - q3 w3 ne; omega)
    apply distinct_source hn (by norm_num) (by decide) v3 (by clear * - qlarge; omega : q≠5)
      (Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩) (Nat.mem_primeFactors.mpr ⟨by norm_num,five,hn.2.ne'⟩)
      (by rw [v5,pow_one]; decide)
    rw [vq,pow_one]
    clear * - q3
    omega
  obtain ⟨q,hq,qd,q3⟩ := fermat_factor_two large
  exact ⟨s,large,⟨m,exp⟩,unique q hq qd q3 ▸ qd,unique⟩

end MixedSevenFermat

namespace MixedSevenFermat.Low

open MixedSevenValuations (mpow mpow_cast cast_minus_one component distinct_source)

private def primeTable : List (ℕ × ℕ × List ℕ) :=
  [(2,0,[]),
   (3,0,[]),
   (5,0,[]),
   (7,0,[]),
   (11,0,[]),
   (13,0,[]),
   (17,0,[]),
   (19,0,[]),
   (31,0,[]),
   (37,0,[]),
   (43,0,[]),
   (47,0,[]),
   (53,0,[]),
   (89,0,[]),
   (103,5,[2,3,17]),
   (137,3,[2,2,2,17]),
   (157,5,[2,2,3,13]),
   (173,2,[2,2,43]),
   (179,2,[2,89]),
   (181,2,[2,2,3,3,5]),
   (347,2,[2,173]),
   (359,7,[2,179]),
   (373,2,[2,2,3,31]),
   (449,3,[2,2,2,2,2,2,7]),
   (719,11,[2,359]),
   (823,3,[2,3,137]),
   (1217,3,[2,2,2,2,2,2,19]),
   (2791,6,[2,3,3,5,31]),
   (11131,2,[2,3,5,7,53]),
   (16657,5,[2,2,2,2,3,347]),
   (16747,2,[2,3,2791]),
   (52673,3,[2,2,2,2,2,2,823]),
   (114689,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,7]),
   (166571,2,[2,5,16657]),
   (752107,2,[2,3,103,1217]),
   (974849,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,7,17]),
   (1896229,2,[2,2,3,3,52673]),
   (2424833,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,37]),
   (2998279,3,[2,3,3,166571]),
   (45592577,3,[2,2,2,2,2,2,2,2,2,2,2,2,11131]),
   (3853149761,6,[2,2,2,2,2,2,5,719,16747]),
   (18533742247,6,[2,3,3,3,181,1896229]),
   (2710954639361,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,11,752107]),
   (67280421310721,3,[2,2,2,2,2,2,2,2,5,47,373,2998279]),
   (116503103764643,2,[2,7,449,18533742247]),
   (1238926361552897,3,[2,2,2,2,2,2,2,2,2,2,2,157,3853149761]),
   (59649589127497217,3,[2,2,2,2,2,2,2,2,2,116503103764643])]
private abbrev PrimeEntry := ℕ × ℕ × List ℕ
private def recordedPrimes := primeTable.map Prod.fst

private def primeEntryOK (row : PrimeEntry) : Prop :=
  let p := row.1
  let g := row.2.1
  let fs := row.2.2
  if p≤100 then p.Prime else
    p-1<2^56 ∧ fs.prod=p-1 ∧ mpow p 56 g (p-1)=1 ∧
    ∀ f ∈ fs, f<p ∧ f∈recordedPrimes ∧ mpow p 56 g ((p-1)/f)%p ≠ 1%p

private instance (row : PrimeEntry) : Decidable (primeEntryOK row) := by
  unfold primeEntryOK; dsimp only; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem primes_checked : ∀ t ∈ primeTable, primeEntryOK t := by decide +kernel

theorem prime_from_table (p : ℕ) (mem : p∈recordedPrimes) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨⟨x,g,fs⟩,row,eq⟩ := List.mem_map.mp mem
    change x=p at eq
    subst x
    have valid := primes_checked _ row
    unfold primeEntryOK at valid
    dsimp only at valid
    split_ifs at valid with small
    · exact valid
    obtain ⟨lim,fac,one,less⟩ := valid
    apply lucas_primality p (g : ZMod p)
    · have calc₁ := mpow_cast (m:=p) 56 g (p-1) lim
      rw [one] at calc₁
      simpa using calc₁.symm
    · intro f hf hd eq
      rw [←fac] at hd
      obtain ⟨v,hv,fv⟩ := hf.prime.dvd_prod_iff.mp hd
      obtain ⟨lt,member,ne⟩ := less v hv
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hf (ih v lt member)).mp fv
      have le := Nat.div_le_self (p-1) f
      have val := mpow_cast (m:=p) 56 g ((p-1)/f) (by omega)
      rw [eq] at val
      apply ne
      simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val val

private def witnesses : List (ℕ × ℕ) := [(6,67280421310721), (7,59649589127497217), (8,1238926361552897), (9,2424833), (10,45592577), (11,974849), (12,114689), (13,2710954639361)]
private theorem checked : ∀ row∈witnesses, row.2∈recordedPrimes ∧ row.2%3=2 ∧
    3967<row.2 ∧ 2^row.1<16384 ∧ mpow row.2 14 2 (2^row.1)=row.2-1 ∧
    (mpow 7933 12 row.2 3966=1 ∨ row.2%5=2 ∨ row.2%5=3) := by decide +kernel

private theorem at_index {s : ℕ} (lo : 6 ≤ s) (hi : s < 14) : ∃ q, (s,q)∈witnesses := by
  interval_cases s <;> first
  | exact ⟨67280421310721, by decide⟩
  | exact ⟨59649589127497217, by decide⟩
  | exact ⟨1238926361552897, by decide⟩
  | exact ⟨2424833, by decide⟩
  | exact ⟨45592577, by decide⟩
  | exact ⟨974849, by decide⟩
  | exact ⟨114689, by decide⟩
  | exact ⟨2710954639361, by decide⟩


theorem index_ge_14 {n z w s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ p, p∈({3967,z,w} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wlo : 15292≤w) (even : Even (n.factorization z)) (not4 : ¬4∣n.factorization z)
    (supply : 7933∣1+z^n.factorization z) (s5 : 5∣n) (s19 : 19∣n)
    (lo : 6 ≤ s) (forced : ∀ q, q.Prime → q∣Nat.fermatNumber s → q%3=2 → q=z) :
    14 ≤ s := by
  by_contra! hi
  obtain ⟨q,r⟩ := at_index lo hi
  obtain ⟨mem,q3,large,lim,val,blocked⟩ := checked (s,q) r
  have pq := prime_from_table q mem
  have res := mpow_cast (m:=q) 14 2 (2^s) lim
  rw [val,Nat.cast_sub pq.one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub] at res
  have qf : q∣Nat.fermatNumber s := by
    rw [Nat.fermatNumber,Nat.add_comm]
    exact cast_minus_one.mpr res.symm
  obtain rfl := forced q pq qf q3
  rcases blocked with h|h
  · have c := mpow_cast (m:=7933) 12 q 3966 (by decide)
    rw [h] at c
    have cyc : (q : ZMod 7933)^3966=1 := by simpa using c.symm
    obtain ⟨j,hj⟩ := even
    have x : (q : ZMod 7933)^(n.factorization q*1983)=1 := by
      rw [show n.factorization q*1983=3966*j by clear * - hj; omega,pow_mul,cyc,one_pow]
    rw [pow_mul,cast_minus_one.mp supply,show (-1 : ZMod 7933)^1983=-1 by norm_num] at x
    exact (by decide : (-1 : ZMod 7933)≠1) x
  · have sq : (q : ZMod 5)^2=-1 := by
      rw [←ZMod.natCast_mod q 5]
      rcases h with h|h <;> rw [h] <;> decide
    have ef : n.factorization q=2*(2*(n.factorization q/4)+1) := by
      obtain ⟨j,hj⟩ := even
      clear * - hj not4
      omega
    have pay : 5∣1+q^n.factorization q := by
      apply cast_minus_one.mpr
      rw [ef,pow_mul,sq]
      exact (show Odd (2*(n.factorization q/4)+1) from ⟨_,rfl⟩).neg_one_pow
    obtain ⟨_,_,qs⟩ := (supp q).mp (by simp)
    have qm := Nat.mem_primeFactors.mpr ⟨pq,(dvd_pow_self _ (by decide : 2≠0)).trans qs,hn.2.ne'⟩
    have simple {p : ℕ} (pr : p.Prime) (d : p∣n) (p2 : p≠2) (sm : p<3967) : n.factorization p=1 := by
      have pos := pr.factorization_pos_of_dvd hn.2.ne' d
      by_contra h
      have ins := (supp p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - h pos; omega)⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at ins
      clear * - sm large wlo ins
      omega
    have f5 := simple (p:=5) (by norm_num) s5 (by decide) (by decide)
    have f19 := simple (p:=19) (by norm_num) s19 (by decide) (by decide)
    exact distinct_source hn (by norm_num) (by decide) f5 (by clear * - large; omega : q≠19) qm
      (Nat.mem_primeFactors.mpr ⟨by norm_num,s19,hn.2.ne'⟩) (by rw [f19,pow_one]; decide) pay

end MixedSevenFermat.Low

namespace MixedSevenFermat

open MixedSevenValuations

private theorem prime6924641 : Nat.Prime 6924641 := by norm_num

set_option maxHeartbeats 1200000 in
theorem exceptions_excluded {n z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (wlo : 15292≤w) (whi : w≤31237) (even : Even (n.factorization z)) (not4 : ¬4∣n.factorization z)
    (supply : 7933∣1+z^n.factorization z) (three : 3∣n) (five : 5∣n) :
    ¬(z=13631489 ∨ z=167772161) := by
  rintro (rfl|rfl)
  · obtain ⟨pr,_,sq⟩ := (supp 13631489).mp (by simp)
    have zm := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self _ (by decide : 2≠0)).trans sq,hn.2.ne'⟩
    have eform : n.factorization 13631489 = 2*(2*(n.factorization 13631489/4)+1) := by
      obtain ⟨j,hj⟩ := even
      clear * - hj not4
      omega
    have pays : 6924641∣1+13631489^n.factorization 13631489 := by
      apply cast_minus_one.mpr
      rw [eform,pow_mul,show (((13631489 : ℕ) : ZMod 6924641)^2) = -1 by decide]
      exact (show Odd (2*(n.factorization 13631489/4)+1) from ⟨_,rfl⟩).neg_one_pow
    have qr : Nat.Prime 6924641 := by exact prime6924641
    have qn := ((Nat.coprime_primes qr Nat.prime_two).mpr (by decide)).dvd_of_dvd_mul_left (pays.trans (component hn zm))
    have simple {r : ℕ} (hr : r.Prime) (rd : r∣n) (r2 : r≠2) (out : r∉({3967,13631489,w} : Finset ℕ)) :
        n.factorization r=1 := by
      have pos := hr.factorization_pos_of_dvd hn.2.ne' rd
      by_contra h
      exact out ((supp r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - h pos; omega)⟩)
    have f3 := simple (r:=3) (by norm_num) three (by decide) (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - wlo whi; omega)
    have f5 := simple (r:=5) (by norm_num) five (by decide) (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - wlo whi; omega)
    have fq := simple qr qn (by decide) (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - wlo whi; omega)
    apply distinct_source hn (by norm_num) (by decide) f3 (by decide : 6924641≠5)
      (Nat.mem_primeFactors.mpr ⟨qr,qn,hn.2.ne'⟩) (Nat.mem_primeFactors.mpr ⟨by norm_num,five,hn.2.ne'⟩)
      (by rw [f5,pow_one]; decide)
    rw [fq,pow_one]
    decide
  · have c := mpow_cast (m:=7933) 12 167772161 3966 (by decide)
    rw [show mpow 7933 12 167772161 3966=1 by decide +kernel] at c
    have cyc : ((167772161 : ℕ) : ZMod 7933)^3966=1 := by simpa using c.symm
    obtain ⟨j,hj⟩ := even
    have x : ((167772161 : ℕ) : ZMod 7933)^(n.factorization 167772161*1983)=1 := by
      rw [show n.factorization 167772161*1983=3966*j by clear * - hj; omega,pow_mul,cyc,one_pow]
    rw [pow_mul,cast_minus_one.mp supply,show (-1 : ZMod 7933)^1983=-1 by norm_num] at x
    exact (by decide : (-1 : ZMod 7933)≠1) x
end MixedSevenFermat

namespace MixedSevenFermat
/-- The seed supplying 7933 exceeds 2^32 and the exponent of 2 is
divisible by 2^14. The exact seven-prime list is unnecessary here. -/
theorem seed_bound {n a z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (a2 : a=n.factorization 2) (apos : 0<a) (a64 : 64∣a) (zlo : 5<z)
    (w3 : w%3=1) (wlo : 15292≤w) (whi : w≤31237)
    (even : Even (n.factorization z)) (not4 : ¬4∣n.factorization z)
    (supply : 7933∣1+z^n.factorization z) (s3 : 3∣n) (s5 : 5∣n) (s19 : 19∣n) :
    16384∣a ∧ 4294967296<z := by
  obtain ⟨s,large,sd,fd,unique⟩ := fermat_support hn supp a2 apos a64 w3 zlo wlo s3 s5
  have hi := Low.index_ge_14 hn supp wlo even not4 supply s5 s19 large unique
  obtain ⟨pr,_,sq⟩ := (supp z).mp (by simp)
  have z3 : z%3=2 := by
    obtain ⟨q,pq,qf,res⟩ := fermat_factor_two large
    exact unique q pq qf res ▸ res
  have fork := divisor_fork hi pr z3 fd
  have gone := exceptions_excluded hn supp wlo whi even not4 supply s3 s5
  exact ⟨(pow_dvd_pow 2 hi).trans sd,fork.resolve_right gone⟩
end MixedSevenFermat




/- Bounds for simple-prime chains in the nonsupplier child of reduction #70834.
The step-size decomposition is Neon's, and the finite refinement combines four
generations and five first starts. -/
namespace SevenForest
private def wheel : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
private def wheelFactors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
private def possible (p : ℕ) : Bool := decide (p.gcd wheel=1)

theorem possible_of_prime {p : ℕ} (hp : p.Prime) (lo : 1000≤p) : possible p=true := by
  apply decide_eq_true
  apply hp.coprime_iff_not_dvd.mpr
  rw [show wheel=wheelFactors.prod by decide +kernel]
  intro h
  obtain ⟨v,hv,dvd⟩ := hp.prime.dvd_prod_iff.mp h
  have each : ∀ q ∈ wheelFactors, 0<q ∧ q<1000 := by decide +kernel
  obtain ⟨pos,lt⟩ := each v hv
  have := Nat.le_of_dvd pos dvd
  omega

private def multipliers : List ℕ := [2,8,32,62,74,86]
private def rate (s : ℕ) : ℚ := ((s : ℚ)+1)/s
private def geo (s : ℕ) : ℚ := ((s : ℚ)+1)/((s : ℚ)-1)
private def choices (s : ℕ) (f : ℕ → ℚ) : List ℕ → ℚ
  | [] => geo (100*s-1)
  | k::ks => let t:=k*s-1
             if possible t then max (f t) (choices s f ks) else choices s f ks

private def cap : ℕ → ℕ → ℚ
  | 0,s => geo s
  | d+1,s => min (geo s) (rate s * choices s (cap d) multipliers)

private def start (w j : ℕ) := 2*4^j*w-1
private def firstProduct (w : ℕ) : ℚ := ∏ j ∈ Finset.range 5,
    if possible (start w j) then cap 4 (start w j) else 1
private def tailFactor (w : ℕ) : ℚ := 3*(4^5*(w:ℚ))/(3*(4^5*(w:ℚ))-4)
private def wBound (w : ℕ) : ℚ := firstProduct w * tailFactor w
private def survivors : List ℕ := [15391,15619,16651,17029,17839,18121,22531]
private def admissible (w : ℕ) : Prop := possible w=true ∧ possible (2*w-1)=true ∧ w∉survivors
private instance (w : ℕ) : Decidable (admissible w) := by unfold admissible; infer_instance
private def excluded (w : ℕ) : Prop := (100015685/100000000 : ℚ)*(wBound w*(4500003/4500001)) <
    (272665146815773/272610164211712)/(100000012/100000000)
private instance (w : ℕ) : Decidable (excluded w) := by unfold excluded; infer_instance

end SevenForest


/- Cofactors and finite products along an admissible simple-prime chain. -/
namespace SevenForest
private def eligible (x : ℕ) : Prop := x.Prime ∧ 1000 ≤ x ∧ x%3=1 ∧
  ∀ r : ℕ, r.Prime → r≠2 → r∣x+1 → 31 ≤ r
private def edge (x y : ℕ) : Prop := x∣y+1 ∧ 2*x ≤ y+1
private def follows : List ℕ → ℕ → Prop
  | [],x => eligible x
  | y::ys,x => eligible x ∧ edge x y ∧ follows ys y

theorem first_eligible {xs x} (h : follows xs x) : eligible x := by
  cases xs with
  | nil => exact h
  | cons y ys => exact h.1

private def avoid : List ℕ := [5,7,11,13,17,19,23,29]
private theorem multiplier_table : ∀ j : Fin 100, j.val%2=0 → j.val%3=2 →
    (∀ r ∈ avoid, ¬r∣j.val) → j.val∈multipliers := by decide +kernel

theorem child_cases {x y : ℕ} (hx : eligible x) (hy : eligible y) (h : edge x y) :
    100*x ≤ y+1 ∨ ∃ k∈multipliers, y=k*x-1 := by
  obtain ⟨k,eq⟩ := h.1
  by_cases big : 100 ≤ k
  · exact Or.inl (by rw [eq,Nat.mul_comm x k]; exact Nat.mul_le_mul_right x big)
  right
  have x2 : x%2=1 := by have := hx.1.eq_two_or_odd; have := hx.2.1; omega
  have y2 : y%2=1 := by have := hy.1.eq_two_or_odd; have := hy.2.1; omega
  have residue (m : ℕ) (xm : x%m=1) : k%m=(y+1)%m := by rw [eq,Nat.mul_mod,xm,one_mul,Nat.mod_mod]
  have k2 : k%2=0 := (residue 2 x2).trans (by rw [Nat.add_mod,y2])
  have k3 : k%3=2 := (residue 3 hx.2.2.1).trans (by rw [Nat.add_mod,hy.2.2.1])
  have no (r : ℕ) (hr : r∈avoid) : ¬r∣k := by
    intro dk
    have data : ∀ r ∈ avoid, r.Prime ∧ r≠2 ∧ r<31 := by decide
    obtain ⟨rp,r2,rl⟩ := data r hr
    have d : r ∣ y+1 := by rw [eq]; exact dk.trans (dvd_mul_left k x)
    exact (Nat.not_le_of_lt rl) (hy.2.2.2 r rp r2 d)
  have ym := hy.2.2.1
  refine ⟨k,multiplier_table ⟨k,by omega⟩ k2 k3 no,?_⟩
  rw [Nat.mul_comm k x, ←eq]; omega

theorem geo_mono {s t : ℕ} (hs : 2 ≤ s) (st : s ≤ t) : geo t ≤ geo s := by
  have s2 : (2:ℚ) ≤ s := by exact_mod_cast hs
  have le : (s:ℚ) ≤ t := by exact_mod_cast st
  unfold geo
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [le]

theorem geo_one {s : ℕ} (hs : 2 ≤ s) : 1 ≤ geo s := by
  have s2 : (2:ℚ) ≤ s := by exact_mod_cast hs
  unfold geo
  rw [one_le_div (by linarith)]; linarith

theorem rate_one {s : ℕ} (hs : 2 ≤ s) : 1 ≤ rate s := by
  have s2 : (2:ℚ) ≤ s := by exact_mod_cast hs
  unfold rate; rw [one_le_div (by linarith)]; linarith

theorem choices_default (s : ℕ) (f : ℕ → ℚ) (ks : List ℕ) :
    geo (100*s-1) ≤ choices s f ks := by
  induction ks with
  | nil => exact le_rfl
  | cons k ks ih =>
    simp only [choices]; split <;> first | exact ih.trans (le_max_right _ _) | exact ih

theorem choices_child {s k : ℕ} {f : ℕ → ℚ} {ks : List ℕ} (h : k∈ks)
    (ok : possible (k*s-1)=true) : f (k*s-1) ≤ choices s f ks := by
  induction ks with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl|mem
    · simp only [choices,ok,if_true]; exact le_max_left _ _
    · simp only [choices]; split <;> first | exact (ih mem).trans (le_max_right _ _) | exact ih mem

theorem cap_one (d : ℕ) {s : ℕ} (hs : 2 ≤ s) : 1 ≤ cap d s := by
  cases d with
  | zero => exact geo_one hs
  | succ d =>
    exact le_min (geo_one hs) (one_le_mul_of_one_le_of_one_le (rate_one hs)
      ((geo_one (by omega : 2 ≤ 100*s-1)).trans (choices_default _ _ _)))

theorem cap_geo (d s : ℕ) : cap d s  ≤  geo s := by
  cases d with
  | zero => exact le_rfl
  | succ d => exact min_le_left _ _

private theorem prepend (s : ℕ) (xs : List ℕ) (hs : 2 ≤ s) :
    ∏ p ∈ (s::xs).toFinset, rate p  ≤  rate s * ∏ p ∈ xs.toFinset, rate p := by
  classical
  rw [List.toFinset_cons]
  by_cases mem : s∈xs.toFinset
  · rw [Finset.insert_eq_of_mem mem]
    apply le_mul_of_one_le_left _ (rate_one hs)
    exact Finset.prod_nonneg (fun p _ => by unfold rate; positivity)
  · rw [Finset.prod_insert mem]

private theorem geo_step {s : ℕ} (hs : 2 ≤ s) : rate s*geo (2*s-1)=geo s := by
  have sq : (2:ℚ) ≤ s := by exact_mod_cast hs
  unfold rate geo
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*s)]
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by linarith)]
  ring

theorem follows_geo {xs s} (ok : follows xs s) :
    ∏ p ∈ (s::xs).toFinset, rate p  ≤  geo s := by
  induction xs generalizing s with
  | nil =>
    have hs := (first_eligible ok).2.1
    have sq : (2:ℚ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
    simp only [List.toFinset_cons,List.toFinset_nil,Finset.prod_insert (Finset.notMem_empty _),Finset.prod_empty,mul_one]
    unfold rate geo
    apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  | cons y ys ih =>
    obtain ⟨hs,hstep,tail⟩ := ok
    have h2 := hs.2.1
    have step := hstep.2
    have bound := (ih tail).trans (geo_mono (by omega : 2 ≤ 2*s-1) (by omega))
    refine (prepend _ _ (by omega)).trans ?_
    exact (mul_le_mul_of_nonneg_left bound (by unfold rate; positivity)).trans_eq (geo_step (by omega))

theorem follows_cap (d : ℕ) {xs s} (ok : follows xs s) :
    ∏ p ∈ (s::xs).toFinset, rate p  ≤  cap d s := by
  induction d generalizing xs s with
  | zero => exact follows_geo ok
  | succ d ih =>
    apply le_min (follows_geo ok)
    have hs := (first_eligible ok).2.1
    have base := (geo_one (by omega : 2 ≤ 100*s-1)).trans (choices_default s (cap d) multipliers)
    cases xs with
    | nil =>
      simp only [List.toFinset_cons,List.toFinset_nil,Finset.prod_insert (Finset.notMem_empty _),Finset.prod_empty,mul_one]
      exact le_mul_of_one_le_right (by unfold rate; positivity) base
    | cons y ys =>
      obtain ⟨hs',edge',hy⟩ := ok
      apply (prepend _ _ (by omega)).trans
      apply mul_le_mul_of_nonneg_left _ (by unfold rate; positivity)
      rcases child_cases hs' (first_eligible hy) edge' with big|⟨k,mem,hk⟩
      · exact (follows_geo hy).trans ((geo_mono (by omega : 2 ≤ 100*s-1) (by omega)).trans (choices_default _ _ _))
      · have pos := possible_of_prime (first_eligible hy).1 (first_eligible hy).2.1
        exact (ih hy).trans (by rw [hk] at pos ⊢; exact choices_child mem pos)

theorem follows_of_index {s : ℕ} {xs : List ℕ}
    (mem : ∀ p ∈ s::xs, eligible p)
    (step : ∀ i, (hi : i+1<(s::xs).length) → edge ((s::xs)[i]) ((s::xs)[i+1])) :
    follows xs s := by
  induction xs generalizing s with
  | nil => exact mem s (by simp)
  | cons t ts ih =>
    exact ⟨mem s (by simp),step 0 (by simp),ih (fun p hp => mem p (List.mem_cons_of_mem _ hp))
      (fun i hi => step (i+1) (by simpa using hi))⟩

end SevenForest


/- Exhaustion of the 1-modulo-6 residue class after the proved packing cutoff. -/
namespace SevenForest
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem excluded_rows : ∀ i : Fin 2658,
    let w := 15295+6*i.val
    admissible w → excluded w := by decide +kernel

theorem seven_of_packing {w : ℕ} (hp : w.Prime) (ht : (2*w-1).Prime) (wm : w%3=1)
    (lo : 15292≤w) (hi : w≤31237)
    (packing : (272665146815773/272610164211712 : ℚ)/(100000012/100000000) ≤
      (100015685/100000000)*(wBound w*(4500003/4500001))) : w∈survivors := by
  by_contra h
  have odd := hp.eq_two_or_odd
  let i : Fin 2658 := ⟨(w-15295)/6,by omega⟩
  have form : 15295+6*i.val=w := by dsimp [i]; omega
  have row := excluded_rows i
  dsimp only at row
  rw [form] at row
  exact (not_lt_of_ge packing) (row ⟨possible_of_prime hp (by omega),possible_of_prime ht (by omega),h⟩)
end SevenForest



/- Keep the original bound outside one family of starts and the sharper
chain bound inside that family. -/
namespace SevenForest

theorem replace_fiber {U F : Finset ℕ} (sub : F⊆U) {old new : ℕ → ℚ}
    (ho : ∀ s ∈ U, 1 ≤ old s) (hn : ∀ s ∈ U, 1 ≤ new s)
    {a b c A B C : ℚ} (split : (∏ s ∈ U, old s)=a*((∏ s ∈ F,old s)*c))
    (aA : a ≤ A) (cC : c ≤ C) (bB : b ≤ B) (bound : (∏ s ∈ F,new s) ≤ b)
    (apos : 0 ≤ A) (cpos : 0 ≤ c) :
    ∏ s ∈ U, min (old s) (new s) ≤ A*(B*C) := by
  classical
  have one : 1 ≤ ∏ s ∈ F,old s := Finset.one_le_prod (fun s hs => ho s (sub hs))
  have eq : (∏ s ∈ U \ F, old s)=a*c := by
    apply mul_right_cancel₀ (lt_of_lt_of_le zero_lt_one one).ne'
    rw [Finset.prod_sdiff sub,split]
    ring
  have small : ∀ s∈U, 0 ≤ min (old s) (new s) := fun s hs => le_min
    (zero_le_one.trans (ho s hs)) (zero_le_one.trans (hn s hs))
  have outer := Finset.prod_le_prod (s:=U \ F)
    (fun s hs => small s (Finset.mem_sdiff.mp hs).1) (fun s _ => min_le_left (old s) (new s))
  have inner := Finset.prod_le_prod (s:=F)
    (fun s hs => small s (sub hs)) (fun s _ => min_le_right (old s) (new s))
  rw [eq] at outer
  have first := outer.trans (mul_le_mul aA cC cpos apos)
  have second := inner.trans (bound.trans bB)
  rw [←Finset.prod_sdiff sub (f:=fun s => min (old s) (new s))]
  have result := mul_le_mul first second
      (Finset.prod_nonneg (fun s hs => small s (sub hs))) (mul_nonneg apos (cpos.trans cC))
  exact result.trans_eq (by ring)

end SevenForest


/- The first five powers of four can be checked individually. The rest
form another factor-four fiber starting at 4^5 times the original root. -/
namespace SevenForest
open MixedSupplierPacking

theorem start_large {w : ℕ} (hw : 1000 ≤ w) (j : ℕ) : 1000 ≤ start w j := by
  have p : 1 ≤ 4^j := Nat.one_le_pow _ _ (by decide)
  have hmul := Nat.mul_le_mul_right w (show 2 ≤ 2*4^j by omega)
  unfold start
  omega

theorem one_tail {w : ℕ} (hw : 2 ≤ w) : 1 ≤ tailFactor w := by
  have q : (2:ℚ) ≤ w := by exact_mod_cast hw
  unfold tailFactor
  rw [one_le_div (by norm_num; linarith)]; linarith

theorem one_bound {w : ℕ} (hw : 1000 ≤ w) : 1 ≤ wBound w := by
  apply one_le_mul_of_one_le_of_one_le _ (one_tail (by omega))
  apply Finset.one_le_prod
  intro j _
  split
  · exact cap_one _ ((by decide : 2 ≤ 1000).trans (start_large hw j))
  · exact le_rfl

theorem fiber {F : Finset ℕ} {w : ℕ} (hw : 1000 ≤ w)
    (hs : ∀ s ∈ F, s.Prime ∧ 1000 ≤ s)
    (forms : ∀ s ∈ F, ∃ j : ℕ, s+1=2*4^j*w) :
    ∏ s ∈ F, cap 4 s ≤ wBound w := by
  classical
  let idx (s : ℕ) := if h : ∃ j : ℕ, s+1=2*4^j*w then Classical.choose h else 0
  have form (s : ℕ) (mem : s ∈ F) : s+1=2*4^(idx s)*w := by
    have h := forms s mem
    simpa [idx,h] using Classical.choose_spec h
  let small := F.filter (fun s => idx s<5)
  let rest := F \ small
  have smsub : small ⊆ F := Finset.filter_subset _ _
  have le₁ : ∏ s ∈ small, cap 4 s ≤ firstProduct w := by
    apply prod_le_prod_range_of_inj (g:=idx)
    · exact fun s mem => (Finset.mem_filter.mp mem).2
    · intro a ha b hb same
      have h1 := form a (smsub ha)
      have h2 := form b (smsub hb)
      rw [same] at h1
      omega
    · intro s h
      have heq : start w (idx s)=s := by unfold start; have := form s (smsub h); omega
      have hsp := hs s (smsub h)
      rw [heq,if_pos (possible_of_prime hsp.1 hsp.2)]
    · exact fun s h => zero_le_one.trans (cap_one _ ((by decide : 2 ≤ 1000).trans (hs s (smsub h)).2))
    · intro j _
      split
      · exact cap_one _ ((by decide : 2 ≤ 1000).trans (start_large hw j))
      · exact le_rfl
  have le₂ : ∏ s ∈ rest, cap 4 s ≤ tailFactor w := by
    have base := factor4_fiber_bound (F:=rest) (z0:=4^5*w) (by norm_num; omega) (by
      intro s mem
      obtain ⟨hsF,hsN⟩ := Finset.mem_sdiff.mp mem
      have j5 : 5 ≤ idx s := by
        by_contra! no
        exact hsN (Finset.mem_filter.mpr ⟨hsF,no⟩)
      have h := form s hsF
      refine ⟨idx s-5,?_⟩
      conv_lhs => rw [h]
      have eq := Nat.sub_add_cancel j5
      conv_lhs => rw [← eq]
      rw [pow_add]; ring)
    refine (Finset.prod_le_prod (fun s h => zero_le_one.trans (cap_one 4
      ((by decide : 2 ≤ 1000).trans (hs s (Finset.mem_sdiff.mp h).1).2))) (fun s _ => cap_geo 4 s)).trans ?_
    simpa only [geo,tailFactor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using base
  have eq := Finset.prod_sdiff smsub (f:=cap 4)
  rw [←eq,mul_comm]
  exact mul_le_mul le₁ le₂ (Finset.prod_nonneg (fun s h => zero_le_one.trans (cap_one _
    ((by decide : 2 ≤ 1000).trans (hs s (Finset.mem_sdiff.mp h).1).2)))) (by
      unfold firstProduct
      apply Finset.prod_nonneg
      intro j _
      split
      · exact zero_le_one.trans (cap_one _ ((by decide : 2 ≤ 1000).trans (start_large hw j)))
      · norm_num)

end SevenForest



/- Separate the supplying seed from the other repeated prime. -/
namespace SevenForest
open MixedSupplierPacking

theorem two_fibers {z w : ℕ} {F : Finset ℕ}
    (zlo : 1500000<z) (wlo : 15292 ≤ w) (z3 : z%3=2) (w3 : w%3=1)
    (basic : ∀ s ∈ F, s.Prime ∧ 4959 ≤ s ∧ s%3=1)
    (roots : ∀ s ∈ F, ordCompl[2] (s+1)=z ∨ ordCompl[2] (s+1)=w) :
    ∏ s ∈ F, cap 4 s ≤ wBound w * (4500003/4500001) := by
  classical
  let Z := F.filter (fun s => ordCompl[2] (s+1)=z)
  have sub : Z⊆F := Finset.filter_subset _ _
  have small : ∏ s ∈ F \ Z, cap 4 s ≤ wBound w := by
    apply fiber (by omega)
    · intro s h
      obtain ⟨hp,lo,_⟩ := basic s (Finset.mem_sdiff.mp h).1
      exact ⟨hp,by omega⟩
    · intro s h
      obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp h
      have root := (roots s inside).resolve_left (fun eq => out (Finset.mem_filter.mpr ⟨inside,eq⟩))
      obtain ⟨t,ht⟩ := odd_pow_mul_ge (basic s inside).2.2 w3 root
      exact ⟨t,by rw [ht,pow_succ',pow_mul]; norm_num⟩
  have big : ∏ s ∈ Z, cap 4 s ≤ (4500003/4500001 : ℚ) := by
    have bound := factor4_fiber_bound (F:=Z) (z0:=2*z) (by omega) (by
      intro s h
      obtain ⟨mem,hoc⟩ := Finset.mem_filter.mp h
      obtain ⟨hp,lo,mod⟩ := basic s mem
      have hpow : s+1=2^(s+1).factorization 2*z := by
        have e := Nat.ordProj_mul_ordCompl_eq_self (s+1) 2
        rw [hoc] at e
        exact e.symm
      obtain ⟨t,ht⟩ := even_exp_of_mod_three mod z3 hpow
      have two : 2∣s+1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); exact ⟨k+1,by omega⟩
      have he := Nat.prime_two.factorization_pos_of_dvd (by omega : s+1≠0) two
      refine ⟨t-1,?_⟩
      rw [hpow,ht,show t+t=2*(t-1)+2 by omega,pow_add,pow_mul]
      norm_num
      ring)
    refine (Finset.prod_le_prod (fun s h => zero_le_one.trans (cap_one 4
      (le_trans (by norm_num) (basic s (sub h)).2.1))) (fun s _ => cap_geo 4 s)).trans (bound.trans ?_)
    push_cast
    have zq : (1500001:ℚ) ≤ z := by exact_mod_cast zlo
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith only [zq]
  rw [←Finset.prod_sdiff sub (f:=cap 4)]
  exact mul_le_mul small big (Finset.prod_nonneg fun s h => zero_le_one.trans (
    cap_one 4 (le_trans (by norm_num) (basic s (sub h)).2.1))) (zero_le_one.trans (one_bound (by omega)))

end SevenForest


/- Neon's base-factor packing with the certified child-chain bound from SevenForest. -/
namespace SevenForest
open MixedSupplierPacking
lemma forest_cap_bound_seven (no31 : Bool) {P : Finset ℕ}
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_no31_child : no31 = true → ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r)
    (hP_uniq : ∀ q ∈ P, ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q ∈ P, ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1), min (capFn no31 s) (cap 4 s) := by
  classical
  refine forest_prod_le_refined
    (fun p hp => let h := hP_prop p hp; ⟨h.1, le_trans (by norm_num) h.2.1⟩)
    hP_uniq
    (fun s hs => le_min (capFn_ge_one no31 (le_trans (by norm_num) (hP_prop s hs).2.1))
      (cap_one 4 (le_trans (by norm_num) (hP_prop s hs).2.1))) ?_
  intro L hL hmemL hstepL
  have hverified : ∏ p ∈ L.toFinset, ((p:ℚ)+1)/p ≤ cap 4 (L[0]'(List.length_pos_of_ne_nil hL)) := by
    cases L with
    | nil => exact (hL rfl).elim
    | cons x xs =>
      have mem (p : ℕ) (hp : p∈x::xs) : eligible p :=
        let h := hP_prop p (hmemL p hp)
        ⟨h.1,le_trans (by norm_num) h.2.1,h.2.2.1,hP_odd31 p (hmemL p hp)⟩
      exact follows_cap 4 (follows_of_index mem hstepL)
  refine le_min ?_ hverified
  set x := L[0]'(List.length_pos_of_ne_nil hL)
  have hxP : x ∈ P := hmemL x (List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => le_trans (by norm_num) (hP_prop y (hmemL y hy)).2.1
  have hdbl : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1 := fun i hi => (hstepL i hi).2
  by_cases h0 : x = 16381
  · cases no31 with
    | true =>
      have href := chain_prod_le_refined hL (c_lb := 7305925) (by norm_num) hge3 hdbl (fun hlen => by
        have hcP := hmemL _ (List.getElem_mem hlen)
        have hcI := hP_prop _ hcP
        have hd : 16381 ∣ L[1]'hlen + 1 := h0 ▸ (hstepL 0 hlen).1
        have hsq : ¬ 16381 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 16381 (h0 ▸ hxP) _ hcP
        have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
        exact child_lb_16381_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
      refine href.trans_eq ?_
      change (((x : ℚ) + 1) / (x : ℚ)) * (((7305925 : ℚ) + 1) / ((7305925 : ℚ) - 1)) = capFn true x
      rw [h0]; simp [capFn]; norm_num
    | false =>
      have href := chain_prod_le_refined hL (c_lb := 1015621) (by norm_num) hge3 hdbl (fun hlen => by
        have hcP := hmemL _ (List.getElem_mem hlen)
        have hcI := hP_prop _ hcP
        have hd : 16381 ∣ L[1]'hlen + 1 := h0 ▸ (hstepL 0 hlen).1
        have hsq : ¬ 16381 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 16381 (h0 ▸ hxP) _ hcP
        exact child_lb_16381 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
      refine href.trans_eq ?_
      change (((x : ℚ) + 1) / (x : ℚ)) * (((1015621 : ℚ) + 1) / ((1015621 : ℚ) - 1)) = capFn false x
      rw [h0]; simp [capFn]; norm_num
  · by_cases h1 : x = 19423
    · cases L with
      | nil => exact (hL rfl).elim
      | cons a rest =>
        have ha19 : a = 19423 := by simpa [x] using h1
        cases rest with
        | nil =>
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
            Finset.prod_empty, mul_one, ha19]
          cases no31 <;> (rw [h1]; simp [capFn]; norm_num)
        | cons y rest' =>
          have hyP : y ∈ P := hmemL y (by simp)
          have hyI := hP_prop y hyP
          have h19dvd : 19423 ∣ y + 1 := by
            have := (hstepL 0 (by simp)).1
            simpa [ha19] using this
          have h19sqf : ¬ 19423 ^ 2 ∣ y + 1 := hP_sqf 19423 (h1 ▸ hxP) y hyP
          have hcases := child_cases_19423 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1 h19dvd h19sqf (hP_odd31 y hyP)
          set R := y :: rest'
          have hRne : R ≠ [] := List.cons_ne_nil _ _
          have ha_not_R : a ∉ R.toFinset := by
            intro haR
            have haR' : a ∈ R := List.mem_toFinset.mp haR
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem haR'
            have hj' : j + 1 < (a :: y :: rest').length := by
              dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
            have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
            exact ne_of_lt hlt hj_eq.symm
          rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha19]
          have hcast19 : (((19423 : ℕ) : ℚ) + 1) / ((19423 : ℕ) : ℚ) = (19424 / 19423 : ℚ) := by norm_num
          cases no31 with
          | true =>
            have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
              rcases hcases with hy155 | hy1204
              · have href := chain_prod_le_refined (L := R) hRne (c_lb := 69300817) (by norm_num)
                  (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                  (fun hlen => by
                    have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                    have hzP := hmemL _ (List.getElem_mem hlen2)
                    have hzI := hP_prop _ hzP
                    have hd : 155383 ∣ R[1]'hlen + 1 := by
                      have := (hstepL 1 hlen2).1
                      simpa [R, hy155] using this
                    have hsq : ¬ 155383 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 155383 (hy155 ▸ hyP) _ hzP
                    have h223 := hP_no31_child rfl _ hzP ⟨y, hyP, by simpa [R] using (hstepL 1 hlen2).1⟩
                    exact child_lb_155383_no31 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq h223)
                refine href.trans_eq ?_
                simp only [R, List.getElem_cons_zero, hy155]; norm_num
              · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                simp only [R, List.getElem_cons_zero] at hcp
                have hyq : (1204225 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy1204
                have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (1204226 / 1204224 : ℚ) := by
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                exact (hcp.trans h1').trans (by norm_num)
            have hcap19 : capFn true x = (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
              rw [h1]; simp [capFn]
            rw [hcap19, hcast19, mul_assoc]
            exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
          | false =>
            have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by
              rcases hcases with hy155 | hy1204
              · have href := chain_prod_le_refined (L := R) hRne (c_lb := 9633745) (by norm_num)
                  (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                  (fun hlen => by
                    have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                    have hzP := hmemL _ (List.getElem_mem hlen2)
                    have hzI := hP_prop _ hzP
                    have hd : 155383 ∣ R[1]'hlen + 1 := by
                      have := (hstepL 1 hlen2).1
                      simpa [R, hy155] using this
                    have hsq : ¬ 155383 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 155383 (hy155 ▸ hyP) _ hzP
                    exact child_lb_155383 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq (hP_odd31 _ hzP))
                refine href.trans_eq ?_
                simp only [R, List.getElem_cons_zero, hy155]; norm_num
              · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                simp only [R, List.getElem_cons_zero] at hcp
                have hyq : (1204225 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy1204
                have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (1204226 / 1204224 : ℚ) := by
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                exact (hcp.trans h1').trans (by norm_num)
            have hcap19 : capFn false x = (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by
              rw [h1]; simp [capFn]
            rw [hcap19, hcast19, mul_assoc]
            exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
    · by_cases h2 : x = 63487
      · cases no31 with
        | true =>
          have href := chain_prod_le_refined hL (c_lb := 28315201) (by norm_num) hge3 hdbl (fun hlen => by
            have hcP := hmemL _ (List.getElem_mem hlen)
            have hcI := hP_prop _ hcP
            have hd : 63487 ∣ L[1]'hlen + 1 := h2 ▸ (hstepL 0 hlen).1
            have hsq : ¬ 63487 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 63487 (h2 ▸ hxP) _ hcP
            have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
            exact child_lb_63487_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
          refine href.trans_eq ?_
          change (((x : ℚ) + 1) / (x : ℚ)) * (((28315201 : ℚ) + 1) / ((28315201 : ℚ) - 1)) = capFn true x
          rw [h2]; simp [capFn]; norm_num
        | false =>
          have href := chain_prod_le_refined hL (c_lb := 3936193) (by norm_num) hge3 hdbl (fun hlen => by
            have hcP := hmemL _ (List.getElem_mem hlen)
            have hcI := hP_prop _ hcP
            have hd : 63487 ∣ L[1]'hlen + 1 := h2 ▸ (hstepL 0 hlen).1
            have hsq : ¬ 63487 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 63487 (h2 ▸ hxP) _ hcP
            exact child_lb_63487 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
          refine href.trans_eq ?_
          change (((x : ℚ) + 1) / (x : ℚ)) * (((3936193 : ℚ) + 1) / ((3936193 : ℚ) - 1)) = capFn false x
          rw [h2]; simp [capFn]; norm_num
      · by_cases h3 : x = 126943
        · cases no31 with
          | true =>
            have href := chain_prod_le_refined hL (c_lb := 16248703) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 126943 ∣ L[1]'hlen + 1 := h3 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 126943 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 126943 (h3 ▸ hxP) _ hcP
              have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
              exact child_lb_126943_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((16248703 : ℚ) + 1) / ((16248703 : ℚ) - 1)) = capFn true x
            rw [h3]; simp [capFn]; norm_num
          | false =>
            have href := chain_prod_le_refined hL (c_lb := 7870465) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 126943 ∣ L[1]'hlen + 1 := h3 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 126943 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 126943 (h3 ▸ hxP) _ hcP
              exact child_lb_126943 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((7870465 : ℚ) + 1) / ((7870465 : ℚ) - 1)) = capFn false x
            rw [h3]; simp [capFn]; norm_num
        · by_cases h4 : x = 131071
          · have href := chain_prod_le_refined hL (c_lb := 4194271) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 131071 ∣ L[1]'hlen + 1 := h4 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 131071 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 131071 (h4 ▸ hxP) _ hcP
              exact child_lb_131071 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((4194271 : ℚ) + 1) / ((4194271 : ℚ) - 1)) = capFn no31 x
            rw [h4]; simp [capFn]; norm_num
          · by_cases h5 : x = 524287
            · cases L with
              | nil => exact (hL rfl).elim
              | cons a rest =>
                have ha524 : a = 524287 := by simpa [x] using h5
                cases rest with
                | nil =>
                  simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
                    Finset.prod_empty, mul_one, ha524]
                  rw [h5]; simp [capFn]; norm_num
                | cons y rest' =>
                  have hyP : y ∈ P := hmemL y (by simp)
                  have hyI := hP_prop y hyP
                  have h524dvd : 524287 ∣ y + 1 := by
                    have := (hstepL 0 (by simp)).1
                    simpa [ha524] using this
                  have h524sqf : ¬ 524287 ^ 2 ∣ y + 1 := hP_sqf 524287 (h5 ▸ hxP) y hyP
                  have hcases := child_cases_524287 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1 h524dvd h524sqf (hP_odd31 y hyP)
                  set R := y :: rest'
                  have hRne : R ≠ [] := List.cons_ne_nil _ _
                  have ha_not_R : a ∉ R.toFinset := by
                    intro haR
                    have haR' : a ∈ R := List.mem_toFinset.mp haR
                    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem haR'
                    have hj' : j + 1 < (a :: y :: rest').length := by
                      dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
                    have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
                    exact ne_of_lt hlt hj_eq.symm
                  rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha524]
                  have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                      (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ) := by
                    rcases hcases with hy104 | hy167
                    · have href := chain_prod_le_refined (L := R) hRne (c_lb := 65011525) (by norm_num)
                        (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                        (fun i hi => by
                          have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                          simpa [R] using this)
                        (fun hlen => by
                          have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                          have hzP := hmemL _ (List.getElem_mem hlen2)
                          have hzI := hP_prop _ hzP
                          have hd : 1048573 ∣ R[1]'hlen + 1 := by
                            have := (hstepL 1 hlen2).1
                            simpa [R, hy104] using this
                          have hsq : ¬ 1048573 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 1048573 (hy104 ▸ hyP) _ hzP
                          exact child_lb_1048573 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq (hP_odd31 _ hzP))
                      refine href.trans_eq ?_
                      simp only [R, List.getElem_cons_zero, hy104]; norm_num
                    · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                        (fun i hi => by
                          have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                          simpa [R] using this)
                      simp only [R, List.getElem_cons_zero] at hcp
                      have hyq : (16777183 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy167
                      have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (16777184 / 16777182 : ℚ) := by
                        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                      exact (hcp.trans h1').trans (by norm_num)
                  have hcap524 : capFn no31 x =
                      (524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ) := by
                    rw [h5]; simp [capFn]
                  have hcast524 : (((524287 : ℕ) : ℚ) + 1) / ((524287 : ℕ) : ℚ) = (524288 / 524287 : ℚ) := by norm_num
                  rw [hcap524, hcast524, mul_assoc]
                  exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
            · rw [capFn_eq_std no31 h0 h1 h2 h3 h4 h5]
              exact chain_prod_le hL hge3 hdbl


end SevenForest

/- Neon's base-factor packing with the certified child-chain bound from SevenForest. -/
namespace SevenForest
open MixedSupplierPacking
lemma packing_non_single_seven (no31 : Bool) {S P : Finset ℕ} {q81 : ℕ}
    (_h3967 : 3967 ∈ S)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_no31_child : no31 = true → ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hq81P : q81 ∈ P) (hq81_dvd : 8191 ∣ q81 + 1)
    {B31 B8191 Bbase Bhi : ℚ}
    (hB31_nn : 0 ≤ B31) (hB8191_nn : 0 ≤ B8191) (hBbase_nn : 0 ≤ Bbase) (_hBhi_nn : 0 ≤ Bhi)
    (hB31_cond : (∃ s ∈ P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1), 31 ∣ s + 1) → capFn no31 63487 ≤ B31)
    (hB31_one : 1 ≤ B31)
    (hB8191_cond : capFn no31 q81 ≤ B8191) (hB8191_one : 1 ≤ B8191)
    (hBbase_cond :
      (capFn no31 19423 * B31) *
      (((1769282 / 1769280 : ℚ) * B8191) *
       (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
        (capFn no31 524287 * (3221225472 / 3221225468 : ℚ)))) *
      (capFn no31 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤ Bbase)
    (hBhi_cond : ∀ Fhigh : Finset ℕ,
      (∀ s ∈ Fhigh, s.Prime ∧ 3 ≤ s ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
        ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) →
      ∏ s ∈ Fhigh, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bhi)
    {Bsingle : ℚ}
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, cap 4 s ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ Bbase * (Bsingle * Bhi) := by
  classical
  set Starts := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hforest := forest_cap_bound_seven no31 hP_prop hP_odd31 hP_no31_child
    (fun q hq => hP_uniq q (Or.inl hq)) (fun q hq => hP_sqf q (Or.inl hq))
  set F607 := Starts.filter (fun s => 607 ∣ s + 1)
  set R1 := Starts \ F607
  set F31 := R1.filter (fun s => 31 ∣ s + 1)
  set R2 := R1 \ F31
  set F223 := R2.filter (fun s => 223 ∣ s + 1)
  set R3 := R2 \ F223
  set F8191 := R3.filter (fun s => 8191 ∣ s + 1)
  set R4 := R3 \ F8191
  set Fm17 := R4.filter (fun s => s = 131071)
  set R5 := R4 \ Fm17
  set Fm19 := R5.filter (fun s => ordCompl[2] (s + 1) = 1)
  set R6 := R5 \ Fm19
  set Fc5 := R6.filter (fun s => s = 126943)
  set R7 := R6 \ Fc5
  set Fc9 := R7.filter (fun s => ordCompl[2] (s + 1) = 3967)
  set R8 := R7 \ Fc9
  set Fsingle := R8.filter (fun s => ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
  set Fhigh := R8 \ Fsingle
  have hpart : ∏ s ∈ Starts, capFn no31 s =
      ((∏ s ∈ F607, capFn no31 s) * (∏ s ∈ F31, capFn no31 s)) *
      (((∏ s ∈ F223, capFn no31 s) * (∏ s ∈ F8191, capFn no31 s)) *
       ((∏ s ∈ Fm17, capFn no31 s) * (∏ s ∈ Fm19, capFn no31 s))) *
      ((∏ s ∈ Fc5, capFn no31 s) * (∏ s ∈ Fc9, capFn no31 s)) *
      ((∏ s ∈ Fsingle, capFn no31 s) * (∏ s ∈ Fhigh, capFn no31 s)) := by
    have hsplit_aux : ∀ (U : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
        ∏ s ∈ U, capFn no31 s = (∏ s ∈ U.filter p, capFn no31 s) * (∏ s ∈ U \ U.filter p, capFn no31 s) := by
      intro U p _
      have h1 : U = U.filter p ∪ (U \ U.filter p) := (Finset.union_sdiff_of_subset (Finset.filter_subset p U)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    have e1 := hsplit_aux Starts (fun s => 607 ∣ s + 1)
    have e2 := hsplit_aux R1 (fun s => 31 ∣ s + 1)
    have e3 := hsplit_aux R2 (fun s => 223 ∣ s + 1)
    have e4 := hsplit_aux R3 (fun s => 8191 ∣ s + 1)
    have e5 := hsplit_aux R4 (fun s => s = 131071)
    have e6 := hsplit_aux R5 (fun s => ordCompl[2] (s + 1) = 1)
    have e7 := hsplit_aux R6 (fun s => s = 126943)
    have e8 := hsplit_aux R7 (fun s => ordCompl[2] (s + 1) = 3967)
    have e9 := hsplit_aux R8 (fun s => ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
    change ∏ s ∈ Starts, capFn no31 s = (∏ s ∈ F607, capFn no31 s) * (∏ s ∈ R1, capFn no31 s) at e1
    change ∏ s ∈ R1, capFn no31 s = (∏ s ∈ F31, capFn no31 s) * (∏ s ∈ R2, capFn no31 s) at e2
    change ∏ s ∈ R2, capFn no31 s = (∏ s ∈ F223, capFn no31 s) * (∏ s ∈ R3, capFn no31 s) at e3
    change ∏ s ∈ R3, capFn no31 s = (∏ s ∈ F8191, capFn no31 s) * (∏ s ∈ R4, capFn no31 s) at e4
    change ∏ s ∈ R4, capFn no31 s = (∏ s ∈ Fm17, capFn no31 s) * (∏ s ∈ R5, capFn no31 s) at e5
    change ∏ s ∈ R5, capFn no31 s = (∏ s ∈ Fm19, capFn no31 s) * (∏ s ∈ R6, capFn no31 s) at e6
    change ∏ s ∈ R6, capFn no31 s = (∏ s ∈ Fc5, capFn no31 s) * (∏ s ∈ R7, capFn no31 s) at e7
    change ∏ s ∈ R7, capFn no31 s = (∏ s ∈ Fc9, capFn no31 s) * (∏ s ∈ R8, capFn no31 s) at e8
    change ∏ s ∈ R8, capFn no31 s = (∏ s ∈ Fsingle, capFn no31 s) * (∏ s ∈ Fhigh, capFn no31 s) at e9
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    ring
  have hcap_nn : ∀ U : Finset ℕ, U ⊆ P → 0 ≤ ∏ s ∈ U, capFn no31 s := fun U hU =>
    Finset.prod_nonneg (fun s hs => le_trans zero_le_one (capFn_ge_one no31 (le_trans (by norm_num) (hP_prop s (hU hs)).2.1)))
  have hStP : Starts ⊆ P := Finset.filter_subset _ _
  have hR1St : R1 ⊆ Starts := Finset.sdiff_subset
  have hR2R1 : R2 ⊆ R1 := Finset.sdiff_subset
  have hR3R2 : R3 ⊆ R2 := Finset.sdiff_subset
  have hR4R3 : R4 ⊆ R3 := Finset.sdiff_subset
  have hR5R4 : R5 ⊆ R4 := Finset.sdiff_subset
  have hR6R5 : R6 ⊆ R5 := Finset.sdiff_subset
  have hR7R6 : R7 ⊆ R6 := Finset.sdiff_subset
  have hR8R7 : R8 ⊆ R7 := Finset.sdiff_subset
  have hB_607 : ∏ s ∈ F607, capFn no31 s ≤ capFn no31 19423 := by
    rcases F607.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact capFn_ge_one no31 (by norm_num)
    · refine prod_singleton_cap_le no31 (x := s0) (capFn_ge_one no31 (by norm_num)) (fun s hs => ?_)
      have ⟨hsSt, hd607⟩ := Finset.mem_filter.mp hs
      have ⟨hs0St, hd0607⟩ := Finset.mem_filter.mp hs0
      have hsP := hStP hsSt
      have heq := hP_uniq 607 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) s hsP s0 (hStP hs0St) hd607 hd0607
      have hsI := hP_prop s hsP
      exact ⟨heq, start_607_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd607
        (hP_sqf 607 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) s hsP) (hP_odd31 s hsP)⟩
  have hB_31 : ∏ s ∈ F31, capFn no31 s ≤ B31 := by
    rcases F31.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact hB31_one
    · have hex31 : ∃ s ∈ Starts, 31 ∣ s + 1 :=
        ⟨s0, hR1St (Finset.mem_filter.mp hs0).1, (Finset.mem_filter.mp hs0).2⟩
      refine prod_singleton_cap_le no31 (x := s0) hB31_one (fun s hs => ?_)
      have ⟨hsR1, hd31⟩ := Finset.mem_filter.mp hs
      have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
      have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
      have ⟨hs0R1, hd031⟩ := Finset.mem_filter.mp hs0
      have hs0P := hStP (hR1St hs0R1)
      have heq := hP_uniq 31 (Or.inr (Or.inl rfl)) s hsP s0 hs0P hd31 hd031
      have hno607 : ¬ 607 ∣ s + 1 := fun hd => hsN607 (Finset.mem_filter.mpr ⟨hsSt, hd⟩)
      have hsI := hP_prop s hsP
      have hcap := start_31_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd31
        (hP_sqf 31 (Or.inr (Or.inl rfl)) s hsP)
        (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP) hno607 (fun r hrp hr2 hrdvd => by
          rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
          · exact (hsNoP r hrP hrdvd).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact (hno607 hrdvd).elim
          · exact Or.inr (Or.inr (by norm_num))
          · exact Or.inr (Or.inr (hS_prime r hrS).2))
      exact ⟨heq, hcap.trans (hB31_cond hex31)⟩
  have hB_223 : ∏ s ∈ F223, capFn no31 s ≤ (1769282 / 1769280 : ℚ) := by
    rcases F223.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; norm_num
    · refine prod_singleton_cap_le no31 (x := s0) (by norm_num) (fun s hs => ?_)
      have ⟨hsR2, hd223⟩ := Finset.mem_filter.mp hs
      have ⟨hsR1, hsN31⟩ := Finset.mem_sdiff.mp hsR2
      have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
      have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
      have ⟨hs0R2, hd0223⟩ := Finset.mem_filter.mp hs0
      have hs0P := hStP (hR1St (hR2R1 hs0R2))
      have heq := hP_uniq 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP s0 hs0P hd223 hd0223
      have hno607 : ¬ 607 ∣ s + 1 := fun hd => hsN607 (Finset.mem_filter.mpr ⟨hsSt, hd⟩)
      have hno31 : ¬ 31 ∣ s + 1 := fun hd => hsN31 (Finset.mem_filter.mpr ⟨hsR1, hd⟩)
      have hsI := hP_prop s hsP
      refine ⟨heq, start_223_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd223
        (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP) (fun r hrp hr2 hrdvd => ?_)⟩
      rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
      · exact (hsNoP r hrP hrdvd).elim
      · exact (hno31 hrdvd).elim
      · exact Or.inl rfl
      · exact (hno607 hrdvd).elim
      · exact Or.inr (by norm_num)
      · exact Or.inr (hS_prime r hrS).2
  have hB_8191 : ∏ s ∈ F8191, capFn no31 s ≤ B8191 := by
    refine prod_singleton_cap_le no31 (x := q81) hB8191_one (fun s hs => ?_)
    have ⟨hsR3, hd8191⟩ := Finset.mem_filter.mp hs
    have hsP := hStP (hR1St (hR2R1 (hR3R2 hsR3)))
    have heq := hP_uniq 8191 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) s hsP q81 hq81P hd8191 hq81_dvd
    exact ⟨heq, heq ▸ hB8191_cond⟩
  have hR4_divS : ∀ s ∈ R4, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S := by
    intro s hsR4 r hrp hr2 hrdvd
    have ⟨hsR3, hsN8191⟩ := Finset.mem_sdiff.mp hsR4
    have ⟨hsR2, hsN223⟩ := Finset.mem_sdiff.mp hsR3
    have ⟨hsR1, hsN31⟩ := Finset.mem_sdiff.mp hsR2
    have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
    have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
    rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
    · exact (hsNoP r hrP hrdvd).elim
    · exact (hsN31 (Finset.mem_filter.mpr ⟨hsR1, hrdvd⟩)).elim
    · exact (hsN223 (Finset.mem_filter.mpr ⟨hsR2, hrdvd⟩)).elim
    · exact (hsN607 (Finset.mem_filter.mpr ⟨hsSt, hrdvd⟩)).elim
    · exact (hsN8191 (Finset.mem_filter.mpr ⟨hsR3, hrdvd⟩)).elim
    · exact hrS
  have hR4_ne_spec : ∀ s ∈ R4, s ≠ 16381 ∧ s ≠ 19423 ∧ s ≠ 63487 := fun s hsR4 =>
    ⟨fun h => by
      have ⟨hsR3, hsN8191⟩ := Finset.mem_sdiff.mp hsR4
      exact hsN8191 (Finset.mem_filter.mpr ⟨hsR3, h ▸ (by norm_num : 8191 ∣ 16381 + 1)⟩),
     fun h => by
      have h607S := hR4_divS s hsR4 607 prime_607 (by norm_num) (h ▸ by norm_num)
      have := (hS_prime 607 h607S).2; omega,
     fun h => by
      have h31S := hR4_divS s hsR4 31 prime_31 (by norm_num) (h ▸ by norm_num)
      have := (hS_prime 31 h31S).2; omega⟩
  have hB_m17 : ∏ s ∈ Fm17, capFn no31 s ≤ (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ) := by
    refine prod_singleton_cap_le no31 (x := 131071) (by norm_num) (fun s hs => ?_)
    have h131 := (Finset.mem_filter.mp hs).2
    refine ⟨h131, ?_⟩
    rw [h131]; simp [capFn]
  have hB_m19 : ∏ s ∈ Fm19, capFn no31 s ≤ capFn no31 524287 * (3221225472 / 3221225468 : ℚ) := by
    set Fm19a := Fm19.filter (fun s => s = 524287)
    set Fm31 := Fm19 \ Fm19a
    have hsplit : ∏ s ∈ Fm19, capFn no31 s =
        (∏ s ∈ Fm19a, capFn no31 s) * (∏ s ∈ Fm31, capFn no31 s) := by
      have h1 : Fm19 = Fm19a ∪ Fm31 := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [hsplit]
    have hA : ∏ s ∈ Fm19a, capFn no31 s ≤ capFn no31 524287 :=
      prod_singleton_cap_le no31 (x := 524287) (capFn_ge_one no31 (by norm_num))
        (fun s hs => ⟨(Finset.mem_filter.mp hs).2, by rw [(Finset.mem_filter.mp hs).2]⟩)
    have hcongr : ∏ s ∈ Fm31, capFn no31 s = ∏ s ∈ Fm31, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have ⟨hsM19, hsN524⟩ := Finset.mem_sdiff.mp hs
      have ⟨hsR5, hoc1⟩ := Finset.mem_filter.mp hsM19
      have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
      have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsM19, h⟩)
      have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
      have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
      have hne126 : s ≠ 126943 := fun h => by
        have hd : 3967 ∣ s + 1 := h ▸ by norm_num
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          rw [hoc1, mul_one] at this; exact this.symm
        rw [hpow] at hd
        have := prime_3967.dvd_of_dvd_pow hd
        norm_num at this
      exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 hne524
    have hB : ∏ s ∈ Fm31, capFn no31 s ≤ (3221225472 / 3221225468 : ℚ) := by
      rw [hcongr]
      have hfac := factor4_fiber_bound (F := Fm31) (z0 := 2 ^ 30) (by norm_num) (fun s hs => by
        have ⟨hsM19, hsN524⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR5, hoc1⟩ := Finset.mem_filter.mp hsM19
        have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 hsR4))))
        have hsI := hP_prop s hsP
        have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
        have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsM19, h⟩)
        rcases mersenne_cases hsI.1 hsI.2.1 hsI.2.2.1 hsI.2.2.2.2 hoc1 with h131 | h524 | hex
        · exact (hne131 h131).elim
        · exact (hne524 h524).elim
        · exact hex)
      refine hfac.trans_eq ?_; norm_num
    have hnnB : (0 : ℚ) ≤ ∏ s ∈ Fm31, capFn no31 s :=
      hcap_nn Fm31 (Finset.sdiff_subset.trans (((((Finset.filter_subset _ _).trans hR5R4).trans hR4R3).trans hR3R2).trans (hR2R1.trans (hR1St.trans hStP))))
    exact mul_le_mul hA hB hnnB (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hR6_ne524 : ∀ s ∈ R6, s ≠ 524287 := fun s hsR6 h524 => by
    have ⟨hsR5, hsNm19⟩ := Finset.mem_sdiff.mp hsR6
    have hoc524 : ordCompl[2] (524287 + 1) = 1 := by
      have : (524287 + 1 : ℕ) = 2 ^ 19 := by norm_num
      rw [this, Nat.ordCompl_self_pow]
      exact Nat.prime_two
    exact hsNm19 (Finset.mem_filter.mpr ⟨hsR5, h524 ▸ hoc524⟩)
  have hB_c5 : ∏ s ∈ Fc5, capFn no31 s ≤ capFn no31 126943 :=
    prod_singleton_cap_le no31 (x := 126943) (capFn_ge_one no31 (by norm_num))
      (fun s hs => ⟨(Finset.mem_filter.mp hs).2, by rw [(Finset.mem_filter.mp hs).2]⟩)
  have hB_c9 : ∏ s ∈ Fc9, capFn no31 s ≤ (2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ) := by
    have hcongr : ∏ s ∈ Fc9, capFn no31 s = ∏ s ∈ Fc9, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have ⟨hsR7, _hoc⟩ := Finset.mem_filter.mp hs
      have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
      have ⟨hsR5, _⟩ := Finset.mem_sdiff.mp hsR6
      have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
      have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
      have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
      have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
      exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 (hR6_ne524 s hsR6)
    rw [hcongr]
    set Fc9a := Fc9.filter (fun s => s = 2031103)
    set Fc17 := Fc9 \ Fc9a
    have hsplit : ∏ s ∈ Fc9, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
        (∏ s ∈ Fc9a, ((s : ℚ) + 1) / ((s : ℚ) - 1)) * (∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1)) := by
      have h1 : Fc9 = Fc9a ∪ Fc17 := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [hsplit]
    have hA : ∏ s ∈ Fc9a, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (2031104 / 2031102 : ℚ) := by
      rcases Fc9a.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]; norm_num
      · have hEq : Fc9a = {2031103} := by
          ext s; simp only [Finset.mem_singleton]
          exact ⟨fun hs => (Finset.mem_filter.mp hs).2, fun h => h ▸ (Finset.mem_filter.mp hy).2 ▸ hy⟩
        rw [hEq, Finset.prod_singleton]; norm_num
    have hB : ∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (779943936 / 779943932 : ℚ) := by
      have hfac := factor4_fiber_bound (F := Fc17) (z0 := 65536 * 3967) (by norm_num) (fun s hs => by
        have ⟨hsC9, hsN203⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR7, hoc⟩ := Finset.mem_filter.mp hsC9
        have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 hsR6))))))
        have hsI := hP_prop s hsP
        have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
        have hne203 : s ≠ 2031103 := fun h => hsN203 (Finset.mem_filter.mpr ⟨hsC9, h⟩)
        rcases pure_3967_cases hsI.1 hsI.2.1 hsI.2.2.1 hsI.2.2.2.1 hoc with h126 | h203 | hex
        · exact (hne126 h126).elim
        · exact (hne203 h203).elim
        · exact hex)
      refine hfac.trans_eq ?_; norm_num
    have hnnB : (0 : ℚ) ≤ ∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
      Finset.prod_nonneg (fun s hs => by
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1)))))))
        have hsq : (4959 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s hsP).2.1
        have : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
        positivity)
    exact mul_le_mul hA hB hnnB (by norm_num)
  have hR8_std : ∀ s ∈ R8, capFn no31 s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
    intro s hsR8
    have ⟨hsR7, _⟩ := Finset.mem_sdiff.mp hsR8
    have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
    have ⟨hsR5, _⟩ := Finset.mem_sdiff.mp hsR6
    have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
    have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
    have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
    have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
    exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 (hR6_ne524 s hsR6)
  have hB_single : ∏ s ∈ Fsingle, cap 4 s ≤ Bsingle := by
    exact hBsingle_cond Fsingle (fun s hs => by
      have ⟨hsR8, hex⟩ := Finset.mem_filter.mp hs
      exact ⟨hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (hR8R7 hsR8)))))))), hex⟩)
  have hB_high : ∏ s ∈ Fhigh, capFn no31 s ≤ Bhi := by
    have hcongr : ∏ s ∈ Fhigh, capFn no31 s = ∏ s ∈ Fhigh, ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
      Finset.prod_congr rfl fun s hs => hR8_std s (Finset.mem_sdiff.mp hs).1
    rw [hcongr]
    refine hBhi_cond Fhigh (fun s hs => ?_)
    have ⟨hsR8, hsNsin⟩ := Finset.mem_sdiff.mp hs
    have ⟨hsR7, hsN3967⟩ := Finset.mem_sdiff.mp hsR8
    have ⟨hsR6, _⟩ := Finset.mem_sdiff.mp hsR7
    have ⟨hsR5, hsN1⟩ := Finset.mem_sdiff.mp hsR6
    have hsR4 := hR5R4 hsR5
    have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 hsR4))))
    have hsI := hP_prop s hsP
    refine ⟨hsI.1, le_trans (by norm_num) hsI.2.1, hR4_divS s hsR4,
      fun h1 => hsN1 (Finset.mem_filter.mpr ⟨hsR5, h1⟩), fun w hw heq => ?_⟩
    by_cases hw3967 : w = 3967
    · exact hsN3967 (Finset.mem_filter.mpr ⟨hsR7, hw3967 ▸ heq⟩)
    · exact hsNsin (Finset.mem_filter.mpr ⟨hsR8, ⟨w, Finset.mem_erase.mpr ⟨hw3967, hw⟩, heq⟩⟩)
  have hnn_F607 := hcap_nn F607 ((Finset.filter_subset _ _).trans hStP)
  have hnn_F31 := hcap_nn F31 (((Finset.filter_subset _ _).trans hR1St).trans hStP)
  have hnn_F223 := hcap_nn F223 ((((Finset.filter_subset _ _).trans hR2R1).trans hR1St).trans hStP)
  have hnn_F8191 := hcap_nn F8191 (((((Finset.filter_subset _ _).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fm17 := hcap_nn Fm17 ((((((Finset.filter_subset _ _).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fm19 := hcap_nn Fm19 (((((((Finset.filter_subset _ _).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc5 := hcap_nn Fc5 ((((((((Finset.filter_subset _ _).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc9 := hcap_nn Fc9 (((((((((Finset.filter_subset _ _).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fsin := hcap_nn Fsingle ((((((((((Finset.filter_subset _ _).trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fhi := hcap_nn Fhigh (((((((((Finset.sdiff_subset.trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hC1 := mul_le_mul hB_607 hB_31 hnn_F31 (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hC2a := mul_le_mul hB_223 hB_8191 hnn_F8191 (by norm_num)
  have hC2b := mul_le_mul hB_m17 hB_m19 hnn_Fm19 (by norm_num)
  have hC2 := mul_le_mul hC2a hC2b (mul_nonneg hnn_Fm17 hnn_Fm19) (mul_nonneg (by norm_num) hB8191_nn)
  have hC3 := mul_le_mul hB_c5 hB_c9 hnn_Fc9 (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hC12 := mul_le_mul hC1 hC2 (mul_nonneg (mul_nonneg hnn_F223 hnn_F8191) (mul_nonneg hnn_Fm17 hnn_Fm19))
    (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) hB31_nn)
  have hC123 := (mul_le_mul hC12 hC3 (mul_nonneg hnn_Fc5 hnn_Fc9)
    (mul_nonneg (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) hB31_nn)
      (mul_nonneg (mul_nonneg (by norm_num) hB8191_nn)
        (mul_nonneg (by norm_num) (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) (by norm_num)))))).trans hBbase_cond
  have sub : Fsingle ⊆ Starts := fun s hs =>
    hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (hR8R7 (Finset.mem_filter.mp hs).1)))))))
  exact hforest.trans ((replace_fiber sub
    (fun s hs => capFn_ge_one no31 (le_trans (by norm_num) (hP_prop s (hStP hs)).2.1))
    (fun s hs => cap_one 4 (le_trans (by norm_num) (hP_prop s (hStP hs)).2.1))
    hpart hC123 hB_high le_rfl hB_single hBbase_nn hnn_Fhi).trans_eq (by ring))

end SevenForest

/- Neon's base-factor packing with the certified child-chain bound from SevenForest. -/
namespace SevenForest
open MixedSupplierPacking
lemma packing_base_seven {S P : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (h16381P : 16381 ∈ P)
    {Bsingle : ℚ} (hBsingle_nn : 0 ≤ Bsingle)
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, cap 4 s ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (100015685 / 100000000 : ℚ) * Bsingle := by
  classical
  set Starts := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hbase_step : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      (100015630 / 100000000 : ℚ) * (Bsingle * (100000050 / 100000000 : ℚ)) := by
    by_cases h31 : ∃ s ∈ Starts, 31 ∣ s + 1
    · obtain ⟨s31, hs31St, hd31⟩ := h31
      have ⟨hs31P, hs31NoP⟩ := Finset.mem_filter.mp hs31St
      have hno31_child : ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r := by
        intro c hcP ⟨x, hxP, hxc⟩ r hrp hr2 hrdvd
        rcases hP_div c hcP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
        · exact le_trans (by norm_num) (hP_prop r hrP).2.1
        · have heq := hP_uniq 31 (Or.inr (Or.inl rfl)) c hcP s31 hs31P hrdvd hd31
          exact (hs31NoP x hxP (heq ▸ hxc)).elim
        · exact le_rfl
        · norm_num
        · norm_num
        · exact le_trans (by norm_num) (hS_prime r hrS).2
      have hbaseA :
          (capFn true 19423 * capFn true 63487) *
          (((1769282 / 1769280 : ℚ) * capFn true 16381) *
           (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
            (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
          (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
          (100015630 / 100000000 : ℚ) := by
        simp only [capFn, if_true]
        have h2 := (mul_le_mul chunkA_2a chunk_m_both (by positivity) (by norm_num)).trans chunkA_2
        have h12 := mul_le_mul chunkA_1 h2 (by positivity) (by norm_num)
        exact (mul_le_mul h12 chunkA_3 (by positivity) (by norm_num)).trans chunkA_base
      exact packing_non_single_seven true h3967 hS_prime hP_prop hP_odd31 (fun _ => hno31_child)
        hP_div hP_uniq hP_sqf h16381P (by norm_num)
        (B31 := capFn true 63487) (B8191 := capFn true 16381)
        (Bbase := 100015630 / 100000000) (Bhi := 100000050 / 100000000) (Bsingle := Bsingle)
        (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
        (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num) (by norm_num)
        (fun _ => le_rfl) (capFn_ge_one true (by norm_num)) le_rfl (capFn_ge_one true (by norm_num))
        hbaseA (fun Fhigh hF => higher_S_bound_15292 h3967 hcard4 hS_prime hother hF) hBsingle_cond
    · have hbaseB :
          (capFn false 19423 * (1 : ℚ)) *
          (((1769282 / 1769280 : ℚ) * capFn false 16381) *
           (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
            (capFn false 524287 * (3221225472 / 3221225468 : ℚ)))) *
          (capFn false 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
          (100015630 / 100000000 : ℚ) := by
        simp only [capFn, if_true]
        have h2 := (mul_le_mul chunkB_2a chunk_m_both (by positivity) (by norm_num)).trans chunkB_2
        have h12 := mul_le_mul chunkB_1 h2 (by positivity) (by norm_num)
        exact (mul_le_mul h12 chunkB_3 (by positivity) (by norm_num)).trans chunkB_base
      exact packing_non_single_seven false h3967 hS_prime hP_prop hP_odd31 (fun h => by cases h)
        hP_div hP_uniq hP_sqf h16381P (by norm_num)
        (B31 := 1) (B8191 := capFn false 16381)
        (Bbase := 100015630 / 100000000) (Bhi := 100000050 / 100000000) (Bsingle := Bsingle)
        (by norm_num) (le_trans zero_le_one (capFn_ge_one false (by norm_num))) (by norm_num) (by norm_num)
        (fun hex => (h31 hex).elim) le_rfl le_rfl (capFn_ge_one false (by norm_num))
        hbaseB (fun Fhigh hF => higher_S_bound_15292 h3967 hcard4 hS_prime hother hF) hBsingle_cond
  refine hbase_step.trans ?_
  have hre : (100015630 / 100000000 : ℚ) * (Bsingle * (100000050 / 100000000 : ℚ)) =
      ((100015630 / 100000000 : ℚ) * (100000050 / 100000000 : ℚ)) * Bsingle := by ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right chunk_base_hi hBsingle_nn




end SevenForest

open MixedSupplierPacking
private theorem strengthen_group1 {w e : ℕ} (cases : w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17839 ∨ w=22531)
    (values : ∀ k, (w,k)∈MixedSevenValuations.bounds → 2^k∣e) :
    (w=15391 ∧ 256∣e) ∨ (w=15619 ∧ 256∣e) ∨ (w=16651 ∧ 512∣e) ∨ (w=17839 ∧ 32∣e) ∨ (w=22531 ∧ 32∣e) := by
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (⟨rfl,values 8 (by decide)⟩)
  · exact Or.inr (Or.inl (⟨rfl,values 8 (by decide)⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨rfl,values 9 (by decide)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,values 5 (by decide)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,values 5 (by decide)⟩))))

private theorem strengthen_group2 {w e : ℕ} (cases : w=17029 ∨ w=18121)
    (values : ∀ k, (w,k)∈MixedSevenValuations.bounds → 2^k∣e) :
    (w=17029 ∧ 64∣e) ∨ (w=18121 ∧ 512∣e) := by
  rcases cases with rfl|rfl
  · exact Or.inl (⟨rfl,values 6 (by decide)⟩)
  · exact Or.inr (⟨rfl,values 9 (by decide)⟩)

private lemma split_candidates {w : ℕ} (seven : w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17029 ∨ w=17839 ∨ w=18121 ∨ w=22531) : (w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17839 ∨ w=22531) ∨ (w=17029 ∨ w=18121) := by tauto

/-- Five primes congruent to 3 modulo 4, with all their multiplicity supplied by simple shifts. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p ∈ S, p ≠ 3967 ∧ ¬4 ∣ v p ∧ 7933 ∣ 1+p^(v p)) →
    (∃ q, v q = 1 ∧ 8191 ∣ q+1 ∧ (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) →
    S.card = 3 → 64 ∣ a → v 16381 = 1 → 16381 ∣ n →
    (∃ z0 w, S = {3967, z0, w} ∧ z0 ≠ 3967 ∧ w ≠ 3967 ∧ z0 ≠ w ∧
      z0 % 3 = 2 ∧ z0 ∣ 2^a + 1 ∧ Even (v z0) ∧ 344321 ≤ z0 ∧ ¬4 ∣ v z0 ∧ 7933 ∣ 1 + z0^(v z0) ∧
      w % 3 = 1 ∧ 15292 ≤ w ∧ w ≤ 31237 ∧ (2 * w - 1).Prime ∧ 4294967296 < z0 ∧ 16384 ∣ a ∧
      (w^(v w) ∣ ∏ q ∈ n.primeFactors.filter (fun q => v q=1 ∧ w∣q+1), (q+1)) ∧
      ((w=15391 ∧ 256∣v w) ∨ (w=15619 ∧ 256∣v w) ∨ (w=16651 ∧ 512∣v w) ∨ (w=17839 ∧ 32∣v w) ∨ (w=22531 ∧ 32∣v w))) →
    a ≤ A

/-- Remaining primes congruent to 1 modulo 4. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p ∈ S, p ≠ 3967 ∧ ¬4 ∣ v p ∧ 7933 ∣ 1+p^(v p)) →
    (∃ q, v q = 1 ∧ 8191 ∣ q+1 ∧ (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) →
    S.card = 3 → 64 ∣ a → v 16381 = 1 → 16381 ∣ n →
    (∃ z0 w, S = {3967, z0, w} ∧ z0 ≠ 3967 ∧ w ≠ 3967 ∧ z0 ≠ w ∧
      z0 % 3 = 2 ∧ z0 ∣ 2^a + 1 ∧ Even (v z0) ∧ 344321 ≤ z0 ∧ ¬4 ∣ v z0 ∧ 7933 ∣ 1 + z0^(v z0) ∧
      w % 3 = 1 ∧ 15292 ≤ w ∧ w ≤ 31237 ∧ (2 * w - 1).Prime ∧ 4294967296 < z0 ∧ 16384 ∣ a ∧
      ((w=17029 ∧ 64∣v w) ∨ (w=18121 ∧ 512∣v w))) →
    a ≤ A

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1.H2 := by
  classical
  rintro ⟨A,left⟩ ⟨B,right⟩
  refine ⟨max 64 (max A B),?_⟩
  intro n
  dsimp only
  intro hn hns S hS hadm hwt h4 h3 h5 h7 h19 hN h16 h64n h31 hsmall h607 h223
    n433 n991 n1213 n1783 h3967 hcase h3967S hcard4 h4096 h8192 e7933 e8191
    hcard2 hprod3967 hlarge3967 hrep7933 hsimp8191 hcard_eq3 a64 hv16381 d16381 witness
  by_cases ha_le : padicValNat 2 n ≤ 64
  · exact ha_le.trans (le_max_left _ _)
  push Not at ha_le
  obtain ⟨hpos, _hbal⟩ := up_balance_nat hn
  have hfa : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have ha64 : 64 ≤ n.factorization 2 := by rw [← hfa]; exact Nat.le_of_lt ha_le
  have hother7756 : ∀ w ∈ S.erase 3967, 7756 ≤ w := fun w hw => S_other_ge_7756 h3967S hcard4 hadm hwt hw
  have hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w := by
    intro w hw
    have hp := ((hS w).mp hw).1
    by_cases h : w = 3967
    · exact ⟨hp, h ▸ le_rfl⟩
    · exact ⟨hp, le_trans (by norm_num) (hother7756 w (Finset.mem_erase.mpr ⟨h, hw⟩))⟩
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz => ⟨(hS_prime z hz).1, hadm z hz⟩

  have hsimple_of_notS : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp hp2 hpNS
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hlt2 : n.factorization p < 2 := by
      by_contra hge2
      push Not at hge2
      exact hpNS ((hS p).mpr ⟨hpp, hp2, (pow_dvd_pow p hge2).trans (Nat.ordProj_dvd n p)⟩)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hge1
  have hsmall_notS : ∀ p : ℕ, p < 3967 → p ∉ S := fun p hp hpS =>
    Nat.not_le_of_gt hp (hS_prime p hpS).2
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (lt_of_lt_of_le (by norm_num : 0 < 64) ha64).ne', hpos.ne'⟩
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_3, h3, hpos.ne'⟩
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_5, h5, hpos.ne'⟩
  have h7pf : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_7, h7, hpos.ne'⟩
  have h19pf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_19, h19, hpos.ne'⟩
  have h31pf : 31 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_31, h31, hpos.ne'⟩
  have h223pf : 223 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_223, h223, hpos.ne'⟩
  have h607pf : 607 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_607, h607, hpos.ne'⟩
  have h7933pf : 7933 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_7933, Nat.dvd_of_factorization_pos (by rw [e7933]; exact one_ne_zero), hpos.ne'⟩
  have h8191pf : 8191 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_8191, Nat.dvd_of_factorization_pos (by rw [e8191]; exact one_ne_zero), hpos.ne'⟩
  have hf3 : n.factorization 3 = 1 := hsimple_of_notS 3 h3pf (by norm_num) (hsmall_notS 3 (by norm_num))
  have hf5 : n.factorization 5 = 1 := hsimple_of_notS 5 h5pf (by norm_num) (hsmall_notS 5 (by norm_num))
  have hf7 : n.factorization 7 = 1 := hsimple_of_notS 7 h7pf (by norm_num) (hsmall_notS 7 (by norm_num))
  have hf19 : n.factorization 19 = 1 := hsimple_of_notS 19 h19pf (by norm_num) (hsmall_notS 19 (by norm_num))
  have hf31 : n.factorization 31 = 1 := hsimple_of_notS 31 h31pf (by norm_num) (hsmall_notS 31 (by norm_num))
  have hf223 : n.factorization 223 = 1 := hsimple_of_notS 223 h223pf (by norm_num) (hsmall_notS 223 (by norm_num))
  have hf607 : n.factorization 607 = 1 := hsimple_of_notS 607 h607pf (by norm_num) (hsmall_notS 607 (by norm_num))
  have h7933NS : 7933 ∉ S := fun h => by
    have hle := (prime_7933.pow_dvd_iff_le_factorization hpos.ne').mp ((hS 7933).mp h).2.2
    rw [e7933] at hle; exact Nat.not_succ_le_self 1 hle
  have h8191NS : 8191 ∉ S := fun h => by
    have hle := (prime_8191.pow_dvd_iff_le_factorization hpos.ne').mp ((hS 8191).mp h).2.2
    rw [e8191] at hle; exact Nat.not_succ_le_self 1 hle
  have h2NS : 2 ∉ S := fun h => ((hS 2).mp h).2.1 rfl
  let K0 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 7933, 8191}
  let Base : Finset ℕ := insert 2 (K0 ∪ S)
  let P : Finset ℕ := n.primeFactors \ Base
  have hS_sub_pf : S ⊆ n.primeFactors := fun w hw => by
    obtain ⟨hwp, _, hw2⟩ := (hS w).mp hw
    exact Nat.mem_primeFactors.mpr ⟨hwp, (dvd_pow_self w (by norm_num)).trans hw2, hpos.ne'⟩
  have hBase_sub : Base ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h2pf
    · rcases Finset.mem_union.mp hx' with hxK | hxS
      · simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hxK
        rcases hxK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h3pf
        · exact h5pf
        · exact h7pf
        · exact h19pf
        · exact h31pf
        · exact h223pf
        · exact h607pf
        · exact h7933pf
        · exact h8191pf
      · exact hS_sub_pf hxS
  have hdisj_K0S : Disjoint K0 S := by
    rw [Finset.disjoint_left]
    intro x hxK hxS
    simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hxK
    rcases hxK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsmall_notS 3 (by norm_num) hxS
    · exact hsmall_notS 5 (by norm_num) hxS
    · exact hsmall_notS 7 (by norm_num) hxS
    · exact hsmall_notS 19 (by norm_num) hxS
    · exact hsmall_notS 31 (by norm_num) hxS
    · exact hsmall_notS 223 (by norm_num) hxS
    · exact hsmall_notS 607 (by norm_num) hxS
    · exact h7933NS hxS
    · exact h8191NS hxS
  have h2not_K0S : 2 ∉ K0 ∪ S := by
    intro h
    rcases Finset.mem_union.mp h with hK | hS'
    · simp [K0] at hK
    · exact h2NS hS'
  let D : ℚ := ((1 + (2 : ℚ) ^ n.factorization 2) / (2 : ℚ) ^ n.factorization 2) *
      ∏ w ∈ S, ((1 + (w : ℚ) ^ n.factorization w) / (w : ℚ) ^ n.factorization w)
  have hD_gt1 : 1 < D := by
    have h2gt : (1 : ℚ) < (1 + (2 : ℚ) ^ n.factorization 2) / (2 : ℚ) ^ n.factorization 2 := by
      rw [one_lt_div (pow_pos (by norm_num : (0 : ℚ) < 2) _)]; linarith only []
    have hSge1 : (1 : ℚ) ≤ ∏ w ∈ S, ((1 + (w : ℚ) ^ n.factorization w) / (w : ℚ) ^ n.factorization w) :=
      one_le_prod_rat (fun w hw => by
        have hwpos : (0 : ℚ) < (w : ℚ) := by exact_mod_cast (hS_prime w hw).1.pos
        rw [one_le_div (pow_pos hwpos _)]; linarith only [])
    dsimp only [D]
    exact one_lt_mul_of_lt_of_le h2gt hSge1
  have hD_le : D ≤ (100000012 / 100000000 : ℚ) :=
    denom_bound ha64 h3967S hcard4 hother7756 (fun w hw =>
      ((hS_prime w hw).1.pow_dvd_iff_le_factorization hpos.ne').mp ((hS w).mp hw).2.2)
  have hP_prod : ∏ p ∈ P, ((p : ℚ) + 1) / p = (272665146815773 / 272610164211712 : ℚ) / D := by
    have hfull := up_prod_rat hn
    rw [← Finset.prod_sdiff hBase_sub] at hfull
    have hP_eq : ∏ p ∈ P, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        ∏ p ∈ P, ((p : ℚ) + 1) / p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have ⟨hp_pf, hp_nb⟩ := Finset.mem_sdiff.mp hp
      have hp2 : p ≠ 2 := fun h => hp_nb (h ▸ Finset.mem_insert_self 2 _)
      have hpNS : p ∉ S := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have hf1 := hsimple_of_notS p hp_pf hp2 hpNS
      rw [hf1, pow_one, add_comm]
    have hK0_prod : ∏ p ∈ K0, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        (545220328423424 / 272665146815773 : ℚ) := by
      dsimp only [K0]
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_pair (by norm_num)]
      rw [hf3, hf5, hf7, hf19, hf31, hf223, hf607, e7933, e8191]
      norm_num
    have hBase_prod : ∏ p ∈ Base, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        D * (545220328423424 / 272665146815773 : ℚ) := by
      dsimp only [Base]
      rw [Finset.prod_insert h2not_K0S, Finset.prod_union hdisj_K0S, hK0_prod]
      dsimp only [D]
      have h2cast : (((2 : ℕ) : ℚ)) = 2 := by norm_num
      rw [h2cast, mul_assoc, mul_comm (545220328423424 / 272665146815773 : ℚ), ← mul_assoc]
    rw [hP_eq, hBase_prod] at hfull
    have hDne : D ≠ 0 := ne_of_gt (lt_trans zero_lt_one hD_gt1)
    have hres := solve_prod_eq hDne (by norm_num : (545220328423424 / 272665146815773 : ℚ) ≠ 0) hfull
    have hdiv : (2 : ℚ) / (545220328423424 / 272665146815773 : ℚ) =
        (272665146815773 / 272610164211712 : ℚ) := by norm_num
    rw [hdiv] at hres
    exact hres
  have hP_lo : (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) ≤
      ∏ p ∈ P, ((p : ℚ) + 1) / p := by
    rw [hP_prod]
    exact mul_inv_le_div (by norm_num) (lt_trans zero_lt_one hD_gt1) (by norm_num) hD_le
  have hP_hi : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (272665146815773 / 272610164211712 : ℚ) := by
    rw [hP_prod]
    exact div_le_self (by norm_num) hD_gt1.le
  obtain ⟨p79, hp79S, hp79ne, hp79n4, hp79dvd⟩ := hrep7933
  have hp79_pf : p79 ∈ n.primeFactors := hS_sub_pf hp79S
  let q81 : ℕ := 16381
  have hq81_v1 : n.factorization q81=1 := hv16381
  have hq81_dvd : 8191∣q81+1 := by decide
  have hq81_pf : q81 ∈ n.primeFactors := by
    rw [← Nat.support_factorization n, Finsupp.mem_support_iff, hq81_v1]
    exact one_ne_zero
  have hq81_notS : q81 ∉ S := fun h => by
    have hqp := Nat.prime_of_mem_primeFactors hq81_pf
    have hle := (hqp.pow_dvd_iff_le_factorization hpos.ne').mp ((hS q81).mp h).2.2
    rw [hq81_v1] at hle; exact Nat.not_succ_le_self 1 hle
  have hq81_notB : q81 ∉ Base := by
    intro h
    rcases Finset.mem_insert.mp h with h2 | hU
    · exact (by decide : (16381 : ℕ) ≠ 2) h2
    · rcases Finset.mem_union.mp hU with hK | hS'
      · have hnot : (16381 : ℕ) ∉ ({3, 5, 7, 19, 31, 223, 607, 7933, 8191} : Finset ℕ) := by decide
        exact hnot hK
      · exact hq81_notS hS'
  have hq81P : q81 ∈ P := Finset.mem_sdiff.mpr ⟨hq81_pf, hq81_notB⟩
  have hP_full : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1 ∧
      ¬ 3 ∣ p + 1 ∧ ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 ∧ ¬ 19 ∣ p + 1 ∧ ¬ 7933 ∣ p + 1 ∧ p ≠ 7933 ∧ p ≠ 8191 := by
    intro p hp
    have ⟨hp_pf, hp_nb⟩ := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp_pf
    have hp2 : p ≠ 2 := fun h => hp_nb (h ▸ Finset.mem_insert_self 2 _)
    have hpNS : p ∉ S := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    have hpNK0 : p ∉ K0 := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    simp only [K0, Finset.mem_insert, Finset.mem_singleton, not_or] at hpNK0
    have hf1 := hsimple_of_notS p hp_pf hp2 hpNS
    have hno3 : ¬ 3 ∣ p + 1 := fun hd => hpNK0.2.1
      (simple_unique_supplier hn prime_3 (by norm_num) hf3 hp_pf h5pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf5]; norm_num))
    have hno5 : ¬ 5 ∣ p + 1 := fun hd => hpNK0.2.2.2.1
      (simple_unique_supplier hn prime_5 (by norm_num) hf5 hp_pf h19pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf19]; norm_num))
    have hno7 : ¬ 7 ∣ p + 1 := fun hd => hpNK0.2.2.2.2.2.1
      (simple_unique_supplier hn prime_7 (by norm_num) hf7 hp_pf h223pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf223]; norm_num))
    have hno19 : ¬ 19 ∣ p + 1 := fun hd => hpNK0.2.2.2.2.2.2.1
      (simple_unique_supplier hn prime_19 (by norm_num) hf19 hp_pf h607pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf607]; norm_num))
    have hno7933 : ¬ 7933 ∣ p + 1 := fun hd => hpNS
      ((simple_unique_supplier hn prime_7933 (by norm_num) e7933 hp_pf hp79_pf
        (by rw [hf1, pow_one, add_comm]; exact hd) hp79dvd) ▸ hp79S)
    have hmod3 : p % 3 = 1 := by
      have h3nd : ¬ 3 ∣ p := fun h => hpNK0.1 (((Nat.prime_dvd_prime_iff_eq prime_3 hpp).mp h).symm)
      exact mod_three_eq_one_of_not_dvd h3nd hno3
    have hp_le : ((p : ℚ) + 1) / p ≤ 272665146815773 / 272610164211712 := by
      have h1 : ((p : ℚ) + 1) / p = ∏ x ∈ ({p} : Finset ℕ), ((x : ℚ) + 1) / x := by simp
      rw [h1]
      refine (prod_le_prod_of_subset_ge_one (Finset.singleton_subset_iff.mpr hp) (fun x hx => ?_)).trans hP_hi
      have hxp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hx).1
      have : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hxp.pos
      rw [one_le_div this]; linarith only []
    have hp_ge4959 : 4959 ≤ p := by
      have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpp.pos
      rw [div_le_div_iff₀ hppos (by norm_num)] at hp_le
      have hq : (4958 : ℚ) < (p : ℚ) := by linarith only [hp_le]
      exact Nat.succ_le_of_lt (by exact_mod_cast hq)
    exact ⟨hpp, hp_ge4959, hmod3, hf1, hno3, hno5, hno7, hno19, hno7933, hpNK0.2.2.2.2.2.2.2.1, hpNK0.2.2.2.2.2.2.2.2⟩
  have hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191 := fun p hp =>
    let h := hP_full p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  have hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r := by
    intro p hp r hrp hr2 hrdvd
    by_contra hlt
    push Not at hlt
    have hpI := hP_full p hp
    have hr_pf := dvd_n_of_dvd_shift hn (Finset.mem_sdiff.mp hp).1 hrp hr2
      (by rw [hpI.2.2.2.1, pow_one, add_comm]; exact hrdvd)
    rcases hsmall r hrp (Nat.dvd_of_mem_primeFactors hr_pf) (lt_trans hlt (by norm_num)) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr2 rfl
    · exact hpI.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.2.2.1 hrdvd
    · exact Nat.lt_irrefl 31 hlt
  have hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S := by
    intro p hp r hrp hr2 hrdvd
    have hpI := hP_full p hp
    have hr_pf := dvd_n_of_dvd_shift hn (Finset.mem_sdiff.mp hp).1 hrp hr2
      (by rw [hpI.2.2.2.1, pow_one, add_comm]; exact hrdvd)
    by_cases hrB : r ∈ Base
    · rcases Finset.mem_insert.mp hrB with rfl | hrU
      · exact (hr2 rfl).elim
      · rcases Finset.mem_union.mp hrU with hrK | hrS
        · simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hrK
          rcases hrK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hpI.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.2.2.1 hrdvd).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact (hpI.2.2.2.2.2.2.2.2.1 hrdvd).elim
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrS))))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hr_pf, hrB⟩)
  have hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := by
    intro q hq p₁ hp₁ p₂ hp₂ hd₁ hd₂
    have hq_info : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl | rfl
      · have hI := hP_full q hqP
        exact ⟨hI.1, ne_of_gt (lt_of_lt_of_le (by norm_num) hI.2.1), hI.2.2.2.1⟩
      · exact ⟨prime_31, by norm_num, hf31⟩
      · exact ⟨prime_223, by norm_num, hf223⟩
      · exact ⟨prime_607, by norm_num, hf607⟩
      · exact ⟨prime_8191, by norm_num, e8191⟩
    exact simple_unique_supplier hn hq_info.1 hq_info.2.1 hq_info.2.2
      (Finset.mem_sdiff.mp hp₁).1 (Finset.mem_sdiff.mp hp₂).1
      (by rw [(hP_full p₁ hp₁).2.2.2.1, pow_one, add_comm]; exact hd₁)
      (by rw [(hP_full p₂ hp₂).2.2.2.1, pow_one, add_comm]; exact hd₂)
  have hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1 := by
    intro q hq p hp hd
    have hq_info : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl | rfl
      · have hI := hP_full q hqP
        exact ⟨hI.1, ne_of_gt (lt_of_lt_of_le (by norm_num) hI.2.1), hI.2.2.2.1⟩
      · exact ⟨prime_31, by norm_num, hf31⟩
      · exact ⟨prime_223, by norm_num, hf223⟩
      · exact ⟨prime_607, by norm_num, hf607⟩
      · exact ⟨prime_8191, by norm_num, e8191⟩
    exact simple_sqf_supplier hn hq_info.1 hq_info.2.1 hq_info.2.2 (Finset.mem_sdiff.mp hp).1
      (by rw [(hP_full p hp).2.2.2.1, pow_one, add_comm]; exact hd)

  obtain ⟨z,w,hEqS,hzn,hwn,hzw,hz3,hseed,heven,hzlo,hn4,hsrc,hw3,hwlo,hwhi,hprime⟩ := witness
  have support : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n :=
    fun r => by rw [←hEqS]; exact hS r
  obtain ⟨a14,zbig⟩ := MixedSevenFermat.seed_bound hn support hfa (by clear * - ha_le; omega)
    a64 (by clear * - hzlo; omega) hw3 hwlo hwhi heven hn4 hsrc h3 h5 h19
  have hzlarge : 1500000<z := (by decide : 1500000≤4294967296).trans_lt zbig
  have values := MixedSevenValuations.valuation_exclusions hn support hzlarge hz3 a64 hseed hwlo
    h3 h5 h7 h19 h223 h607 n433 hsmall
  have valuation (k : ℕ) (row : (w,k)∈MixedSevenValuations.bounds) :=
    MixedSevenValuations.valuation_bound row values
  have hEqE : S.erase 3967={z,w} := by rw [hEqS]; simp [Ne.symm hzn,Ne.symm hwn]
  have hother : ∀ x ∈ S.erase 3967, 15292≤x := by
    intro x hx
    rw [hEqE] at hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact (by decide : 15292≤344321).trans hzlo
    · simpa only [Finset.mem_singleton.mp h] using hwlo
  have pack := SevenForest.packing_base_seven h3967S hcard4 hS_prime hother
    hP_prop hP_odd31 hP_div hP_uniq hP_sqf hq81P
    (Bsingle:=SevenForest.wBound w*(4500003/4500001)) (mul_nonneg
      (zero_le_one.trans (SevenForest.one_bound (le_trans (by norm_num) hwlo))) (by norm_num)) (by
      intro F hF
      apply SevenForest.two_fibers hzlarge hwlo hz3 hw3
      · intro s hs
        have h := hP_prop s (hF s hs).1
        exact ⟨h.1,h.2.1,h.2.2.1⟩
      · intro s hs
        obtain ⟨u,hu,eq⟩ := (hF s hs).2
        rw [hEqE] at hu
        rcases Finset.mem_insert.mp hu with rfl|h
        · exact Or.inl eq
        · exact Or.inr (eq.trans (Finset.mem_singleton.mp h)))
  have hwP := (hS_prime w (by rw [hEqS]; simp)).1
  have seven := SevenForest.seven_of_packing hwP hprime hw3 hwlo hwhi (hP_lo.trans pack)
  simp only [SevenForest.survivors,List.mem_cons,List.not_mem_nil,or_false] at seven
  rcases split_candidates seven with h|h
  · have even2 : Even (n.factorization 2) := by rw [←hfa,Nat.even_iff]; clear * - a64; omega
    have payments := MixedSevenValuations.power_from_simple_shifts hn support h hzlarge even2 heven h7 h223
    apply le_trans _ ((le_max_left A B).trans (le_max_right 64 (max A B)))
    exact left n hn hns S hS hadm hwt h4 h3 h5 h7 h19 hN h16 h64n h31 hsmall h607 h223
      n433 n991 n1213 n1783 h3967 hcase h3967S hcard4 h4096 h8192 e7933 e8191 hcard2
      hprod3967 hlarge3967 ⟨p79,hp79S,hp79ne,hp79n4,hp79dvd⟩ hsimp8191 hcard_eq3 a64 hv16381 d16381
      ⟨z,w,hEqS,hzn,hwn,hzw,hz3,hseed,heven,hzlo,hn4,hsrc,hw3,hwlo,hwhi,hprime,zbig,a14,payments,strengthen_group1 h valuation⟩
  · apply le_trans _ ((le_max_right A B).trans (le_max_right 64 (max A B)))
    exact right n hn hns S hS hadm hwt h4 h3 h5 h7 h19 hN h16 h64n h31 hsmall h607 h223
      n433 n991 n1213 n1783 h3967 hcase h3967S hcard4 h4096 h8192 e7933 e8191 hcard2
      hprod3967 hlarge3967 ⟨p79,hp79S,hp79ne,hp79n4,hp79dvd⟩ hsimp8191 hcard_eq3 a64 hv16381 d16381
      ⟨z,w,hEqS,hzn,hwn,hzw,hz3,hseed,heven,hzlo,hn4,hsrc,hw3,hwlo,hwhi,hprime,zbig,a14,strengthen_group2 h valuation⟩


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1_H2_R1
