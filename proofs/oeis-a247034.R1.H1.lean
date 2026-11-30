import OMAReductions.R_oeis_a247034_R1
import Mathlib


namespace OMA.A247034H

open OMA.S_oeis_a247034

/-- contribution of the candidate divisor `d` of `n` -/
def g (n d : ℕ) : ℕ :=
  cond (n % d == 0) (cond (Nat.blt (d * d) n) (d + n / d) (cond (d * d == n) d 0)) 0

theorem g_eq' (n d : ℕ) : g n d =
    if n % d = 0 then (if d * d < n then d + n / d else if d * d = n then d else 0) else 0 := by
  unfold g
  simp only [cond_eq_if, beq_iff_eq, Nat.blt_eq]

noncomputable def S (n : ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun d acc => acc + g n d) k

theorem S_eq (n k : ℕ) : S n k = ∑ d ∈ Finset.range k, g n d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem g_eq (n d : ℕ) (hn : 0 < n) :
    g n d = (if d ∣ n ∧ d * d < n then d + n / d else 0) + (if d * d = n then d else 0) := by
  rw [g_eq']
  by_cases h1 : d ∣ n
  · have : n % d = 0 := Nat.mod_eq_zero_of_dvd h1
    by_cases h2 : d * d < n
    · have h3 : d * d ≠ n := by omega
      simp [this, h1, h2, h3]
    · by_cases h3 : d * d = n
      · simp [this, h1, h2, h3]
      · simp [this, h1, h2, h3]
  · have : n % d ≠ 0 := fun h => h1 (Nat.dvd_of_mod_eq_zero h)
    have h3 : d * d ≠ n := fun h => h1 ⟨d, h.symm⟩
    simp [this, h1, h3]

theorem sigma_eq_S (b n : ℕ) (hn : 0 < n) (hb : n < b * b) :
    ArithmeticFunction.sigma 1 n = S n b := by
  rw [ArithmeticFunction.sigma_one_apply, S_eq]
  have hlt : ∀ d, d * d ≤ n → d < b := fun d hd => by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul h h
    omega
  have hA : n.divisors.filter (fun d => d * d < n) =
      (Finset.range b).filter (fun d => d ∣ n ∧ d * d < n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨hlt d h2.le, h1, h2⟩
    · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, hn.ne'⟩, h2⟩
  have hB : (n.divisors.filter (fun d => ¬ d * d < n)).filter (fun d => d * d = n) =
      (Finset.range b).filter (fun d => d * d = n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨_, _⟩, _⟩, h2⟩; exact ⟨hlt d h2.le, h2⟩
    · rintro ⟨_, h2⟩
      exact ⟨⟨⟨⟨d, h2.symm⟩, hn.ne'⟩, by omega⟩, h2⟩
  have hC : ∑ d ∈ (n.divisors.filter (fun d => ¬ d * d < n)).filter (fun d => ¬ d * d = n), d =
      ∑ d ∈ n.divisors.filter (fun d => d * d < n), n / d := by
    symm
    apply Finset.sum_nbij' (fun d => n / d) (fun d => n / d)
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, _⟩, hdd⟩ := hd
      obtain ⟨e, rfl⟩ := hdn
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rw [Nat.mul_div_cancel_left e hd0]
      have : d < e := by
        by_contra h; push Not at h
        have := Nat.mul_le_mul_left d h
        rw [Nat.mul_comm d e] at hdd
        nlinarith
      refine ⟨⟨⟨Dvd.intro_left d rfl, hn.ne'⟩, ?_⟩, ?_⟩
      · intro h2; have := Nat.mul_lt_mul_of_pos_right this (by omega : 0 < e); omega
      · intro h2; have := Nat.mul_lt_mul_of_pos_right this (by omega : 0 < e); omega
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨hdn, _⟩, hdd1⟩, hdd2⟩ := hd
      obtain ⟨e, rfl⟩ := hdn
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rw [Nat.mul_div_cancel_left e hd0]
      have : e < d := by
        by_contra h; push Not at h
        have := Nat.mul_le_mul_left d h
        rcases this.lt_or_eq with h3 | h3
        · exact hdd1 h3
        · exact hdd2 h3
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      refine ⟨⟨Dvd.intro d (Nat.mul_comm e d ▸ rfl), hn.ne'⟩, ?_⟩
      have := Nat.mul_lt_mul_of_lt_of_le this (le_refl e) he0
      nlinarith
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hn.ne'
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1.1 hn.ne'
    · intro d hd; rfl
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d * d < n),
    ← Finset.sum_filter_add_sum_filter_not (n.divisors.filter (fun d => ¬ d * d < n))
      (fun d => d * d = n), hC, hB, hA]
  rw [Finset.sum_congr rfl (fun d _ => g_eq n d hn), Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_add_distrib]
  ring

theorem abund_lt_iff (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    abundancy x < abundancy y ↔
      ArithmeticFunction.sigma 1 x * y < ArithmeticFunction.sigma 1 y * x := by
  unfold abundancy
  rw [div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  norm_cast

/-- indicator of `v * y < σ(y) * x`, with `σ(y)` computed by `S y b` -/
noncomputable def h (b x v y : ℕ) : ℕ := cond (Nat.blt (v * y) (S y b * x)) 1 0

theorem h_eq' (b x v y : ℕ) : h b x v y = if v * y < S y b * x then 1 else 0 := by
  unfold h
  simp only [cond_eq_if, Nat.blt_eq]

noncomputable def Cr (b x v lo : ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun i acc => acc + h b x v (lo + i)) k

theorem Cr_eq (b x v lo k : ℕ) : Cr b x v lo k = ∑ i ∈ Finset.range k, h b x v (lo + i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem step (b x v a k s t u : ℕ) (h1 : ∑ y ∈ Finset.range a, h b x v y = s)
    (h2 : Cr b x v a k = t) (h3 : s + t = u) : ∑ y ∈ Finset.range (a + k), h b x v y = u := by
  rw [Finset.sum_range_add, h1, ← Cr_eq, h2, h3]

theorem count_eq (b x v : ℕ) (hx : 0 < x) (hb : x < b * b)
    (hv : ArithmeticFunction.sigma 1 x = v) :
    count x = ∑ y ∈ Finset.range x, h b x v y := by
  unfold count
  rw [Finset.card_filter, Finset.range_eq_Ico]
  rw [Finset.sum_eq_sum_Ico_succ_bot hx]
  have hS0 : S 0 b = 0 := by
    rw [S_eq]
    apply Finset.sum_eq_zero
    intro d _
    rw [g_eq']
    split_ifs with h1 h2 h3 <;> simp_all
  have h0 : h b x v 0 = 0 := by rw [h_eq', hS0]; simp
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.mem_Ico] at hy
  have key : abundancy x < abundancy y ↔ v * y < S y b * x := by
    rw [abund_lt_iff x y hx (by omega), hv, sigma_eq_S b y (by omega) (by nlinarith)]
  rw [h_eq']
  by_cases hc : v * y < S y b * x
  · rw [if_pos (key.2 hc), if_pos hc]
  · rw [if_neg (fun h' => hc (key.1 h')), if_neg hc]

theorem c0_0 : Cr 2 1 1 0 1 = 0 := by decide +kernel

theorem w0 : count 1 = 0 := by
  rw [count_eq 2 1 1 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 2 1 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 2 1 1 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 1, h 2 1 1 y = 0 :=
    step 2 1 1 0 1 0 0 0 e0 c0_0 rfl
  exact e1

theorem c1_0 : Cr 2 3 4 0 3 = 1 := by decide +kernel

theorem w1 : count 3 = 1 := by
  rw [count_eq 2 3 4 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 2 3 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 2 3 4 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 3, h 2 3 4 y = 1 :=
    step 2 3 4 0 3 0 1 1 e0 c1_0 rfl
  exact e1

theorem c2_0 : Cr 4 10 18 0 10 = 2 := by decide +kernel

theorem w2 : count 10 = 2 := by
  rw [count_eq 4 10 18 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 4 10 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 4 10 18 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 10, h 4 10 18 y = 2 :=
    step 4 10 18 0 10 0 2 2 e0 c2_0 rfl
  exact e1

theorem c3_0 : Cr 3 5 6 0 5 = 3 := by decide +kernel

theorem w3 : count 5 = 3 := by
  rw [count_eq 3 5 6 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 3 5 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 3 5 6 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 5, h 3 5 6 y = 3 :=
    step 3 5 6 0 5 0 3 3 e0 c3_0 rfl
  exact e1

theorem c4_0 : Cr 4 9 13 0 9 = 4 := by decide +kernel

theorem w4 : count 9 = 4 := by
  rw [count_eq 4 9 13 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 4 9 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 4 9 13 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 9, h 4 9 13 y = 4 :=
    step 4 9 13 0 9 0 4 4 e0 c4_0 rfl
  exact e1

theorem c5_0 : Cr 3 7 8 0 7 = 5 := by decide +kernel

theorem w5 : count 7 = 5 := by
  rw [count_eq 3 7 8 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 3 7 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 3 7 8 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 7, h 3 7 8 y = 5 :=
    step 3 7 8 0 7 0 5 5 e0 c5_0 rfl
  exact e1

theorem c6_0 : Cr 4 15 24 0 15 = 6 := by decide +kernel

theorem w6 : count 15 = 6 := by
  rw [count_eq 4 15 24 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 4 15 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 4 15 24 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 15, h 4 15 24 y = 6 :=
    step 4 15 24 0 15 0 6 6 e0 c6_0 rfl
  exact e1

theorem c7_0 : Cr 6 32 63 0 32 = 7 := by decide +kernel

theorem w7 : count 32 = 7 := by
  rw [count_eq 6 32 63 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 6 32 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 6 32 63 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 32, h 6 32 63 y = 7 :=
    step 6 32 63 0 32 0 7 7 e0 c7_0 rfl
  exact e1

theorem c8_0 : Cr 12 132 336 0 132 = 8 := by decide +kernel

theorem w8 : count 132 = 8 := by
  rw [count_eq 12 132 336 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 12 132 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 12 132 336 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 132, h 12 132 336 y = 8 :=
    step 12 132 336 0 132 0 8 8 e0 c8_0 rfl
  exact e1

theorem c9_0 : Cr 4 11 12 0 11 = 9 := by decide +kernel

theorem w9 : count 11 = 9 := by
  rw [count_eq 4 11 12 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 4 11 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 4 11 12 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 11, h 4 11 12 y = 9 :=
    step 4 11 12 0 11 0 9 9 e0 c9_0 rfl
  exact e1

theorem c10_0 : Cr 5 21 32 0 21 = 10 := by decide +kernel

theorem w10 : count 21 = 10 := by
  rw [count_eq 5 21 32 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 5 21 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 5 21 32 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 21, h 5 21 32 y = 10 :=
    step 5 21 32 0 21 0 10 10 e0 c10_0 rfl
  exact e1

theorem c11_0 : Cr 4 13 14 0 13 = 11 := by decide +kernel

theorem w11 : count 13 = 11 := by
  rw [count_eq 4 13 14 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 4 13 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 4 13 14 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 13, h 4 13 14 y = 11 :=
    step 4 13 14 0 13 0 11 11 e0 c11_0 rfl
  exact e1

theorem c12_0 : Cr 7 44 84 0 44 = 12 := by decide +kernel

theorem w12 : count 44 = 12 := by
  rw [count_eq 7 44 84 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 7 44 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 7 44 84 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 44, h 7 44 84 y = 12 :=
    step 7 44 84 0 44 0 12 12 e0 c12_0 rfl
  exact e1

theorem c13_0 : Cr 9 70 144 0 70 = 13 := by decide +kernel

theorem w13 : count 70 = 13 := by
  rw [count_eq 9 70 144 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 9 70 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 9 70 144 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 70, h 9 70 144 y = 13 :=
    step 9 70 144 0 70 0 13 13 e0 c13_0 rfl
  exact e1

theorem c14_0 : Cr 8 52 98 0 52 = 14 := by decide +kernel

theorem w14 : count 52 = 14 := by
  rw [count_eq 8 52 98 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 8 52 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 8 52 98 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 52, h 8 52 98 y = 14 :=
    step 8 52 98 0 52 0 14 14 e0 c14_0 rfl
  exact e1

theorem c15_0 : Cr 5 17 18 0 17 = 15 := by decide +kernel

theorem w15 : count 17 = 15 := by
  rw [count_eq 5 17 18 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 5 17 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 5 17 18 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 17, h 5 17 18 y = 15 :=
    step 5 17 18 0 17 0 15 15 e0 c15_0 rfl
  exact e1

theorem c16_0 : Cr 6 25 31 0 25 = 16 := by decide +kernel

theorem w16 : count 25 = 16 := by
  rw [count_eq 6 25 31 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 6 25 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 6 25 31 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 25, h 6 25 31 y = 16 :=
    step 6 25 31 0 25 0 16 16 e0 c16_0 rfl
  exact e1

theorem c17_0 : Cr 5 19 20 0 19 = 17 := by decide +kernel

theorem w17 : count 19 = 17 := by
  rw [count_eq 5 19 20 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 5 19 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 5 19 20 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 19, h 5 19 20 y = 17 :=
    step 5 19 20 0 19 0 17 17 e0 c17_0 rfl
  exact e1

theorem c18_0 : Cr 7 38 60 0 38 = 18 := by decide +kernel

theorem w18 : count 38 = 18 := by
  rw [count_eq 7 38 60 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 7 38 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 7 38 60 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 38, h 7 38 60 y = 18 :=
    step 7 38 60 0 38 0 18 18 e0 c18_0 rfl
  exact e1

theorem c19_0 : Cr 6 33 48 0 33 = 19 := by decide +kernel

theorem w19 : count 33 = 19 := by
  rw [count_eq 6 33 48 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 6 33 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 6 33 48 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 33, h 6 33 48 y = 19 :=
    step 6 33 48 0 33 0 19 19 e0 c19_0 rfl
  exact e1

theorem c20_0 : Cr 15 198 468 0 198 = 20 := by decide +kernel

theorem w20 : count 198 = 20 := by
  rw [count_eq 15 198 468 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 15 198 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 15 198 468 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 198, h 15 198 468 y = 20 :=
    step 15 198 468 0 198 0 20 20 e0 c20_0 rfl
  exact e1

theorem c21_0 : Cr 5 23 24 0 23 = 21 := by decide +kernel

theorem w21 : count 23 = 21 := by
  rw [count_eq 5 23 24 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 5 23 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 5 23 24 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 23, h 5 23 24 y = 21 :=
    step 5 23 24 0 23 0 21 21 e0 c21_0 rfl
  exact e1

theorem c22_0 : Cr 6 35 48 0 35 = 22 := by decide +kernel

theorem w22 : count 35 = 22 := by
  rw [count_eq 6 35 48 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 6 35 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 6 35 48 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 35, h 6 35 48 y = 22 :=
    step 6 35 48 0 35 0 22 22 e0 c22_0 rfl
  exact e1

theorem c23_0 : Cr 7 46 72 0 46 = 23 := by decide +kernel

theorem w23 : count 46 = 23 := by
  rw [count_eq 7 46 72 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 7 46 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 7 46 72 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 46, h 7 46 72 y = 23 :=
    step 7 46 72 0 46 0 23 23 e0 c23_0 rfl
  exact e1

theorem c24_0 : Cr 7 39 56 0 39 = 24 := by decide +kernel

theorem w24 : count 39 = 24 := by
  rw [count_eq 7 39 56 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 7 39 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 7 39 56 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 39, h 7 39 56 y = 24 :=
    step 7 39 56 0 39 0 24 24 e0 c24_0 rfl
  exact e1

theorem c25_0 : Cr 9 76 140 0 76 = 25 := by decide +kernel

theorem w25 : count 76 = 25 := by
  rw [count_eq 9 76 140 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 9 76 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 9 76 140 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 76, h 9 76 140 y = 25 :=
    step 9 76 140 0 76 0 25 25 e0 c25_0 rfl
  exact e1

theorem c26_0 : Cr 16 234 546 0 234 = 26 := by decide +kernel

theorem w26 : count 234 = 26 := by
  rw [count_eq 16 234 546 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 16 234 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 16 234 546 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 234, h 16 234 546 y = 26 :=
    step 16 234 546 0 234 0 26 26 e0 c26_0 rfl
  exact e1

theorem c27_0 : Cr 6 29 30 0 29 = 27 := by decide +kernel

theorem w27 : count 29 = 27 := by
  rw [count_eq 6 29 30 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 6 29 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 6 29 30 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 29, h 6 29 30 y = 27 :=
    step 6 29 30 0 29 0 27 27 e0 c27_0 rfl
  exact e1

theorem c28_0 : Cr 15 220 504 0 220 = 28 := by decide +kernel

theorem w28 : count 220 = 28 := by
  rw [count_eq 15 220 504 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 15 220 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 15 220 504 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 220, h 15 220 504 y = 28 :=
    step 15 220 504 0 220 0 28 28 e0 c28_0 rfl
  exact e1

theorem c29_0 : Cr 6 31 32 0 31 = 29 := by decide +kernel

theorem w29 : count 31 = 29 := by
  rw [count_eq 6 31 32 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 6 31 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 6 31 32 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 31, h 6 31 32 y = 29 :=
    step 6 31 32 0 31 0 29 29 e0 c29_0 rfl
  exact e1

theorem c30_0 : Cr 15 224 504 0 224 = 30 := by decide +kernel

theorem w30 : count 224 = 30 := by
  rw [count_eq 15 224 504 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 15 224 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 15 224 504 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 224, h 15 224 504 y = 30 :=
    step 15 224 504 0 224 0 30 30 e0 c30_0 rfl
  exact e1

theorem c31_0 : Cr 8 62 96 0 62 = 31 := by decide +kernel

theorem w31 : count 62 = 31 := by
  rw [count_eq 8 62 96 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 8 62 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 8 62 96 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 62, h 8 62 96 y = 31 :=
    step 8 62 96 0 62 0 31 31 e0 c31_0 rfl
  exact e1

theorem c32_0 : Cr 8 51 72 0 51 = 32 := by decide +kernel

theorem w32 : count 51 = 32 := by
  rw [count_eq 8 51 72 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 8 51 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 8 51 72 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 51, h 8 51 72 y = 32 :=
    step 8 51 72 0 51 0 32 32 e0 c32_0 rfl
  exact e1

theorem c33_0 : Cr 12 136 270 0 136 = 33 := by decide +kernel

theorem w33 : count 136 = 33 := by
  rw [count_eq 12 136 270 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 12 136 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 12 136 270 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 136, h 12 136 270 y = 33 :=
    step 12 136 270 0 136 0 33 33 e0 c33_0 rfl
  exact e1

theorem c34_0 : Cr 17 260 588 0 260 = 34 := by decide +kernel

theorem w34 : count 260 = 34 := by
  rw [count_eq 17 260 588 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 17 260 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 17 260 588 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 260, h 17 260 588 y = 34 :=
    step 17 260 588 0 260 0 34 34 e0 c34_0 rfl
  exact e1

theorem c35_0 : Cr 7 37 38 0 37 = 35 := by decide +kernel

theorem w35 : count 37 = 35 := by
  rw [count_eq 7 37 38 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 7 37 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 7 37 38 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 37, h 7 37 38 y = 35 :=
    step 7 37 38 0 37 0 35 35 e0 c35_0 rfl
  exact e1

theorem c36_0 : Cr 8 57 80 0 57 = 36 := by decide +kernel

theorem w36 : count 57 = 36 := by
  rw [count_eq 8 57 80 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 8 57 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 8 57 80 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 57, h 8 57 80 y = 36 :=
    step 8 57 80 0 57 0 36 36 e0 c36_0 rfl
  exact e1

theorem c37_0 : Cr 8 55 72 0 55 = 37 := by decide +kernel

theorem w37 : count 55 = 37 := by
  rw [count_eq 8 55 72 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 8 55 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 8 55 72 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 55, h 8 55 72 y = 37 :=
    step 8 55 72 0 55 0 37 37 e0 c37_0 rfl
  exact e1

theorem c38_0 : Cr 9 74 114 0 74 = 38 := by decide +kernel

theorem w38 : count 74 = 38 := by
  rw [count_eq 9 74 114 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 9 74 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 9 74 114 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 74, h 9 74 114 y = 38 :=
    step 9 74 114 0 74 0 38 38 e0 c38_0 rfl
  exact e1

theorem c39_0 : Cr 7 41 42 0 41 = 39 := by decide +kernel

theorem w39 : count 41 = 39 := by
  rw [count_eq 7 41 42 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 7 41 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 7 41 42 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 41, h 7 41 42 y = 39 :=
    step 7 41 42 0 41 0 39 39 e0 c39_0 rfl
  exact e1

theorem c40_0 : Cr 35 1170 3276 0 1170 = 40 := by decide +kernel

theorem w40 : count 1170 = 40 := by
  rw [count_eq 35 1170 3276 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 35 1170 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 35 1170 3276 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 1170, h 35 1170 3276 y = 40 :=
    step 35 1170 3276 0 1170 0 40 40 e0 c40_0 rfl
  exact e1

theorem c41_0 : Cr 7 43 44 0 43 = 41 := by decide +kernel

theorem w41 : count 43 = 41 := by
  rw [count_eq 7 43 44 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 7 43 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 7 43 44 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 43, h 7 43 44 y = 41 :=
    step 7 43 44 0 43 0 41 41 e0 c41_0 rfl
  exact e1

theorem c42_0 : Cr 15 196 399 0 196 = 42 := by decide +kernel

theorem w42 : count 196 = 42 := by
  rw [count_eq 15 196 399 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 15 196 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 15 196 399 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 196, h 15 196 399 y = 42 :=
    step 15 196 399 0 196 0 42 42 e0 c42_0 rfl
  exact e1

theorem c43_0 : Cr 10 82 126 0 82 = 43 := by decide +kernel

theorem w43 : count 82 = 43 := by
  rw [count_eq 10 82 126 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 10 82 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 10 82 126 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 82, h 10 82 126 y = 43 :=
    step 10 82 126 0 82 0 43 43 e0 c43_0 rfl
  exact e1

theorem c44_0 : Cr 9 69 96 0 69 = 44 := by decide +kernel

theorem w44 : count 69 = 44 := by
  rw [count_eq 9 69 96 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 9 69 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 9 69 96 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 69, h 9 69 96 y = 44 :=
    step 9 69 96 0 69 0 44 44 e0 c44_0 rfl
  exact e1

theorem c45_0 : Cr 7 47 48 0 47 = 45 := by decide +kernel

theorem w45 : count 47 = 45 := by
  rw [count_eq 7 47 48 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 7 47 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 7 47 48 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 47, h 7 47 48 y = 45 :=
    step 7 47 48 0 47 0 45 45 e0 c45_0 rfl
  exact e1

theorem c46_0 : Cr 103 10440 35100 0 582 = 0 := by decide +kernel

theorem c46_1 : Cr 103 10440 35100 582 582 = 1 := by decide +kernel

theorem c46_2 : Cr 103 10440 35100 1164 582 = 3 := by decide +kernel

theorem c46_3 : Cr 103 10440 35100 1746 582 = 1 := by decide +kernel

theorem c46_4 : Cr 103 10440 35100 2328 582 = 3 := by decide +kernel

theorem c46_5 : Cr 103 10440 35100 2910 582 = 1 := by decide +kernel

theorem c46_6 : Cr 103 10440 35100 3492 582 = 3 := by decide +kernel

theorem c46_7 : Cr 103 10440 35100 4074 582 = 3 := by decide +kernel

theorem c46_8 : Cr 103 10440 35100 4656 582 = 2 := by decide +kernel

theorem c46_9 : Cr 103 10440 35100 5238 582 = 5 := by decide +kernel

theorem c46_10 : Cr 103 10440 35100 5820 582 = 5 := by decide +kernel

theorem c46_11 : Cr 103 10440 35100 6402 582 = 4 := by decide +kernel

theorem c46_12 : Cr 103 10440 35100 6984 582 = 3 := by decide +kernel

theorem c46_13 : Cr 103 10440 35100 7566 582 = 2 := by decide +kernel

theorem c46_14 : Cr 103 10440 35100 8148 582 = 3 := by decide +kernel

theorem c46_15 : Cr 103 10440 35100 8730 582 = 3 := by decide +kernel

theorem c46_16 : Cr 103 10440 35100 9312 582 = 2 := by decide +kernel

theorem c46_17 : Cr 103 10440 35100 9894 546 = 2 := by decide +kernel

theorem w46 : count 10440 = 46 := by
  rw [count_eq 103 10440 35100 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 103 10440 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 103 10440 35100 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 582, h 103 10440 35100 y = 0 :=
    step 103 10440 35100 0 582 0 0 0 e0 c46_0 rfl
  have e2 : ∑ y ∈ Finset.range 1164, h 103 10440 35100 y = 1 :=
    step 103 10440 35100 582 582 0 1 1 e1 c46_1 rfl
  have e3 : ∑ y ∈ Finset.range 1746, h 103 10440 35100 y = 4 :=
    step 103 10440 35100 1164 582 1 3 4 e2 c46_2 rfl
  have e4 : ∑ y ∈ Finset.range 2328, h 103 10440 35100 y = 5 :=
    step 103 10440 35100 1746 582 4 1 5 e3 c46_3 rfl
  have e5 : ∑ y ∈ Finset.range 2910, h 103 10440 35100 y = 8 :=
    step 103 10440 35100 2328 582 5 3 8 e4 c46_4 rfl
  have e6 : ∑ y ∈ Finset.range 3492, h 103 10440 35100 y = 9 :=
    step 103 10440 35100 2910 582 8 1 9 e5 c46_5 rfl
  have e7 : ∑ y ∈ Finset.range 4074, h 103 10440 35100 y = 12 :=
    step 103 10440 35100 3492 582 9 3 12 e6 c46_6 rfl
  have e8 : ∑ y ∈ Finset.range 4656, h 103 10440 35100 y = 15 :=
    step 103 10440 35100 4074 582 12 3 15 e7 c46_7 rfl
  have e9 : ∑ y ∈ Finset.range 5238, h 103 10440 35100 y = 17 :=
    step 103 10440 35100 4656 582 15 2 17 e8 c46_8 rfl
  have e10 : ∑ y ∈ Finset.range 5820, h 103 10440 35100 y = 22 :=
    step 103 10440 35100 5238 582 17 5 22 e9 c46_9 rfl
  have e11 : ∑ y ∈ Finset.range 6402, h 103 10440 35100 y = 27 :=
    step 103 10440 35100 5820 582 22 5 27 e10 c46_10 rfl
  have e12 : ∑ y ∈ Finset.range 6984, h 103 10440 35100 y = 31 :=
    step 103 10440 35100 6402 582 27 4 31 e11 c46_11 rfl
  have e13 : ∑ y ∈ Finset.range 7566, h 103 10440 35100 y = 34 :=
    step 103 10440 35100 6984 582 31 3 34 e12 c46_12 rfl
  have e14 : ∑ y ∈ Finset.range 8148, h 103 10440 35100 y = 36 :=
    step 103 10440 35100 7566 582 34 2 36 e13 c46_13 rfl
  have e15 : ∑ y ∈ Finset.range 8730, h 103 10440 35100 y = 39 :=
    step 103 10440 35100 8148 582 36 3 39 e14 c46_14 rfl
  have e16 : ∑ y ∈ Finset.range 9312, h 103 10440 35100 y = 42 :=
    step 103 10440 35100 8730 582 39 3 42 e15 c46_15 rfl
  have e17 : ∑ y ∈ Finset.range 9894, h 103 10440 35100 y = 44 :=
    step 103 10440 35100 9312 582 42 2 44 e16 c46_16 rfl
  have e18 : ∑ y ∈ Finset.range 10440, h 103 10440 35100 y = 46 :=
    step 103 10440 35100 9894 546 44 2 46 e17 c46_17 rfl
  exact e18

theorem c47_0 : Cr 13 154 288 0 154 = 47 := by decide +kernel

theorem w47 : count 154 = 47 := by
  rw [count_eq 13 154 288 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 13 154 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 13 154 288 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 154, h 13 154 288 y = 47 :=
    step 13 154 288 0 154 0 47 47 e0 c47_0 rfl
  exact e1

theorem c48_0 : Cr 15 222 456 0 222 = 48 := by decide +kernel

theorem w48 : count 222 = 48 := by
  rw [count_eq 15 222 456 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 15 222 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 15 222 456 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 222, h 15 222 456 y = 48 :=
    step 15 222 456 0 222 0 48 48 e0 c48_0 rfl
  exact e1

theorem c49_0 : Cr 10 94 144 0 94 = 49 := by decide +kernel

theorem w49 : count 94 = 49 := by
  rw [count_eq 10 94 144 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 10 94 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 10 94 144 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 94, h 10 94 144 y = 49 :=
    step 10 94 144 0 94 0 49 49 e0 c49_0 rfl
  exact e1

theorem c50_0 : Cr 23 520 1260 0 520 = 50 := by decide +kernel

theorem w50 : count 520 = 50 := by
  rw [count_eq 23 520 1260 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 23 520 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 23 520 1260 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 520, h 23 520 1260 y = 50 :=
    step 23 520 1260 0 520 0 50 50 e0 c50_0 rfl
  exact e1

theorem c51_0 : Cr 8 53 54 0 53 = 51 := by decide +kernel

theorem w51 : count 53 = 51 := by
  rw [count_eq 8 53 54 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 8 53 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 8 53 54 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 53, h 8 53 54 y = 51 :=
    step 8 53 54 0 53 0 51 51 e0 c51_0 rfl
  exact e1

theorem c52_0 : Cr 28 744 1920 0 744 = 52 := by decide +kernel

theorem w52 : count 744 = 52 := by
  rw [count_eq 28 744 1920 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 28 744 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 28 744 1920 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 744, h 28 744 1920 y = 52 :=
    step 28 744 1920 0 744 0 52 52 e0 c52_0 rfl
  exact e1

theorem c53_0 : Cr 13 148 266 0 148 = 53 := by decide +kernel

theorem w53 : count 148 = 53 := by
  rw [count_eq 13 148 266 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 13 148 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 13 148 266 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 148, h 13 148 266 y = 53 :=
    step 13 148 266 0 148 0 53 53 e0 c53_0 rfl
  exact e1

theorem c54_0 : Cr 9 77 96 0 77 = 54 := by decide +kernel

theorem w54 : count 77 = 54 := by
  rw [count_eq 9 77 96 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 9 77 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 9 77 96 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 77, h 9 77 96 y = 54 :=
    step 9 77 96 0 77 0 54 54 e0 c54_0 rfl
  exact e1

theorem c55_0 : Cr 14 190 360 0 190 = 55 := by decide +kernel

theorem w55 : count 190 = 55 := by
  rw [count_eq 14 190 360 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 14 190 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 14 190 360 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 190, h 14 190 360 y = 55 :=
    step 14 190 360 0 190 0 55 55 e0 c55_0 rfl
  exact e1

theorem c56_0 : Cr 10 87 120 0 87 = 56 := by decide +kernel

theorem w56 : count 87 = 56 := by
  rw [count_eq 10 87 120 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 10 87 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 10 87 120 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 87, h 10 87 120 y = 56 :=
    step 10 87 120 0 87 0 56 56 e0 c56_0 rfl
  exact e1

theorem c57_0 : Cr 8 59 60 0 59 = 57 := by decide +kernel

theorem w57 : count 59 = 57 := by
  rw [count_eq 8 59 60 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 8 59 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 8 59 60 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 59, h 8 59 60 y = 57 :=
    step 8 59 60 0 59 0 57 57 e0 c57_0 rfl
  exact e1

theorem c58_0 : Cr 14 182 336 0 182 = 58 := by decide +kernel

theorem w58 : count 182 = 58 := by
  rw [count_eq 14 182 336 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 14 182 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 14 182 336 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 182, h 14 182 336 y = 58 :=
    step 14 182 336 0 182 0 58 58 e0 c58_0 rfl
  exact e1

theorem c59_0 : Cr 8 61 62 0 61 = 59 := by decide +kernel

theorem w59 : count 61 = 59 := by
  rw [count_eq 8 61 62 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 8 61 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 8 61 62 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 61, h 8 61 62 y = 59 :=
    step 8 61 62 0 61 0 59 59 e0 c59_0 rfl
  exact e1

theorem c60_0 : Cr 10 93 128 0 93 = 60 := by decide +kernel

theorem w60 : count 93 = 60 := by
  rw [count_eq 10 93 128 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 10 93 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 10 93 128 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 93, h 10 93 128 y = 60 :=
    step 10 93 128 0 93 0 60 60 e0 c60_0 rfl
  exact e1

theorem c61_0 : Cr 19 352 756 0 352 = 61 := by decide +kernel

theorem w61 : count 352 = 61 := by
  rw [count_eq 19 352 756 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 19 352 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 19 352 756 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 352, h 19 352 756 y = 61 :=
    step 19 352 756 0 352 0 61 61 e0 c61_0 rfl
  exact e1

theorem c62_0 : Cr 19 350 744 0 350 = 62 := by decide +kernel

theorem w62 : count 350 = 62 := by
  rw [count_eq 19 350 744 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 19 350 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 19 350 744 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 350, h 19 350 744 y = 62 :=
    step 19 350 744 0 350 0 62 62 e0 c62_0 rfl
  exact e1

theorem c63_0 : Cr 13 165 288 0 165 = 63 := by decide +kernel

theorem w63 : count 165 = 63 := by
  rw [count_eq 13 165 288 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 13 165 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 13 165 288 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 165, h 13 165 288 y = 63 :=
    step 13 165 288 0 165 0 63 63 e0 c63_0 rfl
  exact e1

theorem c64_0 : Cr 11 118 180 0 118 = 64 := by decide +kernel

theorem w64 : count 118 = 64 := by
  rw [count_eq 11 118 180 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 11 118 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 11 118 180 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 118, h 11 118 180 y = 64 :=
    step 11 118 180 0 118 0 64 64 e0 c64_0 rfl
  exact e1

theorem c65_0 : Cr 9 67 68 0 67 = 65 := by decide +kernel

theorem w65 : count 67 = 65 := by
  rw [count_eq 9 67 68 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 9 67 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 9 67 68 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 67, h 9 67 68 y = 65 :=
    step 9 67 68 0 67 0 65 65 e0 c65_0 rfl
  exact e1

theorem c66_0 : Cr 10 91 112 0 91 = 66 := by decide +kernel

theorem w66 : count 91 = 66 := by
  rw [count_eq 10 91 112 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 10 91 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 10 91 112 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 91, h 10 91 112 y = 66 :=
    step 10 91 112 0 91 0 66 66 e0 c66_0 rfl
  exact e1

theorem c67_0 : Cr 10 95 120 0 95 = 67 := by decide +kernel

theorem w67 : count 95 = 67 := by
  rw [count_eq 10 95 120 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 10 95 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 10 95 120 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 95, h 10 95 120 y = 67 :=
    step 10 95 120 0 95 0 67 67 e0 c67_0 rfl
  exact e1

theorem c68_0 : Cr 45 1944 5460 0 1333 = 47 := by decide +kernel

theorem c68_1 : Cr 45 1944 5460 1333 611 = 21 := by decide +kernel

theorem w68 : count 1944 = 68 := by
  rw [count_eq 45 1944 5460 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 45 1944 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 45 1944 5460 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 1333, h 45 1944 5460 y = 47 :=
    step 45 1944 5460 0 1333 0 47 47 e0 c68_0 rfl
  have e2 : ∑ y ∈ Finset.range 1944, h 45 1944 5460 y = 68 :=
    step 45 1944 5460 1333 611 47 21 68 e1 c68_1 rfl
  exact e2

theorem c69_0 : Cr 9 71 72 0 71 = 69 := by decide +kernel

theorem w69 : count 71 = 69 := by
  rw [count_eq 9 71 72 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 9 71 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 9 71 72 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 71, h 9 71 72 y = 69 :=
    step 9 71 72 0 71 0 69 69 e0 c69_0 rfl
  exact e1

theorem c70_0 : Cr 14 188 336 0 188 = 70 := by decide +kernel

theorem w70 : count 188 = 70 := by
  rw [count_eq 14 188 336 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 14 188 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 14 188 336 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 188, h 14 188 336 y = 70 :=
    step 14 188 336 0 188 0 70 70 e0 c70_0 rfl
  exact e1

theorem c71_0 : Cr 9 73 74 0 73 = 71 := by decide +kernel

theorem w71 : count 73 = 71 := by
  rw [count_eq 9 73 74 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 9 73 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 9 73 74 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 73, h 9 73 74 y = 71 :=
    step 9 73 74 0 73 0 71 71 e0 c71_0 rfl
  exact e1

theorem c72_0 : Cr 38 1392 3720 0 1392 = 72 := by decide +kernel

theorem w72 : count 1392 = 72 := by
  rw [count_eq 38 1392 3720 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 38 1392 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 38 1392 3720 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 1392, h 38 1392 3720 y = 72 :=
    step 38 1392 3720 0 1392 0 72 72 e0 c72_0 rfl
  exact e1

theorem c73_0 : Cr 11 111 152 0 111 = 73 := by decide +kernel

theorem w73 : count 111 = 73 := by
  rw [count_eq 11 111 152 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 11 111 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 11 111 152 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 111, h 11 111 152 y = 73 :=
    step 11 111 152 0 111 0 73 73 e0 c73_0 rfl
  exact e1

theorem c74_0 : Cr 25 616 1440 0 616 = 74 := by decide +kernel

theorem w74 : count 616 = 74 := by
  rw [count_eq 25 616 1440 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 25 616 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 25 616 1440 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 616, h 25 616 1440 y = 74 :=
    step 25 616 1440 0 616 0 74 74 e0 c74_0 rfl
  exact e1

theorem c75_0 : Cr 29 800 1953 0 800 = 75 := by decide +kernel

theorem w75 : count 800 = 75 := by
  rw [count_eq 29 800 1953 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 29 800 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 29 800 1953 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 800, h 29 800 1953 y = 75 :=
    step 29 800 1953 0 800 0 75 75 e0 c75_0 rfl
  exact e1

theorem c76_0 : Cr 16 250 468 0 250 = 76 := by decide +kernel

theorem w76 : count 250 = 76 := by
  rw [count_eq 16 250 468 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 16 250 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 16 250 468 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 250, h 16 250 468 y = 76 :=
    step 16 250 468 0 250 0 76 76 e0 c76_0 rfl
  exact e1

theorem c77_0 : Cr 9 79 80 0 79 = 77 := by decide +kernel

theorem w77 : count 79 = 77 := by
  rw [count_eq 9 79 80 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 9 79 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 9 79 80 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 79, h 9 79 80 y = 77 :=
    step 9 79 80 0 79 0 77 77 e0 c77_0 rfl
  exact e1

theorem c78_0 : Cr 12 142 216 0 142 = 78 := by decide +kernel

theorem w78 : count 142 = 78 := by
  rw [count_eq 12 142 216 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 12 142 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 12 142 216 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 142, h 12 142 216 y = 78 :=
    step 12 142 216 0 142 0 78 78 e0 c78_0 rfl
  exact e1

theorem c79_0 : Cr 15 212 378 0 212 = 79 := by decide +kernel

theorem w79 : count 212 = 79 := by
  rw [count_eq 15 212 378 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 15 212 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 15 212 378 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 212, h 15 212 378 y = 79 :=
    step 15 212 378 0 212 0 79 79 e0 c79_0 rfl
  exact e1

theorem c80_0 : Cr 13 146 222 0 146 = 80 := by decide +kernel

theorem w80 : count 146 = 80 := by
  rw [count_eq 13 146 222 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 13 146 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 13 146 222 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 146, h 13 146 222 y = 80 :=
    step 13 146 222 0 146 0 80 80 e0 c80_0 rfl
  exact e1

theorem c81_0 : Cr 10 83 84 0 83 = 81 := by decide +kernel

theorem w81 : count 83 = 81 := by
  rw [count_eq 10 83 84 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 10 83 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 10 83 84 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 83, h 10 83 84 y = 81 :=
    step 10 83 84 0 83 0 81 81 e0 c81_0 rfl
  exact e1

theorem c82_0 : Cr 18 296 570 0 296 = 82 := by decide +kernel

theorem w82 : count 296 = 82 := by
  rw [count_eq 18 296 570 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 18 296 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 18 296 570 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 296, h 18 296 570 y = 82 :=
    step 18 296 570 0 296 0 82 82 e0 c82_0 rfl
  exact e1

theorem c83_0 : Cr 24 558 1248 0 558 = 83 := by decide +kernel

theorem w83 : count 558 = 83 := by
  rw [count_eq 24 558 1248 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 24 558 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 24 558 1248 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 558, h 24 558 1248 y = 83 :=
    step 24 558 1248 0 558 0 83 83 e0 c83_0 rfl
  exact e1

theorem c84_0 : Cr 33 1040 2604 0 1040 = 84 := by decide +kernel

theorem w84 : count 1040 = 84 := by
  rw [count_eq 33 1040 2604 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 33 1040 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 33 1040 2604 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 1040, h 33 1040 2604 y = 84 :=
    step 33 1040 2604 0 1040 0 84 84 e0 c84_0 rfl
  exact e1

theorem c85_0 : Cr 12 129 176 0 129 = 85 := by decide +kernel

theorem w85 : count 129 = 85 := by
  rw [count_eq 12 129 176 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 12 129 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 12 129 176 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 129, h 12 129 176 y = 85 :=
    step 12 129 176 0 129 0 85 85 e0 c85_0 rfl
  exact e1

theorem c86_0 : Cr 20 368 744 0 368 = 86 := by decide +kernel

theorem w86 : count 368 = 86 := by
  rw [count_eq 20 368 744 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 20 368 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 20 368 744 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 368, h 20 368 744 y = 86 :=
    step 20 368 744 0 368 0 86 86 e0 c86_0 rfl
  exact e1

theorem c87_0 : Cr 10 89 90 0 89 = 87 := by decide +kernel

theorem w87 : count 89 = 87 := by
  rw [count_eq 10 89 90 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 10 89 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 10 89 90 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 89, h 10 89 90 y = 87 :=
    step 10 89 90 0 89 0 87 87 e0 c87_0 rfl
  exact e1

theorem c88_0 : Cr 11 119 144 0 119 = 88 := by decide +kernel

theorem w88 : count 119 = 88 := by
  rw [count_eq 11 119 144 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 11 119 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 11 119 144 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 119, h 11 119 144 y = 88 :=
    step 11 119 144 0 119 0 88 88 e0 c88_0 rfl
  exact e1

theorem c89_0 : Cr 12 125 156 0 125 = 89 := by decide +kernel

theorem w89 : count 125 = 89 := by
  rw [count_eq 12 125 156 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 12 125 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 12 125 156 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 125, h 12 125 156 y = 89 :=
    step 12 125 156 0 125 0 89 89 e0 c89_0 rfl
  exact e1

theorem c90_0 : Cr 70 4896 14742 0 857 = 12 := by decide +kernel

theorem c90_1 : Cr 70 4896 14742 857 857 = 14 := by decide +kernel

theorem c90_2 : Cr 70 4896 14742 1714 857 = 16 := by decide +kernel

theorem c90_3 : Cr 70 4896 14742 2571 857 = 19 := by decide +kernel

theorem c90_4 : Cr 70 4896 14742 3428 857 = 15 := by decide +kernel

theorem c90_5 : Cr 70 4896 14742 4285 611 = 14 := by decide +kernel

theorem w90 : count 4896 = 90 := by
  rw [count_eq 70 4896 14742 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 70 4896 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 70 4896 14742 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 857, h 70 4896 14742 y = 12 :=
    step 70 4896 14742 0 857 0 12 12 e0 c90_0 rfl
  have e2 : ∑ y ∈ Finset.range 1714, h 70 4896 14742 y = 26 :=
    step 70 4896 14742 857 857 12 14 26 e1 c90_1 rfl
  have e3 : ∑ y ∈ Finset.range 2571, h 70 4896 14742 y = 42 :=
    step 70 4896 14742 1714 857 26 16 42 e2 c90_2 rfl
  have e4 : ∑ y ∈ Finset.range 3428, h 70 4896 14742 y = 61 :=
    step 70 4896 14742 2571 857 42 19 61 e3 c90_3 rfl
  have e5 : ∑ y ∈ Finset.range 4285, h 70 4896 14742 y = 76 :=
    step 70 4896 14742 3428 857 61 15 76 e4 c90_4 rfl
  have e6 : ∑ y ∈ Finset.range 4896, h 70 4896 14742 y = 90 :=
    step 70 4896 14742 4285 611 76 14 90 e5 c90_5 rfl
  exact e6

theorem c91_0 : Cr 32 980 2394 0 980 = 91 := by decide +kernel

theorem w91 : count 980 = 91 := by
  rw [count_eq 32 980 2394 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 32 980 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 32 980 2394 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 980, h 32 980 2394 y = 91 :=
    step 32 980 2394 0 980 0 91 91 e0 c91_0 rfl
  exact e1

theorem c92_0 : Cr 16 244 434 0 244 = 92 := by decide +kernel

theorem w92 : count 244 = 92 := by
  rw [count_eq 16 244 434 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 16 244 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 16 244 434 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 244, h 16 244 434 y = 92 :=
    step 16 244 434 0 244 0 92 92 e0 c92_0 rfl
  exact e1

theorem c93_0 : Cr 12 121 133 0 121 = 93 := by decide +kernel

theorem w93 : count 121 = 93 := by
  rw [count_eq 12 121 133 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 12 121 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 12 121 133 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 121, h 12 121 133 y = 93 :=
    step 12 121 133 0 121 0 93 93 e0 c93_0 rfl
  exact e1

theorem c94_0 : Cr 14 171 260 0 171 = 94 := by decide +kernel

theorem w94 : count 171 = 94 := by
  rw [count_eq 14 171 260 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 14 171 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 14 171 260 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 171, h 14 171 260 y = 94 :=
    step 14 171 260 0 171 0 94 94 e0 c94_0 rfl
  exact e1

theorem c95_0 : Cr 10 97 98 0 97 = 95 := by decide +kernel

theorem w95 : count 97 = 95 := by
  rw [count_eq 10 97 98 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 10 97 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 10 97 98 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 97, h 10 97 98 y = 95 :=
    step 10 97 98 0 97 0 95 95 e0 c95_0 rfl
  exact e1

theorem c96_0 : Cr 27 728 1680 0 728 = 96 := by decide +kernel

theorem w96 : count 728 = 96 := by
  rw [count_eq 27 728 1680 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 27 728 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 27 728 1680 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 728, h 27 728 1680 y = 96 :=
    step 27 728 1680 0 728 0 96 96 e0 c96_0 rfl
  exact e1

theorem c97_0 : Cr 18 310 576 0 310 = 97 := by decide +kernel

theorem w97 : count 310 = 97 := by
  rw [count_eq 18 310 576 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 18 310 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 18 310 576 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 310, h 18 310 576 y = 97 :=
    step 18 310 576 0 310 0 97 97 e0 c97_0 rfl
  exact e1

theorem c98_0 : Cr 29 804 1904 0 804 = 98 := by decide +kernel

theorem w98 : count 804 = 98 := by
  rw [count_eq 29 804 1904 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 29 804 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 29 804 1904 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 804, h 29 804 1904 y = 98 :=
    step 29 804 1904 0 804 0 98 98 e0 c98_0 rfl
  exact e1

theorem c99_0 : Cr 11 101 102 0 101 = 99 := by decide +kernel

theorem w99 : count 101 = 99 := by
  rw [count_eq 11 101 102 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 11 101 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 11 101 102 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 101, h 11 101 102 y = 99 :=
    step 11 101 102 0 101 0 99 99 e0 c99_0 rfl
  exact e1

theorem c100_0 : Cr 14 178 270 0 178 = 100 := by decide +kernel

theorem w100 : count 178 = 100 := by
  rw [count_eq 14 178 270 (by norm_num) (by norm_num)
    (by rw [sigma_eq_S 14 178 (by norm_num) (by norm_num)]; decide +kernel)]
  have e0 : ∑ y ∈ Finset.range 0, h 14 178 270 y = 0 := rfl
  have e1 : ∑ y ∈ Finset.range 178, h 14 178 270 y = 100 :=
    step 14 178 270 0 178 0 100 100 e0 c100_0 rfl
  exact e1

end OMA.A247034H

theorem OMA.solution : OMA.R_oeis_a247034_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨1, by norm_num, OMA.A247034H.w0⟩
  · exact ⟨3, by norm_num, OMA.A247034H.w1⟩
  · exact ⟨10, by norm_num, OMA.A247034H.w2⟩
  · exact ⟨5, by norm_num, OMA.A247034H.w3⟩
  · exact ⟨9, by norm_num, OMA.A247034H.w4⟩
  · exact ⟨7, by norm_num, OMA.A247034H.w5⟩
  · exact ⟨15, by norm_num, OMA.A247034H.w6⟩
  · exact ⟨32, by norm_num, OMA.A247034H.w7⟩
  · exact ⟨132, by norm_num, OMA.A247034H.w8⟩
  · exact ⟨11, by norm_num, OMA.A247034H.w9⟩
  · exact ⟨21, by norm_num, OMA.A247034H.w10⟩
  · exact ⟨13, by norm_num, OMA.A247034H.w11⟩
  · exact ⟨44, by norm_num, OMA.A247034H.w12⟩
  · exact ⟨70, by norm_num, OMA.A247034H.w13⟩
  · exact ⟨52, by norm_num, OMA.A247034H.w14⟩
  · exact ⟨17, by norm_num, OMA.A247034H.w15⟩
  · exact ⟨25, by norm_num, OMA.A247034H.w16⟩
  · exact ⟨19, by norm_num, OMA.A247034H.w17⟩
  · exact ⟨38, by norm_num, OMA.A247034H.w18⟩
  · exact ⟨33, by norm_num, OMA.A247034H.w19⟩
  · exact ⟨198, by norm_num, OMA.A247034H.w20⟩
  · exact ⟨23, by norm_num, OMA.A247034H.w21⟩
  · exact ⟨35, by norm_num, OMA.A247034H.w22⟩
  · exact ⟨46, by norm_num, OMA.A247034H.w23⟩
  · exact ⟨39, by norm_num, OMA.A247034H.w24⟩
  · exact ⟨76, by norm_num, OMA.A247034H.w25⟩
  · exact ⟨234, by norm_num, OMA.A247034H.w26⟩
  · exact ⟨29, by norm_num, OMA.A247034H.w27⟩
  · exact ⟨220, by norm_num, OMA.A247034H.w28⟩
  · exact ⟨31, by norm_num, OMA.A247034H.w29⟩
  · exact ⟨224, by norm_num, OMA.A247034H.w30⟩
  · exact ⟨62, by norm_num, OMA.A247034H.w31⟩
  · exact ⟨51, by norm_num, OMA.A247034H.w32⟩
  · exact ⟨136, by norm_num, OMA.A247034H.w33⟩
  · exact ⟨260, by norm_num, OMA.A247034H.w34⟩
  · exact ⟨37, by norm_num, OMA.A247034H.w35⟩
  · exact ⟨57, by norm_num, OMA.A247034H.w36⟩
  · exact ⟨55, by norm_num, OMA.A247034H.w37⟩
  · exact ⟨74, by norm_num, OMA.A247034H.w38⟩
  · exact ⟨41, by norm_num, OMA.A247034H.w39⟩
  · exact ⟨1170, by norm_num, OMA.A247034H.w40⟩
  · exact ⟨43, by norm_num, OMA.A247034H.w41⟩
  · exact ⟨196, by norm_num, OMA.A247034H.w42⟩
  · exact ⟨82, by norm_num, OMA.A247034H.w43⟩
  · exact ⟨69, by norm_num, OMA.A247034H.w44⟩
  · exact ⟨47, by norm_num, OMA.A247034H.w45⟩
  · exact ⟨10440, by norm_num, OMA.A247034H.w46⟩
  · exact ⟨154, by norm_num, OMA.A247034H.w47⟩
  · exact ⟨222, by norm_num, OMA.A247034H.w48⟩
  · exact ⟨94, by norm_num, OMA.A247034H.w49⟩
  · exact ⟨520, by norm_num, OMA.A247034H.w50⟩
  · exact ⟨53, by norm_num, OMA.A247034H.w51⟩
  · exact ⟨744, by norm_num, OMA.A247034H.w52⟩
  · exact ⟨148, by norm_num, OMA.A247034H.w53⟩
  · exact ⟨77, by norm_num, OMA.A247034H.w54⟩
  · exact ⟨190, by norm_num, OMA.A247034H.w55⟩
  · exact ⟨87, by norm_num, OMA.A247034H.w56⟩
  · exact ⟨59, by norm_num, OMA.A247034H.w57⟩
  · exact ⟨182, by norm_num, OMA.A247034H.w58⟩
  · exact ⟨61, by norm_num, OMA.A247034H.w59⟩
  · exact ⟨93, by norm_num, OMA.A247034H.w60⟩
  · exact ⟨352, by norm_num, OMA.A247034H.w61⟩
  · exact ⟨350, by norm_num, OMA.A247034H.w62⟩
  · exact ⟨165, by norm_num, OMA.A247034H.w63⟩
  · exact ⟨118, by norm_num, OMA.A247034H.w64⟩
  · exact ⟨67, by norm_num, OMA.A247034H.w65⟩
  · exact ⟨91, by norm_num, OMA.A247034H.w66⟩
  · exact ⟨95, by norm_num, OMA.A247034H.w67⟩
  · exact ⟨1944, by norm_num, OMA.A247034H.w68⟩
  · exact ⟨71, by norm_num, OMA.A247034H.w69⟩
  · exact ⟨188, by norm_num, OMA.A247034H.w70⟩
  · exact ⟨73, by norm_num, OMA.A247034H.w71⟩
  · exact ⟨1392, by norm_num, OMA.A247034H.w72⟩
  · exact ⟨111, by norm_num, OMA.A247034H.w73⟩
  · exact ⟨616, by norm_num, OMA.A247034H.w74⟩
  · exact ⟨800, by norm_num, OMA.A247034H.w75⟩
  · exact ⟨250, by norm_num, OMA.A247034H.w76⟩
  · exact ⟨79, by norm_num, OMA.A247034H.w77⟩
  · exact ⟨142, by norm_num, OMA.A247034H.w78⟩
  · exact ⟨212, by norm_num, OMA.A247034H.w79⟩
  · exact ⟨146, by norm_num, OMA.A247034H.w80⟩
  · exact ⟨83, by norm_num, OMA.A247034H.w81⟩
  · exact ⟨296, by norm_num, OMA.A247034H.w82⟩
  · exact ⟨558, by norm_num, OMA.A247034H.w83⟩
  · exact ⟨1040, by norm_num, OMA.A247034H.w84⟩
  · exact ⟨129, by norm_num, OMA.A247034H.w85⟩
  · exact ⟨368, by norm_num, OMA.A247034H.w86⟩
  · exact ⟨89, by norm_num, OMA.A247034H.w87⟩
  · exact ⟨119, by norm_num, OMA.A247034H.w88⟩
  · exact ⟨125, by norm_num, OMA.A247034H.w89⟩
  · exact ⟨4896, by norm_num, OMA.A247034H.w90⟩
  · exact ⟨980, by norm_num, OMA.A247034H.w91⟩
  · exact ⟨244, by norm_num, OMA.A247034H.w92⟩
  · exact ⟨121, by norm_num, OMA.A247034H.w93⟩
  · exact ⟨171, by norm_num, OMA.A247034H.w94⟩
  · exact ⟨97, by norm_num, OMA.A247034H.w95⟩
  · exact ⟨728, by norm_num, OMA.A247034H.w96⟩
  · exact ⟨310, by norm_num, OMA.A247034H.w97⟩
  · exact ⟨804, by norm_num, OMA.A247034H.w98⟩
  · exact ⟨101, by norm_num, OMA.A247034H.w99⟩
  · exact ⟨178, by norm_num, OMA.A247034H.w100⟩
