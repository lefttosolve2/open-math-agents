import OMAStatements.S_mo_462980
import Mathlib

-- Problem: mo-462980
-- Upstream: https://mathoverflow.net/questions/462980
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_462980

open OMA.S_mo_462980 Finset
open scoped BigOperators Topology

private theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [binom, Nat.choose_succ_succ, ih]

private theorem sum_eq (n : ℕ) (f : ℕ → ℕ) :
    natSum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, sum_range_succ, ih]

private theorem memo_eq {N k : ℕ} (h : k ≤ N) (m : ℕ) :
    keelMemo N k m = keelPoly k m := by
  induction N with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ N ih =>
    by_cases hk : k = N + 1
    · subst k
      rfl
    · simp only [keelMemo, if_neg hk]
      exact ih (by omega)

private theorem conv_eq {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    keelConvWith (keelMemo n) n m = keelConv n m := by
  unfold keelConv keelConvWith
  simp only [sum_eq]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [memo_eq (by omega), memo_eq (by omega)]

private theorem poly_three (m : ℕ) : keelPoly 3 m = if m = 0 then 1 else 0 := by
  simp [keelPoly, keelMemo, keelStep]

private theorem poly_zero_step {n : ℕ} (hn : 3 ≤ n) :
    keelPoly (n + 1) 0 = keelPoly n 0 := by
  simp [keelPoly, keelMemo, keelStep, show ¬ n < 3 by omega]

private theorem poly_zero {n : ℕ} (hn : 3 ≤ n) : keelPoly n 0 = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 3 ≤ n
    · rw [poly_zero_step h, ih h]
    · have : n + 1 = 3 := by omega
      rw [this, poly_three, if_pos rfl]

private theorem poly_step {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    keelPoly (n + 1) (m + 1) =
      keelPoly n (m + 1) + keelPoly n m + keelConv n m / 2 := by
  rw [show keelPoly (n + 1) (m + 1) = keelStep (keelMemo n) n (m + 1) by
    simp [keelPoly, keelMemo]]
  simp only [keelStep, if_neg (show ¬ n < 3 by omega), memo_eq (Nat.le_refl n), conv_eq hn]

private def conv (a b : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ r ∈ range (m + 1), a r * b (m - r)

private theorem conv_comm (a b : ℕ → ℕ) (m : ℕ) : conv a b m = conv b a m := by
  unfold conv
  rw [← sum_range_reflect (fun r => a r * b (m - r))]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.mp hr
  rw [show m + 1 - 1 - r = m - r by omega, show m - (m - r) = r by omega, mul_comm]

private theorem keel_conv_eq (n m : ℕ) :
    keelConv n m = ∑ i ∈ range (n - 3),
      n.choose (i + 2) * conv (keelPoly (i + 3)) (keelPoly (n - (i + 2) + 1)) m := by
  simp only [keelConv, keelConvWith, sum_eq, binom_eq, conv]

private theorem even_reflection_sum (f : ℕ → ℕ) (k : ℕ)
    (hs : ∀ i, i < k → f (k - 1 - i) = f i)
    (hc : ∀ i, i < k → k - 1 - i = i → 2 ∣ f i) :
    2 ∣ ∑ i ∈ range k, f i := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    rcases k with _ | k
    · simp
    rcases k with _ | k
    · simpa using hc 0 (by omega) (by omega)
    rw [sum_range_succ, sum_range_succ']
    have hends : f (k + 1) = f 0 := by simpa using hs 0 (by omega)
    have hmid : 2 ∣ ∑ i ∈ range k, f (i + 1) := by
      apply ih k (by omega) (fun i => f (i + 1))
      · intro i hi
        convert hs (i + 1) (by omega) using 2
        omega
      · intro i hi he
        exact hc (i + 1) (by omega) (by omega)
    omega

private theorem central_even {n j : ℕ} (hj : 0 < j) (hn : n = j + j) :
    2 ∣ n.choose j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hn' : n - 1 = (k + 1) + k := by omega
  have hsym := Nat.choose_symm_of_eq_add hn'
  have hpas : n.choose (k + 1) = (n - 1).choose k + (n - 1).choose (k + 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact Nat.choose_succ_succ' _ _
  omega

private theorem keel_even (n m : ℕ) : 2 ∣ keelConv n m := by
  rw [keel_conv_eq]
  apply even_reflection_sum
  · intro i hi
    have h₁ : n - 3 - 1 - i + 2 = n - (i + 2) := by omega
    have h₂ : n - 3 - 1 - i + 3 = n - (i + 2) + 1 := by omega
    rw [h₂, h₁, Nat.choose_symm (by omega : i + 2 ≤ n),
      show n - (n - (i + 2)) + 1 = i + 3 by omega, conv_comm]
  · intro i hi he
    exact dvd_mul_of_dvd_left (central_even (show 0 < i + 2 by omega) (by omega)) _


private theorem middle_choose {n : ℕ} (hn : 3 ≤ n) :
    (∑ i ∈ range (n - 3), n.choose (i + 2)) + (2 + 2 * n) = 2 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h := Nat.sum_range_choose (k + 3)
  rw [sum_range_succ, sum_range_succ, Nat.choose_self, Nat.choose_succ_self_right] at h
  rw [sum_range_succ', sum_range_succ', Nat.choose_zero_right, Nat.choose_one_right] at h
  change (((∑ i ∈ range k, (k + 3).choose (i + 2)) + (k + 3)) + 1) +
    (k + 3) + 1 = 2 ^ (k + 3) at h
  rw [Nat.add_sub_cancel]
  omega

private theorem keel_conv_zero {n : ℕ} (hn : 3 ≤ n) :
    keelConv n 0 + (2 + 2 * n) = 2 ^ n := by
  rw [keel_conv_eq, ← middle_choose hn]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  simp [conv, poly_zero (show 3 ≤ i + 3 by omega),
    poly_zero (show 3 ≤ n - (i + 2) + 1 by omega)]

private theorem poly_one_add {n : ℕ} (hn : 3 ≤ n) :
    keelPoly n 1 + n.choose 2 + 1 = 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 3 ≤ n
    · have hrec := poly_step h 0
      rw [poly_zero h] at hrec
      have hconv := keel_conv_zero h
      have heven := keel_even n 0
      rw [Nat.choose_succ_succ, Nat.choose_one_right, show n + 1 - 1 = n by omega]
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      have hprev := ih h
      change keelPoly (n + 1) 1 = keelPoly n 1 + 1 + keelConv n 0 / 2 at hrec
      change keelPoly (n + 1) 1 + (n + n.choose 2) + 1 = 2 ^ n
      omega
    · have : n + 1 = 3 := by omega
      rw [this]
      decide

private theorem conv_vanish {a b : ℕ → ℕ} {A B m : ℕ}
    (ha : ∀ i, A < i → a i = 0) (hb : ∀ i, B < i → b i = 0)
    (hm : A + B < m) : conv a b m = 0 := by
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  by_cases h : A < i
  · rw [ha i h, zero_mul]
  · rw [hb (m - i) (by omega), mul_zero]

private theorem conv_restrict {a b : ℕ → ℕ} {A B : ℕ} (m : ℕ)
    (ha : ∀ i, A < i → a i = 0) (hb : ∀ i, B < i → b i = 0) :
    conv a b m = ∑ i ∈ (range (m + 1)).filter (fun i => i ≤ A ∧ m - i ≤ B),
      a i * b (m - i) := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rfl
  · rename_i h
    by_cases hia : i ≤ A
    · rw [hb (m - i) (by omega), mul_zero]
    · rw [ha i (by omega), zero_mul]

private theorem conv_symm {a b : ℕ → ℕ} {A B m : ℕ}
    (ha : ∀ i, A < i → a i = 0) (hb : ∀ i, B < i → b i = 0)
    (hsa : ∀ i, i ≤ A → a i = a (A - i))
    (hsb : ∀ i, i ≤ B → b i = b (B - i))
    (hm : m ≤ A + B) : conv a b m = conv a b (A + B - m) := by
  rw [conv_restrict m ha hb, conv_restrict (A + B - m) ha hb]
  apply sum_bij' (fun i _ => A - i) (fun i _ => A - i)
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    rw [← hsa i hi.2.1, hsb (m - i) hi.2.2]
    congr 2
    omega

private theorem poly_support_symm (n : ℕ) (hn : 3 ≤ n) :
    (∀ m, n - 3 < m → keelPoly n m = 0) ∧
    (∀ m, m ≤ n - 3 → keelPoly n m = keelPoly n (n - 3 - m)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 3
    · subst n
      constructor
      · intro m hm
        rw [poly_three, if_neg (by omega)]
      · intro m hm
        have : m = 0 := by omega
        subst m
        rfl
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : 3 ≤ k := by omega
    obtain ⟨hvan, hsym⟩ := ih k (by omega) hk
    have hconvVan (m : ℕ) (hm : k - 4 < m) : keelConv k m = 0 := by
      rw [keel_conv_eq]
      apply sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      have ha := (ih (i + 3) (by omega) (by omega)).1
      have hb := (ih (k - (i + 2) + 1) (by omega) (by omega)).1
      rw [conv_vanish ha hb (by omega), mul_zero]
    have hconvSym (m : ℕ) (hm : m ≤ k - 4) :
        keelConv k m = keelConv k (k - 4 - m) := by
      rw [keel_conv_eq, keel_conv_eq]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      obtain ⟨ha, ha'⟩ := ih (i + 3) (by omega) (by omega)
      obtain ⟨hb, hb'⟩ := ih (k - (i + 2) + 1) (by omega) (by omega)
      rw [conv_symm ha hb ha' hb' (by omega)]
      congr 3
      omega
    have htop : keelPoly (k + 1) (k + 1 - 3) = 1 := by
      rw [show k + 1 - 3 = k - 3 + 1 by omega, poly_step hk,
        hvan _ (by omega), hsym (k - 3) (le_refl _), Nat.sub_self, poly_zero hk]
      have hc : keelConv k (k - 3) = 0 := by
        by_cases hk' : k = 3
        · subst k
          rfl
        · exact hconvVan _ (by omega)
      simp [hc]
    constructor
    · intro m hm
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [poly_step hk, hvan _ (by omega), hvan _ (by omega), hconvVan _ (by omega)]
    · intro m hm
      by_cases hm0 : m = 0
      · subst m
        simpa [poly_zero (show 3 ≤ k + 1 by omega)] using htop.symm
      by_cases hmT : m = k + 1 - 3
      · rw [hmT, htop, Nat.sub_self, poly_zero (show 3 ≤ k + 1 by omega)]
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [show k + 1 - 3 - (r + 1) = (k - 4 - r) + 1 by omega,
        poly_step hk, poly_step hk, hconvSym r (by omega)]
      have h₁ := hsym (r + 1) (by omega)
      have h₂ := hsym r (by omega)
      rw [show k - 3 - (r + 1) = k - 4 - r by omega] at h₁
      rw [show k - 3 - r = k - 4 - r + 1 by omega] at h₂
      rw [h₁, h₂, add_comm (keelPoly k (k - 4 - r))]


private theorem middle_le {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℕ) :
    (∑ i ∈ range (n - 3), f (i + 2)) ≤ ∑ j ∈ range (n + 1), f j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ']
  change (∑ i ∈ range k, f (i + 2)) ≤
    (∑ i ∈ range k, f (i + 2)) + f 1 + f 0 + f (k + 2) + f (k + 3)
  omega

private theorem finite_bound (m : ℕ)
    (ih : ∀ r ≤ m, ∃ C, ∀ n, 3 ≤ n → keelPoly n r ≤ C * (r + 1) ^ n) :
    ∃ K, ∀ r ≤ m, ∀ n, 3 ≤ n → keelPoly n r ≤ K * (r + 1) ^ n := by
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := ih 0 (le_refl _)
    exact ⟨C, fun r hr n hn => by simpa [Nat.eq_zero_of_le_zero hr] using hC n hn⟩
  | succ m hm =>
    obtain ⟨K, hK⟩ := hm (fun r hr => ih r (by omega))
    obtain ⟨C, hC⟩ := ih (m + 1) (le_refl _)
    refine ⟨K + C, fun r hr n hn => ?_⟩
    by_cases h : r = m + 1
    · subst r
      exact (hC n hn).trans (Nat.mul_le_mul_right _ (by omega))
    · exact (hK r (by omega) n hn).trans (Nat.mul_le_mul_right _ (by omega))

private theorem keel_conv_bound {m K n : ℕ} (hn : 3 ≤ n)
    (hK : ∀ r ≤ m, ∀ j, 3 ≤ j → keelPoly j r ≤ K * (r + 1) ^ j) :
    keelConv n m ≤ ((m + 1) * (K * K * (m + 2)^2)) * (m + 2) ^ n := by
  let B := m + 2
  let L := K * K * B^2
  let f (r i : ℕ) := n.choose (i + 2) * ((r + 1)^(i + 2) * (m - r + 1)^(n - (i + 2)))
  have hf (r : ℕ) (hr : r ≤ m) : (∑ i ∈ range (n - 3), f r i) ≤ B^n := by
    calc
      _ ≤ ∑ j ∈ range (n + 1), (r + 1)^j * (m - r + 1)^(n - j) * n.choose j := by
        simpa only [f, Nat.mul_comm (n.choose _) _] using
          middle_le hn (fun j => (r + 1)^j * (m - r + 1)^(n - j) * n.choose j)
      _ = (r + 1 + (m - r + 1))^n := (add_pow _ _ _).symm
      _ = B^n := by congr 1; dsimp [B]; omega
  calc
    keelConv n m ≤ ∑ i ∈ range (n - 3), ∑ r ∈ range (m + 1), L * f r i := by
      rw [keel_conv_eq]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [conv, mul_sum]
      refine sum_le_sum fun r hr => ?_
      have hr' := mem_range.mp hr
      have ha := hK r (by omega) (i + 3) (by omega)
      have hb := hK (m - r) (by omega) (n - (i + 2) + 1) (by omega)
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)).trans ?_
      have hp : (r + 1) * (m - r + 1) ≤ B^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul (by dsimp [B]; omega) (by dsimp [B]; omega)
      calc
        _ = (K * K * f r i) * ((r + 1) * (m - r + 1)) := by
          dsimp [f]
          rw [show i + 3 = i + 2 + 1 by rfl, pow_succ (r + 1) (i + 2),
            pow_succ (m - r + 1) (n - (i + 2))]
          ring
        _ ≤ (K * K * f r i) * B^2 := Nat.mul_le_mul_left _ hp
        _ = _ := by dsimp [L]; ring
    _ = ∑ r ∈ range (m + 1), L * ∑ i ∈ range (n - 3), f r i := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ _r ∈ range (m + 1), L * B^n :=
      sum_le_sum fun r hr => Nat.mul_le_mul_left _ (hf r (by have := mem_range.mp hr; omega))
    _ = _ := by simp [L, B, mul_assoc]

private theorem poly_exp (m : ℕ) : ∃ C, ∀ n, 3 ≤ n → keelPoly n m ≤ C * (m + 1)^n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      exact ⟨1, fun n hn => by simp [poly_zero hn]⟩
    | succ m =>
      obtain ⟨K, hK⟩ := finite_bound m (fun r hr => ih r (by omega))
      let B := m + 2
      let D := (m + 1) * (K * K * B^2)
      let C := K + D
      refine ⟨C, fun n hn => ?_⟩
      change keelPoly n (m + 1) ≤ C * B^n
      induction n with
      | zero => omega
      | succ n ihN =>
        by_cases h : 3 ≤ n
        · have hb : 2 ≤ B := by dsimp [B]; omega
          have step₁ := ihN h
          have step₂ : keelPoly n m ≤ K * B^n :=
            (hK m (le_refl _) n h).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [B]; omega) _))
          have step₃ : keelConv n m / 2 ≤ D * B^n :=
            (Nat.div_le_self _ _).trans (keel_conv_bound h hK)
          calc
            _ = keelPoly n (m + 1) + keelPoly n m + keelConv n m / 2 := poly_step h m
            _ ≤ C * B^n + K * B^n + D * B^n := Nat.add_le_add (Nat.add_le_add step₁ step₂) step₃
            _ = (C * B^n) * 2 := by dsimp [C]; ring
            _ ≤ (C * B^n) * B := Nat.mul_le_mul_left _ hb
            _ = _ := by rw [pow_succ, mul_assoc]
        · have he : n + 1 = 3 := by omega
          rw [he, poly_three, if_neg (by omega)]
          exact Nat.zero_le _


private theorem poly_lower (m k : ℕ) (hk : 3 ≤ k) :
    keelPoly k 1 ≤ keelPoly (k + m) (m + 1) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    exact ih.trans (by
      rw [show k + (m + 1) = k + m + 1 by rfl, poly_step (by omega : 3 ≤ k + m) (m + 1)]
      omega)

private theorem betti_even (m n : ℕ) : bettiM0 (2 * m) n = keelPoly n m := by
  unfold bettiM0
  rw [if_pos (by omega), show 2 * m / 2 = m by omega]

private theorem betti_odd {j : ℕ} (hj : j % 2 = 1) (n : ℕ) : bettiM0 j n = 0 := by
  simp [bettiM0, hj]

private theorem betti_lower (m n : ℕ) (hm : 1 ≤ m) (hn : m + 2 ≤ n) :
    bettiM0 2 (n - (m - 1)) ≤ bettiM0 (2 * m) n := by
  rw [betti_even, show bettiM0 2 (n - (m - 1)) = keelPoly (n - (m - 1)) 1 from betti_even 1 _]
  have h := poly_lower (m - 1) (n - (m - 1)) (by omega)
  rwa [show n - (m - 1) + (m - 1) = n by omega, show m - 1 + 1 = m by omega] at h

private theorem exponential_escapes (C d : ℕ) : ∃ n, 3 ≤ n ∧ C * n^d < 2^(n - 1) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (r := 2) (by norm_num)).const_mul
    (2 * (C : ℝ))
  have hl : Filter.Tendsto (fun n : ℕ => 2 * (C : ℝ) * ((n : ℝ)^d / 2^n))
      Filter.atTop (𝓝 (0 : ℝ)) := by simpa only [mul_zero] using h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hl.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))
  let n := max 3 N
  have hn : 3 ≤ n := le_max_left _ _
  have hx : 2 * (C : ℝ) * ((n : ℝ)^d / 2^n) < 1 := hN n (le_max_right _ _)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^n), one_mul] at hx
  have hy : 2 * (C * n^d) < (2 : ℕ)^n := by
    exact_mod_cast (show (2 : ℝ) * ((C : ℝ) * (n : ℝ)^d) < (2 : ℝ)^n by
      rwa [← mul_assoc])
  have hp : (2 : ℕ)^n = 2 * 2^(n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  exact ⟨n, hn, by omega⟩

private theorem nonpoly_of_exp {seq : ℕ → ℕ}
    (hseq : ∀ n, 3 ≤ n → 2^(n - 1) ≤ seq n + n^2 + 1) : ¬ IsPolyBounded seq := by
  rintro ⟨C, d, hC⟩
  obtain ⟨n, hn, hlt⟩ := exponential_escapes (C + 2) (d + 2)
  have hd : n^d ≤ n^(d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : n^2 ≤ n^(d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₁ : 1 ≤ n^(d + 2) := Nat.succ_le_of_lt (by positivity)
  have hC' := (hC n hn).trans (Nat.mul_le_mul_left C hd)
  have hs := hseq n hn
  rw [Nat.add_mul, two_mul] at hlt
  omega

private theorem nonpoly_one : ¬ IsPolyBounded (fun n => keelPoly n 1) := by
  apply nonpoly_of_exp
  intro n hn
  have h := poly_one_add hn
  have hb := Nat.choose_le_pow n 2
  omega

private theorem nonpoly_degree {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsPolyBounded (fun n => keelPoly n m) := by
  rintro ⟨C, d, hC⟩
  apply nonpoly_one
  refine ⟨C * m^d, d, fun n hn => ?_⟩
  have hlow := poly_lower (m - 1) n hn
  rw [show m - 1 + 1 = m by omega] at hlow
  have hnm : n + (m - 1) ≤ m * n := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]
    have := Nat.mul_le_mul_left k (show 1 ≤ n by omega)
    simp only [Nat.mul_one] at this
    omega
  calc
    _ ≤ keelPoly (n + (m - 1)) m := hlow
    _ ≤ C * (n + (m - 1))^d := hC _ (by omega)
    _ ≤ C * (m * n)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm _)
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem genus_zero_class (j : ℕ) :
    (IsZeroSeq (bettiM0 j) ↔ j % 2 = 1) ∧
    (IsPolyBounded (bettiM0 j) ↔ j = 0 ∨ j % 2 = 1) := by
  by_cases ho : j % 2 = 1
  · have hz : IsZeroSeq (bettiM0 j) := fun n _ => betti_odd ho n
    have hp : IsPolyBounded (bettiM0 j) := ⟨0, 0, fun n hn => by simp [hz n hn]⟩
    exact ⟨⟨fun _ => ho, fun _ => hz⟩, ⟨fun _ => Or.inr ho, fun _ => hp⟩⟩
  have hj : j = 2 * (j / 2) := by omega
  obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, hj⟩
  have heq : bettiM0 (2 * m) = (fun n => keelPoly n m) := funext (betti_even m)
  rw [heq]
  simp only [Nat.mul_mod_right, zero_ne_one, or_false, iff_false]
  cases m with
  | zero =>
    constructor
    · intro hz
      have h := hz 3 (by omega)
      change keelPoly 3 0 = 0 at h
      rw [poly_zero (by omega : 3 ≤ 3)] at h
      omega
    · exact ⟨fun _ => rfl, fun _ => ⟨1, 0, fun n hn => by simp [poly_zero hn]⟩⟩
  | succ m =>
    have hp := nonpoly_degree (m := m + 1) (by omega)
    constructor
    · intro hz
      exact hp ⟨0, 0, fun n hn => by simp [hz n hn]⟩
    · have hne : 2 * (m + 1) ≠ 0 := by omega
      exact ⟨fun h => (hp h).elim, fun h => (hne h).elim⟩

private theorem divisors_formula {g n : ℕ} (hg : 3 ≤ g) (hn : 1 ≤ n) :
    arbarelloCornalbaB2 g n = 2 + n + boundaryDivisorCount g n := by
  obtain ⟨r, rfl⟩ : ∃ r, g = r + 3 := ⟨g - 3, by omega⟩
  have hn' := Nat.lt_two_pow_self (n := n)
  have hp : (2 : ℕ)^n = 2 * 2^(n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  simp only [arbarelloCornalbaB2, boundaryDivisorCount]
  let a := (r + 3 - 1) / 2
  let e : ℕ := if (r + 3) % 2 = 0 then 1 else 0
  let p := (2 : ℕ)^(n - 1)
  have he : (if (r + 3) % 2 = 0 then (2 : ℕ)^(n - 1) else 0) = e * p := by
    dsimp [e, p]
    split <;> simp
  have ha : 2 + 2 * a + e = r + 3 + 1 := by
    dsimp [a, e]
    split <;> omega
  rw [he]
  change 1 + (r + 3 + 1) * p = 2 + n + (2^n - n - 1 + a * 2^n + e * p)
  calc
    _ = 1 + 2^n + a * 2^n + e * p := by
      rw [← ha, hp]
      change 1 + (2 + 2 * a + e) * p = 1 + 2 * p + a * (2 * p) + e * p
      ring
    _ = _ := by omega

private theorem genus_nonpoly (g : ℕ) : ¬ IsPolyBounded (arbarelloCornalbaB2 g) := by
  apply nonpoly_of_exp
  intro n hn
  rcases g with _ | _ | _ | g
  · have hb := Nat.choose_le_pow n 2
    simp only [arbarelloCornalbaB2, binom_eq]
    omega
  · have hp : (2 : ℕ)^(n - 1) ≤ 2^n := Nat.pow_le_pow_right (by omega) (by omega)
    have hnn : n ≤ n^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    simp only [arbarelloCornalbaB2]
    omega
  · simp only [arbarelloCornalbaB2]
    omega
  · simp only [arbarelloCornalbaB2]
    change 2^(n - 1) ≤ 1 + (g + 3 + 1) * 2^(n - 1) + n^2 + 1
    have h := Nat.le_mul_of_pos_left ((2 : ℕ)^(n - 1)) (show 0 < g + 3 + 1 by omega)
    omega

private theorem binom_growth (c k : ℕ) (hc : 1 ≤ c) :
    ¬ IsZeroSeq (fun n => c * binom n k) ∧ IsPolyBounded (fun n => c * binom n k) := by
  constructor
  · intro h
    have hz := h (max k 3) (le_max_right _ _)
    change c * binom (max k 3) k = 0 at hz
    rw [binom_eq] at hz
    have hp := Nat.choose_pos (le_max_left k 3)
    exact (Nat.ne_of_gt (Nat.mul_pos (by omega) hp)) hz
  · refine ⟨c, k, fun n _ => ?_⟩
    change c * binom n k ≤ c * n^k
    rw [binom_eq]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

private theorem betti_exp (j : ℕ) : IsExpBounded (bettiM0 j) := by
  by_cases ho : j % 2 = 1
  · exact ⟨0, 1, le_rfl, fun n _ => by simp [betti_odd ho]⟩
  have he : j = 2 * (j / 2) := by omega
  obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, he⟩
  obtain ⟨C, hC⟩ := poly_exp m
  exact ⟨C, m + 1, by omega, fun n hn => by rw [betti_even]; exact hC n hn⟩

end OMA.Aux_mo_462980

open OMA.Aux_mo_462980 OMA.S_mo_462980 in
theorem OMA.solution : type_of% @OMA.S_mo_462980.main := by
  refine ⟨⟨fun n m _ => keel_even n m, ?_, ?_, ?_⟩,
    ⟨fun j => (genus_zero_class j).1, fun j => (genus_zero_class j).2, betti_lower⟩,
    ⟨fun n m hn => (poly_support_symm n hn).1 m, fun n m hn => (poly_support_symm n hn).2 m⟩,
    ⟨poly_exp, betti_exp⟩,
    ⟨fun g n hg hn => divisors_formula hg hn, genus_nonpoly, fun c k hc _ => binom_growth c k hc⟩⟩
  · intro n hn
    rw [show bettiM0 0 n = keelPoly n 0 from betti_even 0 n, poly_zero hn]
  · decide
  · intro n hn
    rw [show bettiM0 2 n = keelPoly n 1 from betti_even 1 n, binom_eq]
    have := poly_one_add hn
    omega
