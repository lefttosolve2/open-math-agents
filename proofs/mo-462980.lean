import OMAStatements.S_mo_462980
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

-- Crux (all variables are natural numbers):
-- ∀ n, 3 ≤ n →
--   (∀ m, n - 3 < m → keelPoly n m = 0) ∧
--   (∀ m, m ≤ n - 3 → keelPoly n m = keelPoly n (n - 3 - m)).

namespace OMA.S_mo_462980

open Finset

private theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [binom, Nat.choose_succ_succ, ih]

private theorem natSum_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    natSum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, sum_range_succ, ih]

private theorem conv_range (prev : ℕ → ℕ → ℕ) (n m : ℕ) :
    keelConvWith prev n m = ∑ i ∈ range (n - 3),
      n.choose (i + 2) * ∑ r ∈ range (m + 1),
        prev (i + 3) r * prev (n - (i + 2) + 1) (m - r) := by
  simp only [keelConvWith, natSum_eq_sum, binom_eq_choose]

private theorem memo_stable {N k m : ℕ} (h : k ≤ N) :
    keelMemo N k m = keelPoly k m := by
  induction N with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ N ih =>
    by_cases e : k = N + 1
    · subst k
      rfl
    · simpa only [keelMemo, if_neg e] using ih (by omega)

private theorem keel_three (m : ℕ) :
    keelPoly 3 m = if m = 0 then 1 else 0 := by
  simp [keelPoly, keelMemo, keelStep]

private theorem keel_zero_next {n : ℕ} (hn : 3 ≤ n) :
    keelPoly (n + 1) 0 = keelPoly n 0 := by
  change (if n + 1 = n + 1 then keelStep (keelMemo n) n 0 else keelMemo n (n + 1) 0) = _
  simp [keelStep, Nat.not_lt.mpr hn, keelPoly]

private theorem keel_zero {n : ℕ} (hn : 3 ≤ n) : keelPoly n 0 = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n + 1 = 3
    · simp [h, keel_three]
    · rw [keel_zero_next (by omega)]
      exact ih (by omega)

private theorem keel_next {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    keelPoly (n + 1) (m + 1) =
      keelPoly n (m + 1) + keelPoly n m + keelConv n m / 2 := by
  have hc : keelConvWith (keelMemo n) n m = keelConv n m := by
    rw [keelConv, conv_range, conv_range]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    congr 1
    apply sum_congr rfl
    intro r _
    rw [memo_stable (by omega), memo_stable (by omega)]
  change (if n + 1 = n + 1 then keelStep (keelMemo n) n (m + 1)
    else keelMemo n (n + 1) (m + 1)) = _
  simp [keelStep, Nat.not_lt.mpr hn, hc, keelPoly]

private theorem conv_three (m : ℕ) : keelConv 3 m = 0 := by
  simp [keelConv, conv_range]

private theorem pair_support {f g : ℕ → ℕ} {a b m : ℕ}
    (hf : ∀ r, a < r → f r = 0) (hg : ∀ r, b < r → g r = 0)
    (hm : a + b < m) :
    (∑ r ∈ range (m + 1), f r * g (m - r)) = 0 := by
  apply sum_eq_zero
  intro r hr
  by_cases h : a < r
  · rw [hf r h, zero_mul]
  · rw [hg (m - r) (by omega), mul_zero]

private theorem pair_symm {f g : ℕ → ℕ} {a b m : ℕ}
    (hf : ∀ r, a < r → f r = 0) (hg : ∀ r, b < r → g r = 0)
    (hf' : ∀ r, r ≤ a → f r = f (a - r))
    (hg' : ∀ r, r ≤ b → g r = g (b - r))
    (hm : m ≤ a + b) :
    (∑ r ∈ range (m + 1), f r * g (m - r)) =
      ∑ r ∈ range (a + b - m + 1), f r * g (a + b - m - r) := by
  have restrict (k : ℕ) :
      (∑ r ∈ (range (k + 1)).filter (fun r => r ≤ a ∧ k - r ≤ b),
        f r * g (k - r)) = ∑ r ∈ range (k + 1), f r * g (k - r) := by
    apply sum_subset (filter_subset _ _)
    intro r hr hout
    have h : ¬(r ≤ a ∧ k - r ≤ b) := fun h => hout (mem_filter.mpr ⟨hr, h⟩)
    by_cases ha : r ≤ a
    · rw [hg _ (by omega), mul_zero]
    · rw [hf _ (by omega), zero_mul]
  rw [← restrict m, ← restrict (a + b - m)]
  refine sum_bij (fun r _ => a - r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_range] at hr ⊢
    omega
  · intro r hr s hs he
    simp only [mem_filter, mem_range] at hr hs
    omega
  · intro s hs
    simp only [mem_filter, mem_range] at hs
    refine ⟨a - s, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    omega
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    rw [hf' r (by omega), hg' (m - r) (by omega)]
    congr 2
    omega

private theorem keel_rows (n : ℕ) (hn : 3 ≤ n) :
    (∀ m, n - 3 < m → keelPoly n m = 0) ∧
    (∀ m, m ≤ n - 3 → keelPoly n m = keelPoly n (n - 3 - m)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n = 3
    · subst n
      constructor
      · intro m hm
        simp [keel_three, show m ≠ 0 by omega]
      · intro m hm
        have : m = 0 := by omega
        subst m
        rfl
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have ht : 3 ≤ t := by omega
    have old := ih t (by omega) ht
    have conv_support (m : ℕ) (hm : t - 4 < m) : keelConv t m = 0 := by
      rw [keelConv, conv_range]
      apply sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      have left := ih (i + 3) (by omega) (by omega)
      have right := ih (t - (i + 2) + 1) (by omega) (by omega)
      rw [pair_support left.1 right.1 (by omega), mul_zero]
    have conv_symm (m : ℕ) (hm : m ≤ t - 4) :
        keelConv t m = keelConv t (t - 4 - m) := by
      rw [keelConv, keelConv, conv_range, conv_range]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have left := ih (i + 3) (by omega) (by omega)
      have right := ih (t - (i + 2) + 1) (by omega) (by omega)
      have hdeg : i + 3 - 3 + (t - (i + 2) + 1 - 3) = t - 4 := by omega
      rw [pair_symm left.1 right.1 left.2 right.2 (by omega), hdeg]
    have conv_high (m : ℕ) (hm : t - 3 ≤ m) : keelConv t m = 0 := by
      by_cases h : t = 3
      · simp [h, conv_three]
      · exact conv_support m (by omega)
    have top : keelPoly (t + 1) (t + 1 - 3) = 1 := by
      rw [show t + 1 - 3 = t - 3 + 1 by omega, keel_next ht,
        old.1 _ (by omega), old.2 (t - 3) le_rfl, Nat.sub_self, keel_zero ht,
        conv_high _ le_rfl]
    constructor
    · intro m hm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [keel_next ht, old.1 (r + 1) (by omega), old.1 r (by omega),
        conv_high r (by omega)]
    · intro m hm
      by_cases h0 : m = 0
      · rw [h0, Nat.sub_zero, keel_zero (by omega), top]
      by_cases htop : m = t + 1 - 3
      · rwa [htop, Nat.sub_self, keel_zero (by omega)]
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
        (show t + 1 - 3 - (a + 1) ≠ 0 by omega)
      rw [hb, keel_next ht, keel_next ht,
        old.2 (a + 1) (by omega), old.2 a (by omega),
        conv_symm a (by omega),
        show t - 3 - (a + 1) = b by omega,
        show t - 3 - a = b + 1 by omega,
        show t - 4 - a = b by omega]
      omega

private theorem pair_comm (f g : ℕ → ℕ) (m : ℕ) :
    (∑ r ∈ range (m + 1), f r * g (m - r)) =
      ∑ r ∈ range (m + 1), g r * f (m - r) := by
  calc
    _ = ∑ r ∈ range (m + 1), f (m + 1 - 1 - r) * g (m - (m + 1 - 1 - r)) :=
      (sum_range_reflect (fun r => f r * g (m - r)) (m + 1)).symm
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      have hr' := mem_range.mp hr
      rw [show m + 1 - 1 - r = m - r by omega, show m - (m - r) = r by omega, mul_comm]

private theorem conv_even (n m : ℕ) (_hn : 3 ≤ n) : 2 ∣ keelConv n m := by
  let p i := ∑ r ∈ range (m + 1),
    keelPoly (i + 3) r * keelPoly (n - (i + 2) + 1) (m - r)
  rw [keelConv, conv_range]
  change 2 ∣ ∑ i ∈ range (n - 3), n.choose (i + 2) * p i
  have split :
      (∑ i ∈ range (n - 3), n.choose (i + 2) * p i) =
        (∑ i ∈ range (n - 3), (n - 1).choose (i + 1) * p i) +
          ∑ i ∈ range (n - 3), (n - 1).choose (i + 2) * p i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have eq : n.choose (i + 2) = (n - 1).choose (i + 1) + (n - 1).choose (i + 2) := by
      have h := Nat.choose_succ_succ' (n - 1) (i + 1)
      rwa [show n - 1 + 1 = n by omega] at h
    rw [eq, add_mul]
  have reflect :
      (∑ i ∈ range (n - 3), (n - 1).choose (i + 2) * p i) =
        ∑ i ∈ range (n - 3), (n - 1).choose (i + 1) * p i := by
    calc
      _ = ∑ i ∈ range (n - 3), (n - 1).choose ((n - 3 - 1 - i) + 2) *
          p (n - 3 - 1 - i) :=
        (sum_range_reflect (fun i => (n - 1).choose (i + 2) * p i) (n - 3)).symm
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have hleft : n - 3 - 1 - i + 3 = n - (i + 2) + 1 := by omega
        have hright : n - (n - 3 - 1 - i + 2) + 1 = i + 3 := by omega
        have hc : n - 3 - 1 - i + 2 = n - 1 - (i + 1) := by omega
        rw [hc, Nat.choose_symm (by omega)]
        congr 1
        simp only [p, hleft, hright]
        exact pair_comm _ _ _
  rw [split, reflect]
  exact ⟨∑ i ∈ range (n - 3), (n - 1).choose (i + 1) * p i, by rw [two_mul]⟩

private theorem conv_zero_total (n : ℕ) (hn : 3 ≤ n) :
    keelConv n 0 + 2 * n + 2 = 2 ^ n := by
  rw [keelConv, conv_range, ← Nat.sum_range_choose]
  have inner (i : ℕ) (hi : i ∈ range (n - 3)) :
      n.choose (i + 2) * (∑ r ∈ range (0 + 1),
        keelPoly (i + 3) r * keelPoly (n - (i + 2) + 1) (0 - r)) =
      n.choose (i + 2) := by
    have hi' := mem_range.mp hi
    simp [keel_zero (show 3 ≤ i + 3 by omega),
      keel_zero (show 3 ≤ n - (i + 2) + 1 by omega)]
  rw [sum_congr rfl inner]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [sum_range_succ' (fun i => (k + 3).choose i) (k + 3),
    sum_range_succ' (fun i => (k + 3).choose (i + 1)) (k + 2),
    sum_range_succ (fun i => (k + 3).choose (i + 2)) (k + 1),
    sum_range_succ (fun i => (k + 3).choose (i + 2)) k]
  have hc : (k + 3).choose (k + 2) = k + 3 := by
    rw [show k + 2 = k + 3 - 1 by omega, Nat.choose_symm (by omega),
      Nat.choose_one_right]
  simp only [Nat.add_sub_cancel, Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right,
    ← Nat.add_assoc, Nat.choose_self, hc]
  omega

private theorem keel_one_exact (n : ℕ) (hn : 3 ≤ n) :
    keelPoly n 1 + n.choose 2 + 1 = 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases base : n + 1 = 3
    · rw [base]
      decide
    · have hn' : 3 ≤ n := by omega
      have hold := ih hn'
      have hconv := conv_zero_total n hn'
      have hp : 2 ^ n = 2 ^ (n - 1) * 2 := by
        conv_lhs => rw [show n = n - 1 + 1 by omega]
        rw [pow_succ]
      have hc : (n + 1).choose 2 = n + n.choose 2 := by
        rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
      obtain ⟨q, hq⟩ := conv_even n 0 hn'
      rw [hq] at hconv
      rw [keel_next hn' 0, keel_zero hn', hc, show n + 1 - 1 = n by omega, hq]
      simp only [Nat.zero_add, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      omega

private theorem betti_even (m n : ℕ) : bettiM0 (2 * m) n = keelPoly n m := by
  simp [bettiM0, Nat.mul_comm]

private theorem betti_zero (n : ℕ) (hn : 3 ≤ n) : bettiM0 0 n = 1 := by
  simpa [bettiM0] using keel_zero hn

private theorem betti_one (n : ℕ) (hn : 3 ≤ n) :
    bettiM0 2 n = 2 ^ (n - 1) - binom n 2 - 1 := by
  have eq := keel_one_exact n hn
  rw [show bettiM0 2 n = keelPoly n 1 from betti_even 1 n, binom_eq_choose]
  omega

private theorem keel_lower (m n : ℕ) (hm : 1 ≤ m) (hn : m + 2 ≤ n) :
    keelPoly (n - (m - 1)) 1 ≤ keelPoly n m := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have hprev := ih t (by omega) (by omega)
      rw [show t + 1 - (m + 1 - 1) = t - (m - 1) by omega, keel_next (by omega)]
      omega

private theorem betti_lower (m n : ℕ) (hm : 1 ≤ m) (hn : m + 2 ≤ n) :
    bettiM0 2 (n - (m - 1)) ≤ bettiM0 (2 * m) n := by
  rw [show bettiM0 2 (n - (m - 1)) = keelPoly (n - (m - 1)) 1 from betti_even 1 _,
    betti_even]
  exact keel_lower m n hm hn

private theorem middle_binomial (a b n : ℕ) (hn : 3 ≤ n) :
    (∑ i ∈ range (n - 3), a ^ (i + 2) * b ^ (n - (i + 2)) * n.choose (i + 2)) ≤
      (a + b) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [add_pow]
  let f i := a ^ i * b ^ (k + 3 - i) * (k + 3).choose i
  change (∑ i ∈ range (k + 3 - 3), f (i + 2)) ≤ ∑ i ∈ range (k + 3 + 1), f i
  rw [sum_range_succ' f (k + 3), sum_range_succ' (fun i => f (i + 1)) (k + 2)]
  calc
    _ ≤ ∑ i ∈ range (k + 2), f (i + 2) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      exact fun _ _ _ => Nat.zero_le _
    _ ≤ _ := by
      change (∑ i ∈ range (k + 2), f (i + 2)) ≤
        (∑ i ∈ range (k + 2), f (i + 2)) + f 1 + f 0
      omega

private theorem keel_growth_uniform (m : ℕ) :
    ∃ C : ℕ, ∀ r ≤ m, ∀ n, 3 ≤ n → keelPoly n r ≤ C * (r + 1) ^ n := by
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    intro r hr n hn
    have : r = 0 := by omega
    subst r
    simp [keel_zero hn]
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    let b := k + 2
    let A := C * C * (b * b)
    let K := C + (k + 1) * A
    have hb : 2 ≤ b := by dsimp [b]; omega
    have conv_bound (n : ℕ) (hn : 3 ≤ n) : keelConv n k ≤ (k + 1) * A * b ^ n := by
      rw [keelConv, conv_range]
      simp only [mul_sum]
      rw [sum_comm]
      have bound (r : ℕ) (hr : r ∈ range (k + 1)) :
          (∑ i ∈ range (n - 3), n.choose (i + 2) *
            (keelPoly (i + 3) r * keelPoly (n - (i + 2) + 1) (k - r))) ≤ A * b ^ n := by
        have hr' := mem_range.mp hr
        let a := r + 1
        let c := k - r + 1
        have hab : a + c = b := by dsimp [a, b, c]; omega
        have hac : a * c ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
        calc
          _ ≤ ∑ i ∈ range (n - 3),
              A * (a ^ (i + 2) * c ^ (n - (i + 2)) * n.choose (i + 2)) := by
            apply sum_le_sum
            intro i hi
            have hi' := mem_range.mp hi
            have hleft := hC r (by omega) (i + 3) (by omega)
            have hright := hC (k - r) (by omega) (n - (i + 2) + 1) (by omega)
            calc
              _ ≤ n.choose (i + 2) *
                  ((C * a ^ (i + 3)) * (C * c ^ (n - (i + 2) + 1))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hleft hright)
              _ = (C * C * (a * c)) *
                  (a ^ (i + 2) * c ^ (n - (i + 2)) * n.choose (i + 2)) := by
                rw [pow_succ a (i + 2), pow_succ c (n - (i + 2))]
                ring
              _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hac)
          _ = A * (∑ i ∈ range (n - 3),
              a ^ (i + 2) * c ^ (n - (i + 2)) * n.choose (i + 2)) :=
            (mul_sum _ _ _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ (hab ▸ middle_binomial a c n hn)
      calc
        _ ≤ ∑ _ ∈ range (k + 1), A * b ^ n := sum_le_sum bound
        _ = _ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          change (k + 1) * (A * b ^ n) = _
          rw [← mul_assoc]
    have new_bound (n : ℕ) (hn : 3 ≤ n) : keelPoly n (k + 1) ≤ K * b ^ n := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases base : n + 1 = 3
        · simp [base, keel_three]
        · have hn' : 3 ≤ n := by omega
          have old_bound : keelPoly n k ≤ C * b ^ n :=
            (hC k le_rfl n hn').trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [b]; omega) _))
          have hc : keelConv n k / 2 ≤ (k + 1) * A * b ^ n :=
            (Nat.div_le_self _ _).trans (conv_bound n hn')
          have force_bound : keelPoly n k + keelConv n k / 2 ≤ K * b ^ n := by
            rw [show K * b ^ n = C * b ^ n + ((k + 1) * A) * b ^ n from add_mul ..]
            exact Nat.add_le_add old_bound hc
          rw [keel_next hn']
          calc
            _ = keelPoly n (k + 1) + (keelPoly n k + keelConv n k / 2) := Nat.add_assoc ..
            _ ≤ K * b ^ n + K * b ^ n := Nat.add_le_add (ih hn') force_bound
            _ = 2 * (K * b ^ n) := (two_mul _).symm
            _ ≤ b * (K * b ^ n) := Nat.mul_le_mul_right _ hb
            _ = K * b ^ (n + 1) := by rw [pow_succ]; ac_rfl
    refine ⟨K, ?_⟩
    intro r hr n hn
    by_cases h : r ≤ k
    · exact (hC r h n hn).trans (Nat.mul_le_mul_right _ (by dsimp [K]; omega))
    · have eq : r = k + 1 := by omega
      subst r
      exact new_bound n hn

private theorem keel_growth (m : ℕ) :
    ∃ C, ∀ n, 3 ≤ n → keelPoly n m ≤ C * (m + 1) ^ n := by
  obtain ⟨C, hC⟩ := keel_growth_uniform m
  exact ⟨C, hC m le_rfl⟩

private theorem betti_growth (j : ℕ) : IsExpBounded (bettiM0 j) := by
  by_cases h : j % 2 = 0
  · obtain ⟨C, hC⟩ := keel_growth (j / 2)
    exact ⟨C, j / 2 + 1, by omega, fun n hn => by simpa [bettiM0, h] using hC n hn⟩
  · exact ⟨0, 1, by decide, fun n _ => by simp [bettiM0, h]⟩

private theorem pow_two_split (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℕ) ^ n = 2 ^ (n - 1) * 2 := by
  conv_lhs => rw [show n = n - 1 + 1 by omega]
  rw [pow_succ]

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem exp_not_poly : ¬ IsPolyBounded (fun n => 2 ^ (n - 1)) := by
  rintro ⟨C, d, hb⟩
  let A : ℝ := 2 * ((C : ℝ) + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  have ev := Filter.Tendsto.eventually_lt_const (show 0 < 1 / A by positivity)
    (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2))
  obtain ⟨n, hs, hn⟩ := (ev.and (Filter.eventually_ge_atTop (3 : ℕ))).exists
  have hs' := (div_lt_iff₀ (show 0 < (2 : ℝ) ^ n by positivity)).mp hs
  rw [div_mul_eq_mul_div, one_mul] at hs'
  have hsmall := (lt_div_iff₀ hA).mp hs'
  have hbound : (2 : ℝ) ^ (n - 1) ≤ (C : ℝ) * (n : ℝ) ^ d := by
    exact_mod_cast hb n hn
  have hp : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    exact_mod_cast pow_two_split n (by omega)
  dsimp [A] at hsmall
  nlinarith only [hsmall, hbound, hp, show 0 ≤ (n : ℝ) ^ d by positivity]

private theorem keel_one_not_poly : ¬ IsPolyBounded (fun n => keelPoly n 1) := by
  rintro ⟨C, d, hC⟩
  apply exp_not_poly
  let D := max d 2
  refine ⟨C + 2, D, ?_⟩
  intro n hn
  have hd : n ^ d ≤ n ^ D := Nat.pow_le_pow_right (by omega) (le_max_left d 2)
  have htwo : n.choose 2 ≤ n ^ D := (Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right d 2))
  have hone : 1 ≤ n ^ D := pow_pos (show 0 < n by omega) D
  change 2 ^ (n - 1) ≤ (C + 2) * n ^ D
  rw [← keel_one_exact n hn]
  calc
    _ ≤ C * n ^ D + n ^ D + n ^ D :=
      Nat.add_le_add (Nat.add_le_add ((hC n hn).trans (Nat.mul_le_mul_left _ hd)) htwo) hone
    _ = _ := by ring

private theorem betti_even_not_poly (m : ℕ) (hm : 1 ≤ m) :
    ¬ IsPolyBounded (bettiM0 (2 * m)) := by
  rintro ⟨C, d, hC⟩
  apply keel_one_not_poly
  refine ⟨C * m ^ d, d, ?_⟩
  intro n hn
  let t := n + (m - 1)
  have ht : m + 2 ≤ t := by dsimp [t]; omega
  have hnt : t ≤ m * n := by
    have hmul : m - 1 ≤ (m - 1) * n := by
      simpa using Nat.mul_le_mul_left (m - 1) (show 1 ≤ n by omega)
    calc
      t ≤ n + (m - 1) * n := Nat.add_le_add_left hmul n
      _ = (1 + (m - 1)) * n := by rw [add_mul, one_mul]
      _ = _ := by rw [show 1 + (m - 1) = m by omega]
  have hl := keel_lower m t hm ht
  have heq : t - (m - 1) = n := Nat.add_sub_cancel _ _
  rw [heq] at hl
  have hct := hC t (by omega)
  rw [betti_even] at hct
  calc
    keelPoly n 1 ≤ keelPoly t m := hl
    _ ≤ C * t ^ d := hct
    _ ≤ C * (m * n) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnt _)
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem betti_is_zero (j : ℕ) : IsZeroSeq (bettiM0 j) ↔ j % 2 = 1 := by
  constructor
  · intro h
    by_contra hodd
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    have top := (keel_rows (m + 3) (by omega)).2 m (by omega)
    rw [show m + 3 - 3 - m = 0 by omega, keel_zero (by omega)] at top
    have hz := h (m + 3) (by omega)
    rw [betti_even, top] at hz
    omega
  · intro hj n _
    simp [bettiM0, show j % 2 ≠ 0 by omega]

private theorem betti_is_poly (j : ℕ) :
    IsPolyBounded (bettiM0 j) ↔ j = 0 ∨ j % 2 = 1 := by
  constructor
  · intro hp
    by_cases hodd : j % 2 = 1
    · exact Or.inr hodd
    · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      by_cases hm : m = 0
      · simp [hm]
      · exact (betti_even_not_poly m (by omega) hp).elim
  · rintro (rfl | h)
    · exact ⟨1, 0, fun n hn => by simp [betti_zero n hn]⟩
    · have hz := (betti_is_zero j).mpr h
      exact ⟨0, 0, fun n hn => by simp [hz n hn]⟩

private theorem boundary_formula (g n : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) :
    arbarelloCornalbaB2 g n = 2 + n + boundaryDivisorCount g n := by
  have hp := pow_two_split n hn
  have hge := succ_le_two_pow n
  have genus_factor : 2 + 2 * ((g - 1) / 2) + (if g % 2 = 0 then 1 else 0) = g + 1 := by
    split <;> omega
  have ht : (if g % 2 = 0 then 2 ^ (n - 1) else 0) =
      (if g % 2 = 0 then 1 else 0) * 2 ^ (n - 1) := by
    split <;> simp_all
  have hval : arbarelloCornalbaB2 g n = 1 + (g + 1) * 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 3 := ⟨g - 3, by omega⟩
    rfl
  calc
    _ = 1 + (2 + 2 * ((g - 1) / 2) + (if g % 2 = 0 then 1 else 0)) * 2 ^ (n - 1) := by
      rw [genus_factor, hval]
    _ = 1 + 2 ^ n + ((g - 1) / 2) * 2 ^ n +
        (if g % 2 = 0 then 1 else 0) * 2 ^ (n - 1) := by
      rw [hp]
      ring
    _ = _ := by
      rw [boundaryDivisorCount, ht]
      omega

private theorem arbarello_not_poly (g : ℕ) : ¬ IsPolyBounded (arbarelloCornalbaB2 g) := by
  cases g with
  | zero =>
    rintro ⟨C, d, hC⟩
    apply keel_one_not_poly
    refine ⟨C, d, ?_⟩
    intro n hn
    have h := betti_one n hn
    rw [show bettiM0 2 n = keelPoly n 1 from betti_even 1 n] at h
    simpa only [arbarelloCornalbaB2, ← h] using hC n hn
  | succ g =>
    rintro ⟨C, d, hC⟩
    apply exp_not_poly
    refine ⟨C, d, fun n hn => le_trans ?_ (hC n hn)⟩
    cases g with
    | zero =>
      have hb := succ_le_two_pow (n - 1)
      have hp := pow_two_split n (by omega)
      simp only [arbarelloCornalbaB2]
      omega
    | succ g =>
      cases g with
      | zero => simp only [arbarelloCornalbaB2]; omega
      | succ g =>
        change 2 ^ (n - 1) ≤ 1 + (g + 3 + 1) * 2 ^ (n - 1)
        calc
          (2 : ℕ) ^ (n - 1) = 1 * 2 ^ (n - 1) := (one_mul _).symm
          _ ≤ (g + 3 + 1) * 2 ^ (n - 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ _ := by omega

private theorem binom_class (c k : ℕ) (hc : 1 ≤ c) (_hk : 1 ≤ k) :
    ¬ IsZeroSeq (fun n => c * binom n k) ∧ IsPolyBounded (fun n => c * binom n k) := by
  constructor
  · intro h
    have hz := h (max 3 k) (le_max_left 3 k)
    have hp : 0 < (max 3 k).choose k := Nat.choose_pos (le_max_right 3 k)
    have hprod := Nat.mul_pos (show 0 < c by omega) hp
    change c * binom (max 3 k) k = 0 at hz
    rw [binom_eq_choose] at hz
    omega
  · exact ⟨c, k, fun n _ => by
      change c * binom n k ≤ c * n ^ k
      rw [binom_eq_choose]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)⟩

private theorem sample_betti :
    bettiM0 2 4 = 1 ∧ bettiM0 2 5 = 5 ∧ bettiM0 4 5 = 1 ∧
      bettiM0 2 6 = 16 ∧ bettiM0 4 6 = 16 ∧ bettiM0 6 6 = 1 := by
  decide

end OMA.S_mo_462980

open OMA.S_mo_462980 in
theorem OMA.solution : type_of% @OMA.S_mo_462980.main := by
  exact ⟨⟨conv_even, betti_zero, sample_betti, betti_one⟩,
    ⟨betti_is_zero, betti_is_poly, betti_lower⟩,
    ⟨fun n m hn => (keel_rows n hn).1 m, fun n m hn => (keel_rows n hn).2 m⟩,
    ⟨keel_growth, betti_growth⟩, ⟨boundary_formula, arbarello_not_poly, binom_class⟩⟩
