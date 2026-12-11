import OMAStatements.S_oeis_a055496

namespace OMA.R_oeis_a055496_R1

open OMA.S_oeis_a055496 Filter

private theorem upper_gt (n : ℕ) : 2 * upper n < upper (n + 1) := by
  exact (Nat.find_spec (Nat.exists_infinite_primes (2 * upper n + 1))).1

private theorem upper_pow (n : ℕ) : 2 ^ n ≤ upper n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ, mul_comm]
      exact (Nat.mul_le_mul_left 2 ih).trans (upper_gt n).le

private theorem lower_ge_two (n : ℕ) : 2 ≤ lower n := by
  induction n with
  | zero => decide
  | succ n ih =>
      exact Finset.le_sup (f := id) (b := 2) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)

private theorem lower_le_double (n : ℕ) : lower (n + 1) ≤ 2 * lower n := by
  apply Finset.sup_le
  intro p hp
  exact (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le

private theorem ratio_mono : Monotone (fun n : ℕ ↦ (upper n : ℝ) / lower n) := by
  apply monotone_nat_of_le_succ
  intro n
  have h0 : (0 : ℝ) < lower n := by exact_mod_cast (lower_ge_two n).trans_lt' (by decide : 0 < 2)
  have h1 : (0 : ℝ) < lower (n + 1) := by
    exact_mod_cast (lower_ge_two (n + 1)).trans_lt' (by decide : 0 < 2)
  have hU : 2 * (upper n : ℝ) ≤ upper (n + 1) := by exact_mod_cast (upper_gt n).le
  have hL : (lower (n + 1) : ℝ) ≤ 2 * lower n := by exact_mod_cast lower_le_double n
  apply (div_le_div_iff₀ h0 h1).mpr
  calc
    (upper n : ℝ) * lower (n + 1) ≤ (upper n : ℝ) * (2 * lower n) := by gcongr
    _ = (2 * (upper n : ℝ)) * lower n := by ring
    _ ≤ (upper (n + 1) : ℝ) * lower n := by gcongr

private theorem loss_nonneg (n : ℕ) : 0 ≤ 1 / (3 * (n : ℝ) ^ 3) := by
  exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg n) _))

private theorem slack_step {n : ℕ} (hn : 2 ≤ n) :
    1 / (3 * (n : ℝ) ^ 3) ≤ 1 / (3 * (n : ℝ) ^ 2) - 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg ((n : ℝ) - 2), mul_nonneg (sq_nonneg ((n : ℝ) - 2))
    (show (0 : ℝ) ≤ n - 2 by linarith)]

private theorem inv_power_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (k : ℕ) :
    1 / (3 * y ^ k) ≤ 1 / (3 * x ^ k) := by
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy _) (by norm_num)

private theorem lower_from_prime {n p : ℕ} (hp : p.Prime) (hlt : p < 2 * lower n) :
    p ≤ lower (n + 1) := by
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)

private theorem upper_from_prime {n p : ℕ} (hp : p.Prime) (hlt : 2 * upper n < p) :
    upper (n + 1) ≤ p := by
  exact Nat.find_min' (Nat.exists_infinite_primes (2 * upper n + 1)) ⟨by omega, hp⟩

-- The explicit interval estimate is needed in both directions because the two recurrences use
-- opposite strict inequalities at their doubling points.
-- Axler's Theorem 4.1 gives the forward estimate, including when applied just below x.
-- Source: https://arxiv.org/html/1703.08032v2#S4.Thmthm1
def H1 : Prop :=
  ∀ n : ℕ, 8192 ≤ n → ∀ x : ℕ, 2 ^ n ≤ x →
    (∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ (x : ℝ) * (1 + 1 / (3 * (n : ℝ) ^ 3))) ∧
    (∃ p : ℕ, p.Prime ∧ p < x ∧ (x : ℝ) * (1 - 1 / (3 * (n : ℝ) ^ 3)) ≤ p)

-- The finite certificate bounds the lower sequence and brackets the ratio at step 8192.
def H2 : Prop :=
  (3 / 5 : ℝ) * 2 ^ (8192 : ℕ) ≤ lower 8192 ∧
  (5.1648264 : ℝ) ≤ (upper 8192 : ℝ) / lower 8192 ∧
  (upper 8192 : ℝ) / lower 8192 ≤ 5.16482641

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055496.main := by
  intro primeIntervals certificate
  let start : ℕ := 8192
  let slack (n : ℕ) : ℝ := 1 / (3 * (n : ℝ) ^ 2)
  let loss (n : ℕ) : ℝ := 1 / (3 * (n : ℝ) ^ 3)
  let ratio (n : ℕ) : ℝ := (upper n : ℝ) / lower n
  have hSmall : 2 ≤ start := by decide
  have hSlackNonneg (n : ℕ) : 0 ≤ slack n :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg n) _))
  have hRatioNonneg (n : ℕ) : 0 ≤ ratio n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hRatioMono : Monotone ratio := ratio_mono
  obtain ⟨hSeed, hRatioLo, hRatioHi⟩ := certificate
  change (3 / 5 : ℝ) * 2 ^ start ≤ lower start at hSeed
  change (5.1648264 : ℝ) ≤ ratio start at hRatioLo
  change ratio start ≤ (5.16482641 : ℝ) at hRatioHi
  let b (n : ℕ) := 1 - slack start + slack n
  let c (n : ℕ) := 1 + 3 * (slack start - slack n)
  have hSlack : slack start ≤ (1 / 15 : ℝ) := by norm_num [start]
  have hbLo (n : ℕ) : (5 / 6 : ℝ) ≤ b n := by
    have hs := hSlackNonneg n
    dsimp only [b]
    linarith [hSlack]
  have bounds (n : ℕ) (hn : start ≤ n) :
      (3 / 5 : ℝ) * 2 ^ n * b n ≤ lower n ∧ ratio n ≤ ratio start * c n := by
    induction n, hn using Nat.le_induction with
    | base =>
        simp only [b, c, sub_add_cancel, sub_self, mul_zero, add_zero, mul_one]
        exact ⟨hSeed, le_rfl⟩
    | succ n hn ih =>
        have hn2 : 2 ≤ n := hSmall.trans hn
        have hs0 : (0 : ℝ) < start := by norm_num [start]
        have hsLe : (start : ℝ) ≤ n := by exact_mod_cast hn
        have hslackLe : slack n ≤ slack start := inv_power_mono hs0 hsLe 2
        have hb1 : b n ≤ 1 := by dsimp only [b]; linarith
        have hc1 : c n ≤ (6 / 5 : ℝ) := by
          have hs := hSlackNonneg n
          dsimp only [c]
          linarith [hSlack]
        have hstep : loss n ≤ slack n - slack (n + 1) := slack_step hn2
        have hLoss : loss n ≤ (1 / 5 : ℝ) := by
          have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          calc
            loss n ≤ 1 / (3 * (2 : ℝ) ^ 3) := inv_power_mono (by norm_num) hx 3
            _ ≤ _ := by norm_num
        have hpw : (0 : ℝ) ≤ 2 ^ n := by positivity
        have hLowerX : 2 ^ n ≤ 2 * lower n := by
          apply_mod_cast
          calc
            (2 : ℝ) ^ n ≤ ((3 / 5 : ℝ) * 2 ^ n * b n) * 2 := by
              nlinarith [mul_le_mul_of_nonneg_left (hbLo n) hpw]
            _ ≤ (2 : ℝ) * lower n := by linarith [ih.1]
        have hUpperX : 2 ^ n ≤ 2 * upper n := (upper_pow n).trans (by omega)
        obtain ⟨p, hp, hltp, hpb⟩ := (primeIntervals n (show 8192 ≤ n from hn) (2 * lower n) hLowerX).2
        obtain ⟨q, hq, hltq, hqb⟩ := (primeIntervals n (show 8192 ≤ n from hn) (2 * upper n) hUpperX).1
        have hL : (2 * (lower n : ℝ)) * (1 - loss n) ≤ lower (n + 1) := by
          push_cast at hpb
          exact hpb.trans (by exact_mod_cast lower_from_prime (n := n) hp hltp)
        have hU : (upper (n + 1) : ℝ) ≤ (2 * (upper n : ℝ)) * (1 + loss n) := by
          push_cast at hqb
          exact (by exact_mod_cast upper_from_prime (n := n) hq hltq :
            (upper (n + 1) : ℝ) ≤ q).trans hqb
        have hbStep : b (n + 1) ≤ b n * (1 - loss n) := by
          have hm : b n * loss n ≤ 1 * loss n := mul_le_mul_of_nonneg_right hb1 (loss_nonneg n)
          dsimp only [b] at ⊢ hm
          linarith only [hstep, hm]
        have hLossPos : 0 < 1 - loss n := by linarith
        have hR0 := hRatioNonneg start
        have hFactor0 : 0 ≤ 1 + (5 / 2 : ℝ) * loss n :=
          add_nonneg (by norm_num) (mul_nonneg (by norm_num) (loss_nonneg n))
        have hR : ratio (n + 1) ≤ ratio n * (1 + (5 / 2 : ℝ) * loss n) := by
          have hdn : (0 : ℝ) < lower n := by
            exact_mod_cast (lower_ge_two n).trans_lt' (by decide : 0 < 2)
          have hdn' : (0 : ℝ) < lower (n + 1) := by
            exact_mod_cast (lower_ge_two (n + 1)).trans_lt' (by decide : 0 < 2)
          have hFactor : 1 + loss n ≤ (1 - loss n) * (1 + (5 / 2 : ℝ) * loss n) := by
            nlinarith [mul_nonneg (loss_nonneg n) (show 0 ≤ 1 - 5 * loss n by linarith)]
          change (upper (n + 1) : ℝ) / lower (n + 1) ≤
            (upper n : ℝ) / lower n * (1 + (5 / 2 : ℝ) * loss n)
          rw [div_mul_eq_mul_div]
          apply (div_le_div_iff₀ hdn' hdn).mpr
          calc
            (upper (n + 1) : ℝ) * lower n ≤
                ((2 * (upper n : ℝ)) * (1 + loss n)) * lower n :=
                  mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)
            _ = ((upper n : ℝ) * lower n * 2) * (1 + loss n) := by ring
            _ ≤ ((upper n : ℝ) * lower n * 2) *
                ((1 - loss n) * (1 + (5 / 2 : ℝ) * loss n)) :=
                  mul_le_mul_of_nonneg_left hFactor
                    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num))
            _ = ((upper n : ℝ) * (1 + (5 / 2 : ℝ) * loss n)) *
                ((2 * (lower n : ℝ)) * (1 - loss n)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hL (mul_nonneg (Nat.cast_nonneg _) hFactor0)
        have hcStep : c n * (1 + (5 / 2 : ℝ) * loss n) ≤ c (n + 1) := by
          have hm : c n * loss n ≤ (6 / 5 : ℝ) * loss n :=
            mul_le_mul_of_nonneg_right hc1 (loss_nonneg n)
          dsimp only [c] at ⊢ hm
          linarith only [hstep, hm]
        constructor
        · calc
            (3 / 5 : ℝ) * 2 ^ (n + 1) * b (n + 1) ≤
                (3 / 5 : ℝ) * 2 ^ (n + 1) * (b n * (1 - loss n)) :=
                  mul_le_mul_of_nonneg_left hbStep (by positivity)
            _ = (2 * ((3 / 5 : ℝ) * 2 ^ n * b n)) * (1 - loss n) := by rw [pow_succ]; ring
            _ ≤ (2 * (lower n : ℝ)) * (1 - loss n) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih.1 (by norm_num)) hLossPos.le
            _ ≤ _ := hL
        · calc
            ratio (n + 1) ≤ ratio n * (1 + (5 / 2 : ℝ) * loss n) := hR
            _ ≤ (ratio start * c n) * (1 + (5 / 2 : ℝ) * loss n) :=
              mul_le_mul_of_nonneg_right ih.2 hFactor0
            _ = ratio start * (c n * (1 + (5 / 2 : ℝ) * loss n)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hcStep hR0
  let cap := (5.16482641 : ℝ) * (1 + 3 * slack start)
  have hCap : ∀ n, ratio n ≤ cap := by
    intro n
    by_cases hn : start ≤ n
    · have hs := hSlackNonneg n
      have hc : c n ≤ 1 + 3 * slack start := by dsimp only [c]; linarith
      calc
        ratio n ≤ ratio start * c n := (bounds n hn).2
        _ ≤ ratio start * (1 + 3 * slack start) := mul_le_mul_of_nonneg_left hc (hRatioNonneg _)
        _ ≤ cap := mul_le_mul_of_nonneg_right hRatioHi
          (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (hSlackNonneg _)))
    · exact (hRatioMono (Nat.le_of_lt (Nat.lt_of_not_ge hn))).trans (by
        dsimp only [cap]
        calc
          ratio start ≤ 5.16482641 := hRatioHi
          _ ≤ _ := by
            have hs := hSlackNonneg start
            linarith)
  have hBdd : BddAbove (Set.range ratio) := ⟨cap, by rintro _ ⟨n, rfl⟩; exact hCap n⟩
  refine ⟨⨆ n, ratio n, hRatioLo.trans (le_ciSup hBdd start), ?_, ?_⟩
  · exact lt_of_le_of_lt (ciSup_le hCap) (by norm_num [cap, start])
  · exact tendsto_atTop_ciSup hRatioMono hBdd

end OMA.R_oeis_a055496_R1
