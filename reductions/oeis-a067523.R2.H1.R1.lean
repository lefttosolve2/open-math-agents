import OMAReductions.R_oeis_a067523_R2

-- Reduction oeis-a067523.R2.H1.R1 of step oeis-a067523.R2.H1
-- Credit: @inflation

namespace OMA.R_oeis_a067523_R2_H1_R1

open Finset
open scoped ArithmeticFunction

/-- Lower bound for the part with small Möbius argument on a central digit slice. -/
def H1 : Prop :=
  ∀ k r : ℕ, 22 ≤ k → (r = 1 ∨ r = 4 ∨ r = 7) → 200 < 9 * k + r →
    let y := 10 ^ k
    let S := (Ico (r * y ^ 2) ((r + 1) * y ^ 2)).filter fun n => (Nat.digits 10 n).sum = 9 * k + r
    (#S : ℝ) / 2 ≤ ∑ n ∈ S, ∑ u ∈ n.divisorsAntidiagonal with u.1 ≤ y,
      (ArithmeticFunction.moebius u.1 : ℝ) * Real.log u.2

/-- One-sided cancellation estimate for the complementary range of the Möbius argument. -/
def H2 : Prop :=
  ∀ k r : ℕ, 22 ≤ k → (r = 1 ∨ r = 4 ∨ r = 7) → 200 < 9 * k + r →
    let y := 10 ^ k
    let S := (Ico (r * y ^ 2) ((r + 1) * y ^ 2)).filter fun n => (Nat.digits 10 n).sum = 9 * k + r
    (-(#S : ℝ)) / 4 ≤ ∑ n ∈ S, ∑ u ∈ n.divisorsAntidiagonal with y < u.1,
      (ArithmeticFunction.moebius u.1 : ℝ) * Real.log u.2

lemma digit_step (a : ℕ) :
    (Nat.digits 10 a).sum = a % 10 + (Nat.digits 10 (a / 10)).sum := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rw [Nat.digits_def' (by decide : 1 < 10) ha, List.sum_cons]

lemma digit_block (k q a : ℕ) (ha : a < 10 ^ k) :
    (Nat.digits 10 (q * 10 ^ k + a)).sum =
      (Nat.digits 10 q).sum + (Nat.digits 10 a).sum := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [this]
  | succ k ih =>
    rw [pow_succ] at ha ⊢
    have h := ih (a / 10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 ha)
    rw [← mul_assoc, add_comm _ a, digit_step, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ (by decide), add_comm (a / 10), h, digit_step a]
    omega

/-- Complementing a block includes leading zeroes, even when the complement is zero. -/
lemma complement_digits (k a : ℕ) (ha : a < 10 ^ k) :
    (Nat.digits 10 (10 ^ k - 1 - a)).sum + (Nat.digits 10 a).sum = 9 * k := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [this]
  | succ k ih =>
    rw [pow_succ] at ha ⊢
    have h := ih (a / 10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 ha)
    have hq : (10 ^ k * 10 - 1 - a) / 10 = 10 ^ k - 1 - a / 10 := by omega
    rw [digit_step, hq, digit_step a]
    omega

/-- Count collisions of digit sums by Cauchy-Schwarz on the possible values. -/
lemma count_collisions (k : ℕ) :
    let y := 10 ^ k
    let w := fun a : ℕ => (Nat.digits 10 a).sum
    y ^ 2 ≤ (9 * k + 1) * #((range y ×ˢ range y).filter fun u => w u.1 = w u.2) := by
  let y := 10 ^ k
  let w := fun a : ℕ => (Nat.digits 10 a).sum
  let F := fun j => (range y).filter fun a => w a = j
  let P := (range y ×ˢ range y).filter fun u => w u.1 = w u.2
  let J := range (9 * k + 1)
  have hw : Set.MapsTo w (range y) J := by
    intro a ha
    have hc := complement_digits k a (mem_range.mp ha)
    exact mem_range.mpr (Nat.lt_succ_of_le (hc ▸ Nat.le_add_left _ _))
  have hp : Set.MapsTo (fun u : ℕ × ℕ => w u.1) P J := by
    intro u hu
    exact hw (mem_product.mp (mem_filter.mp hu).1).1
  have h1 : y = ∑ j ∈ J, #(F j) := by
    simpa only [card_range] using card_eq_sum_card_fiberwise hw
  have h2 : #P = ∑ j ∈ J, #(F j) ^ 2 := by
    rw [card_eq_sum_card_fiberwise hp]
    refine sum_congr rfl fun j _ => ?_
    have hfj : (P.filter fun u => w u.1 = j) = F j ×ˢ F j := by
      ext u
      simp only [P, F, mem_product, mem_filter]
      grind
    rw [hfj, card_product, sq]
  have h := sq_sum_le_card_mul_sum_sq (s := J) (f := fun j => #(F j))
  rw [← h1, ← h2, show #J = 9 * k + 1 from card_range _] at h
  exact h

/-- Put a single digit before the complement of the first block and the second block. -/
lemma count_slice (k r : ℕ) (hr : 0 < r) (hr' : r < 10) :
    let y := 10 ^ k
    let S := (Ico (r * y ^ 2) ((r + 1) * y ^ 2)).filter fun n => (Nat.digits 10 n).sum = 9 * k + r
    y ^ 2 ≤ (9 * k + 1) * #S := by
  let y := 10 ^ k
  let f := fun u : ℕ × ℕ => (r * y + (y - 1 - u.1)) * y + u.2
  have hy : 0 < y := pow_pos (by decide) k
  refine (count_collisions k).trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn f ?_ ?_))
  · rintro ⟨a, b⟩ hab
    simp only [mem_coe, mem_filter, mem_product, mem_range] at hab
    obtain ⟨⟨ha, hb⟩, he⟩ := hab
    have hc : y - 1 - a < 10 ^ k := by change _ < y; omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
    · change r * y ^ 2 ≤ (r * y + (y - 1 - a)) * y + b
      rw [sq, ← mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    · change (r * y + (y - 1 - a)) * y + b < (r + 1) * y ^ 2
      calc
        _ < (r * y + (y - 1 - a) + 1) * y := by
          rw [add_mul _ 1, one_mul]
          exact Nat.add_lt_add_left hb _
        _ ≤ (r + 1) * y ^ 2 := by
          rw [sq, ← mul_assoc, add_mul r, one_mul]
          exact Nat.mul_le_mul_right _ (by omega)
    · change (Nat.digits 10 ((r * 10 ^ k + (10 ^ k - 1 - a)) * 10 ^ k + b)).sum = _
      rw [digit_block k _ b hb, digit_block k r _ hc, Nat.digits_of_lt 10 r hr.ne' hr',
        List.sum_singleton, ← he, add_assoc, complement_digits k a ha, add_comm]
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    simp only [mem_coe, mem_filter, mem_product, mem_range] at hab hcd
    change (r * y + (y - 1 - a)) * y + b = (r * y + (y - 1 - c)) * y + d at h
    have hb : b < y := hab.1.2
    have hd : d < y := hcd.1.2
    have hbd := congrArg (· % y) h
    simp only [add_comm _ b, add_comm _ d, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at hbd
    have ha : a < y := hab.1.1
    have hcc : c < y := hcd.1.1
    rw [hbd] at h
    have he := Nat.mul_right_cancel hy (Nat.add_right_cancel h)
    exact Prod.ext (by dsimp; omega) hbd

lemma slice_large (k r : ℕ) (hk : 22 ≤ k) (hr : 0 < r) (hr' : r < 10) :
    let y := 10 ^ k
    let S := (Ico (r * y ^ 2) ((r + 1) * y ^ 2)).filter fun n => (Nat.digits 10 n).sum = 9 * k + r
    800 * y < #S := by
  have hg : 800 * (9 * k + 1) < 10 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have ht := Nat.mul_lt_mul_of_pos_right hg (pow_pos (by decide : 0 < 10) k)
  rw [mul_comm 800, mul_assoc, ← sq] at ht
  exact Nat.lt_of_mul_lt_mul_left (ht.trans_le (count_slice k r hr hr'))

/-- An explicit estimate for higher prime powers, using the square, cube and fifth roots. -/
lemma higher_powers {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 21 * Real.sqrt x := by
  have h (a : ℝ) (ha : a ≤ 1 / 2) :
      Chebyshev.psi (x ^ a) ≤ 7 * Real.sqrt x := by
    refine (Chebyshev.psi_le_const_mul_self (by positivity)).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)])
      (Real.rpow_le_rpow_of_exponent_le hx ha) (by positivity) (by norm_num)
  linarith [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x, h (2⁻¹) (by norm_num),
    h (3⁻¹) (by norm_num), h (5⁻¹) (by norm_num)]

/-- This bound applies to arbitrary sets of integers bounded by the indicated square. -/
lemma nonprime_sum (S : Finset ℕ) (y : ℕ) (hy : 0 < y)
    (hs : ∀ n ∈ S, n ≤ (4 * y) ^ 2) :
    ∑ n ∈ S with ¬n.Prime, Λ n ≤ 84 * (y : ℝ) := by
  let X := (4 * y) ^ 2
  let T := Icc 0 X
  have hX : (1 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast show 1 ≤ X from Nat.one_le_iff_ne_zero.mpr (by unfold X; positivity)
  have he : ∑ n ∈ T with ¬n.Prime, Λ n = Chebyshev.psi X - Chebyshev.theta X := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    have hp : ∑ n ∈ T with n.Prime, Real.log n = ∑ n ∈ T with n.Prime, Λ n := by
      exact sum_congr rfl fun n hn => (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2).symm
    change (∑ n ∈ T with n.Prime, Real.log n) + _ = _
    rw [hp]
    exact sum_filter_add_sum_filter_not T Nat.Prime _
  calc
    _ ≤ ∑ n ∈ T with ¬n.Prime, Λ n := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hs n (mem_filter.mp hn).1⟩,
          (mem_filter.mp hn).2⟩
      · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ 21 * Real.sqrt (X : ℝ) := he.le.trans (higher_powers hX)
    _ = _ := by
      unfold X
      push_cast
      rw [Real.sqrt_sq (by positivity)]
      ring

/-- The two divisor ranges give the exact von Mangoldt weight. -/
lemma split_divisors (S : Finset ℕ) (y : ℕ) :
    (∑ n ∈ S, ∑ u ∈ n.divisorsAntidiagonal with u.1 ≤ y,
      (ArithmeticFunction.moebius u.1 : ℝ) * Real.log u.2) +
    (∑ n ∈ S, ∑ u ∈ n.divisorsAntidiagonal with y < u.1,
      (ArithmeticFunction.moebius u.1 : ℝ) * Real.log u.2) = ∑ n ∈ S, Λ n := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply, ← not_le]
  exact sum_filter_add_sum_filter_not _ (fun u : ℕ × ℕ => u.1 ≤ y) _

/-- The two estimates imply a quantitative lower bound for the prime contribution. -/
lemma prime_mass (h₁ : H1) (h₂ : H2) (k r : ℕ) (hk : 22 ≤ k)
    (hr : r = 1 ∨ r = 4 ∨ r = 7) (hs : 200 < 9 * k + r) :
    let y := 10 ^ k
    let S := (Ico (r * y ^ 2) ((r + 1) * y ^ 2)).filter fun n => (Nat.digits 10 n).sum = 9 * k + r
    (#S : ℝ) / 8 < ∑ n ∈ S with n.Prime, Λ n := by
  let y := 10 ^ k
  let S := (Ico (r * y ^ 2) ((r + 1) * y ^ 2)).filter fun n => (Nat.digits 10 n).sum = 9 * k + r
  have hcard : 800 * (y : ℝ) < (#S : ℝ) := by
    exact_mod_cast show 800 * y < #S from slice_large k r hk (by omega) (by omega)
  have hupper : ∀ n ∈ S, n ≤ (4 * y) ^ 2 := by
    intro n hn
    have hn' := (mem_Ico.mp (mem_filter.mp hn).1).2
    rw [mul_pow]
    exact hn'.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hnp := nonprime_sum S y (pow_pos (by decide) k) hupper
  have hw : (#S : ℝ) / 4 ≤ ∑ n ∈ S, Λ n := by
    rw [← split_divisors S y]
    refine le_trans ?_ (add_le_add (h₁ k r hk hr hs) (h₂ k r hk hr hs))
    change (#S : ℝ) / 4 ≤ (#S : ℝ) / 2 + -(#S : ℝ) / 4
    linarith
  rw [← sum_filter_add_sum_filter_not S Nat.Prime] at hw
  change (#S : ℝ) / 8 < ∑ n ∈ S with n.Prime, Λ n
  linarith [Nat.cast_nonneg (α := ℝ) y]

theorem main : H1 → H2 → OMA.R_oeis_a067523_R2.H1 := by
  intro h₁ h₂ s hs hm
  let k := s / 9
  let r := s % 9
  have hr : r = 1 ∨ r = 4 ∨ r = 7 := by unfold r; omega
  have he : 9 * k + r = s := Nat.div_add_mod _ _
  let y := 10 ^ k
  let S := (Ico (r * y ^ 2) ((r + 1) * y ^ 2)).filter fun n => (Nat.digits 10 n).sum = 9 * k + r
  have hpos : 0 < ∑ n ∈ S with n.Prime, Λ n := by
    have hh : (#S : ℝ) / 8 < ∑ n ∈ S with n.Prime, Λ n :=
      prime_mass h₁ h₂ k r (by unfold k; omega) hr (by omega)
    exact lt_of_le_of_lt (by positivity) hh
  obtain ⟨p, hp⟩ := nonempty_of_sum_ne_zero hpos.ne'
  obtain ⟨hm, hp⟩ := mem_filter.mp hp
  exact ⟨p, hp, (mem_filter.mp hm).2.trans he⟩

end OMA.R_oeis_a067523_R2_H1_R1
