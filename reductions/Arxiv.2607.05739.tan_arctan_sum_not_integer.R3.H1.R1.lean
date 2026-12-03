import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3
import Mathlib

/-!
# Explicit Reduction of `R3.H1`: Parity Dichotomy, Exclusion of `k <= 3`, Octavic Phase Lock, and 7th-Order Pole Localization

Reduces `OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3.H1` to two sharpened parity branches
`H1` (`n % 4 = 1`) and `H2` (`n % 4 = 3`) past `200000`:
1. Exact 2-adic valuation of the Gaussian product forces `m % 8 = n % 8` when `n % 4 = 1`
   and `4 ∣ m` when `n % 4 = 3` (`B n = A n * m`).
2. Telescoping Euler-Maclaurin + explicit `arctan`/`atanh` Taylor bounds evaluate `c` tightly
   enough to eliminate `k <= 1` (`t < 64`), `k = 2` (`n = 396`, even parity), and `k = 3`
   (`9164.6 < t < 9165.4`), forcing `4 <= k` and `200000 <= n`.
3. Effective Gaussian content + inert prime saving up to `2000` + Chebyshev `psi` bound
   yields `n ^ 8 <= |m|` and `|angleSum n - q * (pi / 2)| <= 1 / n ^ 8` for all `n >= 200000`.
4. The 8th-order midpoint expansion identifies the constant `C = c` via `tendsto_nhds_unique`,
   locks the half-period index `q = j = 2 * k`, and tightens the pole window from `2 / n ^ 2`
   to the 7th-order expansion `Fits7 100000 t (2 * n + 1)`.
-/

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1

open Arxiv.«2607.05739»

/-- Even-parity residue branch (`n % 4 = 1`) past `200000` with exact mod-8 quotient law,
octavic quotient and phase bounds, and 7th-order pole localization. -/
def H1 : Prop :=
  ∀ k : ℤ, 4 ≤ k →
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let j := 2 * k
    let t := Real.exp ((j : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    200000 ≤ n → n % 4 = 1 →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬(p : ℤ) ∣ A (n % p)) →
    ∀ m : ℤ, B n = A n * m →
    m % 8 = (n : ℤ) % 8 → (n : ℤ) ^ 8 ≤ |m| →
    |(∑ r ∈ Finset.Icc 1 n, Real.arctan (1 / (r : ℝ))) - (j : ℝ) * (Real.pi / 2)| ≤ 1 / (n : ℝ) ^ 8 →
    |2 * t - 5 / (12 * t) + 13 / (192 * t ^ 3) - 16385 / (290304 * t ^ 5) - (2 * (n : ℝ) + 1)| ≤ 100000 / t ^ 7 →
    False

/-- Odd-parity residue branch (`n % 4 = 3`) past `200000` with 4-divisible quotient law,
octavic quotient and phase bounds, and 7th-order pole localization. -/
def H2 : Prop :=
  ∀ k : ℤ, 4 ≤ k →
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let j := 2 * k
    let t := Real.exp ((j : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    200000 ≤ n → n % 4 = 3 →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬(p : ℤ) ∣ A (n % p)) →
    ∀ m : ℤ, B n = A n * m →
    (4 : ℤ) ∣ m → (n : ℤ) ^ 8 ≤ |m| →
    |(∑ r ∈ Finset.Icc 1 n, Real.arctan (1 / (r : ℝ))) - (j : ℝ) * (Real.pi / 2)| ≤ 1 / (n : ℝ) ^ 8 →
    |2 * t - 5 / (12 * t) + 13 / (192 * t ^ 3) - 16385 / (290304 * t ^ 5) - (2 * (n : ℝ) + 1)| ≤ 100000 / t ^ 7 →
    False

section TwoAdic

private lemma gaussProd_step (n : ℕ) :
    gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) :=
  Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1) _

private lemma gaussProd_step4 (r : ℕ) :
    gaussProd (4 * (r + 1)) =
      gaussProd (4 * r) *
        (⟨2 * (-5 + 8 * (5 * (r : ℤ) + 29 * (r : ℤ) ^ 2 + 40 * (r : ℤ) ^ 3 + 16 * (r : ℤ) ^ 4)),
          8 * (-5 - 33 * (r : ℤ) - 60 * (r : ℤ) ^ 2 - 32 * (r : ℤ) ^ 3)⟩ : GaussianInt) := by
  rw [show 4 * (r + 1) = 4 * r + 1 + 1 + 1 + 1 by omega]
  rw [gaussProd_step, gaussProd_step, gaussProd_step, gaussProd_step]
  ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> ring

private lemma two_adic_four_block (r : ℕ) :
    ∃ u v : ℤ, Odd u ∧ A (4 * r) = 2 ^ r * u ∧ B (4 * r) = 2 ^ (r + 2) * v := by
  induction r with
  | zero =>
    refine ⟨1, 0, odd_one, ?_, ?_⟩ <;> simp [A, B, gaussProd]
  | succ r ih =>
    obtain ⟨u, v, hu, hA, hB⟩ := ih
    let Kre : ℤ := 5 * (r : ℤ) + 29 * (r : ℤ) ^ 2 + 40 * (r : ℤ) ^ 3 + 16 * (r : ℤ) ^ 4
    let Kim : ℤ := -5 - 33 * (r : ℤ) - 60 * (r : ℤ) ^ 2 - 32 * (r : ℤ) ^ 3
    let u' : ℤ := u * (-5 + 8 * Kre) - 16 * v * Kim
    let v' : ℤ := u * Kim + v * (-5 + 8 * Kre)
    have hu' : Odd u' := by
      obtain ⟨k, rfl⟩ := hu
      refine ⟨-5 * k - 3 + 4 * (2 * k + 1) * Kre - 8 * v * Kim, ?_⟩
      dsimp [u']
      ring
    refine ⟨u', v', hu', ?_, ?_⟩
    · simp only [A]
      rw [gaussProd_step4, Zsqrtd.re_mul]
      simp only [A, B] at hA hB
      rw [hA, hB]
      dsimp [u']
      rw [pow_succ, pow_add]
      ring
    · simp only [B]
      rw [gaussProd_step4, Zsqrtd.im_mul]
      simp only [A, B] at hA hB
      rw [hA, hB]
      dsimp [v']
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ, pow_add]
      ring

private lemma odd_coprime_two_pow {a : ℤ} (ha : Odd a) (k : ℕ) : IsCoprime a ((2 : ℤ) ^ k) := by
  obtain ⟨t, rfl⟩ := ha
  have hc : IsCoprime (2 * t + 1) (2 : ℤ) := ⟨1, -t, by ring⟩
  exact hc.pow_right

private lemma two_adic_mod4_one {n : ℕ} {m : ℤ} (hn : n % 4 = 1) (hm : B n = A n * m) :
    m % 8 = (n : ℤ) % 8 := by
  obtain ⟨r, hr⟩ : ∃ r, n = 4 * r + 1 := ⟨n / 4, by omega⟩
  subst hr
  obtain ⟨u, v, hu, hA, hB⟩ := two_adic_four_block r
  let a1 : ℤ := u - 4 * (4 * (r : ℤ) + 1) * v
  let b1 : ℤ := (4 * (r : ℤ) + 1) * u + 4 * v
  have ha1_eq : A (4 * r + 1) = 2 ^ r * a1 := by
    simp only [A]
    rw [gaussProd_step, Zsqrtd.re_mul]
    simp only [A, B] at hA hB
    rw [hA, hB, pow_add]
    push_cast
    dsimp [a1]
    ring
  have hb1_eq : B (4 * r + 1) = 2 ^ r * b1 := by
    simp only [B]
    rw [gaussProd_step, Zsqrtd.im_mul]
    simp only [A, B] at hA hB
    rw [hA, hB, pow_add]
    push_cast
    dsimp [b1]
    ring
  have h2r : (2 : ℤ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hbm : b1 = a1 * m := by
    apply mul_left_cancel₀ h2r
    calc (2 : ℤ) ^ r * b1 = B (4 * r + 1) := hb1_eq.symm
      _ = A (4 * r + 1) * m := hm
      _ = (2 : ℤ) ^ r * (a1 * m) := by rw [ha1_eq, mul_assoc]
  have hdiff8 : (8 : ℤ) ∣ a1 * (m - (4 * (r : ℤ) + 1)) := by
    refine ⟨v * (8 * (r : ℤ) ^ 2 + 4 * (r : ℤ) + 1), ?_⟩
    rw [mul_sub, ← hbm]
    dsimp [a1, b1]
    ring
  have ha1_odd : Odd a1 := by
    obtain ⟨t, rfl⟩ := hu
    refine ⟨t - 2 * (4 * (r : ℤ) + 1) * v, ?_⟩
    dsimp [a1]
    ring
  have h8 : (8 : ℤ) ∣ m - (4 * (r : ℤ) + 1) :=
    (odd_coprime_two_pow ha1_odd 3).symm.dvd_of_dvd_mul_left hdiff8
  obtain ⟨q, hq⟩ := h8
  push_cast
  omega

private lemma two_adic_mod4_three {n : ℕ} {m : ℤ} (hn : n % 4 = 3) (hm : B n = A n * m) :
    (4 : ℤ) ∣ m := by
  obtain ⟨r, hr⟩ : ∃ r, n = 4 * r + 3 := ⟨n / 4, by omega⟩
  subst hr
  obtain ⟨u, v, hu, hA, hB⟩ := two_adic_four_block r
  have hstep3 :
      gaussProd (4 * r + 3) =
        gaussProd (4 * r) *
          (⟨2 * (-5 - 24 * (r : ℤ) - 24 * (r : ℤ) ^ 2),
            32 * (-2 * (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - (r : ℤ))⟩ : GaussianInt) := by
    rw [show 4 * r + 3 = 4 * r + 1 + 1 + 1 by omega, gaussProd_step, gaussProd_step, gaussProd_step]
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> ring
  let Kre : ℤ := -5 - 24 * (r : ℤ) - 24 * (r : ℤ) ^ 2
  let Kim : ℤ := -2 * (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - (r : ℤ)
  let a3 : ℤ := u * Kre - 64 * v * Kim
  let b3 : ℤ := 4 * u * Kim + v * Kre
  have ha3_eq : A (4 * r + 3) = 2 ^ (r + 1) * a3 := by
    simp only [A]
    rw [hstep3, Zsqrtd.re_mul]
    simp only [A, B] at hA hB
    rw [hA, hB, pow_succ, pow_add]
    dsimp [a3]
    ring
  have hb3_eq : B (4 * r + 3) = 2 ^ (r + 3) * b3 := by
    simp only [B]
    rw [hstep3, Zsqrtd.im_mul]
    simp only [A, B] at hA hB
    rw [hA, hB, pow_add, pow_add]
    dsimp [b3]
    ring
  have h2r1 : (2 : ℤ) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) (by norm_num)
  have hdiv4 : (4 : ℤ) ∣ a3 * m := by
    refine ⟨b3, ?_⟩
    apply mul_left_cancel₀ h2r1
    calc (2 : ℤ) ^ (r + 1) * (a3 * m) = A (4 * r + 3) * m := by rw [← mul_assoc, ← ha3_eq]
      _ = B (4 * r + 3) := hm.symm
      _ = 2 ^ (r + 3) * b3 := hb3_eq
      _ = (2 : ℤ) ^ (r + 1) * (4 * b3) := by rw [show r + 3 = r + 1 + 2 by omega, pow_add]; ring
  have ha3_odd : Odd a3 := by
    obtain ⟨t, rfl⟩ := hu
    refine ⟨-5 * t - 3 - 12 * (2 * t + 1) * ((r : ℤ) + (r : ℤ) ^ 2) - 32 * v * Kim, ?_⟩
    dsimp [a3, Kre]
    ring
  exact (odd_coprime_two_pow ha3_odd 2).symm.dvd_of_dvd_mul_left hdiv4

end TwoAdic

section CExclusion

open Real Finset

private noncomputable def dFn (x : ℝ) : ℝ :=
  Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x

private noncomputable def angleSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ))

private lemma angleSum_succ (n : ℕ) :
    angleSum (n + 1) = angleSum n + Real.arctan (1 / ((n : ℝ) + 1)) := by
  unfold angleSum
  rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]

private lemma nonneg_on_interval {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc 0 b, HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc 0 b, 0 ≤ g x)
    {x : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) b)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono ⟨le_rfl, hb⟩ ⟨hx0, hxb⟩ hx0

private lemma local_bound_d {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    let e := (20 / 3 * x ^ 3) / (4 - x ^ 2) ^ 2 - dFn x
    0 ≤ e ∧ e ≤ x ^ 5 := by
  let e (y : ℝ) := (20 / 3 * y ^ 3) / (4 - y ^ 2) ^ 2 - dFn y
  let v (y : ℝ) := y ^ 4 * (380 + 5 * y ^ 2) / (3 * (4 - y ^ 2) ^ 3 * (1 + y ^ 2))
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt e (v y) y := by
    obtain ⟨h0, h1⟩ := hy
    have hs : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    have hD : 0 < 4 - y ^ 2 := by linarith
    have hp : 1 + y / 2 ≠ 0 := by linarith
    have hm : 1 - y / 2 ≠ 0 := by linarith
    have h1' : HasDerivAt (fun z : ℝ => 1 + z / 2) (1 / 2) y := ((hasDerivAt_id y).div_const 2).const_add 1
    have h2' : HasDerivAt (fun z : ℝ => 1 - z / 2) (-(1 / 2)) y := ((hasDerivAt_id y).div_const 2).const_sub 1
    have hlog := ((h1'.log hp).sub (h2'.log hm)).sub (Real.hasDerivAt_arctan y)
    have hpot := ((hasDerivAt_pow 3 y).const_mul (20 / 3 : ℝ)).div
      (((hasDerivAt_pow 2 y).const_sub 4).pow 2) (pow_ne_zero 2 hD.ne')
    refine (hpot.sub hlog).congr_deriv ?_
    dsimp [v]
    have hh : 2 - y ≠ 0 := by linarith
    field_simp [hh]
    ring
  have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ v y ∧ v y ≤ 5 * y ^ 4 := by
    obtain ⟨h0, h1⟩ := hy
    have hs : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    have hD : 3 ≤ 4 - y ^ 2 := by linarith
    have hd3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hD 3
    have hden : 81 ≤ 3 * (4 - y ^ 2) ^ 3 * (1 + y ^ 2) := by
      nlinarith only [hd3, mul_nonneg (pow_nonneg (show 0 ≤ 4 - y ^ 2 by linarith) 3) (sq_nonneg y)]
    dsimp [v]
    constructor
    · exact div_nonneg (by positivity) (by linarith only [hden])
    · apply (div_le_iff₀ (by linarith only [hden] : 0 < 3 * (4 - y ^ 2) ^ 3 * (1 + y ^ 2))).mpr
      have hh : 380 + 5 * y ^ 2 ≤ 5 * (3 * (4 - y ^ 2) ^ 3 * (1 + y ^ 2)) := by linarith only [hs, hden]
      nlinarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg h0 4)]
  have hz : e 0 = 0 := by norm_num [e, dFn]
  constructor
  · exact nonneg_on_interval zero_le_one hz hd (fun y hy => (hb y hy).1) hx hx1
  · apply sub_nonneg.mp
    apply nonneg_on_interval (f := fun y => y ^ 5 - e y) (g := fun y => 5 * y ^ 4 - v y)
      zero_le_one (by norm_num [hz]) _ (fun y hy => sub_nonneg.mpr (hb y hy).2) hx hx1
    intro y hy
    refine ((hasDerivAt_pow 5 y).sub (hd y hy)).congr_deriv ?_
    ring

private lemma midpoint_step_d {t : ℝ} (ht : 1 ≤ t) :
    let e := (5 / (24 * (t + 1 / 2) ^ 2) - 5 / (24 * (t + 3 / 2) ^ 2)) - dFn (1 / (t + 1))
    0 ≤ e ∧ e ≤ (1 / (t + 1)) ^ 5 := by
  have ht0 : 0 ≤ 1 / (t + 1) := by positivity
  have ht1 : 1 / (t + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hrat : (20 / 3 * (1 / (t + 1)) ^ 3) / (4 - (1 / (t + 1)) ^ 2) ^ 2 =
      5 / (24 * (t + 1 / 2) ^ 2) - 5 / (24 * (t + 3 / 2) ^ 2) := by
    have h1 : t + 1 ≠ 0 := by linarith
    have h2 : t + 1 / 2 ≠ 0 := by linarith
    have h3 : t + 3 / 2 ≠ 0 := by linarith
    have hden : (4 - (1 / (t + 1)) ^ 2) ≠ 0 := by
      have hsq : (1 / (t + 1)) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ ht0 ht1 2
        linarith
      linarith
    rw [div_eq_iff (pow_ne_zero 2 hden)]
    field_simp
    ring
  simpa only [hrat] using local_bound_d ht0 ht1

private lemma dFn_pos_tail (r : ℕ) :
    0 ≤ dFn (1 / (((r + 1 : ℕ) : ℝ) + 1)) ∧
      dFn (1 / (((r + 1 : ℕ) : ℝ) + 1)) ≤ (1 / (((r + 1 : ℕ) : ℝ) + 1)) ^ 3 := by
  let x : ℝ := 1 / (((r + 1 : ℕ) : ℝ) + 1)
  have hx0 : 0 ≤ x := by positivity
  have hden : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hx2 : x ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hx1 : x ≤ 1 := by linarith
  have hsq : x ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hx0 hx2 2
    linarith
  have hD : (15 / 4 : ℝ) ≤ 4 - x ^ 2 := by linarith
  have hD2 : (225 / 16 : ℝ) ≤ (4 - x ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hD 2
    linarith
  have hDmax : (4 - x ^ 2) ^ 2 ≤ 16 := by
    have h4x : 4 - x ^ 2 ≤ 4 := by linarith only [sq_nonneg x]
    have := pow_le_pow_left₀ (by linarith only [hD] : 0 ≤ 4 - x ^ 2) h4x 2
    linarith only [this]
  obtain ⟨h0, h1⟩ := local_bound_d hx0 hx1
  have hR_lo : (5 / 12 : ℝ) * x ^ 3 ≤ (20 / 3 * x ^ 3) / (4 - x ^ 2) ^ 2 := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx0 3]
  have hR_hi : (20 / 3 * x ^ 3) / (4 - x ^ 2) ^ 2 ≤ x ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx0 3]
  have hx5 : x ^ 5 ≤ (1 / 4 : ℝ) * x ^ 3 := by
    have : x ^ 5 = x ^ 2 * x ^ 3 := by ring
    nlinarith [pow_nonneg hx0 3]
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  constructor
  · linarith only [h1, hR_lo, hx5, hx3]
  · linarith only [h0, hR_hi]

private lemma summable_dFn : Summable (fun r : ℕ => dFn (1 / ((r : ℝ) + 1))) := by
  rw [← summable_nat_add_iff 1]
  have hcub : Summable (fun r : ℕ => (1 / (((r + 1 : ℕ) : ℝ) + 1)) ^ 3) := by
    have hs := (summable_nat_add_iff (f := fun j : ℕ => (1 / (j : ℝ) ^ 3)) 2).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
    refine hs.congr fun r => ?_
    simp only [one_div, inv_pow, Nat.cast_add, Nat.cast_one]
    ring_nf
  exact hcub.of_nonneg_of_le (fun r => (dFn_pos_tail r).1) (fun r => (dFn_pos_tail r).2)

private lemma summable_shifted_pow {p : ℕ} (hp : 1 < p) (N : ℕ) :
    Summable (fun r : ℕ => (1 / ((((N + r : ℕ) : ℝ) + 1))) ^ p) := by
  have hs := (summable_nat_add_iff (f := fun j : ℕ => (1 / (j : ℝ) ^ p)) (N + 1)).mpr
    (Real.summable_one_div_nat_pow.mpr hp)
  refine hs.congr fun r => ?_
  simp only [one_div, inv_pow, Nat.cast_add, Nat.cast_one]
  ring_nf

private lemma angleSum_log_telescope (N : ℕ) :
    -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1)) =
      angleSum N - Real.log ((N : ℝ) + 1 / 2) - ∑' r : ℕ, dFn (1 / (((N + r : ℕ) : ℝ) + 1)) := by
  have hpart : ∑ r ∈ Finset.range N, dFn (1 / ((r : ℝ) + 1)) =
      Real.log ((N : ℝ) + 1 / 2) - Real.log (1 / 2) - angleSum N := by
    induction N with
    | zero =>
      simp [angleSum]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, angleSum_succ]
      have hterm : dFn (1 / ((N : ℝ) + 1)) =
          (Real.log ((N : ℝ) + 1 + 1 / 2) - Real.log ((N : ℝ) + 1 / 2)) -
            Real.arctan (1 / ((N : ℝ) + 1)) := by
        have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
        have hpos3 : (0 : ℝ) < (N : ℝ) + 1 + 1 / 2 := by positivity
        have ha : 1 + (1 / ((N : ℝ) + 1)) / 2 = ((N : ℝ) + 1 + 1 / 2) / ((N : ℝ) + 1) := by
          field_simp
        have hb : 1 - (1 / ((N : ℝ) + 1)) / 2 = ((N : ℝ) + 1 / 2) / ((N : ℝ) + 1) := by
          field_simp; ring
        unfold dFn
        rw [ha, hb, Real.log_div hpos3.ne' hpos1.ne', Real.log_div hpos2.ne' hpos1.ne']
        ring
      rw [hterm, Nat.cast_succ]
      ring
  have hsplit := summable_dFn.sum_add_tsum_nat_add N
  simp_rw [Nat.add_comm _ N] at hsplit
  rw [← hsplit, hpart]
  ring

private lemma tail_d_bounds {N : ℕ} (hN : 1 ≤ N) :
    5 / (24 * ((N : ℝ) + 1 / 2) ^ 2) - 1 / (4 * (N : ℝ) ^ 4) ≤
      ∑' r : ℕ, dFn (1 / (((N + r : ℕ) : ℝ) + 1)) ∧
      ∑' r : ℕ, dFn (1 / (((N + r : ℕ) : ℝ) + 1)) ≤ 5 / (24 * ((N : ℝ) + 1 / 2) ^ 2) := by
  let R : ℕ → ℝ := fun r => 5 / (24 * (((N + r : ℕ) : ℝ) + 1 / 2) ^ 2)
  let E : ℕ → ℝ := fun r => (R r - R (r + 1)) - dFn (1 / (((N + r : ℕ) : ℝ) + 1))
  have hR_sum : Summable R := by
    have hs := (summable_shifted_pow (by decide : 1 < 2) (N - 1)).mul_left (5 / 24 : ℝ)
    refine Summable.of_nonneg_of_le (fun r => by dsimp [R]; positivity) (fun r => ?_) hs
    dsimp [R]
    have h1 : ((((N - 1 + r : ℕ) : ℝ) + 1)) ≤ (((N + r : ℕ) : ℝ) + 1 / 2) := by
      push_cast; have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast this
      linarith
    have hpos : (0 : ℝ) < (((N - 1 + r : ℕ) : ℝ) + 1) := by positivity
    have hsq := pow_le_pow_left₀ hpos.le h1 2
    calc 5 / (24 * (((N + r : ℕ) : ℝ) + 1 / 2) ^ 2)
        = (5 / 24) * ((((N + r : ℕ) : ℝ) + 1 / 2) ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (5 / 24) * ((((N - 1 + r : ℕ) : ℝ) + 1) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hpos 2) hsq) (by positivity)
      _ = 5 / 24 * (1 / (((N - 1 + r : ℕ) : ℝ) + 1)) ^ 2 := by rw [one_div, inv_pow]
  have hR_tel : Summable (fun r => R r - R (r + 1)) ∧ (∑' r, (R r - R (r + 1))) = R 0 := by
    have hs1 := (summable_nat_add_iff (f := R) 1).mpr hR_sum
    refine ⟨hR_sum.sub hs1, ?_⟩
    rw [hR_sum.tsum_sub hs1]
    linarith [hR_sum.tsum_eq_zero_add]
  have hE_bds : ∀ r : ℕ, 0 ≤ E r ∧ E r ≤ (1 / (((N + r : ℕ) : ℝ) + 1)) ^ 5 := by
    intro r
    have htr : (1 : ℝ) ≤ ((N + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + r)
    have hstep := midpoint_step_d htr
    dsimp only at hstep
    have hcast1 : ((N + r : ℕ) : ℝ) + 3 / 2 = ((N + (r + 1) : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
    change 0 ≤ R r - R (r + 1) - dFn (1 / (((N + r : ℕ) : ℝ) + 1)) ∧
      R r - R (r + 1) - dFn (1 / (((N + r : ℕ) : ℝ) + 1)) ≤ (1 / (((N + r : ℕ) : ℝ) + 1)) ^ 5
    dsimp [R]
    rw [← hcast1]
    exact hstep
  have hd_shift : Summable (fun r : ℕ => dFn (1 / (((N + r : ℕ) : ℝ) + 1))) := by
    refine ((summable_nat_add_iff N).mpr summable_dFn).congr fun r => ?_
    simp [Nat.cast_add, add_comm, add_assoc]
  have hE_sum : Summable E := hR_tel.1.sub hd_shift
  let Q : ℕ → ℝ := fun r => 1 / (4 * ((N + r : ℕ) : ℝ) ^ 4)
  have hQ_sum : Summable Q := by
    have hs := (summable_shifted_pow (by decide : 1 < 4) (N - 1)).mul_left (1 / 4 : ℝ)
    refine Summable.of_nonneg_of_le (fun r => by dsimp [Q]; positivity) (fun r => ?_) hs
    have h1 : (((N - 1 + r : ℕ) : ℝ) + 1) = ((N + r : ℕ) : ℝ) := by
      have : (N - 1 : ℕ) + r + 1 = N + r := by omega
      exact_mod_cast this
    dsimp [Q]
    rw [h1]
    apply le_of_eq
    simp only [one_div, inv_pow]
    ring
  have hQ_tel : Summable (fun r => Q r - Q (r + 1)) ∧ (∑' r, (Q r - Q (r + 1))) = Q 0 := by
    have hs1 := (summable_nat_add_iff (f := Q) 1).mpr hQ_sum
    refine ⟨hQ_sum.sub hs1, ?_⟩
    rw [hQ_sum.tsum_sub hs1]
    linarith [hQ_sum.tsum_eq_zero_add]
  have hEQ : ∀ r : ℕ, E r ≤ Q r - Q (r + 1) := by
    intro r
    refine (hE_bds r).2.trans ?_
    let x : ℝ := ((N + r : ℕ) : ℝ)
    have hx : 0 < x := by dsimp [x]; exact_mod_cast (by omega : 0 < N + r)
    have hx1 : 0 < x + 1 := by linarith
    dsimp [Q]
    have hxsucc : ((N + (r + 1) : ℕ) : ℝ) = x + 1 := by
      dsimp [x]; push_cast; ring
    rw [hxsucc]
    change (1 / (x + 1)) ^ 5 ≤ 1 / (4 * x ^ 4) - 1 / (4 * (x + 1) ^ 4)
    rw [one_div_pow, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (pow_pos hx1 5) (by positivity)]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hE_nonneg : 0 ≤ ∑' r : ℕ, E r := tsum_nonneg (fun r => (hE_bds r).1)
  have hE_le : ∑' r : ℕ, E r ≤ Q 0 := by
    calc ∑' r : ℕ, E r ≤ ∑' r : ℕ, (Q r - Q (r + 1)) := hE_sum.tsum_le_tsum hEQ hQ_tel.1
      _ = Q 0 := hQ_tel.2
  have htsum_eq : ∑' r : ℕ, dFn (1 / (((N + r : ℕ) : ℝ) + 1)) = R 0 - ∑' r : ℕ, E r := by
    have hsplit : (fun r => dFn (1 / (((N + r : ℕ) : ℝ) + 1))) = fun r => (R r - R (r + 1)) - E r := by
      ext r; dsimp [E]; ring
    rw [hsplit, hR_tel.1.tsum_sub hE_sum, hR_tel.2]
  have hR0 : R 0 = 5 / (24 * ((N : ℝ) + 1 / 2) ^ 2) := by dsimp [R]
  have hQ0 : Q 0 = 1 / (4 * (N : ℝ) ^ 4) := by dsimp [Q]
  rw [htsum_eq, hR0]
  rw [hQ0] at hE_le
  constructor <;> linarith

private noncomputable def atanPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

private lemma atanPoly_hasDerivAt (m : ℕ) (x : ℝ) :
    HasDerivAt (atanPoly m) (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k)) x := by
  unfold atanPoly
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hk : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 := ((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1 : ℕ) : ℝ)
  refine h1.congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp

private lemma atan_bounds (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    atanPoly m x - (if m % 2 = 0 then 0 else x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) ≤ Real.arctan x ∧
      Real.arctan x ≤ atanPoly m x + (if m % 2 = 0 then x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) else 0) := by
  let g (y : ℝ) := (-1 : ℝ) ^ m * (Real.arctan y - atanPoly m y)
  have hg0 : g 0 = 0 := by
    simp [g, atanPoly]
  have hgd : ∀ y : ℝ, HasDerivAt g (y ^ (2 * m) / (1 + y ^ 2)) y := by
    intro y
    have hs := (Real.hasDerivAt_arctan y).sub (atanPoly_hasDerivAt m y)
    have hmul := hs.const_mul ((-1 : ℝ) ^ m)
    refine hmul.congr_deriv ?_
    have hsum : (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * y ^ (2 * k)) =
        ∑ k ∈ Finset.range m, (-(y ^ 2)) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      calc (-1 : ℝ) ^ k * y ^ (2 * k) = (-1 : ℝ) ^ k * (y ^ 2) ^ k := by rw [pow_mul]
        _ = (-1 * y ^ 2) ^ k := (mul_pow (-1 : ℝ) (y ^ 2) k).symm
        _ = (-(y ^ 2)) ^ k := by ring_nf
    have hpowm : (-(y ^ 2)) ^ m = (-1 : ℝ) ^ m * y ^ (2 * m) := by
      calc (-(y ^ 2)) ^ m = (-1 * y ^ 2) ^ m := by ring_nf
        _ = (-1 : ℝ) ^ m * (y ^ 2) ^ m := mul_pow (-1 : ℝ) (y ^ 2) m
        _ = (-1 : ℝ) ^ m * y ^ (2 * m) := by rw [pow_mul]
    have hg := geom_sum_mul_neg (-(y ^ 2)) m
    have hgeom : (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * y ^ (2 * k)) * (1 + y ^ 2) =
        1 - (-1 : ℝ) ^ m * y ^ (2 * m) := by
      rw [hsum, show (1 + y ^ 2 : ℝ) = 1 - -(y ^ 2) by ring, hg, hpowm]
    have hpos : 1 + y ^ 2 ≠ 0 := by positivity
    have hdiff : 1 / (1 + y ^ 2) - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * y ^ (2 * k) =
        (-1 : ℝ) ^ m * y ^ (2 * m) / (1 + y ^ 2) := by
      field_simp
      linarith only [hgeom]
    have h1m : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
      rw [← pow_add, show m + m = 2 * m by omega, pow_mul]; norm_num
    calc (-1 : ℝ) ^ m * (1 / (1 + y ^ 2) - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * y ^ (2 * k))
        = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * y ^ (2 * m) / (1 + y ^ 2)) := by rw [hdiff]
      _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * y ^ (2 * m) / (1 + y ^ 2) := by ring
      _ = y ^ (2 * m) / (1 + y ^ 2) := by rw [h1m, one_mul]
  have hg_lo : 0 ≤ g x :=
    nonneg_on_interval hx hg0 (fun y _ => hgd y) (fun y hy => div_nonneg (pow_nonneg hy.1 _) (by positivity)) hx le_rfl
  have hg_hi : g x ≤ x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) := by
    apply sub_nonneg.mp
    refine nonneg_on_interval (f := fun y => y ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) - g y)
      (g := fun y => y ^ (2 * m) - y ^ (2 * m) / (1 + y ^ 2)) hx (by simp [hg0]) ?_ ?_ hx le_rfl
    · intro y _
      have hp := (hasDerivAt_pow (2 * m + 1) y).div_const ((2 * m + 1 : ℕ) : ℝ)
      have hp' : HasDerivAt (fun z => z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) (y ^ (2 * m)) y := by
        refine hp.congr_deriv ?_
        have : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp
      exact hp'.sub (hgd y)
    · intro y hy
      have h1 : 1 ≤ 1 + y ^ 2 := by linarith only [sq_nonneg y]
      have hd : y ^ (2 * m) / (1 + y ^ 2) ≤ y ^ (2 * m) := div_le_self (pow_nonneg hy.1 _) h1
      linarith only [hd]
  dsimp [g] at hg_lo hg_hi
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hm : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hmod : (2 * k) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte, sub_zero, hm, one_mul] at hg_lo hg_hi ⊢
    constructor <;> linarith only [hg_lo, hg_hi]
  · have hm : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte, add_zero, hm, neg_one_mul] at hg_lo hg_hi ⊢
    constructor <;> linarith only [hg_lo, hg_hi]

private noncomputable def atanh2Poly (m : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range m, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

private lemma atanh2Poly_hasDerivAt (m : ℕ) (x : ℝ) :
    HasDerivAt (atanh2Poly m) (2 * ∑ k ∈ Finset.range m, x ^ (2 * k)) x := by
  unfold atanh2Poly
  refine HasDerivAt.const_mul 2 (HasDerivAt.fun_sum fun k _ => ?_)
  have hk : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 := (hasDerivAt_pow (2 * k + 1) x).div_const ((2 * k + 1 : ℕ) : ℝ)
  refine h1.congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp

private lemma log_ratio_bounds (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    atanh2Poly m x ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤
        atanh2Poly m x + (2 / (1 - x ^ 2)) * (x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) := by
  let g (y : ℝ) := Real.log (1 + y) - Real.log (1 - y) - atanh2Poly m y
  have hg0 : g 0 = 0 := by simp [g, atanh2Poly]
  have hgd : ∀ y ∈ Set.Icc 0 x, HasDerivAt g (2 * y ^ (2 * m) / (1 - y ^ 2)) y := by
    intro y hy
    have hy0 : 0 ≤ y := hy.1
    have hy1 : y < 1 := hy.2.trans_lt hx1
    have hp : 1 + y ≠ 0 := by linarith
    have hm : 1 - y ≠ 0 := by linarith
    have hsq : 1 - y ^ 2 ≠ 0 := by nlinarith
    have h1p : HasDerivAt (fun z => 1 + z) 1 y := (hasDerivAt_id y).const_add (1 : ℝ)
    have h1m : HasDerivAt (fun z => 1 - z) (-1) y := (hasDerivAt_id y).const_sub (1 : ℝ)
    have hlog' := (h1p.log hp).sub (h1m.log hm)
    have hs := hlog'.sub (atanh2Poly_hasDerivAt m y)
    refine hs.congr_deriv ?_
    have hsum : (∑ k ∈ Finset.range m, y ^ (2 * k)) = ∑ i ∈ Finset.range m, (y ^ 2) ^ i :=
      Finset.sum_congr rfl fun k _ => pow_mul y 2 k
    have hgeom : (∑ k ∈ Finset.range m, y ^ (2 * k)) * (1 - y ^ 2) = 1 - y ^ (2 * m) := by
      rw [hsum, geom_sum_mul_neg (y ^ 2) m, pow_mul]
    have hsum_eq : (∑ k ∈ Finset.range m, y ^ (2 * k)) = (1 - y ^ (2 * m)) / (1 - y ^ 2) :=
      eq_div_of_mul_eq hsq hgeom
    rw [hsum_eq]
    field_simp
    ring
  have hg_lo : 0 ≤ g x :=
    nonneg_on_interval hx0 hg0 hgd (fun y hy => by
      have hsq : y ^ 2 < 1 := by nlinarith [hy.1, hy.2.trans_lt hx1]
      exact div_nonneg (mul_nonneg zero_le_two (pow_nonneg hy.1 _)) (by linarith)) hx0 le_rfl
  have hg_hi : g x ≤ (2 / (1 - x ^ 2)) * (x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) := by
    let c0 : ℝ := 2 / (1 - x ^ 2)
    have hxsq : 0 < 1 - x ^ 2 := by nlinarith [hx0, hx1]
    apply sub_nonneg.mp
    refine nonneg_on_interval (f := fun y => c0 * (y ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) - g y)
      (g := fun y => c0 * y ^ (2 * m) - 2 * y ^ (2 * m) / (1 - y ^ 2)) hx0 (by simp [hg0]) ?_ ?_ hx0 le_rfl
    · intro y hy
      have hp := ((hasDerivAt_pow (2 * m + 1) y).div_const ((2 * m + 1 : ℕ) : ℝ)).const_mul c0
      have hp' : HasDerivAt (fun z => c0 * (z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))) (c0 * y ^ (2 * m)) y := by
        refine hp.congr_deriv ?_
        have : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp
      exact hp'.sub (hgd y hy)
    · intro y hy
      have hysq : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
      have hden : 1 - x ^ 2 ≤ 1 - y ^ 2 := by linarith
      have hd : 2 * y ^ (2 * m) / (1 - y ^ 2) ≤ 2 * y ^ (2 * m) / (1 - x ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg zero_le_two (pow_nonneg hy.1 _)) hxsq hden
      have : 2 * y ^ (2 * m) / (1 - x ^ 2) = c0 * y ^ (2 * m) := by dsimp [c0]; ring
      linarith only [hd, this]
  have heq : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  rw [heq]
  dsimp [g] at hg_lo hg_hi
  constructor <;> linarith only [hg_lo, hg_hi]

private lemma log_two_bounds :
    (693146 / 1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (693148 / 1000000 : ℝ) := by
  have h := log_ratio_bounds 6 (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at h
  norm_num [atanh2Poly, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1, h.2]

private lemma log_25_16_bounds :
    (446286 / 1000000 : ℝ) ≤ Real.log (25 / 16) ∧ Real.log (25 / 16) ≤ (446288 / 1000000 : ℝ) := by
  have h := log_ratio_bounds 4 (by norm_num : (0 : ℝ) ≤ 9 / 41) (by norm_num)
  rw [show ((1 : ℝ) + 9 / 41) / (1 - 9 / 41) = 25 / 16 by norm_num] at h
  norm_num [atanh2Poly, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1, h.2]

private lemma log_9_8_bounds :
    (117782 / 1000000 : ℝ) ≤ Real.log (9 / 8) ∧ Real.log (9 / 8) ≤ (117784 / 1000000 : ℝ) := by
  have h := log_ratio_bounds 3 (by norm_num : (0 : ℝ) ≤ 1 / 17) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 17) / (1 - 1 / 17) = 9 / 8 by norm_num] at h
  norm_num [atanh2Poly, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1, h.2]

private lemma angleSum_12_bounds :
    (2828689 / 1000000 : ℝ) ≤ angleSum 12 ∧ angleSum 12 ≤ (2828703 / 1000000 : ℝ) := by
  have hset : Finset.Icc 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  have hexp : angleSum 12 =
      Real.arctan 1 + Real.arctan (1 / 2) + Real.arctan (1 / 3) + Real.arctan (1 / 4) +
        Real.arctan (1 / 5) + Real.arctan (1 / 6) + Real.arctan (1 / 7) + Real.arctan (1 / 8) +
        Real.arctan (1 / 9) + Real.arctan (1 / 10) + Real.arctan (1 / 11) + Real.arctan (1 / 12) := by
    unfold angleSum
    rw [hset]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Nat.cast_one, div_one, Nat.cast_ofNat]
    ring
  have h1_lo : (785398 / 1000000 : ℝ) ≤ Real.arctan 1 := by
    rw [Real.arctan_one]; linarith only [Real.pi_gt_d6]
  have h1_hi : Real.arctan 1 ≤ (785399 / 1000000 : ℝ) := by
    rw [Real.arctan_one]; linarith only [Real.pi_lt_d6]
  have h2 := atan_bounds 8 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h3 := atan_bounds 5 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h4 := atan_bounds 4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h5 := atan_bounds 3 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have h6 := atan_bounds 3 (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have h7 := atan_bounds 3 (by norm_num : (0 : ℝ) ≤ 1 / 7)
  have h8 := atan_bounds 3 (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have h9 := atan_bounds 2 (by norm_num : (0 : ℝ) ≤ 1 / 9)
  have h10 := atan_bounds 2 (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have h11 := atan_bounds 2 (by norm_num : (0 : ℝ) ≤ 1 / 11)
  have h12 := atan_bounds 2 (by norm_num : (0 : ℝ) ≤ 1 / 12)
  norm_num [atanPoly, Finset.sum_range_succ] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [hexp]
  constructor <;> linarith only [h1_lo, h1_hi, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
    h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2]

private lemma c_bounds :
    let c := -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1))
    (301623 / 1000000 : ℝ) ≤ c ∧ c ≤ (301658 / 1000000 : ℝ) := by
  have htel := angleSum_log_telescope 12
  have htail := tail_d_bounds (by decide : 1 ≤ 12)
  have hang := angleSum_12_bounds
  have hl2 := log_two_bounds
  have hl25 := log_25_16_bounds
  have hlog125 : Real.log (((12 : ℕ) : ℝ) + 1 / 2) = 3 * Real.log 2 + Real.log (25 / 16) := by
    have h1 : (((12 : ℕ) : ℝ) + 1 / 2) = (2 : ℝ) ^ 3 * (25 / 16) := by norm_num
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hnum : (5 / (24 * (((12 : ℕ) : ℝ) + 1 / 2) ^ 2) : ℝ) = 1 / 750 := by norm_num
  have hnum4 : (1 / (4 * ((12 : ℕ) : ℝ) ^ 4) : ℝ) = 1 / 82944 := by norm_num
  rw [hnum, hnum4] at htail
  dsimp
  rw [htel, hlog125]
  constructor <;> linarith only [htail.1, htail.2, hang.1, hang.2, hl2.1, hl2.2, hl25.1, hl25.2]

private lemma exclude_k_le_one {k : ℤ} (hk : k ≤ 1) :
    let c := -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1))
    ⌊Real.exp (((2 * k : ℤ) : ℝ) * (Real.pi / 2) - c)⌋₊ < 64 := by
  intro c
  obtain ⟨hc_lo, _⟩ := c_bounds
  have hl2 := log_two_bounds
  have hkj : ((2 * k : ℤ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : 2 * k ≤ 2)
  have hpi := Real.pi_lt_d6
  have hpi2 : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_pos.le zero_le_two
  have harg : ((2 * k : ℤ) : ℝ) * (Real.pi / 2) - c < Real.log 64 := by
    have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]; norm_num
    rw [hlog64]
    have hmul : ((2 * k : ℤ) : ℝ) * (Real.pi / 2) ≤ 2 * (Real.pi / 2) := mul_le_mul_of_nonneg_right hkj hpi2
    linarith only [hmul, hpi, hc_lo, hl2.1]
  have hexp : Real.exp (((2 * k : ℤ) : ℝ) * (Real.pi / 2) - c) < 64 := by
    calc Real.exp (((2 * k : ℤ) : ℝ) * (Real.pi / 2) - c) < Real.exp (Real.log 64) :=
          Real.exp_lt_exp.mpr harg
      _ = 64 := Real.exp_log (by norm_num)
  exact Nat.floor_lt' (by decide) |>.mpr hexp

private lemma exclude_k_two :
    let c := -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1))
    let t := Real.exp (((2 * (2 : ℤ) : ℤ) : ℝ) * (Real.pi / 2) - c)
    (396 : ℝ) < t ∧ t < (3962 / 10 : ℝ) := by
  intro c t
  obtain ⟨hc_lo, hc_hi⟩ := c_bounds
  have hl2 := log_two_bounds
  have hl25 := log_25_16_bounds
  have h199 := log_ratio_bounds 1 (by norm_num : (0 : ℝ) ≤ 1 / 199) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 199) / (1 - 1 / 199) = 100 / 99 by norm_num] at h199
  norm_num [atanh2Poly, Finset.sum_range_succ] at h199
  have h3981 := log_ratio_bounds 1 (by norm_num : (0 : ℝ) ≤ 19 / 3981) (by norm_num)
  rw [show ((1 : ℝ) + 19 / 3981) / (1 - 19 / 3981) = 2000 / 1981 by norm_num] at h3981
  norm_num [atanh2Poly, Finset.sum_range_succ] at h3981
  have hlog396 : Real.log 396 = 8 * Real.log 2 + Real.log (25 / 16) - Real.log (100 / 99) := by
    have hdiv : (396 : ℝ) = (2 : ℝ) ^ 8 * (25 / 16) / (100 / 99) := by norm_num
    rw [hdiv, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlog3962 : Real.log (3962 / 10 : ℝ) = 8 * Real.log 2 + Real.log (25 / 16) - Real.log (2000 / 1981) := by
    have hdiv : (3962 / 10 : ℝ) = (2 : ℝ) ^ 8 * (25 / 16) / (2000 / 1981) := by norm_num
    rw [hdiv, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hlo : Real.log 396 < (((2 * (2 : ℤ) : ℤ) : ℝ) * (Real.pi / 2) - c) := by
    rw [hlog396]; push_cast
    linarith only [hpi_lo, hc_hi, hl2.2, hl25.2, h199.1]
  have hhi : (((2 * (2 : ℤ) : ℤ) : ℝ) * (Real.pi / 2) - c) < Real.log (3962 / 10 : ℝ) := by
    rw [hlog3962]; push_cast
    linarith only [hpi_hi, hc_lo, hl2.1, hl25.1, h3981.2]
  constructor
  · calc (396 : ℝ) = Real.exp (Real.log 396) := (Real.exp_log (by norm_num)).symm
      _ < t := Real.exp_lt_exp.mpr hlo
  · calc t < Real.exp (Real.log (3962 / 10 : ℝ)) := Real.exp_lt_exp.mpr hhi
      _ = 3962 / 10 := Real.exp_log (by norm_num)

private lemma exclude_k_three :
    let c := -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1))
    let t := Real.exp (((2 * (3 : ℤ) : ℤ) : ℝ) * (Real.pi / 2) - c)
    (91646 / 10 : ℝ) < t ∧ t < (91654 / 10 : ℝ) := by
  intro c t
  obtain ⟨hc_lo, hc_hi⟩ := c_bounds
  have hl2 := log_two_bounds
  have hl98 := log_9_8_bounds
  have hu1 := log_ratio_bounds 1 (by norm_num : (0 : ℝ) ≤ 257 / 91903) (by norm_num)
  rw [show ((1 : ℝ) + 257 / 91903) / (1 - 257 / 91903) = 46080 / 45823 by norm_num] at hu1
  norm_num [atanh2Poly, Finset.sum_range_succ] at hu1
  have hu2 := log_ratio_bounds 1 (by norm_num : (0 : ℝ) ≤ 253 / 91907) (by norm_num)
  rw [show ((1 : ℝ) + 253 / 91907) / (1 - 253 / 91907) = 46080 / 45827 by norm_num] at hu2
  norm_num [atanh2Poly, Finset.sum_range_succ] at hu2
  have hlog1 : Real.log (91646 / 10 : ℝ) = 13 * Real.log 2 + Real.log (9 / 8) - Real.log (46080 / 45823) := by
    have hdiv : (91646 / 10 : ℝ) = (2 : ℝ) ^ 13 * (9 / 8) / (46080 / 45823) := by norm_num
    rw [hdiv, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlog2 : Real.log (91654 / 10 : ℝ) = 13 * Real.log 2 + Real.log (9 / 8) - Real.log (46080 / 45827) := by
    have hdiv : (91654 / 10 : ℝ) = (2 : ℝ) ^ 13 * (9 / 8) / (46080 / 45827) := by norm_num
    rw [hdiv, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hlo : Real.log (91646 / 10 : ℝ) < (((2 * (3 : ℤ) : ℤ) : ℝ) * (Real.pi / 2) - c) := by
    rw [hlog1]; push_cast
    linarith only [hpi_lo, hc_hi, hl2.2, hl98.2, hu1.1]
  have hhi : (((2 * (3 : ℤ) : ℤ) : ℝ) * (Real.pi / 2) - c) < Real.log (91654 / 10 : ℝ) := by
    rw [hlog2]; push_cast
    linarith only [hpi_hi, hc_lo, hl2.1, hl98.1, hu2.2]
  constructor
  · calc (91646 / 10 : ℝ) = Real.exp (Real.log (91646 / 10 : ℝ)) := (Real.exp_log (by norm_num)).symm
      _ < t := Real.exp_lt_exp.mpr hlo
  · calc t < Real.exp (Real.log (91654 / 10 : ℝ)) := Real.exp_lt_exp.mpr hhi
      _ = 91654 / 10 := Real.exp_log (by norm_num)

private lemma ge_four_lower_200000 {k : ℤ} (hk : 4 ≤ k) :
    let c := -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1))
    200000 ≤ ⌊Real.exp (((2 * k : ℤ) : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  intro c
  obtain ⟨_, hc_hi⟩ := c_bounds
  have hl2 := log_two_bounds
  have hl25 := log_25_16_bounds
  have hkj : (8 : ℝ) ≤ ((2 * k : ℤ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 2 * k)
  have hpi := Real.pi_gt_d6
  have hpi2 : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_pos.le zero_le_two
  have hmul : 8 * (Real.pi / 2) ≤ ((2 * k : ℤ) : ℝ) * (Real.pi / 2) := mul_le_mul_of_nonneg_right hkj hpi2
  have harg : Real.log (204800 : ℝ) < ((2 * k : ℤ) : ℝ) * (Real.pi / 2) - c := by
    have hlog : Real.log (204800 : ℝ) = 17 * Real.log 2 + Real.log (25 / 16) := by
      rw [show (204800 : ℝ) = (2 : ℝ) ^ 17 * (25 / 16) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    rw [hlog]
    linarith only [hmul, hpi, hc_hi, hl2.2, hl25.2]
  have hexp : (200000 : ℝ) ≤ Real.exp (((2 * k : ℤ) : ℝ) * (Real.pi / 2) - c) := by
    have hlt : (204800 : ℝ) < Real.exp (((2 * k : ℤ) : ℝ) * (Real.pi / 2) - c) := by
      calc (204800 : ℝ) = Real.exp (Real.log 204800) := (Real.exp_log (by norm_num)).symm
        _ < Real.exp (((2 * k : ℤ) : ℝ) * (Real.pi / 2) - c) := Real.exp_lt_exp.mpr harg
    linarith only [hlt]
  exact Nat.le_floor hexp

end CExclusion

section ExplicitMod1

open Finset

private lemma min_le_emultiplicity_add {p x y : GaussianInt} :
    min (emultiplicity p x) (emultiplicity p y) ≤ emultiplicity p (x + y) := by
  by_contra! hlt
  have hfin : emultiplicity p (x + y) ≠ ⊤ := hlt.ne_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
  have hlt' : emultiplicity p (x + y) < ((k + 1 : ℕ) : ℕ∞) := by
    rw [← hk]
    exact_mod_cast Nat.lt_succ_self k
  have hx : ((k + 1 : ℕ) : ℕ∞) ≤ emultiplicity p x := by
    have : ((k : ℕ) : ℕ∞) < emultiplicity p x := hk ▸ lt_of_lt_of_le hlt (min_le_left _ _)
    exact Order.add_one_le_of_lt this
  have hy : ((k + 1 : ℕ) : ℕ∞) ≤ emultiplicity p y := by
    have : ((k : ℕ) : ℕ∞) < emultiplicity p y := hk ▸ lt_of_lt_of_le hlt (min_le_right _ _)
    exact Order.add_one_le_of_lt this
  exact not_pow_dvd_of_emultiplicity_lt hlt'
    (dvd_add (pow_dvd_of_le_emultiplicity hx) (pow_dvd_of_le_emultiplicity hy))

private lemma min_le_emultiplicity_sub {p x y : GaussianInt} :
    min (emultiplicity p x) (emultiplicity p y) ≤ emultiplicity p (x - y) := by
  simpa only [sub_eq_add_neg, emultiplicity_neg] using min_le_emultiplicity_add (p := p) (x := x) (y := -y)

private lemma two_products_dvd_ufd {s t : Finset ℕ} (hs : s.Nonempty) (ht : t.Nonempty)
    {d D L : GaussianInt} (hd0 : d ≠ 0) {a b : ℕ → GaussianInt}
    (ha : d ∣ ∏ j ∈ s, a j) (hb : d ∣ ∏ k ∈ t, b k)
    (ha_diff : ∀ j ∈ s, (∏ k ∈ s.erase j, (a j - a k)) ∣ D)
    (hb_diff : ∀ k ∈ t, (∏ l ∈ t.erase k, (b k - b l)) ∣ D)
    (hsum : ∀ j ∈ s, ∀ k ∈ t, a j + b k ∣ L) :
    d ∣ D * L := by
  classical
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hd0]
  intro p hp
  have hda : emultiplicity p d ≤ ∑ j ∈ s, emultiplicity p (a j) := by
    calc emultiplicity p d ≤ emultiplicity p (∏ j ∈ s, a j) := emultiplicity_le_emultiplicity_of_dvd_right ha
      _ = ∑ j ∈ s, emultiplicity p (a j) := Finset.emultiplicity_prod hp s a
  have hdb : emultiplicity p d ≤ ∑ k ∈ t, emultiplicity p (b k) := by
    calc emultiplicity p d ≤ emultiplicity p (∏ k ∈ t, b k) := emultiplicity_le_emultiplicity_of_dvd_right hb
      _ = ∑ k ∈ t, emultiplicity p (b k) := Finset.emultiplicity_prod hp t b
  obtain ⟨j0, hj0, hmax_a⟩ := Finset.exists_max_image s (fun j => emultiplicity p (a j)) hs
  obtain ⟨k0, hk0, hmax_b⟩ := Finset.exists_max_image t (fun k => emultiplicity p (b k)) ht
  rw [emultiplicity_mul hp]
  rcases le_total (emultiplicity p (a j0)) (emultiplicity p (b k0)) with hle | hle
  · have hL : emultiplicity p (a j0) ≤ emultiplicity p L := by
      calc emultiplicity p (a j0) = min (emultiplicity p (a j0)) (emultiplicity p (b k0)) := (min_eq_left hle).symm
        _ ≤ emultiplicity p (a j0 + b k0) := min_le_emultiplicity_add
        _ ≤ emultiplicity p L := emultiplicity_le_emultiplicity_of_dvd_right (hsum j0 hj0 k0 hk0)
    have hD : ∑ j ∈ s.erase j0, emultiplicity p (a j) ≤ emultiplicity p D := by
      calc ∑ j ∈ s.erase j0, emultiplicity p (a j)
          ≤ ∑ j ∈ s.erase j0, emultiplicity p (a j0 - a j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hle_j : emultiplicity p (a j) ≤ emultiplicity p (a j0) := hmax_a j (Finset.mem_of_mem_erase hj)
            calc emultiplicity p (a j) = min (emultiplicity p (a j0)) (emultiplicity p (a j)) := (min_eq_right hle_j).symm
              _ ≤ emultiplicity p (a j0 - a j) := min_le_emultiplicity_sub
        _ = emultiplicity p (∏ j ∈ s.erase j0, (a j0 - a j)) := (Finset.emultiplicity_prod hp _ _).symm
        _ ≤ emultiplicity p D := emultiplicity_le_emultiplicity_of_dvd_right (ha_diff j0 hj0)
    have hs_split := Finset.add_sum_erase s (fun j => emultiplicity p (a j)) hj0
    calc emultiplicity p d ≤ ∑ j ∈ s, emultiplicity p (a j) := hda
      _ = emultiplicity p (a j0) + ∑ j ∈ s.erase j0, emultiplicity p (a j) := hs_split.symm
      _ ≤ emultiplicity p L + emultiplicity p D := add_le_add hL hD
      _ = emultiplicity p D + emultiplicity p L := add_comm _ _
  · have hL : emultiplicity p (b k0) ≤ emultiplicity p L := by
      calc emultiplicity p (b k0) = min (emultiplicity p (a j0)) (emultiplicity p (b k0)) := (min_eq_right hle).symm
        _ ≤ emultiplicity p (a j0 + b k0) := min_le_emultiplicity_add
        _ ≤ emultiplicity p L := emultiplicity_le_emultiplicity_of_dvd_right (hsum j0 hj0 k0 hk0)
    have hD : ∑ k ∈ t.erase k0, emultiplicity p (b k) ≤ emultiplicity p D := by
      calc ∑ k ∈ t.erase k0, emultiplicity p (b k)
          ≤ ∑ k ∈ t.erase k0, emultiplicity p (b k0 - b k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hle_k : emultiplicity p (b k) ≤ emultiplicity p (b k0) := hmax_b k (Finset.mem_of_mem_erase hk)
            calc emultiplicity p (b k) = min (emultiplicity p (b k0)) (emultiplicity p (b k)) := (min_eq_right hle_k).symm
              _ ≤ emultiplicity p (b k0 - b k) := min_le_emultiplicity_sub
        _ = emultiplicity p (∏ k ∈ t.erase k0, (b k0 - b k)) := (Finset.emultiplicity_prod hp _ _).symm
        _ ≤ emultiplicity p D := emultiplicity_le_emultiplicity_of_dvd_right (hb_diff k0 hk0)
    have ht_split := Finset.add_sum_erase t (fun k => emultiplicity p (b k)) hk0
    calc emultiplicity p d ≤ ∑ k ∈ t, emultiplicity p (b k) := hdb
      _ = emultiplicity p (b k0) + ∑ k ∈ t.erase k0, emultiplicity p (b k) := ht_split.symm
      _ ≤ emultiplicity p L + emultiplicity p D := add_le_add hL hD
      _ = emultiplicity p D + emultiplicity p L := add_comm _ _

private lemma gaussProd_ne_zero (n : ℕ) : gaussProd n ≠ 0 := by
  intro hz
  have hn : (∏ k ∈ Finset.Icc 1 n, (k ^ 2 + 1)) = 0 := by
    rw [ArctanGlobal.product_norm, A, B, hz]
    norm_num
  exact (Finset.prod_pos fun k _ => Nat.succ_pos (k ^ 2)).ne' hn

private lemma shifted_products (n : ℕ) :
    (∏ k ∈ Finset.range n, ((k : GaussianInt) + 1 - (⟨0, 1⟩ : GaussianInt))) =
        (-((⟨0, 1⟩ : GaussianInt))) ^ n * gaussProd n ∧
      (∏ k ∈ Finset.range n, ((k : GaussianInt) + 1 + (⟨0, 1⟩ : GaussianInt))) =
        ((⟨0, 1⟩ : GaussianInt)) ^ n * star (gaussProd n) := by
  let I : GaussianInt := ⟨0, 1⟩
  induction n with
  | zero => simp [gaussProd]
  | succ n ih =>
    have h1 : (n : GaussianInt) + 1 - I = (-I) * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
      ext <;> simp [I, Zsqrtd.re_mul, Zsqrtd.im_mul]
    have h2 : (n : GaussianInt) + 1 + I = I * star (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
      ext <;> simp [I, Zsqrtd.re_mul, Zsqrtd.im_mul]
    simp_rw [Finset.prod_range_succ]
    rw [ih.1, ih.2, h1, h2, gaussProd_step, star_mul, pow_succ]
    constructor <;> ring

private lemma factorial_diffs_int (n j : ℕ) (hj : j ∈ Finset.range n) :
    (∏ k ∈ (Finset.range n).erase j, ((j : ℤ) - (k : ℤ))) ∣ ((n - 1).factorial : ℤ) := by
  have hjn : j < n := Finset.mem_range.mp hj
  have hpart : (Finset.range n).erase j = Finset.range j ∪ Finset.Ico (j + 1) n := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico (j + 1) n) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 => by
      have h1 := Finset.mem_range.mp hk1
      have h2 := (Finset.mem_Ico.mp hk2).1
      omega
  have hleft : ∀ m : ℕ, ∏ k ∈ Finset.range m, ((m : ℤ) - (k : ℤ)) = (m.factorial : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero]
      have hsub : (∏ k ∈ Finset.range m, (((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))) =
          ∏ k ∈ Finset.range m, ((m : ℤ) - (k : ℤ)) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        push_cast; ring
      rw [hsub, ih, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
  have hright : ∀ m : ℕ, ∏ k ∈ Finset.Ico (j + 1) (j + 1 + m), ((j : ℤ) - (k : ℤ)) =
      (-1 : ℤ) ^ m * (m.factorial : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show j + 1 + (m + 1) = (j + 1 + m) + 1 by omega, Finset.prod_Ico_succ_top (by omega), ih]
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      ring
  have hprod : ∏ k ∈ (Finset.range n).erase j, ((j : ℤ) - (k : ℤ)) =
      (-1 : ℤ) ^ (n - 1 - j) * ((j.factorial * (n - 1 - j).factorial : ℕ) : ℤ) := by
    rw [hpart, Finset.prod_union hdisj, hleft j]
    conv_lhs => rw [show n = j + 1 + (n - 1 - j) by omega]
    rw [hright (n - 1 - j)]
    push_cast
    ring
  rw [hprod]
  have hdvd : j.factorial * (n - 1 - j).factorial ∣ (n - 1).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial (by omega : j ≤ n - 1)
  refine dvd_trans ?_ (Int.natCast_dvd_natCast.mpr hdvd)
  refine ⟨(-1 : ℤ) ^ (n - 1 - j), ?_⟩
  have hsq : (-1 : ℤ) ^ (n - 1 - j) * (-1 : ℤ) ^ (n - 1 - j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc ((j.factorial * (n - 1 - j).factorial : ℕ) : ℤ)
      = ((-1 : ℤ) ^ (n - 1 - j) * (-1 : ℤ) ^ (n - 1 - j)) *
          ((j.factorial * (n - 1 - j).factorial : ℕ) : ℤ) := by rw [hsq, one_mul]
    _ = ((-1 : ℤ) ^ (n - 1 - j) * ((j.factorial * (n - 1 - j).factorial : ℕ) : ℤ)) *
          (-1 : ℤ) ^ (n - 1 - j) := by ring

private lemma gaussian_content_nat (n : ℕ) (hn : 0 < n) :
    Int.gcd (A n) (B n) ∣ (n - 1).factorial * Nat.lcmUpto (2 * n) := by
  let g := Int.gcd (A n) (B n)
  have hgr : (g : ℤ) ∣ A n := Int.gcd_dvd_left ..
  have hgi : (g : ℤ) ∣ B n := Int.gcd_dvd_right ..
  have hd : (g : GaussianInt) ∣ gaussProd n := by
    rw [← Int.cast_natCast, Zsqrtd.intCast_dvd]
    exact ⟨hgr, hgi⟩
  have hd' : (g : GaussianInt) ∣ star (gaussProd n) := by
    rw [← Int.cast_natCast, Zsqrtd.intCast_dvd]
    exact ⟨hgr, by rw [Zsqrtd.im_star, dvd_neg]; exact hgi⟩
  have hg : (g : GaussianInt) ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd
    exact gaussProd_ne_zero n hd
  let I : GaussianInt := ⟨0, 1⟩
  let a (k : ℕ) : GaussianInt := (k : GaussianInt) + 1 - I
  let b (k : ℕ) : GaussianInt := (k : GaussianInt) + 1 + I
  have ha : (g : GaussianInt) ∣ ∏ k ∈ Finset.range n, a k := by
    rw [show (∏ k ∈ Finset.range n, a k) = _ from (shifted_products n).1]
    exact dvd_mul_of_dvd_right hd _
  have hb : (g : GaussianInt) ∣ ∏ k ∈ Finset.range n, b k := by
    rw [show (∏ k ∈ Finset.range n, b k) = _ from (shifted_products n).2]
    exact dvd_mul_of_dvd_right hd' _
  let L := Nat.lcmUpto (2 * n)
  have hG : (g : GaussianInt) ∣ ((n - 1).factorial : GaussianInt) * (L : GaussianInt) := by
    apply two_products_dvd_ufd (Finset.nonempty_range_iff.mpr hn.ne')
      (Finset.nonempty_range_iff.mpr hn.ne') hg ha hb
    · intro j hj
      have heq : ∏ k ∈ (Finset.range n).erase j, (a j - a k) =
          ((∏ k ∈ (Finset.range n).erase j, ((j : ℤ) - (k : ℤ)) : ℤ) : GaussianInt) := by
        push_cast
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp [a]
        ring
      rw [heq]
      exact (Int.castRingHom GaussianInt).map_dvd (factorial_diffs_int n j hj)
    · intro k hk
      have heq : ∏ l ∈ (Finset.range n).erase k, (b k - b l) =
          ((∏ l ∈ (Finset.range n).erase k, ((k : ℤ) - (l : ℤ)) : ℤ) : GaussianInt) := by
        push_cast
        refine Finset.prod_congr rfl fun l _ => ?_
        dsimp [b]
        ring
      rw [heq]
      exact (Int.castRingHom GaussianInt).map_dvd (factorial_diffs_int n k hk)
    · intro j hj k hk
      have hj' := Finset.mem_range.mp hj
      have hk' := Finset.mem_range.mp hk
      have he : a j + b k = ((j + k + 2 : ℕ) : GaussianInt) := by
        dsimp [a, b]; push_cast; ring
      rw [he]
      have hNat : j + k + 2 ∣ L := by
        dsimp [L, Nat.lcmUpto]
        exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      obtain ⟨z, hz⟩ := hNat
      exact ⟨z, by rw [hz, Nat.cast_mul]⟩
  apply Int.natCast_dvd_natCast.mp
  apply (Zsqrtd.intCast_dvd_intCast (d := -1) _ _).mp
  simpa only [Int.cast_natCast, Int.cast_mul, Nat.cast_mul] using hG

private lemma weight2000_exact :
    (∑ p ∈ (Finset.range 2001).filter (fun q : ℕ => q.Prime ∧ q % 4 = 3), p.log2 * (2048 / p)) = 7746 := by
  let wheel : ℕ := 60415263063373835637355132068513997507264512000000000
  have wheel_factorial : wheel = Nat.factorial 43 := by decide +kernel
  let primeCheck (p : ℕ) : Bool :=
    if p ≤ 43 then decide p.Prime else p.gcd wheel == 1
  have primeCheck_iff {p : ℕ} (hp : p ≤ 2000) : primeCheck p = true ↔ p.Prime := by
    unfold primeCheck
    split
    · simp
    · rename_i hbig
      rw [beq_iff_eq, wheel_factorial, ← Nat.coprime_iff_gcd_eq_one]
      constructor
      · intro hc
        apply Nat.prime_def_le_sqrt.mpr
        refine ⟨by omega, ?_⟩
        intro d hd2 hds hd
        have hs' := Nat.sqrt_le_sqrt hp
        have h45 : Nat.sqrt 2000 < 45 := Nat.sqrt_lt.mpr (by decide)
        have hd44 : d ≤ 44 := (hds.trans hs').trans (Nat.le_of_lt_succ h45)
        rcases (by omega : d ≤ 43 ∨ d = 44) with hd43 | rfl
        · have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < d) hd43)
          rw [hc.gcd_eq_one] at hdiv
          have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
          omega
        · have h2p : 2 ∣ p := dvd_trans (by decide : 2 ∣ 44) hd
          have hdiv := Nat.dvd_gcd h2p (Nat.dvd_factorial (by decide : 0 < 2) (by decide : 2 ≤ 43))
          rw [hc.gcd_eq_one] at hdiv
          have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
          omega
      · intro pp
        exact pp.coprime_factorial_of_lt (by omega)
  let score (p : ℕ) : ℕ :=
    if p % 4 = 3 then (if primeCheck p then p.log2 * (2048 / p) else 0) else 0
  have score_eq {p : ℕ} (hp : p ≤ 2000) :
      score p = if p.Prime ∧ p % 4 = 3 then p.log2 * (2048 / p) else 0 := by
    by_cases hm : p % 4 = 3 <;> simp [score, hm, primeCheck_iff hp]
  let subtotal (lo count : ℕ) : ℕ := Nat.rec 0 (fun k t => t + score (lo + k)) count
  have subtotal_add (start len : ℕ) :
      (∑ p ∈ Finset.range (start + len), score p) =
        (∑ p ∈ Finset.range start, score p) + subtotal start len := by
    induction len with
    | zero => simp [subtotal]
    | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih]
      exact Nat.add_assoc _ _ _
  have next {n old new : ℕ} (prev : (∑ p ∈ Finset.range n, score p) = old) (len : ℕ)
      (h : old + subtotal n len = new) : (∑ p ∈ Finset.range (n + len), score p) = new := by
    rw [subtotal_add, prev, h]
  have zero : (∑ p ∈ Finset.range 0, score p) = 0 := by simp
  have c1000 : (∑ p ∈ Finset.range 1000, score p) = 7058 := next zero 1000 (by decide +kernel)
  have c2001 : (∑ p ∈ Finset.range 2001, score p) = 7746 := next c1000 1001 (by decide +kernel)
  rw [Finset.sum_filter, ← c2001]
  refine Finset.sum_congr rfl fun p hp => ?_
  exact (score_eq (by have := Finset.mem_range.mp hp; omega)).symm

private lemma explicit_quotient_ge_n8 {n : ℕ} {m : ℤ} (hn : 200000 ≤ n) (hm : B n = A n * m) :
    (n : ℤ) ^ 8 ≤ |m| := by
  let g := Int.gcd (A n) (B n)
  have hg_eq : g = (A n).natAbs := by
    apply Nat.dvd_antisymm (Int.natCast_dvd.mp (Int.gcd_dvd_left ..))
    apply Int.dvd_gcd
    · exact Int.natAbs_dvd.mpr dvd_rfl
    · rw [hm]
      exact dvd_mul_of_dvd_left (Int.natAbs_dvd.mpr dvd_rfl) m
  have hP : (∏ k ∈ Finset.Icc 1 n, (k ^ 2 + 1)) = g ^ 2 * (1 + m.natAbs ^ 2) := by
    rw [ArctanGlobal.product_norm, hg_eq, hm, Int.natAbs_mul]
    ring
  have hposP : 0 < ∏ k ∈ Finset.Icc 1 n, (k ^ 2 + 1) :=
    Finset.prod_pos fun k _ => Nat.succ_pos (k ^ 2)
  have hg_pos : 0 < g := by
    by_contra! hg0
    have h0 : g = 0 := by omega
    rw [h0] at hP
    omega
  have hv2_g : g.factorization 2 ≤ (n + 1) / 4 := by
    have hv2P := ArctanCert.Valuations.product_two n
    have hdvd : g ^ 2 ∣ ∏ k ∈ Finset.Icc 1 n, (k ^ 2 + 1) := by rw [hP]; exact dvd_mul_right _ _
    have hle := (Nat.factorization_prime_le_iff_dvd (pow_pos hg_pos 2).ne' hposP.ne').mpr hdvd 2 Nat.prime_two
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hv2P] at hle
    omega
  have hv2_fact : n / 2 + n / 4 + n / 8 + n / 16 ≤ n.factorial.factorization 2 := by
    have hlog2 : Nat.log 2 n < Nat.log 2 n + 2 := by omega
    rw [Nat.factorization_factorial Nat.prime_two hlog2]
    have hsub : Finset.Icc 1 4 ⊆ Finset.Ico 1 (Nat.log 2 n + 2) := by
      have hn16 : 2 ^ 4 ≤ n := by omega
      have hlog4 : 4 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn16
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact Finset.mem_Ico.mpr ⟨hj'.1, by omega⟩
    have hsum4 := Finset.sum_le_sum_of_subset hsub (f := fun j => n / 2 ^ j)
    have hset : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hset] at hsum4
    norm_num at hsum4
    linarith only [hsum4]
  let J : Finset ℕ := (Finset.range 2001).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3)
  let expJ (p : ℕ) : ℕ := (n / 2048) * (2048 / p)
  let I_inert : ℕ := ∏ p ∈ J, p ^ expJ p
  let v2_sav : ℕ := n / 2 + n / 4 + n / 8 + n / 16 - (n + 1) / 4
  have hI_pos : 0 < I_inert :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.1.pos _
  have hI_fact : ∀ p, I_inert.factorization p = if p ∈ J then expJ p else 0 := by
    intro p
    dsimp only [I_inert]
    rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (Finset.mem_filter.mp hq).2.1.ne_zero)]
    calc ∑ q ∈ J, (q ^ expJ q).factorization p
        = ∑ q ∈ J, if p = q then expJ q else 0 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [(Finset.mem_filter.mp hq).2.1.factorization_pow]
          simp [Finsupp.single_apply, eq_comm]
      _ = _ := Finset.sum_ite_eq _ _ _
  have hI_dvd_fact : I_inert ∣ n.factorial := by
    apply (Nat.factorization_le_iff_dvd hI_pos.ne' n.factorial_ne_zero).mp
    intro p
    rw [hI_fact]
    split
    · rename_i hp
      have hp' := (Finset.mem_filter.mp hp).2.1
      have hdiv : expJ p ≤ n / p := by
        apply (Nat.le_div_iff_mul_le hp'.pos).mpr
        calc expJ p * p = (n / 2048) * ((2048 / p) * p) := by dsimp [expJ]; ring
          _ ≤ (n / 2048) * 2048 := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
          _ ≤ n := Nat.div_mul_le_self _ _
      apply hdiv.trans
      rw [Nat.factorization_factorial hp' (show Nat.log p n < Nat.log p n + 2 by omega)]
      have h1 : 1 ∈ Finset.Ico 1 (Nat.log p n + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa only [pow_one] using Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
    · exact Nat.zero_le _
  have hg_content : g ∣ n.factorial * Nat.lcmUpto (2 * n) :=
    (gaussian_content_nat n (by omega)).trans
      (Nat.mul_dvd_mul_right (Nat.factorial_dvd_factorial (Nat.sub_le n 1)) _)
  have hjoint : g * (2 ^ v2_sav * I_inert) ∣ n.factorial * Nat.lcmUpto (2 * n) := by
    have hLpos : 0 < n.factorial * Nat.lcmUpto (2 * n) :=
      mul_pos (Nat.factorial_pos n) (Nat.lcmUpto_pos (2 * n))
    have h2I_pos : 0 < 2 ^ v2_sav * I_inert :=
      mul_pos (pow_pos (by decide : 0 < 2) v2_sav) hI_pos
    have hGI_pos : 0 < g * (2 ^ v2_sav * I_inert) := mul_pos hg_pos h2I_pos
    apply (Nat.factorization_prime_le_iff_dvd hGI_pos.ne' hLpos.ne').mp
    intro p hp
    have hmul1 : (g * (2 ^ v2_sav * I_inert)).factorization p =
        g.factorization p + ((2 ^ v2_sav).factorization p + I_inert.factorization p) := by
      rw [Nat.factorization_mul hg_pos.ne' h2I_pos.ne',
        Nat.factorization_mul (pow_pos (by decide : 0 < 2) v2_sav).ne' hI_pos.ne']
      simp only [Finsupp.coe_add, Pi.add_apply]
    have hmul2 : (n.factorial * Nat.lcmUpto (2 * n)).factorization p =
        n.factorial.factorization p + (Nat.lcmUpto (2 * n)).factorization p := by
      rw [Nat.factorization_mul (Nat.factorial_pos n).ne' (Nat.lcmUpto_pos (2 * n)).ne']
      simp only [Finsupp.coe_add, Pi.add_apply]
    rw [hmul1, hmul2]
    have hgc := (Nat.factorization_prime_le_iff_dvd hg_pos.ne' hLpos.ne').mpr hg_content p hp
    rw [hmul2] at hgc
    by_cases hp2 : p = 2
    · subst hp2
      have hI2 : I_inert.factorization 2 = 0 := by
        rw [hI_fact, if_neg]
        intro hmem
        have := (Finset.mem_filter.mp hmem).2.2
        omega
      rw [hI2, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      omega
    · have hp2z : (2 ^ v2_sav).factorization p = 0 := by
        rw [Nat.prime_two.factorization_pow, Finsupp.single_apply, if_neg (Ne.symm hp2)]
      rw [hp2z, zero_add]
      by_cases hpJ : p ∈ J
      · have hmod3 := (Finset.mem_filter.mp hpJ).2.2
        have hndvdA : ¬(p : ℤ) ∣ A n := ArctanPhase.inert_not_dvd_A hp hmod3 hm
        have hndvd_g : ¬p ∣ g := by
          rw [hg_eq]
          intro hdvd
          exact hndvdA (Int.natCast_dvd.mpr hdvd)
        have hg0 := Nat.factorization_eq_zero_of_not_dvd hndvd_g
        have hIf := (Nat.factorization_le_iff_dvd hI_pos.ne' n.factorial_ne_zero).mpr hI_dvd_fact p
        omega
      · have hI0 : I_inert.factorization p = 0 := by rw [hI_fact, if_neg hpJ]
        omega
  have hbig : n.factorial ≤ g * (1 + m.natAbs) := by
    have H := ArctanGlobal.factorial_sq_le_product n
    rw [hP] at H
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow]
    exact H.trans (Nat.mul_le_mul_left _ (by nlinarith only [Nat.zero_le m.natAbs]))
  have hdiv_le : g * (2 ^ v2_sav * I_inert) ≤ g * (1 + m.natAbs) * Nat.lcmUpto (2 * n) := by
    exact (Nat.le_of_dvd (mul_pos (Nat.factorial_pos n) (Nat.lcmUpto_pos (2 * n))) hjoint).trans
      (Nat.mul_le_mul_right _ hbig)
  have hcut : 2 ^ v2_sav * I_inert ≤ (1 + m.natAbs) * Nat.lcmUpto (2 * n) := by
    have hrew : g * (1 + m.natAbs) * Nat.lcmUpto (2 * n) = g * ((1 + m.natAbs) * Nat.lcmUpto (2 * n)) := by ring
    rw [hrew] at hdiv_le
    exact Nat.le_of_mul_le_mul_left hdiv_le hg_pos
  have hI_pow : 2 ^ ((n / 2048) * 7746) ≤ I_inert := by
    calc 2 ^ ((n / 2048) * 7746)
        = ∏ p ∈ J, (2 ^ p.log2) ^ expJ p := by
          rw [← weight2000_exact, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_mul]
          congr 1
          dsimp [expJ]; ring
      _ ≤ I_inert := by
          refine Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left ?_ _
          exact (Nat.le_log2 (Finset.mem_filter.mp hp).2.1.ne_zero).mp le_rfl
  have hcomb : 2 ^ (v2_sav + (n / 2048) * 7746) ≤ (1 + m.natAbs) * Nat.lcmUpto (2 * n) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ hI_pow).trans hcut
  by_contra! hm_lt
  have hm_nat : m.natAbs < n ^ 8 := by
    have hcast : ((m.natAbs : ℤ) : ℤ) < (n : ℤ) ^ 8 := by rwa [Int.natCast_natAbs]
    exact_mod_cast hcast
  have hm1 : 1 + m.natAbs ≤ n ^ 8 := by omega
  have hpow_le : 2 ^ (v2_sav + (n / 2048) * 7746) ≤ n ^ 8 * Nat.lcmUpto (2 * n) :=
    hcomb.trans (Nat.mul_le_mul_right _ hm1)
  have hlog_ineq :
      ((v2_sav + (n / 2048) * 7746 : ℕ) : ℝ) * Real.log 2 ≤
        8 * Real.log (n : ℝ) + Real.log ((Nat.lcmUpto (2 * n) : ℕ) : ℝ) := by
    have hreal : ((2 ^ (v2_sav + (n / 2048) * 7746) : ℕ) : ℝ) ≤
        (((n ^ 8 * Nat.lcmUpto (2 * n) : ℕ) : ℝ)) := by exact_mod_cast hpow_le
    have hlog := Real.log_le_log (by positivity) hreal
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast (Nat.lcmUpto_pos (2 * n)).ne'),
      Nat.cast_pow, Real.log_pow] at hlog
    simpa [Nat.cast_ofNat] using hlog
  have hpsi : Real.log ((Nat.lcmUpto (2 * n) : ℕ) : ℝ) ≤
      4 * (n : ℝ) * Real.log 2 + 2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) := by
    have h1 := Chebyshev.psi_eq_log_lcmUpto (2 * n)
    push_cast at h1
    have h2 := Chebyshev.psi_le (x := (2 * (n : ℝ))) (by exact_mod_cast (by omega : 1 ≤ 2 * n))
    rw [h1] at h2
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog4] at h2
    linarith only [h2]
  have hlog2n_bd : Real.log (2 * (n : ℝ)) ≤ Real.sqrt (2 * (n : ℝ)) / 32 - 2 + 12 * Real.log 2 := by
    have hspos : 0 < Real.sqrt (2 * (n : ℝ)) / 64 := by positivity
    have hsub1 := Real.log_le_sub_one_of_pos hspos
    have h2n_eq : 2 * (n : ℝ) = (Real.sqrt (2 * (n : ℝ)) / 64) ^ 2 * (2 : ℝ) ^ 12 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      norm_num
    have hlog_pow : Real.log ((Real.sqrt (2 * (n : ℝ)) / 64) ^ 2 * (2 : ℝ) ^ 12) =
        2 * Real.log (Real.sqrt (2 * (n : ℝ)) / 64) + 12 * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    rw [← h2n_eq] at hlog_pow
    linarith only [hlog_pow, hsub1]
  have hnR : (200000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_le : Real.sqrt (2 * (n : ℝ)) ≤ (n : ℝ) / 300 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have : 2 * (n : ℝ) * 300 ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hnR]
    linarith only [this]
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith only [hnR])
  have hsqrtsq : Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) = 2 * (n : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hl2 := log_two_bounds
  have hprod_bd : 2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) ≤
      (n : ℝ) / 8 + (24 * Real.log 2 - 4) * Real.sqrt (2 * (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog2n_bd (show 0 ≤ 2 * Real.sqrt (2 * (n : ℝ)) by positivity)
    calc 2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ))
        ≤ 2 * Real.sqrt (2 * (n : ℝ)) * (Real.sqrt (2 * (n : ℝ)) / 32 - 2 + 12 * Real.log 2) := hmul
      _ = (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ))) / 16 +
            (24 * Real.log 2 - 4) * Real.sqrt (2 * (n : ℝ)) := by ring
      _ = (n : ℝ) / 8 + (24 * Real.log 2 - 4) * Real.sqrt (2 * (n : ℝ)) := by rw [hsqrtsq]; ring
  have h24 : 0 ≤ 24 * Real.log 2 - 4 := by linarith only [hl2.1]
  have hlin_sqrt : (24 * Real.log 2 - 4) * Real.sqrt (2 * (n : ℝ)) ≤ (24 * Real.log 2 - 4) * ((n : ℝ) / 300) :=
    mul_le_mul_of_nonneg_left hsqrt_le h24
  have hlin_sqrt2 : (24 * Real.log 2 - 4) * ((n : ℝ) / 300) ≤ (13 / 300 : ℝ) * (n : ℝ) := by
    have hcoeff : 24 * Real.log 2 - 4 ≤ 13 := by linarith only [hl2.2]
    have := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ (n : ℝ) / 300 by positivity)
    linarith only [this]
  have hlogn_lin : 8 * Real.log (n : ℝ) ≤ (n : ℝ) / 1200 + 96 * Real.log 2 := by
    have h1 : Real.log (n : ℝ) ≤ (n : ℝ) / 9600 - 2 + 12 * Real.log 2 := by linarith only [hlogn_le, hlog2n_bd, hsqrt_le]
    linarith only [h1]
  have hv2_nat : 16 * v2_sav + 64 ≥ 11 * n := by dsimp [v2_sav]; omega
  have hv2_real : (11 * (n : ℝ) - 64) / 16 ≤ (v2_sav : ℝ) := by
    have : 11 * (n : ℝ) ≤ 16 * (v2_sav : ℝ) + 64 := by exact_mod_cast hv2_nat
    linarith only [this]
  have hblock_nat : 2048 * (n / 2048) + 2048 ≥ n := by omega
  have hblock_real : ((n : ℝ) - 2048) / 2048 ≤ ((n / 2048 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 2048 * ((n / 2048 : ℕ) : ℝ) + 2048 := by exact_mod_cast hblock_nat
    linarith only [this]
  have hexp_real : ((9154 / 2048 : ℝ) * (n : ℝ) - 7750) ≤ ((v2_sav + (n / 2048) * 7746 : ℕ) : ℝ) := by
    push_cast
    linarith only [hv2_real, hblock_real]
  have hlhs_low : ((9154 / 2048 : ℝ) * (n : ℝ) - 7750) * (693146 / 1000000 : ℝ) ≤
      ((v2_sav + (n / 2048) * 7746 : ℕ) : ℝ) * Real.log 2 := by
    have hp1 : 0 ≤ (9154 / 2048 : ℝ) * (n : ℝ) - 7750 := by linarith only [hnR]
    calc ((9154 / 2048 : ℝ) * (n : ℝ) - 7750) * (693146 / 1000000 : ℝ)
        ≤ ((9154 / 2048 : ℝ) * (n : ℝ) - 7750) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hl2.1 hp1
      _ ≤ ((v2_sav + (n / 2048) * 7746 : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hexp_real (by linarith only [hl2.1])
  have hrhs_4n : 4 * (n : ℝ) * Real.log 2 ≤ 4 * (n : ℝ) * (693148 / 1000000 : ℝ) :=
    mul_le_mul_of_nonneg_left hl2.2 (by positivity)
  linarith only [hlog_ineq, hpsi, hprod_bd, hlin_sqrt, hlin_sqrt2, hlogn_lin, hlhs_low, hrhs_4n, hl2.2, hnR]

private theorem scaled_coordinates (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      Real.cos (∑ k ∈ Finset.Icc 1 n, Real.arctan k) = c * (A n : ℝ) ∧
      Real.sin (∑ k ∈ Finset.Icc 1 n, Real.arctan k) = c * (B n : ℝ) := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, by norm_num [A, gaussProd], by norm_num [B, gaussProd]⟩
  | succ n ih =>
    obtain ⟨c, hc, hcos, hsin⟩ := ih
    let t : ℝ := (n + 1 : ℕ)
    have ht := Real.cos_arctan_pos t
    have hs : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
      apply (div_eq_iff ht.ne').mp
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have ha : (A (n + 1) : ℝ) = A n - t * B n := by
      simp [A, B, gaussProd_step, t, Zsqrtd.re_mul]; ring
    have hb : (B (n + 1) : ℝ) = t * A n + B n := by
      simp [A, B, gaussProd_step, t, Zsqrtd.im_mul]; ring
    refine ⟨c * Real.cos (Real.arctan t), mul_pos hc ht, ?_, ?_⟩
    · rw [Finset.sum_Icc_succ_top (by omega), Real.cos_add, hcos, hsin, ha]
      change _ - _ * Real.sin (Real.arctan t) = _
      rw [hs]; ring
    · rw [Finset.sum_Icc_succ_top (by omega), Real.sin_add, hcos, hsin, hb]
      change _ + _ * Real.sin (Real.arctan t) = _
      rw [hs]; ring

private theorem arctan_abs (x : ℝ) : |Real.arctan x| ≤ |x| := by
  suffices H : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y by
    rcases le_total 0 x with hp | hn
    · simpa only [abs_of_nonneg (Real.arctan_nonneg.mpr hp), abs_of_nonneg hp] using H x hp
    · rw [abs_of_nonpos hn, abs_of_nonpos (Real.arctan_le_zero.mpr hn), ← Real.arctan_neg]
      exact H (-x) (neg_nonneg.mpr hn)
  intro y hy
  simpa only [Real.tan_arctan] using Real.le_tan (Real.arctan_nonneg.mpr hy) (Real.arctan_lt_pi_div_two y)

private theorem complementary_angles (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, Real.arctan k) + angleSum n = (n : ℝ) * (Real.pi / 2) := by
  unfold angleSum
  rw [← Finset.sum_add_distrib]
  calc _ = ∑ _k ∈ Finset.Icc 1 n, Real.pi / 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hp : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        rw [one_div, Real.arctan_inv_of_pos hp]; ring
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

private lemma explicit_phase_close {n : ℕ} {m : ℤ} (hn : 200000 ≤ n) (hm : B n = A n * m) :
    (n : ℤ) ^ 8 ≤ |m| ∧ ∃ q : ℕ, |angleSum n - (q : ℝ) * (Real.pi / 2)| ≤ 1 / (n : ℝ) ^ 8 := by
  have hnat_int := explicit_quotient_ge_n8 hn hm
  refine ⟨hnat_int, ?_⟩
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz] at hnat_int
    have : (1 : ℤ) ≤ (n : ℤ) ^ 8 := by
      have : (1 : ℤ) ≤ (n : ℤ) := by omega
      exact one_le_pow₀ this
    norm_num at hnat_int
    omega
  let ang := ∑ k ∈ Finset.Icc 1 n, Real.arctan k
  let ε := Real.arctan (1 / (m : ℝ))
  obtain ⟨c, _hc, hcos, hsin⟩ := scaled_coordinates n
  have hε : Real.sin ε = (1 / (m : ℝ)) * Real.cos ε := by
    apply (div_eq_iff (Real.cos_arctan_pos _).ne').mp
    exact (Real.tan_eq_sin_div_cos _).symm.trans (Real.tan_arctan _)
  have zm : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hzero : Real.cos (ang + ε) = 0 := by
    rw [Real.cos_add, hε]
    dsimp only [ang]
    rw [hcos, hsin, hm, Int.cast_mul]
    field_simp
    ring
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hzero
  let q : ℤ := (n : ℤ) - (2 * k + 1)
  have hs := complementary_angles n
  change ang + angleSum n = _ at hs
  have hq : angleSum n - (q : ℝ) * (Real.pi / 2) = ε := by
    dsimp only [q]
    push_cast
    linarith only [hs, hk]
  have hnr : (n : ℝ) ^ 8 ≤ |(m : ℝ)| := by exact_mod_cast hnat_int
  have hnr_pos : (0 : ℝ) < (n : ℝ) ^ 8 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hsmall_ε : |ε| ≤ 1 / (n : ℝ) ^ 8 := by
    apply (arctan_abs _).trans
    rw [abs_div, abs_one]
    exact one_div_le_one_div_of_le hnr_pos hnr
  have hq0 : 0 ≤ q := by
    by_contra! h
    have hneg : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
    have hpn : 0 ≤ angleSum n := by
      unfold angleSum
      exact Finset.sum_nonneg fun _ _ => Real.arctan_nonneg.mpr (by positivity)
    have hdx := (abs_le.mp (hq ▸ hsmall_ε)).2
    have h3 := mul_le_mul_of_nonneg_right hneg (show 0 ≤ Real.pi / 2 by positivity)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have h5 : (2 : ℝ) ≤ (n : ℝ) ^ 8 := by
      calc (2 : ℝ) ≤ (n : ℝ) := hn2
        _ = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith only [hn2]) (by decide)
    have h4 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h5
    linarith [Real.two_le_pi, hq]
  use q.toNat
  rw [show (q.toNat : ℝ) = (q : ℝ) by exact_mod_cast Int.toNat_of_nonneg hq0, hq]
  exact hsmall_ε

end ExplicitMod1

section Midpoint7AndMain

open Real

private noncomputable def err3 (s : ℝ) : ℝ :=
  arctan (2 * s) - log (1 + s) + log (1 - s) -
    5 / 6 * ((s / (1 + s)) ^ 2 - (s / (1 - s)) ^ 2) +
    19 / 12 * ((s / (1 + s)) ^ 4 - (s / (1 - s)) ^ 4) -
    755 / 126 * ((s / (1 + s)) ^ 6 - (s / (1 - s)) ^ 6)

private noncomputable def rate3 (s : ℝ) : ℝ :=
  s ^ 8 * (106554 + 250978 * s ^ 2 + 120622 * s ^ 4 + 5046 * s ^ 6) /
    (21 * (1 + 4 * s ^ 2) * (1 - s ^ 2) ^ 7)

private lemma err3_deriv {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    HasDerivAt err3 (rate3 s) s := by
  have hu : (1 : ℝ) + s ≠ 0 := by linarith
  have hv : (1 : ℝ) - s ≠ 0 := by linarith
  have hsq : 1 - s ^ 2 ≠ 0 := by nlinarith [mul_nonneg hs (show 0 ≤ 1 / 2 - s by linarith)]
  have h4 : 1 + 4 * s ^ 2 ≠ 0 := by positivity
  have one := hasDerivAt_const s (1 : ℝ)
  have x := hasDerivAt_id' s
  have u := one.add x
  have v := one.sub x
  have t := x.const_mul 2
  have a := (hasDerivAt_arctan (2 * s)).comp s t
  have ru := x.div u hu
  have rv := x.div v hv
  apply HasDerivAt.congr_deriv ((((((a.sub (u.log hu)).add (v.log hv)).sub
    (((ru.pow 2).sub (rv.pow 2)).const_mul (5 / 6))).add
    (((ru.pow 4).sub (rv.pow 4)).const_mul (19 / 12))).sub
    (((ru.pow 6).sub (rv.pow 6)).const_mul (755 / 126))))
  dsimp [rate3]
  field_simp [hu, hv, hsq, h4]
  ring

private lemma rate3_bounds {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    0 ≤ rate3 s ∧ rate3 s ≤ 64000 * s ^ 8 := by
  have sq : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hs hs' 2
  have fo : s ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hs hs' 4
  have si : s ^ 6 ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ hs hs' 6
  have hp : (3 / 4 : ℝ) ^ 7 ≤ (1 - s ^ 2) ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
  have hden_lo : 2.8 ≤ 21 * (1 + 4 * s ^ 2) * (1 - s ^ 2) ^ 7 := by
    have h1 : 1 ≤ 1 + 4 * s ^ 2 := by linarith [sq_nonneg s]
    have h2 : (3 / 4 : ℝ) ^ 7 ≥ 2.8 / 21 := by norm_num
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ (1 - s ^ 2) ^ 7 by positivity)]
  have hden_pos : 0 < 21 * (1 + 4 * s ^ 2) * (1 - s ^ 2) ^ 7 := by linarith
  have hnum_nonneg : 0 ≤ 106554 + 250978 * s ^ 2 + 120622 * s ^ 4 + 5046 * s ^ 6 := by positivity
  have hnum_hi : 106554 + 250978 * s ^ 2 + 120622 * s ^ 4 + 5046 * s ^ 6 ≤ 177000 := by
    norm_num at sq fo si
    linarith
  unfold rate3
  constructor
  · exact div_nonneg (mul_nonneg (pow_nonneg hs 8) hnum_nonneg) hden_pos.le
  · apply (div_le_iff₀ hden_pos).mpr
    have hs8 : 0 ≤ s ^ 8 := pow_nonneg hs 8
    have : 177000 ≤ 64000 * (21 * (1 + 4 * s ^ 2) * (1 - s ^ 2) ^ 7) := by linarith
    nlinarith [mul_nonneg hs8 (sub_nonneg.mpr hnum_hi)]

private lemma err3_bounds {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    0 ≤ err3 s ∧ err3 s ≤ 64000 * s ^ 9 := by
  have hcont : ContinuousOn err3 (Set.Icc 0 s) := fun x hx =>
    (err3_deriv hx.1 (hx.2.trans hs')).continuousAt.continuousWithinAt
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope err3 rate3 hs hcont
    (fun x hx => err3_deriv hx.1.le (hx.2.le.trans hs'))
  have hz : err3 0 = 0 := by norm_num [err3]
  rw [hz, sub_zero, sub_zero] at he
  have he' := (eq_div_iff hs.ne').mp he
  obtain ⟨hlo, hhi⟩ := rate3_bounds hc.1.le (hc.2.le.trans hs')
  have hp := pow_le_pow_left₀ hc.1.le hc.2.le 8
  constructor
  · nlinarith [mul_nonneg hlo hs.le]
  · nlinarith [mul_nonneg (show 0 ≤ 64000 * s ^ 8 - rate3 c by linarith) hs.le]

private noncomputable def midpoint3 (z : ℝ) : ℝ :=
  log z + 5 / (24 * z ^ 2) - 19 / (192 * z ^ 4) + 755 / (8064 * z ^ 6)

private lemma err3_identity {r : ℝ} (hr : 1 ≤ r) :
    arctan r⁻¹ - (midpoint3 (r + 1 / 2) - midpoint3 (r - 1 / 2)) = err3 (1 / (2 * r)) := by
  have hr' : 0 < r := by linarith
  have hp : 0 < 1 + 1 / (2 * r) := by positivity
  have hq : 0 < 1 - 1 / (2 * r) := by
    rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 2 * r)]
    linarith
  have hlp : r + 1 / 2 = r * (1 + 1 / (2 * r)) := by field_simp
  have hlq : r - 1 / 2 = r * (1 - 1 / (2 * r)) := by field_simp
  have h2 : 2 * (1 / (2 * r)) = r⁻¹ := by ring
  unfold err3 midpoint3
  rw [h2, hlp, hlq, log_mul hr'.ne' hp.ne', log_mul hr'.ne' hq.ne']
  field_simp
  ring

private noncomputable def rem3 (n : ℕ) : ℝ := angleSum n - midpoint3 ((n : ℝ) + 1 / 2)

private lemma rem3_step (n : ℕ) :
    0 ≤ rem3 (n + 1) - rem3 n ∧ rem3 (n + 1) - rem3 n ≤ 128 / ((n : ℝ) + 1) ^ 9 := by
  let r : ℝ := n + 1
  have hr : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : 1 / (2 * r) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity : 0 < 2 * r)]; linarith
  obtain ⟨hl, hu⟩ := err3_bounds (by positivity : 0 < 1 / (2 * r)) hs
  have hi : rem3 (n + 1) - rem3 n = err3 (1 / (2 * r)) := by
    unfold rem3
    have hid := err3_identity hr
    rw [← hid, angleSum_succ, one_div ((n : ℝ) + 1)]
    have h1 : r - 1 / 2 = (n : ℝ) + 1 / 2 := by dsimp [r]; ring
    have h2 : r + 1 / 2 = ↑(n + 1) + 1 / 2 := by dsimp [r]; push_cast; ring
    rw [h1, h2]
    change angleSum n + arctan r⁻¹ - midpoint3 (↑(n + 1) + 1 / 2) -
        (angleSum n - midpoint3 (↑n + 1 / 2)) =
      arctan r⁻¹ - (midpoint3 (↑(n + 1) + 1 / 2) - midpoint3 (↑n + 1 / 2))
    ring
  rw [hi]
  refine ⟨hl, ?_⟩
  apply hu.trans
  change 64000 * (1 / (2 * r)) ^ 9 ≤ 128 / r ^ 9
  field_simp
  norm_num

private lemma telescope_weight8 {x : ℝ} (hx : 1 ≤ x) :
    1 / (x + 1) ^ 9 ≤ 1 / (8 * x ^ 8) - 1 / (8 * (x + 1) ^ 8) := by
  have hx' : 0 < x := by linarith
  have hxp : 0 < x + 1 := by linarith
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

private lemma rem3_interval (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    rem3 n ≤ rem3 m ∧ rem3 m + 16 / (m : ℝ) ^ 8 ≤ rem3 n + 16 / (n : ℝ) ^ 8 := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ m hm ih =>
    obtain ⟨hl, hu⟩ := rem3_step m
    have hw := telescope_weight8 (x := (m : ℝ)) (by exact_mod_cast hn.trans hm)
    push_cast
    refine ⟨by linarith [ih.1], ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmul : 128 * (1 / ((m : ℝ) + 1) ^ 9) ≤ 128 * (1 / (8 * (m : ℝ) ^ 8) - 1 / (8 * ((m : ℝ) + 1) ^ 8)) :=
      mul_le_mul_of_nonneg_left hw (by norm_num)
    have heq1 : 128 * (1 / ((m : ℝ) + 1) ^ 9) = 128 / ((m : ℝ) + 1) ^ 9 := by ring
    have heq2 : 128 * (1 / (8 * (m : ℝ) ^ 8) - 1 / (8 * ((m : ℝ) + 1) ^ 8)) =
        16 / (m : ℝ) ^ 8 - 16 / ((m : ℝ) + 1) ^ 8 := by field_simp; ring
    rw [heq1, heq2] at hmul
    linarith [ih.2]

private noncomputable def C_mid : ℝ := sSup (rem3 '' Set.Ici 1)

private lemma rem3_C_mid (n : ℕ) (hn : 1 ≤ n) :
    -(16 / (n : ℝ) ^ 8) ≤ angleSum n - (C_mid + midpoint3 ((n : ℝ) + 1 / 2)) ∧
      angleSum n - (C_mid + midpoint3 ((n : ℝ) + 1 / 2)) ≤ 0 := by
  let S := rem3 '' Set.Ici 1
  have h1 : rem3 1 ∈ S := ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hb : BddAbove S := by
    use rem3 1 + 16
    rintro _ ⟨m, hm, rfl⟩
    have h := (rem3_interval 1 m le_rfl hm).2
    norm_num at h
    have hm_pos : 0 ≤ 16 / (m : ℝ) ^ 8 := by positivity
    linarith
  have hu : rem3 n ≤ C_mid := le_csSup hb ⟨n, hn, rfl⟩
  have hl : C_mid ≤ rem3 n + 16 / (n : ℝ) ^ 8 := by
    apply csSup_le ⟨_, h1⟩
    rintro _ ⟨m, hm, rfl⟩
    rcases le_total n m with h | h
    · have := (rem3_interval n m hn h).2
      have : 0 ≤ 16 / (m : ℝ) ^ 8 := by positivity
      linarith
    · have := (rem3_interval m n hm h).1
      have : 0 ≤ 16 / (n : ℝ) ^ 8 := by positivity
      linarith
  dsimp [rem3] at hu hl
  constructor <;> linarith

private lemma C_mid_eq_c :
    C_mid = -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1)) := by
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1))
  let f : ℕ → ℝ := fun N => angleSum N - Real.log ((N : ℝ) + 1 / 2)
  have h1overN : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hC : Filter.Tendsto f Filter.atTop (nhds C_mid) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using h1overN.const_mul (17 : ℝ))
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hrem := rem3_C_mid N hN
    have hN12 : (1 : ℝ) ≤ (N : ℝ) + 1 / 2 := by linarith only [hNR]
    have hm1 : |angleSum N - (C_mid + midpoint3 ((N : ℝ) + 1 / 2))| ≤ 16 / (N : ℝ) := by
      have hpow : (N : ℝ) ≤ (N : ℝ) ^ 8 := le_self_pow₀ hNR (by decide)
      have hdiv : 16 / (N : ℝ) ^ 8 ≤ 16 / (N : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith only [hNR]) hpow
      rw [abs_le]
      constructor <;> linarith only [hrem.1, hrem.2, hdiv]
    have hm2 : |midpoint3 ((N : ℝ) + 1 / 2) - Real.log ((N : ℝ) + 1 / 2)| ≤ 1 / (N : ℝ) := by
      let z : ℝ := (N : ℝ) + 1 / 2
      have hz : 1 ≤ z := hN12
      have hsq : z ≤ z ^ 2 := le_self_pow₀ hz (by decide)
      have h4 : z ≤ z ^ 4 := le_self_pow₀ hz (by decide)
      have h6 : z ≤ z ^ 6 := le_self_pow₀ hz (by decide)
      have h5 : 5 / (24 * z ^ 2) ≤ 5 / (24 * z) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      have h19 : 19 / (192 * z ^ 4) ≤ 19 / (192 * z) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      have h755 : 755 / (8064 * z ^ 6) ≤ 755 / (8064 * z) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      have hdiff : midpoint3 z - Real.log z = 5 / (24 * z ^ 2) - 19 / (192 * z ^ 4) + 755 / (8064 * z ^ 6) := by
        unfold midpoint3; ring
      have hsum_le : |midpoint3 z - Real.log z| ≤ (5 / 24 + 19 / 192 + 755 / 8064) / z := by
        rw [hdiff, abs_le]
        have hp1 : 0 ≤ 5 / (24 * z ^ 2) := by positivity
        have hp2 : 0 ≤ 19 / (192 * z ^ 4) := by positivity
        have hp3 : 0 ≤ 755 / (8064 * z ^ 6) := by positivity
        have h1z : (5 / 24 + 19 / 192 + 755 / 8064) / z =
            5 / (24 * z) + 19 / (192 * z) + 755 / (8064 * z) := by ring
        rw [h1z]
        constructor <;> linarith only [h5, h19, h755, hp1, hp2, hp3]
      have hzN : (1 : ℝ) / z ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le (by linarith only [hNR]) (by dsimp [z]; linarith only)
      have htot : (5 / 24 + 19 / 192 + 755 / 8064) / z ≤ 1 / (N : ℝ) := by
        have hlt1 : (5 / 24 + 19 / 192 + 755 / 8064 : ℝ) ≤ 1 := by norm_num
        calc (5 / 24 + 19 / 192 + 755 / 8064) / z ≤ 1 / z := div_le_div_of_nonneg_right hlt1 (by linarith only [hz])
          _ ≤ 1 / (N : ℝ) := hzN
      exact hsum_le.trans htot
    have heq17 : 16 / (N : ℝ) + 1 / (N : ℝ) = 17 * (1 / (N : ℝ)) := by ring
    rw [Real.norm_eq_abs, show f N - C_mid =
        (angleSum N - (C_mid + midpoint3 ((N : ℝ) + 1 / 2))) +
          (midpoint3 ((N : ℝ) + 1 / 2) - Real.log ((N : ℝ) + 1 / 2)) by dsimp [f]; ring]
    exact (abs_add_le _ _).trans (by linarith only [hm1, hm2, heq17])
  have hc : Filter.Tendsto f Filter.atTop (nhds c) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h1overN
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have htel := angleSum_log_telescope N
    have htail := tail_d_bounds hN
    have heq : f N - c = ∑' r : ℕ, dFn (1 / (((N + r : ℕ) : ℝ) + 1)) := by
      dsimp [f, c]
      linarith only [htel]
    rw [Real.norm_eq_abs, heq, abs_le]
    have hlo_nonneg : 0 ≤ 5 / (24 * ((N : ℝ) + 1 / 2) ^ 2) := by positivity
    have hq_nonneg : 0 ≤ 1 / (4 * (N : ℝ) ^ 4) := by positivity
    have hsq : (N : ℝ) ≤ ((N : ℝ) + 1 / 2) ^ 2 := by nlinarith only [hNR]
    have h4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := le_self_pow₀ hNR (by decide)
    have h5N : 5 / (24 * ((N : ℝ) + 1 / 2) ^ 2) ≤ 1 / (N : ℝ) := by
      calc 5 / (24 * ((N : ℝ) + 1 / 2) ^ 2) ≤ 5 / (24 * (N : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith only [hNR]) (by linarith only [hsq])
        _ = (5 / 24) / (N : ℝ) := by ring
        _ ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by linarith only [hNR])
    have hqN : 1 / (4 * (N : ℝ) ^ 4) ≤ 1 / (N : ℝ) := by
      calc 1 / (4 * (N : ℝ) ^ 4) ≤ 1 / (4 * (N : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith only [hNR]) (by linarith only [h4])
        _ = (1 / 4) / (N : ℝ) := by ring
        _ ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by linarith only [hNR])
    constructor <;> linarith only [htail.1, htail.2, h5N, hqN, hlo_nonneg, hq_nonneg]
  exact tendsto_nhds_unique hC hc

private def Fits7 (K t : ℝ) (y : ℤ) : Prop :=
  ∃ e : ℝ, |e| ≤ K ∧
    (y : ℝ) = 2 * t - 5 / (12 * t) + 13 / (192 * t ^ 3) - 16385 / (290304 * t ^ 5) + e / t ^ 7

private noncomputable def w0_poly (s : ℝ) : ℝ :=
  5 / 24 * s - 19 / 192 * s ^ 2 + 755 / 8064 * s ^ 3

private noncomputable def P_poly (s u : ℝ) : ℝ :=
  2 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) -
    5 / 12 * s * (1 - u + u ^ 2 / 2) +
    13 / 192 * s ^ 2 * (1 - 3 * u) -
    16385 / 290304 * s ^ 3 - 2

private lemma P_poly_w0 (s : ℝ) :
    P_poly s (w0_poly s) = s ^ 4 * (86867 / 774144 - 755 / 18144 * s + 2928103 / 346816512 * s ^ 2 +
      272555 / 297271296 * s ^ 3 - 10830475 / 12485394432 * s ^ 4 +
      430368875 / 1573159698432 * s ^ 5) := by
  unfold P_poly w0_poly
  ring

private lemma P_poly_diff (s u v : ℝ) :
    P_poly s u - P_poly s v = (u - v) * (2 + (u + v) + (u ^ 2 + u * v + v ^ 2) / 3 +
      5 / 12 * s - 5 / 24 * s * (u + v) - 39 / 192 * s ^ 2) := by
  unfold P_poly
  ring

private lemma inverse_scaled7 {s w : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 100)
    (hw : |w - 5 / 24 * s + 19 / 192 * s ^ 2 - 755 / 8064 * s ^ 3| ≤ 200 * s ^ 4) :
    |2 * exp w - 5 / 12 * s * exp (-w) + 13 / 192 * s ^ 2 * exp (-3 * w) -
        16385 / 290304 * s ^ 3 * exp (-5 * w) - 2| ≤ 650 * s ^ 4 := by
  let w0 : ℝ := w0_poly s
  have hw0_diff : |w - w0| ≤ 200 * s ^ 4 := by
    rw [show w - w0 = w - 5 / 24 * s + 19 / 192 * s ^ 2 - 755 / 8064 * s ^ 3 by
      dsimp [w0, w0_poly]; ring]
    exact hw
  have hs_le1 : s ≤ 1 := by linarith
  have hw0_abs : |w0| ≤ s / 4 := by
    dsimp [w0, w0_poly]
    apply abs_le.mpr
    constructor <;> nlinarith [pow_nonneg hs 2, pow_nonneg hs 3]
  have hw_abs : |w| ≤ s / 3 := by
    have h1 := abs_sub_abs_le_abs_sub w w0
    have hs4_s : 200 * s ^ 4 ≤ s / 12 := by
      have : s ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hs hs' 3
      nlinarith [pow_nonneg hs 3]
    linarith [hw0_abs, hw0_diff]
  have hw1 : |w| ≤ 1 := by linarith
  have hw3 : |-3 * w| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have hw5 : |-5 * w| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have hexp4 := Real.exp_bound (n := 4) hw1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp4
  have h4 : |exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)| ≤ (s / 3) ^ 4 * (5 / 96) :=
    hexp4.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg w) hw_abs 4) (by norm_num))
  have hexp3 := Real.exp_bound (x := -w) (n := 3) (by rwa [abs_neg]) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp3
  have h3 : |exp (-w) - (1 - w + w ^ 2 / 2)| ≤ (s / 3) ^ 3 * (2 / 9) := by
    rw [show 1 + -w + w ^ 2 / 2 = 1 - w + w ^ 2 / 2 by ring] at hexp3
    exact hexp3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg w) hw_abs 3) (by norm_num))
  have hexp2 := Real.exp_bound (x := -3 * w) (n := 2) hw3 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp2
  have h2 : |exp (-3 * w) - (1 - 3 * w)| ≤ s ^ 2 * (3 / 4) := by
    rw [show 1 + -(3 * w) = 1 - 3 * w by ring, show -(3 * w) = -3 * w by ring] at hexp2
    exact hexp2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num))
  have hexp1 := Real.exp_bound (x := -5 * w) (n := 1) hw5 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp1
  have h1 : |exp (-5 * w) - 1| ≤ (5 / 3 * s) * 2 := by
    rw [show -(5 * w) = -5 * w by ring] at hexp1
    exact hexp1.trans (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
  have hp2 : 0 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 := ⟨pow_nonneg hs 2, pow_le_one₀ hs hs_le1⟩
  have hp3 : 0 ≤ s ^ 3 ∧ s ^ 3 ≤ 1 := ⟨pow_nonneg hs 3, pow_le_one₀ hs hs_le1⟩
  have hp4 : 0 ≤ s ^ 4 ∧ s ^ 4 ≤ 1 := ⟨pow_nonneg hs 4, pow_le_one₀ hs hs_le1⟩
  have hp5 : 0 ≤ s ^ 5 ∧ s ^ 5 ≤ 1 := ⟨pow_nonneg hs 5, pow_le_one₀ hs hs_le1⟩
  have hPw0_bd : |P_poly s w0| ≤ s ^ 4 := by
    rw [show w0 = w0_poly s from rfl, P_poly_w0, abs_mul, abs_of_nonneg hp4.1]
    have hq_lo : -1 ≤ 86867 / 774144 - 755 / 18144 * s + 2928103 / 346816512 * s ^ 2 +
        272555 / 297271296 * s ^ 3 - 10830475 / 12485394432 * s ^ 4 +
        430368875 / 1573159698432 * s ^ 5 := by linarith
    have hq_hi : 86867 / 774144 - 755 / 18144 * s + 2928103 / 346816512 * s ^ 2 +
        272555 / 297271296 * s ^ 3 - 10830475 / 12485394432 * s ^ 4 +
        430368875 / 1573159698432 * s ^ 5 ≤ 1 := by linarith
    calc s ^ 4 * |86867 / 774144 - 755 / 18144 * s + 2928103 / 346816512 * s ^ 2 +
          272555 / 297271296 * s ^ 3 - 10830475 / 12485394432 * s ^ 4 +
          430368875 / 1573159698432 * s ^ 5|
        ≤ s ^ 4 * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hq_lo, hq_hi⟩) hp4.1
      _ = s ^ 4 := mul_one _
  have hPdiff : |P_poly s w - P_poly s w0| ≤ 600 * s ^ 4 := by
    rw [P_poly_diff, abs_mul]
    have hw_1 : |w| ≤ 1 / 100 := by linarith
    have hw0_1 : |w0| ≤ 1 / 100 := by linarith
    have h_uv : |w + w0| ≤ 1 / 50 := (abs_add_le w w0).trans (by linarith)
    have h_quad : |(w ^ 2 + w * w0 + w0 ^ 2) / 3| ≤ 1 / 100 := by
      have : |w ^ 2 + w * w0 + w0 ^ 2| ≤ |w| ^ 2 + |w| * |w0| + |w0| ^ 2 := by
        calc |w ^ 2 + w * w0 + w0 ^ 2| ≤ |w ^ 2 + w * w0| + |w0 ^ 2| := abs_add_le _ _
          _ ≤ |w ^ 2| + |w * w0| + |w0 ^ 2| := by linarith [abs_add_le (w ^ 2) (w * w0)]
          _ = |w| ^ 2 + |w| * |w0| + |w0| ^ 2 := by simp only [abs_pow, abs_mul]
      have hsq1 : |w| ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_1 2
      have hsq2 : |w0| ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw0_1 2
      have hsq3 : |w| * |w0| ≤ (1 / 100) * (1 / 100) := mul_le_mul hw_1 hw0_1 (abs_nonneg _) (by norm_num)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have h_sw : |5 / 24 * s * (w + w0)| ≤ 1 / 100 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 24), abs_of_nonneg hs]
      have : (5 / 24 : ℝ) * s * |w + w0| ≤ (5 / 24) * (1 / 100) * (1 / 50) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) h_uv (abs_nonneg _) (by norm_num)
      linarith
    have h_s2 : |39 / 192 * s ^ 2| ≤ 1 / 100 := by
      have hssq : s ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hs hs' 2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 39 / 192), abs_of_nonneg hp2.1]; linarith
    have h_s1 : |5 / 12 * s| ≤ 1 / 100 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 12), abs_of_nonneg hs]; linarith
    have hbound_fac : |2 + (w + w0) + (w ^ 2 + w * w0 + w0 ^ 2) / 3 +
        5 / 12 * s - 5 / 24 * s * (w + w0) - 39 / 192 * s ^ 2| ≤ 3 := by
      rw [abs_le]
      obtain ⟨hl1, hu1⟩ := abs_le.mp h_uv
      obtain ⟨hl2, hu2⟩ := abs_le.mp h_quad
      obtain ⟨hl3, hu3⟩ := abs_le.mp h_s1
      obtain ⟨hl4, hu4⟩ := abs_le.mp h_sw
      obtain ⟨hl5, hu5⟩ := abs_le.mp h_s2
      constructor <;> linarith
    calc |w - w0| * |2 + (w + w0) + (w ^ 2 + w * w0 + w0 ^ 2) / 3 +
          5 / 12 * s - 5 / 24 * s * (w + w0) - 39 / 192 * s ^ 2|
        ≤ (200 * s ^ 4) * 3 := mul_le_mul hw0_diff hbound_fac (abs_nonneg _) (by positivity)
      _ = 600 * s ^ 4 := by ring
  have hsplit : 2 * exp w - 5 / 12 * s * exp (-w) + 13 / 192 * s ^ 2 * exp (-3 * w) -
      16385 / 290304 * s ^ 3 * exp (-5 * w) - 2 =
      P_poly s w + 2 * (exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)) -
      5 / 12 * s * (exp (-w) - (1 - w + w ^ 2 / 2)) +
      13 / 192 * s ^ 2 * (exp (-3 * w) - (1 - 3 * w)) -
      16385 / 290304 * s ^ 3 * (exp (-5 * w) - 1) := by unfold P_poly; ring
  rw [hsplit]
  have hP : |P_poly s w| ≤ 601 * s ^ 4 := by
    have := abs_add_le (P_poly s w - P_poly s w0) (P_poly s w0)
    rw [sub_add_cancel] at this; linarith
  have he1 : |2 * (exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6))| ≤ s ^ 4 := by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith [hp4.1]
  have he2 : |5 / 12 * s * (exp (-w) - (1 - w + w ^ 2 / 2))| ≤ s ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 5 / 12 * s)]
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 5 / 12 * s)
    linarith [hp4.1]
  have he3 : |13 / 192 * s ^ 2 * (exp (-3 * w) - (1 - 3 * w))| ≤ s ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 13 / 192 * s ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 13 / 192 * s ^ 2)
    linarith [hp4.1]
  have he4 : |16385 / 290304 * s ^ 3 * (exp (-5 * w) - 1)| ≤ s ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 16385 / 290304 * s ^ 3)]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16385 / 290304 * s ^ 3)
    linarith [hp4.1]
  have a1 := abs_sub (P_poly s w + 2 * (exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)) -
    5 / 12 * s * (exp (-w) - (1 - w + w ^ 2 / 2)) +
    13 / 192 * s ^ 2 * (exp (-3 * w) - (1 - 3 * w)))
    (16385 / 290304 * s ^ 3 * (exp (-5 * w) - 1))
  have a2 := abs_add_le (P_poly s w + 2 * (exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)) -
    5 / 12 * s * (exp (-w) - (1 - w + w ^ 2 / 2)))
    (13 / 192 * s ^ 2 * (exp (-3 * w) - (1 - 3 * w)))
  have a3 := abs_sub (P_poly s w + 2 * (exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)))
    (5 / 12 * s * (exp (-w) - (1 - w + w ^ 2 / 2)))
  have a4 := abs_add_le (P_poly s w) (2 * (exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)))
  linarith [hp4.1]

private lemma scale_to_fits7 {z w t : ℝ} {y : ℤ}
    (hz : 0 < z) (ht : t = z * exp w) (hy : (y : ℝ) = 2 * z)
    (hs : 1 / z ^ 2 ≤ 1 / 100)
    (hw : |w - 5 / 24 * (1 / z ^ 2) + 19 / 192 * (1 / z ^ 2) ^ 2 -
        755 / 8064 * (1 / z ^ 2) ^ 3| ≤ 200 * (1 / z ^ 2) ^ 4) :
    Fits7 100000 t y ∧ z / 2 ≤ t ∧ t ≤ 2 * z := by
  let s := 1 / z ^ 2
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 / 100 := hs
  have hw_abs : |w| ≤ 1 / 3 := by
    have h1 := abs_sub_abs_le_abs_sub w (5 / 24 * s - 19 / 192 * s ^ 2 + 755 / 8064 * s ^ 3)
    have h0 : |5 / 24 * s - 19 / 192 * s ^ 2 + 755 / 8064 * s ^ 3| ≤ s / 4 := by
      apply abs_le.mpr; constructor <;> nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3]
    have hd : |w - (5 / 24 * s - 19 / 192 * s ^ 2 + 755 / 8064 * s ^ 3)| ≤ 200 * s ^ 4 := by
      simpa only [sub_add_eq_sub_sub, add_sub_assoc] using by convert hw using 2; ring
    have hs4 : s ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hs0 hs1 4
    linarith
  have hexp_hi : exp w ≤ 2 := by
    have h := (abs_le.mp (Real.exp_bound (by linarith : |w| ≤ 1) (n := 1) (by decide))).2
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hexp_lo : 1 / 2 ≤ exp w := by
    have hw_neg : |-w| ≤ 1 := by rw [abs_neg]; linarith
    have h := (abs_le.mp (Real.exp_bound hw_neg (n := 1) (by decide))).2
    norm_num [Finset.sum_range_succ] at h
    have hle : exp (-w) ≤ 2 := by linarith
    rw [Real.exp_neg] at hle
    have hinv : (2 : ℝ)⁻¹ ≤ ((exp w)⁻¹)⁻¹ := inv_anti₀ (by positivity) hle
    rw [inv_inv] at hinv
    linarith only [hinv]
  have ht0 : 0 < t := by rw [ht]; positivity
  have htz : t ≤ 2 * z := by rw [ht]; nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hexp_hi)]
  have htz_lo : z / 2 ≤ t := by rw [ht]; nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hexp_lo)]
  have hpow : t ^ 7 ≤ (2 * z) ^ 7 := pow_le_pow_left₀ ht0.le htz 7
  have hi := inverse_scaled7 hs0 hs1 hw
  have e1 : exp (-w) = (exp w)⁻¹ := Real.exp_neg w
  have e3 : exp (-3 * w) = (exp w)⁻¹ ^ 3 := by
    rw [show (-3 : ℝ) * w = -(((3 : ℕ) : ℝ) * w) by norm_num, Real.exp_neg, Real.exp_nat_mul, inv_pow]
  have e5 : exp (-5 * w) = (exp w)⁻¹ ^ 5 := by
    rw [show (-5 : ℝ) * w = -(((5 : ℕ) : ℝ) * w) by norm_num, Real.exp_neg, Real.exp_nat_mul, inv_pow]
  have heq : (2 * t - 5 / (12 * t) + 13 / (192 * t ^ 3) - 16385 / (290304 * t ^ 5) - 2 * z) / z =
      2 * exp w - 5 / 12 * s * exp (-w) + 13 / 192 * s ^ 2 * exp (-3 * w) -
        16385 / 290304 * s ^ 3 * exp (-5 * w) - 2 := by
    rw [e1, e3, e5, ht]; dsimp [s]; field_simp
  rw [← heq, abs_div, abs_of_pos hz, div_le_iff₀ hz] at hi
  have hi' : |2 * t - 5 / (12 * t) + 13 / (192 * t ^ 3) - 16385 / (290304 * t ^ 5) - 2 * z| ≤ 650 / z ^ 7 := by
    apply hi.trans; apply le_of_eq; dsimp [s]; field_simp
  refine ⟨⟨((y : ℝ) - (2 * t - 5 / (12 * t) + 13 / (192 * t ^ 3) - 16385 / (290304 * t ^ 5))) * t ^ 7, ?_, ?_⟩,
      htz_lo, htz⟩
  · rw [abs_mul, abs_of_pos (pow_pos ht0 _), hy, abs_sub_comm]
    apply le_trans (mul_le_mul hi' hpow (pow_pos ht0 _).le (by positivity))
    have : 650 / z ^ 7 * (2 * z) ^ 7 = 650 * 128 := by field_simp; ring
    linarith
  · field_simp; ring

private lemma phase_pole_fits7_c (n : ℕ) (p : ℝ) (hn : 32 ≤ n)
    (hnear : |angleSum n - p| ≤ 1 / (n : ℝ) ^ 8) :
    let c := -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1))
    Fits7 100000 (exp (p - c)) (2 * (n : ℤ) + 1) ∧
      ((n : ℝ) + 1 / 2) / 2 ≤ exp (p - c) ∧ exp (p - c) ≤ 2 * ((n : ℝ) + 1 / 2) := by
  intro c
  have hC := C_mid_eq_c
  change C_mid = c at hC
  let z : ℝ := (n : ℝ) + 1 / 2
  let w : ℝ := p - C_mid - log z
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hs : 1 / z ^ 2 ≤ 1 / 100 := by
    rw [div_le_iff₀ (pow_pos hz _)]
    dsimp [z]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (by positivity : 0 ≤ (n : ℝ) + 32)]
  have hcomp : 17 / (n : ℝ) ^ 8 ≤ 200 * (1 / z ^ 2) ^ 4 := by
    have h1 : z ≤ 5 / 4 * (n : ℝ) := by dsimp [z]; linarith
    have h2 : z ^ 8 ≤ (390625 / 65536) * (n : ℝ) ^ 8 := by
      calc z ^ 8 ≤ (5 / 4 * (n : ℝ)) ^ 8 := pow_le_pow_left₀ hz.le h1 8
        _ = (390625 / 65536) * (n : ℝ) ^ 8 := by ring
    field_simp
    linarith [pow_pos hn0 8]
  have hres := scale_to_fits7 (z := z) (w := w) (t := exp (p - c)) (y := 2 * (n : ℤ) + 1) hz ?_ ?_ hs ?_
  · exact hres
  · dsimp [w]
    rw [hC, Real.exp_sub (p - c) (log z), exp_log hz]
    field_simp
  · dsimp [z]; push_cast; ring
  · obtain ⟨h1, h2⟩ := rem3_C_mid n (by omega)
    obtain ⟨h3, h4⟩ := abs_le.mp hnear
    apply le_trans _ hcomp
    have hrewrite : w - 5 / 24 * (1 / z ^ 2) + 19 / 192 * (1 / z ^ 2) ^ 2 -
        755 / 8064 * (1 / z ^ 2) ^ 3 = p - (C_mid + midpoint3 z) := by
      unfold w midpoint3; field_simp; ring
    rw [hrewrite]
    apply abs_le.mpr
    simp only [div_eq_mul_inv, one_mul] at h1 h2 h3 h4 ⊢
    have hp : 0 ≤ ((n : ℝ) ^ 8)⁻¹ := by positivity
    constructor <;> linarith

private lemma exp_pi_half_ge_four : (4 : ℝ) ≤ Real.exp (Real.pi / 2) := by
  have hpi : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith only [Real.pi_gt_three]
  have hsum : (4 : ℝ) ≤ ∑ i ∈ Finset.range 4, (3 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hsum.trans ((Real.sum_le_exp_of_nonneg (by norm_num) 4).trans (Real.exp_le_exp.mpr hpi))

private lemma lock_q_eq_j {k : ℤ} {q n : ℕ}
    (hn : 200000 ≤ n)
    (hfl : n = ⌊Real.exp (((2 * k : ℤ) : ℝ) * (Real.pi / 2) -
      (-Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1))))⌋₊)
    (ht'_lo : ((n : ℝ) + 1 / 2) / 2 ≤ Real.exp ((q : ℝ) * (Real.pi / 2) -
      (-Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1)))))
    (ht'_hi : Real.exp ((q : ℝ) * (Real.pi / 2) -
      (-Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1)))) ≤ 2 * ((n : ℝ) + 1 / 2)) :
    (q : ℤ) = 2 * k := by
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1))
  let j : ℤ := 2 * k
  let t : ℝ := Real.exp ((j : ℝ) * (Real.pi / 2) - c)
  let t' : ℝ := Real.exp ((q : ℝ) * (Real.pi / 2) - c)
  have ht_pos : 0 < t := Real.exp_pos _
  have hnt_lo : (n : ℝ) ≤ t := by rw [hfl]; exact Nat.floor_le ht_pos.le
  have hnt_hi : t < (n : ℝ) + 1 := by rw [hfl]; exact Nat.lt_floor_add_one t
  have hnR : (200000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp4 := exp_pi_half_ge_four
  have hratio1 : Real.exp (((q : ℝ) - (j : ℝ)) * (Real.pi / 2)) < Real.exp (Real.pi / 2) := by
    have heq : Real.exp (((q : ℝ) - (j : ℝ)) * (Real.pi / 2)) = t' / t := by
      rw [show ((q : ℝ) - (j : ℝ)) * (Real.pi / 2) = ((q : ℝ) * (Real.pi / 2) - c) - ((j : ℝ) * (Real.pi / 2) - c) by ring,
        Real.exp_sub]
    rw [heq, div_lt_iff₀ ht_pos]
    have : 2 * ((n : ℝ) + 1 / 2) < 4 * (n : ℝ) := by linarith only [hnR]
    nlinarith only [ht'_hi, hnt_lo, this, hexp4]
  have hratio2 : Real.exp (((j : ℝ) - (q : ℝ)) * (Real.pi / 2)) < Real.exp (Real.pi / 2) := by
    have heq : Real.exp (((j : ℝ) - (q : ℝ)) * (Real.pi / 2)) = t / t' := by
      rw [show ((j : ℝ) - (q : ℝ)) * (Real.pi / 2) = ((j : ℝ) * (Real.pi / 2) - c) - ((q : ℝ) * (Real.pi / 2) - c) by ring,
        Real.exp_sub]
    rw [heq, div_lt_iff₀ (Real.exp_pos _)]
    have : (n : ℝ) + 1 < 4 * (((n : ℝ) + 1 / 2) / 2) := by linarith only [hnR]
    nlinarith only [ht'_lo, hnt_hi, this, hexp4]
  have h1 := Real.exp_lt_exp.mp hratio1
  have h2 := Real.exp_lt_exp.mp hratio2
  have hpi2 : 0 < Real.pi / 2 := div_pos Real.pi_pos zero_lt_two
  have hq_lt : (q : ℝ) - (j : ℝ) < 1 := (mul_lt_iff_lt_one_left hpi2).mp (by linarith only [h1])
  have hj_lt : (j : ℝ) - (q : ℝ) < 1 := (mul_lt_iff_lt_one_left hpi2).mp (by linarith only [h2])
  have hqZ1 : (q : ℤ) - j < 1 := by exact_mod_cast hq_lt
  have hqZ2 : j - (q : ℤ) < 1 := by exact_mod_cast hj_lt
  omega

private lemma fits7_to_ineq {t : ℝ} {n : ℕ} (ht : 0 < t) (hfits : Fits7 100000 t (2 * (n : ℤ) + 1)) :
    |2 * t - 5 / (12 * t) + 13 / (192 * t ^ 3) - 16385 / (290304 * t ^ 5) - (2 * (n : ℝ) + 1)| ≤
      100000 / t ^ 7 := by
  obtain ⟨e, he, hy⟩ := hfits
  have hy' : (2 * (n : ℝ) + 1) =
      2 * t - 5 / (12 * t) + 13 / (192 * t ^ 3) - 16385 / (290304 * t ^ 5) + e / t ^ 7 := by
    simpa using hy
  have hdiff : 2 * t - 5 / (12 * t) + 13 / (192 * t ^ 3) - 16385 / (290304 * t ^ 5) - (2 * (n : ℝ) + 1) =
      -(e / t ^ 7) := by linarith only [hy']
  rw [hdiff, abs_neg, abs_div, abs_of_pos (pow_pos ht 7)]
  exact div_le_div_of_nonneg_right he (pow_nonneg ht.le 7)

/-- Main formal reduction of `OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3.H1`
to the two sharpened parity branches `H1` and `H2`. -/
theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3.H1 := by
  intro h1 h2
  dsimp only [OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3.H1]
  intro k hn64 hodd hwin hlo hhi hinert ⟨m, hm⟩
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  let j := 2 * k
  let t := Real.exp ((j : ℝ) * (Real.pi / 2) - c)
  let n := ⌊t⌋₊
  have hn64' : 64 ≤ n := hn64
  have hodd' : Odd ((n : ℤ) - j) := hodd
  have hlo' : (n : ℝ) + 1 / 2 + 1 / (8 * (n : ℝ)) < t := hlo
  have hhi' : t < (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) := hhi
  have hc_eq : c = -Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1)) := by
    dsimp [c, d, dFn]
  by_cases hk1 : k ≤ 1
  · have hlt : n < 64 := by
      dsimp [n, t, j]
      rw [hc_eq]
      exact exclude_k_le_one hk1
    omega
  by_cases hk2 : k = 2
  · subst hk2
    obtain ⟨htlo, hthi⟩ := exclude_k_two
    have ht_eq : t = Real.exp (((2 * (2 : ℤ) : ℤ) : ℝ) * (Real.pi / 2) -
        (-Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1)))) := by
      dsimp [t, j]; rw [← hc_eq]
    rw [← ht_eq] at htlo hthi
    have hn_eq : n = 396 := by
      apply Nat.floor_eq_iff (by linarith only [htlo]) |>.mpr
      constructor <;> norm_num <;> linarith only [htlo, hthi]
    rw [hn_eq] at hodd'
    have hnot : ¬Odd ((396 : ℤ) - j) := by dsimp [j]; decide
    exact hnot hodd'
  by_cases hk3 : k = 3
  · subst hk3
    obtain ⟨htlo, hthi⟩ := exclude_k_three
    have ht_eq : t = Real.exp (((2 * (3 : ℤ) : ℤ) : ℝ) * (Real.pi / 2) -
        (-Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1)))) := by
      dsimp [t, j]; rw [← hc_eq]
    rw [← ht_eq] at htlo hthi
    have hcases : n = 9164 ∨ n = 9165 := by
      have hge : 9164 ≤ n := Nat.le_floor (by norm_num; linarith only [htlo])
      have hlt : n < 9166 := Nat.floor_lt' (by decide) |>.mpr (by norm_num; linarith only [hthi])
      omega
    rcases hcases with hn4 | hn5
    · rw [hn4] at hhi'
      norm_num at hhi'
      linarith only [htlo, hhi']
    · rw [hn5] at hlo'
      norm_num at hlo'
      linarith only [hthi, hlo']
  have hk4 : 4 ≤ k := by omega
  have hn200k : 200000 ≤ n := by
    dsimp [n, t, j]
    rw [hc_eq]
    exact ge_four_lower_200000 hk4
  have hodd_n : n % 2 = 1 := by
    obtain ⟨z, hz⟩ := hodd'
    dsimp [j] at hz
    omega
  obtain ⟨hm8, q, hphase⟩ := explicit_phase_close hn200k hm
  have hfits_all := phase_pole_fits7_c n ((q : ℝ) * (Real.pi / 2)) (by omega) hphase
  rw [← hc_eq] at hfits_all
  have hqj : (q : ℤ) = j := by
    have hfl : n = ⌊Real.exp (((2 * k : ℤ) : ℝ) * (Real.pi / 2) -
        (-Real.log (1 / 2) - ∑' r : ℕ, dFn (1 / ((r : ℝ) + 1))))⌋₊ := by
      dsimp [n, t, j]; rw [← hc_eq]
    exact lock_q_eq_j hn200k hfl (hc_eq ▸ hfits_all.2.1) (hc_eq ▸ hfits_all.2.2)
  have hfits_t : Fits7 100000 t (2 * (n : ℤ) + 1) := by
    have heq : (q : ℝ) * (Real.pi / 2) - c = (j : ℝ) * (Real.pi / 2) - c := by
      have hqjR : (q : ℝ) = (j : ℝ) := by exact_mod_cast hqj
      rw [hqjR]
    simpa [t, heq] using hfits_all.1
  have hineq := fits7_to_ineq (Real.exp_pos _) hfits_t
  have hphase_j : |(∑ r ∈ Finset.Icc 1 n, Real.arctan (1 / (r : ℝ))) - (j : ℝ) * (Real.pi / 2)| ≤ 1 / (n : ℝ) ^ 8 := by
    have hqjR : (q : ℝ) = (j : ℝ) := by exact_mod_cast hqj
    rw [← hqjR]
    exact hphase
  have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod4 with hm1 | hm3
  · exact h1 k hk4 hn200k hm1 hinert m hm (two_adic_mod4_one hm1 hm) hm8 hphase_j hineq
  · exact h2 k hk4 hn200k hm3 hinert m hm (two_adic_mod4_three hm3 hm) hm8 hphase_j hineq

end Midpoint7AndMain

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1
