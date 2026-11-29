import OMAStatements.S_oeis_a266736
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Proof of OEIS A266736 (Irwin formulas for 123-avoiding 3-regular words)

We establish both identities in `OMA.S_oeis_a266736.main` for all `n : ℕ`:
1. The moment integral reduces via `t = cos² θ` to `(4 / π) ∫_0^(π/2) sin² θ (64 cos⁶ θ - 32 cos⁴ θ)^n dθ`,
   which expands by the binomial theorem and Catalan trigonometric moments into
   `∑ k ≤ n, C(n, k) (-1)^k 2^k C_{3n-k} = C_{3n} · gauss n`.
2. Expanding `sin θ (2 cos θ)^(3n)` and `sin θ (2 cos 3θ + 2 cos θ)^n` in the orthogonal sine basis
   `sin((d + 1) θ)` on `[0, π]` expresses `moment n = ∑_{d=0}^{3n} Q(3n, d) P(n, d)`.
3. Reversing each `123`-avoiding word to a `321`-avoiding word and applying 2-row Robinson-Schensted-Knuth
   insertion yields an explicit bijection with pairs of length-`3n` ballot paths and 2-row semistandard
   Young tableaux of content `(3, ..., 3)` and row-length difference `d`, giving
   `wordCount n = ∑_{d=0}^{3n} Q(3n, d) P(n, d)`.
-/

namespace OMA.A266736

open Real MeasureTheory intervalIntegral Finset BigOperators OMA.S_oeis_a266736

/-! ### Section 1: Analytic integral and Gauss hypergeometric identity -/

lemma moment_eq_trig (n : ℕ) :
    moment n = (4 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ 2 * (64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4) ^ n := by
  unfold moment
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le hpi,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let f : ℝ → ℝ := fun θ => Real.cos θ ^ 2
  let f' : ℝ → ℝ := fun θ => -(2 * Real.cos θ * Real.sin θ)
  have hf_img : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, f]
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      have hpos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
      have hlt : Real.cos θ < 1 := by
        have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨h0.le, by linarith⟩ h0
        simpa using this
      exact ⟨sq_pos_of_pos hpos, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨Real.arccos (Real.sqrt t), ?_, ?_⟩
      · have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr h0
        have hs1 : Real.sqrt t < 1 := by
          rw [Real.sqrt_lt' (by norm_num)]; linarith
        constructor
        · rw [Real.arccos_pos]; exact hs1
        · rw [Real.arccos_lt_pi_div_two]; exact hs0
      · rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg t]) (by rw [Real.sqrt_le_one]; linarith),
            Real.sq_sqrt h0.le]
  have hf_inj : Set.InjOn f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro a ha b hb hab
    have ha' : a ∈ Set.Icc 0 Real.pi := ⟨ha.1.le, by linarith [ha.2]⟩
    have hb' : b ∈ Set.Icc 0 Real.pi := ⟨hb.1.le, by linarith [hb.2]⟩
    have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1], ha.2⟩
    have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1], hb.2⟩
    have hceq : Real.cos a = Real.cos b := by nlinarith
    exact Real.injOn_cos ha' hb' hceq
  have hf_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (f' θ) (Set.Ioo 0 (Real.pi / 2)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => Real.cos x ^ 2) (2 * Real.cos θ ^ (2 - 1) * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).pow 2
    have h2 : (2 * Real.cos θ ^ (2 - 1) * (-Real.sin θ)) = f' θ := by dsimp only [f']; ring
    rw [h2] at h1
    exact h1.hasDerivWithinAt
  rw [← hf_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf_deriv hf_inj]
  rw [show (4 / Real.pi : ℝ) = (2 / Real.pi) * 2 by ring, mul_assoc]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have habs : |f' θ| = 2 * Real.cos θ * Real.sin θ := by
    simp only [f', abs_neg]
    exact abs_of_pos (by positivity)
  have hsq : Real.sqrt ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2) = Real.sin θ / Real.cos θ := by
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        ← div_pow, Real.sqrt_sq (by positivity)]
  simp only [smul_eq_mul, f, habs, hsq]
  have hpow : (64 * (Real.cos θ ^ 2) ^ 3 - 32 * (Real.cos θ ^ 2) ^ 2) =
      64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4 := by ring
  rw [hpow]
  field_simp [hcos.ne']

lemma integral_cos_even_succ (m : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * m + 2) =
      ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * m) := by
  have h := integral_cos_pow_aux (a := 0) (b := Real.pi / 2) (2 * m)
  rw [Real.cos_pi_div_two, Real.sin_zero, zero_pow (by omega), zero_mul, mul_zero, sub_self,
      zero_add] at h
  have hd : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  push_cast at h ⊢
  field_simp [hd]
  linarith

lemma integral_sin_sq_cos_even (m : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ ^ (2 * m) =
      (1 / (2 * m + 2 : ℝ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * m) := by
  have hfun : (fun θ => Real.sin θ ^ 2 * Real.cos θ ^ (2 * m)) =
      (fun θ => Real.cos θ ^ (2 * m) - Real.cos θ ^ (2 * m + 2)) := by
    ext θ
    have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hs, pow_add, pow_two]
    ring
  rw [hfun, intervalIntegral.integral_sub
    (f := fun θ => Real.cos θ ^ (2 * m)) (g := fun θ => Real.cos θ ^ (2 * m + 2))
    ((Real.continuous_cos.pow _).intervalIntegrable _ _)
    ((Real.continuous_cos.pow _).intervalIntegrable _ _),
    integral_cos_even_succ]
  have hd : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hd]
  ring

lemma catalan_recurrence (m : ℕ) :
    ((m + 2 : ℝ) * (catalan (m + 1) : ℝ)) = 2 * (2 * m + 1 : ℝ) * (catalan m : ℝ) := by
  have hnat : (m + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
    have h1 : (m + 1) * catalan m = Nat.centralBinom m := by
      rw [catalan_eq_centralBinom_div]
      exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom m)
    have h2 : (m + 2) * catalan (m + 1) = Nat.centralBinom (m + 1) := by
      rw [catalan_eq_centralBinom_div]
      exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom (m + 1))
    have hcb := Nat.succ_mul_centralBinom_succ m
    nlinarith
  exact_mod_cast hnat

lemma trig_catalan_moment (m : ℕ) :
    (4 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ ^ (2 * m) =
      (catalan m : ℝ) / (4 : ℝ) ^ m := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, mul_one, catalan_zero, Nat.cast_one, div_one]
    rw [integral_sin_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    simp
    ring
  | succ m ih =>
    rw [integral_sin_sq_cos_even (m + 1), show 2 * (m + 1) = 2 * m + 2 by omega,
        integral_cos_even_succ m]
    have hprev := integral_sin_sq_cos_even m
    have hd1 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hd2 : (2 * ((m + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    have hrel : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * m) =
        (2 * m + 2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ ^ (2 * m) := by
      rw [hprev]; field_simp [hd1]
    rw [hrel]
    have hstep : (4 / Real.pi) * (1 / (2 * ((m + 1 : ℕ) : ℝ) + 2) *
        ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ) * ((2 * m + 2 : ℝ) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ ^ (2 * m)))) =
        ((2 * m + 1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 2)) *
        ((4 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ ^ (2 * m)) := by
      field_simp [hd1, hd2, Real.pi_ne_zero]
    rw [hstep, ih]
    have hcat := catalan_recurrence m
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    push_cast at hd2 ⊢
    rw [pow_succ]
    field_simp [hd2, h4, hm2]
    linarith

lemma moment_eq_binom_sum (n : ℕ) :
    moment n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ k * (catalan (3 * n - k) : ℝ) := by
  rw [moment_eq_trig]
  have hpoly : ∀ θ : ℝ,
      Real.sin θ ^ 2 * (64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ (6 * n - k)) *
          (Real.sin θ ^ 2 * Real.cos θ ^ (2 * (3 * n - k))) := by
    intro θ
    rw [show (64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4 : ℝ) =
        (-32 * Real.cos θ ^ 4) + (64 * Real.cos θ ^ 6) by ring,
        add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show (-32 * Real.cos θ ^ 4 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ (5 * k) * Real.cos θ ^ (4 * k) by
          rw [mul_pow, show (-32 : ℝ) = (-1) * 2 ^ 5 by norm_num, mul_pow, ← pow_mul, ← pow_mul],
        show (64 * Real.cos θ ^ 6 : ℝ) ^ (n - k) = (2 : ℝ) ^ (6 * (n - k)) * Real.cos θ ^ (6 * (n - k)) by
          rw [mul_pow, show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_mul]]
    have hc : Real.cos θ ^ (4 * k) * Real.cos θ ^ (6 * (n - k)) = Real.cos θ ^ (2 * (3 * n - k)) := by
      rw [← pow_add, show 4 * k + 6 * (n - k) = 2 * (3 * n - k) by omega]
    have h2 : (2 : ℝ) ^ (5 * k) * (2 : ℝ) ^ (6 * (n - k)) = (2 : ℝ) ^ (6 * n - k) := by
      rw [← pow_add, show 5 * k + 6 * (n - k) = 6 * n - k by omega]
    calc Real.sin θ ^ 2 * (((-1 : ℝ) ^ k * (2 : ℝ) ^ (5 * k) * Real.cos θ ^ (4 * k)) *
          ((2 : ℝ) ^ (6 * (n - k)) * Real.cos θ ^ (6 * (n - k))) * (n.choose k : ℝ))
        = (n.choose k : ℝ) * (-1 : ℝ) ^ k * ((2 : ℝ) ^ (5 * k) * (2 : ℝ) ^ (6 * (n - k))) *
          (Real.sin θ ^ 2 * (Real.cos θ ^ (4 * k) * Real.cos θ ^ (6 * (n - k)))) := by ring
      _ = ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ (6 * n - k)) *
          (Real.sin θ ^ 2 * Real.cos θ ^ (2 * (3 * n - k))) := by rw [hc, h2]
  simp_rw [hpoly]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul]
    have hre : (4 / Real.pi) * (((n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ (6 * n - k)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ ^ (2 * (3 * n - k))) =
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ (6 * n - k)) *
        ((4 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ ^ (2 * (3 * n - k))) := by ring
    rw [hre, trig_catalan_moment]
    have h4 : (4 : ℝ) ^ (3 * n - k) = (2 : ℝ) ^ (6 * n - 2 * k) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (3 * n - k) = 6 * n - 2 * k by omega]
    have h2split : (2 : ℝ) ^ (6 * n - k) = (2 : ℝ) ^ k * (2 : ℝ) ^ (6 * n - 2 * k) := by
      rw [← pow_add, show k + (6 * n - 2 * k) = 6 * n - k by omega]
    rw [h4, h2split]
    have hne : (2 : ℝ) ^ (6 * n - 2 * k) ≠ 0 := by positivity
    field_simp [hne]
  · intro k _
    exact ((continuous_const.mul ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow _)))).intervalIntegrable _ _

lemma pochhammer_succ (x : ℝ) (k : ℕ) :
    pochhammer x (k + 1) = pochhammer x k * (x + k) := by
  simp [pochhammer, Finset.prod_range_succ]

lemma pochhammer_half_ne_zero (n k : ℕ) :
    pochhammer (1 / 2 - 3 * (n : ℝ)) k ≠ 0 := by
  unfold pochhammer
  rw [Finset.prod_ne_zero_iff]
  intro j _ hzero
  have h1 : (1 : ℝ) + 2 * (j : ℝ) = 6 * (n : ℝ) := by linarith
  have h2 : 1 + 2 * j = 6 * n := by exact_mod_cast h1
  omega

lemma gauss_term_eq (n k : ℕ) (hk : k ≤ n) :
    (catalan (3 * n) : ℝ) *
      (pochhammer (-1 - 3 * (n : ℝ)) k * pochhammer (-(n : ℝ)) k /
        (pochhammer (1 / 2 - 3 * (n : ℝ)) k * (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k) =
      (n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ k * (catalan (3 * n - k) : ℝ) := by
  induction k with
  | zero =>
    simp [pochhammer]
  | succ k ih =>
    have ih' := ih (by omega)
    rw [pochhammer_succ, pochhammer_succ, pochhammer_succ, Nat.factorial_succ, pow_succ]
    have hp0 := pochhammer_half_ne_zero n k
    have hpf : (1 / 2 - 3 * (n : ℝ) + (k : ℝ)) ≠ 0 := by
      intro hzero
      have h1 : (1 : ℝ) + 2 * (k : ℝ) = 6 * (n : ℝ) := by linarith
      have h2 : 1 + 2 * k = 6 * n := by exact_mod_cast h1
      omega
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep : (catalan (3 * n) : ℝ) *
        (pochhammer (-1 - 3 * (n : ℝ)) k * (-1 - 3 * (n : ℝ) + k) *
          (pochhammer (-(n : ℝ)) k * (-(n : ℝ) + k)) /
          (pochhammer (1 / 2 - 3 * (n : ℝ)) k * (1 / 2 - 3 * (n : ℝ) + k) *
            (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) * ((1 / 2 : ℝ) ^ k * (1 / 2))) =
        ((catalan (3 * n) : ℝ) *
          (pochhammer (-1 - 3 * (n : ℝ)) k * pochhammer (-(n : ℝ)) k /
            (pochhammer (1 / 2 - 3 * (n : ℝ)) k * (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k)) *
        (((-1 - 3 * (n : ℝ) + k) * (-(n : ℝ) + k)) /
          (((1 : ℝ) - 6 * (n : ℝ) + 2 * (k : ℝ)) * ((k + 1 : ℕ) : ℝ))) := by
      have h2f : ((1 : ℝ) - 6 * (n : ℝ) + 2 * (k : ℝ)) = 2 * (1 / 2 - 3 * (n : ℝ) + (k : ℝ)) := by ring
      have h2ne : ((1 : ℝ) - 6 * (n : ℝ) + 2 * (k : ℝ)) ≠ 0 := by rw [h2f]; exact mul_ne_zero (by norm_num) hpf
      field_simp [hp0, hpf, hkf, hk1, h2ne]
      ring
    rw [Nat.cast_mul, hstep, ih']
    have hchoose : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
        ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
      have hnat : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
        have h := Nat.choose_succ_right_eq n k
        linarith
      exact_mod_cast hnat
    have hcat := catalan_recurrence (3 * n - (k + 1))
    rw [show 3 * n - (k + 1) + 1 = 3 * n - k by omega] at hcat
    have hsub1 : ((3 * n - (k + 1) : ℕ) : ℝ) = 3 * (n : ℝ) - (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hsub1] at hcat
    rw [hsub2] at hchoose
    have h2ne : ((1 : ℝ) - 6 * (n : ℝ) + 2 * (k : ℝ)) ≠ 0 := by
      intro h0; exact hpf (by linarith)
    have hden : ((1 : ℝ) - 6 * (n : ℝ) + 2 * (k : ℝ)) * ((k + 1 : ℕ) : ℝ) ≠ 0 :=
      mul_ne_zero h2ne hk1
    rw [pow_succ, pow_succ]
    have hgoal : (n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ k * (catalan (3 * n - k) : ℝ) *
        ((-1 - 3 * (n : ℝ) + (k : ℝ)) * (-(n : ℝ) + (k : ℝ))) =
        (n.choose (k + 1) : ℝ) * ((-1 : ℝ) ^ k * -1) * ((2 : ℝ) ^ k * 2) *
          (catalan (3 * n - (k + 1)) : ℝ) *
          (((1 : ℝ) - 6 * (n : ℝ) + 2 * (k : ℝ)) * ((k + 1 : ℕ) : ℝ)) := by
      have h1 : (n.choose k : ℝ) * (catalan (3 * n - k) : ℝ) *
          ((-1 - 3 * (n : ℝ) + (k : ℝ)) * (-(n : ℝ) + (k : ℝ))) =
          ((3 * (n : ℝ) - (k : ℝ) - 1 + 2) * (catalan (3 * n - k) : ℝ)) *
          (((n : ℝ) - (k : ℝ)) * (n.choose k : ℝ)) := by ring
      have h2 : (n.choose (k + 1) : ℝ) * (-1) * 2 * (catalan (3 * n - (k + 1)) : ℝ) *
          (((1 : ℝ) - 6 * (n : ℝ) + 2 * (k : ℝ)) * ((k + 1 : ℕ) : ℝ)) =
          (2 * (2 * (3 * (n : ℝ) - (k : ℝ) - 1) + 1) * (catalan (3 * n - (k + 1)) : ℝ)) *
          (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) := by ring
      have h3 : (n.choose k : ℝ) * (catalan (3 * n - k) : ℝ) *
          ((-1 - 3 * (n : ℝ) + (k : ℝ)) * (-(n : ℝ) + (k : ℝ))) =
          (n.choose (k + 1) : ℝ) * (-1) * 2 * (catalan (3 * n - (k + 1)) : ℝ) *
          (((1 : ℝ) - 6 * (n : ℝ) + 2 * (k : ℝ)) * ((k + 1 : ℕ) : ℝ)) := by
        rw [h1, h2, hcat, hchoose]
      calc (n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ k * (catalan (3 * n - k) : ℝ) *
            ((-1 - 3 * (n : ℝ) + (k : ℝ)) * (-(n : ℝ) + (k : ℝ)))
          = (-1 : ℝ) ^ k * (2 : ℝ) ^ k * ((n.choose k : ℝ) * (catalan (3 * n - k) : ℝ) *
            ((-1 - 3 * (n : ℝ) + (k : ℝ)) * (-(n : ℝ) + (k : ℝ)))) := by ring
        _ = (-1 : ℝ) ^ k * (2 : ℝ) ^ k * ((n.choose (k + 1) : ℝ) * (-1) * 2 *
            (catalan (3 * n - (k + 1)) : ℝ) *
            (((1 : ℝ) - 6 * (n : ℝ) + 2 * (k : ℝ)) * ((k + 1 : ℕ) : ℝ))) := by rw [h3]
        _ = _ := by ring
    rw [mul_div_assoc', div_eq_iff hden]
    exact hgoal

lemma moment_eq_catalan_gauss (n : ℕ) :
    moment n = (catalan (3 * n) : ℝ) * gauss n := by
  rw [moment_eq_binom_sum, gauss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact (gauss_term_eq n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm

/-! ### Section 2: Trigonometric character orthogonality -/

def Q : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | N + 1, d => (if d = 0 then 0 else Q N (d - 1)) + Q N (d + 1)

def P : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | n + 1, d =>
      P n (d + 3) +
      (if 1 ≤ d then P n (d + 1) else 0) +
      (if 2 ≤ d then P n (d - 1) else 0) +
      (if 3 ≤ d then P n (d - 3) else 0)

lemma Q_eq_zero_of_gt {N d : ℕ} (h : N < d) : Q N d = 0 := by
  induction N generalizing d with
  | zero => simp [Q, show d ≠ 0 by omega]
  | succ N ih =>
    simp only [Q]
    have h1 : Q N (d - 1) = 0 := ih (by omega)
    have h2 : Q N (d + 1) = 0 := ih (by omega)
    split_ifs <;> omega

lemma P_eq_zero_of_gt {n d : ℕ} (h : 3 * n < d) : P n d = 0 := by
  induction n generalizing d with
  | zero => simp [P, show d ≠ 0 by omega]
  | succ n ih =>
    simp only [P]
    have h1 : P n (d + 3) = 0 := ih (by omega)
    have h2 : P n (d + 1) = 0 := ih (by omega)
    have h3 : P n (d - 1) = 0 := ih (by omega)
    have h4 : P n (d - 3) = 0 := ih (by omega)
    split_ifs <;> omega

lemma sin_mul_two_cos (m : ℕ) (θ : ℝ) :
    Real.sin ((m + 1 : ℕ) * θ) * (2 * Real.cos θ) =
      Real.sin ((m + 2 : ℕ) * θ) + Real.sin ((m : ℕ) * θ) := by
  have h1 := Real.sin_add ((m + 1 : ℕ) * θ) θ
  have h2 := Real.sin_sub ((m + 1 : ℕ) * θ) θ
  have ha : ((m + 1 : ℕ) : ℝ) * θ + θ = ((m + 2 : ℕ) : ℝ) * θ := by push_cast; ring
  have hb : ((m + 1 : ℕ) : ℝ) * θ - θ = ((m : ℕ) : ℝ) * θ := by push_cast; ring
  rw [ha] at h1
  rw [hb] at h2
  linarith

lemma Q_trig (N : ℕ) (θ : ℝ) :
    Real.sin θ * (2 * Real.cos θ) ^ N =
      ∑ d ∈ Finset.range (N + 1), (Q N d : ℝ) * Real.sin ((d + 1 : ℕ) * θ) := by
  induction N with
  | zero =>
    simp [Q]
  | succ N ih =>
    rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
    have hstep : ∀ d, (Q N d : ℝ) * Real.sin ((d + 1 : ℕ) * θ) * (2 * Real.cos θ) =
        (Q N d : ℝ) * Real.sin ((d + 2 : ℕ) * θ) + (Q N d : ℝ) * Real.sin ((d : ℕ) * θ) := by
      intro d
      rw [mul_assoc, sin_mul_two_cos, mul_add]
    simp_rw [hstep, Finset.sum_add_distrib]
    have hsum1 : ∑ d ∈ Finset.range (N + 1), (Q N d : ℝ) * Real.sin ((d + 2 : ℕ) * θ) =
        ∑ d ∈ Finset.range (N + 2), (if d = 0 then (0 : ℝ) else (Q N (d - 1) : ℝ)) * Real.sin ((d + 1 : ℕ) * θ) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
    have hsum2 : ∑ d ∈ Finset.range (N + 1), (Q N d : ℝ) * Real.sin ((d : ℕ) * θ) =
        ∑ d ∈ Finset.range (N + 2), (Q N (d + 1) : ℝ) * Real.sin ((d + 1 : ℕ) * θ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, add_zero]
      rw [Finset.sum_range_succ (fun d => (Q N (d + 1) : ℝ) * Real.sin ((d + 1 : ℕ) * θ)) (N + 1)]
      have hz : Q N (N + 2) = 0 := Q_eq_zero_of_gt (by omega)
      rw [Finset.sum_range_succ (fun d => (Q N (d + 1) : ℝ) * Real.sin ((d + 1 : ℕ) * θ)) N]
      have hz2 : Q N (N + 1) = 0 := Q_eq_zero_of_gt (by omega)
      simp [hz, hz2]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Q, Nat.cast_add]
    split_ifs <;> ring

lemma sin_mul_h3 (d : ℕ) (θ : ℝ) :
    Real.sin ((d + 1 : ℕ) * θ) * (2 * Real.cos (3 * θ) + 2 * Real.cos θ) =
      Real.sin ((d + 4 : ℕ) * θ) +
      Real.sin ((d + 2 : ℕ) * θ) +
      (if 1 ≤ d then Real.sin ((d : ℕ) * θ) else 0) +
      (if 3 ≤ d then Real.sin ((d - 2 : ℕ) * θ) else
        if d = 1 then -Real.sin ((1 : ℕ) * θ) else
        if d = 0 then -Real.sin ((2 : ℕ) * θ) else 0) := by
  have h1 := Real.sin_add ((d + 1 : ℕ) * θ) (3 * θ)
  have h2 := Real.sin_sub ((d + 1 : ℕ) * θ) (3 * θ)
  have h3 := Real.sin_add ((d + 1 : ℕ) * θ) θ
  have h4 := Real.sin_sub ((d + 1 : ℕ) * θ) θ
  have ha1 : ((d + 1 : ℕ) : ℝ) * θ + 3 * θ = ((d + 4 : ℕ) : ℝ) * θ := by push_cast; ring
  have ha3 : ((d + 1 : ℕ) : ℝ) * θ + θ = ((d + 2 : ℕ) : ℝ) * θ := by push_cast; ring
  have ha4 : ((d + 1 : ℕ) : ℝ) * θ - θ = ((d : ℕ) : ℝ) * θ := by push_cast; ring
  rw [ha1] at h1; rw [ha3] at h3; rw [ha4] at h4
  have htot : Real.sin ((d + 1 : ℕ) * θ) * (2 * Real.cos (3 * θ) + 2 * Real.cos θ) =
      Real.sin ((d + 4 : ℕ) * θ) + Real.sin ((d + 2 : ℕ) * θ) +
      Real.sin ((d : ℕ) * θ) + Real.sin (((d + 1 : ℕ) : ℝ) * θ - 3 * θ) := by linarith
  rw [htot]
  match d with
  | 0 =>
    have hs : ((0 + 1 : ℕ) : ℝ) * θ - 3 * θ = -(((2 : ℕ) : ℝ) * θ) := by push_cast; ring
    rw [hs, Real.sin_neg]
    simp
  | 1 =>
    have hs : ((1 + 1 : ℕ) : ℝ) * θ - 3 * θ = -(((1 : ℕ) : ℝ) * θ) := by push_cast; ring
    rw [hs, Real.sin_neg]
    simp
  | 2 =>
    have hs : ((2 + 1 : ℕ) : ℝ) * θ - 3 * θ = 0 := by push_cast; ring
    rw [hs, Real.sin_zero]
    simp
  | d + 3 =>
    have hsub : (((d + 3 + 1 : ℕ) : ℝ) * θ - 3 * θ) = ((d + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    simp only [show 1 ≤ d + 3 by omega, show 3 ≤ d + 3 by omega, ↓reduceIte,
      show d + 3 - 2 = d + 1 by omega, hsub]

lemma P_trig (n : ℕ) (θ : ℝ) :
    Real.sin θ * (2 * Real.cos (3 * θ) + 2 * Real.cos θ) ^ n =
      ∑ d ∈ Finset.range (3 * n + 1), (P n d : ℝ) * Real.sin ((d + 1 : ℕ) * θ) := by
  induction n with
  | zero =>
    simp [P]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
    have hmul : ∀ d, (P n d : ℝ) * Real.sin ((d + 1 : ℕ) * θ) * (2 * Real.cos (3 * θ) + 2 * Real.cos θ) =
        (P n d : ℝ) * Real.sin ((d + 4 : ℕ) * θ) +
        (P n d : ℝ) * Real.sin ((d + 2 : ℕ) * θ) +
        (P n d : ℝ) * (if 1 ≤ d then Real.sin ((d : ℕ) * θ) else 0) +
        (P n d : ℝ) * (if 3 ≤ d then Real.sin ((d - 2 : ℕ) * θ) else
          if d = 1 then -Real.sin ((1 : ℕ) * θ) else
          if d = 0 then -Real.sin ((2 : ℕ) * θ) else 0) := by
      intro d; rw [mul_assoc, sin_mul_h3]; ring
    simp_rw [hmul, Finset.sum_add_distrib]
    have hN : 3 * (n + 1) + 1 = 3 * n + 4 := by omega
    rw [hN]
    have s1 : ∑ d ∈ Finset.range (3 * n + 1), (P n d : ℝ) * Real.sin ((d + 4 : ℕ) * θ) =
        ∑ d ∈ Finset.range (3 * n + 4), (if 3 ≤ d then (P n (d - 3) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ) := by
      symm
      rw [show 3 * n + 4 = 3 + (3 * n + 1) by omega, Finset.sum_range_add]
      have h0 : ∑ d ∈ Finset.range 3, (if 3 ≤ d then (P n (d - 3) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have := Finset.mem_range.mp hd
        simp [show ¬ (3 ≤ d) by omega]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [show 3 + d + 1 = d + 4 by omega]
    have s2 : ∑ d ∈ Finset.range (3 * n + 1), (P n d : ℝ) * Real.sin ((d + 2 : ℕ) * θ) =
        ∑ d ∈ Finset.range (3 * n + 4), (if 1 ≤ d then (P n (d - 1) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ) := by
      symm
      rw [show 3 * n + 4 = (1 + (3 * n + 1)) + 2 by omega, Finset.sum_range_add, Finset.sum_range_add]
      have h0 : ∑ d ∈ Finset.range 1, (if 1 ≤ d then (P n (d - 1) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ) = 0 := by
        simp
      have htail : ∑ d ∈ Finset.range 2,
          (if 1 ≤ 1 + (3 * n + 1) + d then (P n (1 + (3 * n + 1) + d - 1) : ℝ) else 0) *
            Real.sin ((1 + (3 * n + 1) + d + 1 : ℕ) * θ) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        have hz : P n (1 + (3 * n + 1) + d - 1) = 0 := P_eq_zero_of_gt (by omega)
        simp [hz]
      rw [h0, zero_add, htail, add_zero]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [show 1 + d + 1 = d + 2 by omega]
    have s3 : ∑ d ∈ Finset.range (3 * n + 1), (P n d : ℝ) * (if 1 ≤ d then Real.sin ((d : ℕ) * θ) else 0) =
        ∑ d ∈ Finset.range (3 * n + 4), (P n (d + 1) : ℝ) * Real.sin ((d + 1 : ℕ) * θ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le.mpr (by omega : 0 < 1), ↓reduceIte, mul_zero, add_zero]
      have hpos : ∀ d, (P n (d + 1) : ℝ) * (if 1 ≤ d + 1 then Real.sin ((d + 1 : ℕ) * θ) else 0) =
          (P n (d + 1) : ℝ) * Real.sin ((d + 1 : ℕ) * θ) := by
        intro d; simp
      simp_rw [hpos]
      symm
      rw [Finset.sum_range_add (n := 3 * n) (m := 4)]
      have htail : ∑ d ∈ Finset.range 4, (P n (3 * n + d + 1) : ℝ) * Real.sin ((3 * n + d + 1 : ℕ) * θ) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        have hz : P n (3 * n + d + 1) = 0 := P_eq_zero_of_gt (by omega)
        simp [hz]
      rw [htail, add_zero]
    have s4 : ∑ d ∈ Finset.range (3 * n + 1),
        (P n d : ℝ) * (if 3 ≤ d then Real.sin ((d - 2 : ℕ) * θ) else
          if d = 1 then -Real.sin ((1 : ℕ) * θ) else
          if d = 0 then -Real.sin ((2 : ℕ) * θ) else 0) =
        (∑ d ∈ Finset.range (3 * n + 4), (P n (d + 3) : ℝ) * Real.sin ((d + 1 : ℕ) * θ)) -
          (P n 1 : ℝ) * Real.sin ((1 : ℕ) * θ) - (P n 0 : ℝ) * Real.sin ((2 : ℕ) * θ) := by
      let g : ℕ → ℝ := fun d =>
        (P n d : ℝ) * (if 3 ≤ d then Real.sin ((d - 2 : ℕ) * θ) else
          if d = 1 then -Real.sin ((1 : ℕ) * θ) else
          if d = 0 then -Real.sin ((2 : ℕ) * θ) else 0)
      change ∑ d ∈ Finset.range (3 * n + 1), g d = _
      have hext : ∑ d ∈ Finset.range (3 * n + 1), g d = ∑ d ∈ Finset.range (3 + (3 * n + 4)), g d := by
        symm
        rw [show 3 + (3 * n + 4) = (3 * n + 1) + 6 by omega, Finset.sum_range_add]
        have htail : ∑ d ∈ Finset.range 6, g (3 * n + 1 + d) = 0 := by
          refine Finset.sum_eq_zero fun d _ => ?_
          have hz : P n (3 * n + 1 + d) = 0 := P_eq_zero_of_gt (by omega)
          simp [g, hz]
        rw [htail, add_zero]
      rw [hext, Finset.sum_range_add]
      have hhead : ∑ d ∈ Finset.range 3, g d =
          -(P n 1 : ℝ) * Real.sin ((1 : ℕ) * θ) - (P n 0 : ℝ) * Real.sin ((2 : ℕ) * θ) := by
        simp [g, Finset.sum_range_succ]; ring
      rw [hhead]
      have hrest : ∑ d ∈ Finset.range (3 * n + 4), g (3 + d) =
          ∑ d ∈ Finset.range (3 * n + 4), (P n (d + 3) : ℝ) * Real.sin ((d + 1 : ℕ) * θ) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        simp [g, Nat.add_comm]
      rw [hrest]; ring
    rw [s1, s2, s3, s4]
    have hcorr :
        (∑ d ∈ Finset.range (3 * n + 4), (if 1 ≤ d then (P n (d - 1) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ)) -
          (P n 0 : ℝ) * Real.sin ((2 : ℕ) * θ) =
        ∑ d ∈ Finset.range (3 * n + 4), (if 2 ≤ d then (P n (d - 1) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ) := by
      have hsub : (∑ d ∈ Finset.range (3 * n + 4),
          (if 1 ≤ d then (P n (d - 1) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ)) -
          (∑ d ∈ Finset.range (3 * n + 4),
          (if 2 ≤ d then (P n (d - 1) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ)) =
          (P n 0 : ℝ) * Real.sin ((2 : ℕ) * θ) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
        · simp
        · intro d _ hd1
          by_cases h0 : d = 0
          · simp [h0]
          · simp [show 1 ≤ d by omega, show 2 ≤ d by omega]
        · intro h; simp at h
      linarith
    have hcorr2 :
        (∑ d ∈ Finset.range (3 * n + 4), (P n (d + 1) : ℝ) * Real.sin ((d + 1 : ℕ) * θ)) -
          (P n 1 : ℝ) * Real.sin ((1 : ℕ) * θ) =
        ∑ d ∈ Finset.range (3 * n + 4), (if 1 ≤ d then (P n (d + 1) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ) := by
      have hsub : (∑ d ∈ Finset.range (3 * n + 4), (P n (d + 1) : ℝ) * Real.sin ((d + 1 : ℕ) * θ)) -
          (∑ d ∈ Finset.range (3 * n + 4), (if 1 ≤ d then (P n (d + 1) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ)) =
          (P n 1 : ℝ) * Real.sin ((1 : ℕ) * θ) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
        · simp
        · intro d _ hd0
          simp [show 1 ≤ d by omega]
        · intro h; simp at h
      linarith
    have hcomb :
        (∑ d ∈ Finset.range (3 * n + 4), (if 3 ≤ d then (P n (d - 3) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ)) +
        (∑ d ∈ Finset.range (3 * n + 4), (if 2 ≤ d then (P n (d - 1) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ)) +
        (∑ d ∈ Finset.range (3 * n + 4), (if 1 ≤ d then (P n (d + 1) : ℝ) else 0) * Real.sin ((d + 1 : ℕ) * θ)) +
        (∑ d ∈ Finset.range (3 * n + 4), (P n (d + 3) : ℝ) * Real.sin ((d + 1 : ℕ) * θ)) =
        ∑ d ∈ Finset.range (3 * n + 4), (P (n + 1) d : ℝ) * Real.sin ((d + 1 : ℕ) * θ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [P, Nat.cast_add]
      split_ifs <;> ring
    linarith

lemma integral_sin_mul_sin_pi (a b : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      Real.sin ((a + 1 : ℕ) * θ) * Real.sin ((b + 1 : ℕ) * θ) =
      if a = b then 1 else 0 := by
  have hcos_int : ∀ m : ℕ, 0 < m → ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) = 0 := by
    intro m hm
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x => Real.sin ((m : ℝ) * x) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ := by
      intro θ _
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have h1 := ((hasDerivAt_id θ).const_mul (m : ℝ)).sin.div_const (m : ℝ)
      have h2 : Real.cos ((m : ℝ) * id θ) * ((m : ℝ) * 1) / (m : ℝ) = Real.cos ((m : ℝ) * θ) := by
        simp [hm']
      rw [h2] at h1
      exact h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [Real.sin_nat_mul_pi]
  have hprod : ∀ θ : ℝ,
      Real.sin ((a + 1 : ℕ) * θ) * Real.sin ((b + 1 : ℕ) * θ) =
      (Real.cos (((a + 1 : ℕ) : ℝ) * θ - ((b + 1 : ℕ) : ℝ) * θ) -
        Real.cos (((a + 1 : ℕ) : ℝ) * θ + ((b + 1 : ℕ) : ℝ) * θ)) / 2 := by
    intro θ
    rw [Real.cos_sub, Real.cos_add]; ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (f := fun θ => Real.cos (((a + 1 : ℕ) : ℝ) * θ - ((b + 1 : ℕ) : ℝ) * θ))
    (g := fun θ => Real.cos (((a + 1 : ℕ) : ℝ) * θ + ((b + 1 : ℕ) : ℝ) * θ))
    ((by fun_prop : Continuous fun θ => Real.cos (((a + 1 : ℕ) : ℝ) * θ - ((b + 1 : ℕ) : ℝ) * θ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ => Real.cos (((a + 1 : ℕ) : ℝ) * θ + ((b + 1 : ℕ) : ℝ) * θ)).intervalIntegrable _ _)]
  have hadd : (fun θ => Real.cos (((a + 1 : ℕ) : ℝ) * θ + ((b + 1 : ℕ) : ℝ) * θ)) =
      (fun θ => Real.cos (((a + b + 2 : ℕ) : ℝ) * θ)) := by
    ext θ; congr 1; push_cast; ring
  rw [hadd, hcos_int (a + b + 2) (by omega), sub_zero]
  by_cases hab : a = b
  · subst hab
    simp [Real.pi_ne_zero]
  · simp only [hab, ↓reduceIte]
    have hsub : ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (((a + 1 : ℕ) : ℝ) * θ - ((b + 1 : ℕ) : ℝ) * θ) = 0 := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have heq : (fun θ => Real.cos (((a + 1 : ℕ) : ℝ) * θ - ((b + 1 : ℕ) : ℝ) * θ)) =
            (fun θ => Real.cos (((b - a : ℕ) : ℝ) * θ)) := by
          ext θ
          rw [← Real.cos_neg]; congr 1; rw [Nat.cast_sub hlt.le]; push_cast; ring
        rw [heq]; exact hcos_int (b - a) (by omega)
      · have heq : (fun θ => Real.cos (((a + 1 : ℕ) : ℝ) * θ - ((b + 1 : ℕ) : ℝ) * θ)) =
            (fun θ => Real.cos (((a - b : ℕ) : ℝ) * θ)) := by
          ext θ; congr 1; rw [Nat.cast_sub hgt.le]; push_cast; ring
        rw [heq]; exact hcos_int (a - b) (by omega)
    rw [hsub]; simp

lemma sum_Q_mul_P_eq_moment (n : ℕ) :
    (∑ d ∈ Finset.range (3 * n + 1), (Q (3 * n) d * P n d : ℝ)) = moment n := by
  have hprod : ∀ θ : ℝ,
      (Real.sin θ * (2 * Real.cos θ) ^ (3 * n)) *
        (Real.sin θ * (2 * Real.cos (3 * θ) + 2 * Real.cos θ) ^ n) =
      Real.sin θ ^ 2 * (64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4) ^ n := by
    intro θ
    have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
      rw [show (3 * θ : ℝ) = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [show 2 * Real.sin θ * Real.cos θ * Real.sin θ = 2 * Real.sin θ ^ 2 * Real.cos θ by ring, hs]
      ring
    have hbase : (2 * Real.cos θ) ^ 3 * (2 * Real.cos (3 * θ) + 2 * Real.cos θ) =
        64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4 := by
      rw [hcos3]; ring
    calc (Real.sin θ * (2 * Real.cos θ) ^ (3 * n)) *
          (Real.sin θ * (2 * Real.cos (3 * θ) + 2 * Real.cos θ) ^ n)
        = Real.sin θ ^ 2 * (((2 * Real.cos θ) ^ 3) ^ n * (2 * Real.cos (3 * θ) + 2 * Real.cos θ) ^ n) := by
          rw [pow_mul]; ring
      _ = Real.sin θ ^ 2 * ((2 * Real.cos θ) ^ 3 * (2 * Real.cos (3 * θ) + 2 * Real.cos θ)) ^ n := by
          rw [← mul_pow]
      _ = Real.sin θ ^ 2 * (64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4) ^ n := by rw [hbase]
  have hsym : ∫ θ in (0 : ℝ)..Real.pi,
      Real.sin θ ^ 2 * (64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4) ^ n =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 * (64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4) ^ n := by
    let g : ℝ → ℝ := fun θ => Real.sin θ ^ 2 * (64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4) ^ n
    have hcont : Continuous g := by fun_prop
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
    have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, g θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
      have hc := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [g, Real.sin_pi_sub, Real.cos_pi_sub]
      ring_nf
    change ∫ θ in (0 : ℝ)..Real.pi, g θ = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ
    rw [hsplit, hrefl]; ring
  rw [moment_eq_trig, show (4 / Real.pi : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ 2 * (64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4) ^ n =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ ^ 2 * (64 * Real.cos θ ^ 6 - 32 * Real.cos θ ^ 4) ^ n by rw [hsym]; ring]
  simp_rw [← hprod, Q_trig, P_trig, Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      rw [Finset.sum_eq_single a]
      · have hre : ∀ θ : ℝ,
            (Q (3 * n) a : ℝ) * Real.sin ((a + 1 : ℕ) * θ) *
              ((P n a : ℝ) * Real.sin ((a + 1 : ℕ) * θ)) =
            ((Q (3 * n) a : ℝ) * (P n a : ℝ)) *
              (Real.sin ((a + 1 : ℕ) * θ) * Real.sin ((a + 1 : ℕ) * θ)) := fun θ => by ring
        simp_rw [hre]
        rw [intervalIntegral.integral_const_mul]
        have h1 : (2 / Real.pi) * ((Q (3 * n) a : ℝ) * (P n a : ℝ) *
            ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((a + 1 : ℕ) * θ) * Real.sin ((a + 1 : ℕ) * θ)) =
            (Q (3 * n) a : ℝ) * (P n a : ℝ) * ((2 / Real.pi) *
            ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((a + 1 : ℕ) * θ) * Real.sin ((a + 1 : ℕ) * θ)) := by ring
        rw [h1, integral_sin_mul_sin_pi]; simp
      · intro b _ hba
        have hre : ∀ θ : ℝ,
            (Q (3 * n) a : ℝ) * Real.sin ((a + 1 : ℕ) * θ) *
              ((P n b : ℝ) * Real.sin ((b + 1 : ℕ) * θ)) =
            ((Q (3 * n) a : ℝ) * (P n b : ℝ)) *
              (Real.sin ((a + 1 : ℕ) * θ) * Real.sin ((b + 1 : ℕ) * θ)) := fun θ => by ring
        simp_rw [hre]
        rw [intervalIntegral.integral_const_mul]
        have h1 : (2 / Real.pi) * ((Q (3 * n) a : ℝ) * (P n b : ℝ) *
            ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((a + 1 : ℕ) * θ) * Real.sin ((b + 1 : ℕ) * θ)) =
            (Q (3 * n) a : ℝ) * (P n b : ℝ) * ((2 / Real.pi) *
            ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((a + 1 : ℕ) * θ) * Real.sin ((b + 1 : ℕ) * θ)) := by ring
        rw [h1, integral_sin_mul_sin_pi, if_neg (Ne.symm hba), mul_zero]
      · intro hna; exact absurd ha hna
    · intro b _; exact (by fun_prop : Continuous fun θ =>
        (Q (3 * n) a : ℝ) * Real.sin ((a + 1 : ℕ) * θ) * ((P n b : ℝ) * Real.sin ((b + 1 : ℕ) * θ))).intervalIntegrable _ _
  · intro a _; exact (by fun_prop : Continuous fun θ =>
      ∑ b ∈ Finset.range (3 * n + 1),
        (Q (3 * n) a : ℝ) * Real.sin ((a + 1 : ℕ) * θ) * ((P n b : ℝ) * Real.sin ((b + 1 : ℕ) * θ))).intervalIntegrable _ _

/-! ### Row-1 bumping and unbumping -/

def bumpRow1 : List ℕ → ℕ → List ℕ × Option ℕ
  | [], x => ([x], none)
  | a :: as, x =>
    if x < a then (x :: as, some a)
    else let p := bumpRow1 as x; (a :: p.1, p.2)

def unbumpRev : List ℕ → ℕ → List ℕ × ℕ
  | [], y => ([], y)
  | a :: as, y =>
    if a < y then (y :: as, a)
    else let p := unbumpRev as y; (a :: p.1, p.2)

def unbumpRow1 (r : List ℕ) (y : ℕ) : List ℕ × ℕ :=
  let p := unbumpRev r.reverse y
  (p.1.reverse, p.2)

lemma bumpRow1_none_iff (r : List ℕ) (x : ℕ) :
    (bumpRow1 r x).2 = none ↔ ∀ a ∈ r, a ≤ x := by
  induction r with
  | nil => simp [bumpRow1]
  | cons a as ih =>
    simp only [bumpRow1]
    split_ifs with h
    · constructor
      · intro hc; simp at hc
      · intro hall; have := hall a (by simp); omega
    · simp only [ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ha => ⟨by omega, ha⟩, fun ⟨_, ha⟩ => ha⟩

lemma bumpRow1_eq_append_of_none {r : List ℕ} {x : ℕ} (h : (bumpRow1 r x).2 = none) :
    (bumpRow1 r x).1 = r ++ [x] := by
  induction r with
  | nil => simp [bumpRow1]
  | cons a as ih =>
    simp only [bumpRow1] at h ⊢
    by_cases hlt : x < a
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h ⊢
      simp only [ih h, List.cons_append]

lemma bumpRow1_some_split {r : List ℕ} {x y : ℕ} (h : (bumpRow1 r x).2 = some y) :
    ∃ p s : List ℕ, r = p ++ y :: s ∧ (∀ a ∈ p, a ≤ x) ∧ x < y ∧
      (bumpRow1 r x).1 = p ++ x :: s := by
  induction r with
  | nil => simp [bumpRow1] at h
  | cons a as ih =>
    simp only [bumpRow1] at h ⊢
    split_ifs at h ⊢ with hlt
    · cases h
      exact ⟨[], as, rfl, by simp, hlt, rfl⟩
    · obtain ⟨p, s, hr, hp, hxy, hr1⟩ := ih h
      refine ⟨a :: p, s, by simp [hr], ?_, hxy, by simp [hr1]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · exact hp b hb'

lemma bumpRow1_of_split {p s : List ℕ} {x y : ℕ} (hp : ∀ a ∈ p, a ≤ x) (hxy : x < y) :
    bumpRow1 (p ++ y :: s) x = (p ++ x :: s, some y) := by
  induction p with
  | nil => simp [bumpRow1, hxy]
  | cons a ps ih =>
    have ha : a ≤ x := hp a (by simp)
    have hps : ∀ b ∈ ps, b ≤ x := fun b hb => hp b (by simp [hb])
    simp only [List.cons_append, bumpRow1, if_neg (show ¬ x < a by omega), ih hps]

lemma unbumpRev_of_split {p s : List ℕ} {x y : ℕ} (hs : ∀ b ∈ s, y ≤ b) (hxy : x < y) :
    unbumpRev (s ++ x :: p) y = (s ++ y :: p, x) := by
  induction s with
  | nil => simp [unbumpRev, hxy]
  | cons b bs ih =>
    have hb : y ≤ b := hs b (by simp)
    have hbs : ∀ c ∈ bs, y ≤ c := fun c hc => hs c (by simp [hc])
    simp only [List.cons_append, unbumpRev, if_neg (show ¬ b < y by omega), ih hbs]

lemma unbumpRow1_of_split {p s : List ℕ} {x y : ℕ} (hs : ∀ b ∈ s, y ≤ b) (hxy : x < y) :
    unbumpRow1 (p ++ x :: s) y = (p ++ y :: s, x) := by
  unfold unbumpRow1
  have hrev : (p ++ x :: s).reverse = s.reverse ++ x :: p.reverse := by simp
  rw [hrev, unbumpRev_of_split (fun b hb => hs b (List.mem_reverse.mp hb)) hxy]
  simp

lemma unbumpRev_split {r : List ℕ} {y : ℕ} (hex : ∃ a ∈ r, a < y) :
    ∃ s p : List ℕ, ∃ x : ℕ, r = s ++ x :: p ∧ (∀ b ∈ s, y ≤ b) ∧ x < y ∧
      unbumpRev r y = (s ++ y :: p, x) := by
  induction r with
  | nil => simp at hex
  | cons a as ih =>
    by_cases hlt : a < y
    · exact ⟨[], as, a, rfl, by simp, hlt, by simp [unbumpRev, hlt]⟩
    · have hex' : ∃ b ∈ as, b < y := by
        obtain ⟨b, hb, hby⟩ := hex
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd hby hlt
        · exact ⟨b, hb', hby⟩
      obtain ⟨s, p, x, has, hs, hxy, hu⟩ := ih hex'
      refine ⟨a :: s, p, x, by simp [has], ?_, hxy, by simp [unbumpRev, hlt, hu]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · exact hs b hb'

lemma unbumpRow1_split {r : List ℕ} {y : ℕ} (hex : ∃ a ∈ r, a < y) :
    ∃ p s : List ℕ, ∃ x : ℕ, r = p ++ x :: s ∧ (∀ b ∈ s, y ≤ b) ∧ x < y ∧
      unbumpRow1 r y = (p ++ y :: s, x) := by
  have hex' : ∃ a ∈ r.reverse, a < y := by
    obtain ⟨a, ha, hay⟩ := hex
    exact ⟨a, List.mem_reverse.mpr ha, hay⟩
  obtain ⟨sr, pr, x, hrev, hs, hxy, hu⟩ := unbumpRev_split hex'
  refine ⟨pr.reverse, sr.reverse, x, ?_, ?_, hxy, ?_⟩
  · have := congrArg List.reverse hrev
    simpa using this
  · intro b hb; exact hs b (List.mem_reverse.mp hb)
  · simp [unbumpRow1, hu]

lemma pairwise_of_bump_none {r : List ℕ} {x : ℕ}
    (hr : r.Pairwise (· ≤ ·)) (h : ∀ a ∈ r, a ≤ x) :
    (r ++ [x]).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  exact ⟨hr, by simp, fun a ha b hb => by simp at hb; subst hb; exact h a ha⟩

lemma pairwise_of_bump_some {p s : List ℕ} {x y : ℕ}
    (hr : (p ++ y :: s).Pairwise (· ≤ ·)) (hp : ∀ a ∈ p, a ≤ x) (hxy : x < y) :
    (p ++ x :: s).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append] at hr ⊢
  obtain ⟨hpw, hys, hps⟩ := hr
  rw [List.pairwise_cons] at hys ⊢
  refine ⟨hpw, ⟨fun b hb => le_trans (le_of_lt hxy) (hys.1 b hb), hys.2⟩, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact hp a ha
  · exact hps a ha b (List.mem_cons_of_mem _ hb')

lemma pairwise_of_unbump {p s : List ℕ} {x y : ℕ}
    (hr : (p ++ x :: s).Pairwise (· ≤ ·)) (hs : ∀ b ∈ s, y ≤ b) (hxy : x < y) :
    (p ++ y :: s).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append] at hr ⊢
  obtain ⟨hpw, hxs, hps⟩ := hr
  rw [List.pairwise_cons] at hxs ⊢
  refine ⟨hpw, ⟨hs, hxs.2⟩, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact le_trans (hps a ha x (by simp)) (le_of_lt hxy)
  · exact hps a ha b (List.mem_cons_of_mem _ hb')

/-! ### 2-Row SSYT, Ballot Paths, and RSK maps -/

def IsSSYT2' (r1 r2 : List ℕ) : Prop :=
  r1.Pairwise (· ≤ ·) ∧ r2.Pairwise (· ≤ ·) ∧ r2.length ≤ r1.length ∧
    ∀ (j : ℕ) (h1 : j < r1.length) (h2 : j < r2.length), r1[j]'h1 < r2[j]'h2

def IsBallot (q : List Bool) : Prop :=
  ∀ m : ℕ, (q.take m).count true ≤ (q.take m).count false

def HasContent (n : ℕ) (w : List ℕ) : Prop :=
  (∀ x ∈ w, x < n) ∧ ∀ a < n, w.count a = 3

def Avoids321 (w : List ℕ) : Prop :=
  ∀ i j k (hi : i < w.length) (hj : j < w.length) (hk : k < w.length),
    i < j → j < k → ¬ (w[j]'hj < w[i]'hi ∧ w[k]'hk < w[j]'hj)

def rskStep (st : List ℕ × List ℕ × List Bool) (x : ℕ) : List ℕ × List ℕ × List Bool :=
  match bumpRow1 st.1 x with
  | (r1', none) => (r1', st.2.1, st.2.2 ++ [false])
  | (r1', some y) => (r1', st.2.1 ++ [y], st.2.2 ++ [true])

def rskRun (w : List ℕ) : List ℕ × List ℕ × List Bool :=
  w.foldl rskStep ([], [], [])

lemma rskRun_nil : rskRun [] = ([], [], []) := rfl

lemma rskRun_append_singleton (w : List ℕ) (x : ℕ) :
    rskRun (w ++ [x]) = rskStep (rskRun w) x := by
  simp [rskRun, List.foldl_append]

def rskUnstep (r1 r2 : List ℕ) (b : Bool) : List ℕ × List ℕ × ℕ :=
  if b then
    let y := r2.getLastD 0
    let p := unbumpRow1 r1 y
    (p.1, r2.dropLast, p.2)
  else
    (r1.dropLast, r2, r1.getLastD 0)

def rskUnrunRev : List ℕ → List ℕ → List Bool → List ℕ
  | _, _, [] => []
  | r1, r2, b :: bs =>
    let u := rskUnstep r1 r2 b
    rskUnrunRev u.1 u.2.1 bs ++ [u.2.2]

def rskUnrun (r1 r2 : List ℕ) (q : List Bool) : List ℕ :=
  rskUnrunRev r1 r2 q.reverse

lemma rskUnrun_nil (r1 r2 : List ℕ) : rskUnrun r1 r2 [] = [] := rfl

lemma rskUnrun_append_singleton (r1 r2 : List ℕ) (q : List Bool) (b : Bool) :
    rskUnrun r1 r2 (q ++ [b]) =
      let u := rskUnstep r1 r2 b
      rskUnrun u.1 u.2.1 q ++ [u.2.2] := by
  simp [rskUnrun, rskUnrunRev]

lemma isBallot_append_iff (q : List Bool) (b : Bool) :
    IsBallot (q ++ [b]) ↔
      IsBallot q ∧ (b = true → q.count true < q.count false) := by
  constructor
  · intro h
    refine ⟨fun m => ?_, fun hb => ?_⟩
    · by_cases hm : m ≤ q.length
      · have htake : (q ++ [b]).take m = q.take m := List.take_append_of_le_length hm
        simpa [htake] using h m
      · have hq1 : q.take m = q := List.take_of_length_le (by omega)
        have hq2 : (q ++ [b]).take q.length = q := by simp
        rw [hq1]
        simpa [hq2] using h q.length
    · subst hb
      have hlen := h (q.length + 1)
      have htake : (q ++ [true]).take (q.length + 1) = q ++ [true] := by simp
      rw [htake, List.count_append, List.count_append] at hlen
      simp at hlen
      omega
  · rintro ⟨hq, hlt⟩ m
    by_cases hm : m ≤ q.length
    · rw [List.take_append_of_le_length hm]
      exact hq m
    · have htake : (q ++ [b]).take m = q ++ [b] := List.take_of_length_le (by simp; omega)
      rw [htake, List.count_append, List.count_append]
      have hqall : q.count true ≤ q.count false := by
        simpa using hq q.length
      cases b
      · simp; omega
      · have := hlt rfl; simp; omega

/-! ### Forward RSK invariants and `Avoids321 → IsSSYT2'` -/

lemma rskRun_basic (w : List ℕ) :
    (rskRun w).1.Pairwise (· ≤ ·) ∧
    (rskRun w).2.2.length = w.length ∧
    (rskRun w).2.2.count false = (rskRun w).1.length ∧
    (rskRun w).2.2.count true = (rskRun w).2.1.length ∧
    ((rskRun w).1 ++ (rskRun w).2.1).Perm w ∧
    (∀ y ∈ (rskRun w).1, ∃ i : ℕ, ∃ hi : i < w.length, w[i]'hi = y) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [rskRun_nil]
  | append_singleton w x ih =>
    obtain ⟨h1pw, hqlen, hqf, hqt, hperm, hmem1⟩ := ih
    rw [rskRun_append_singleton]
    dsimp only [rskStep]
    cases hb : bumpRow1 (rskRun w).1 x with
    | mk r1' opt =>
      cases opt with
      | none =>
        dsimp only
        have hnone : (bumpRow1 (rskRun w).1 x).2 = none := by rw [hb]
        have hr1' : r1' = (rskRun w).1 ++ [x] := by
          have := bumpRow1_eq_append_of_none hnone; rw [hb] at this; exact this
        have hall : ∀ a ∈ (rskRun w).1, a ≤ x := (bumpRow1_none_iff _ _).mp hnone
        subst hr1'
        refine ⟨pairwise_of_bump_none h1pw hall, by simp [hqlen],
          by simp [hqf], by simp [hqt], ?_, ?_⟩
        · have h1 : (((rskRun w).1 ++ [x]) ++ (rskRun w).2.1).Perm
              (((rskRun w).1 ++ (rskRun w).2.1) ++ [x]) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
          exact h1.trans (hperm.append_right [x])
        · intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy1 | rfl
          · obtain ⟨i, hi, hwi⟩ := hmem1 y hy1
            exact ⟨i, by simp; omega, by rw [List.getElem_append_left hi]; exact hwi⟩
          · exact ⟨w.length, by simp, by simp⟩
      | some y =>
        dsimp only
        have hsome : (bumpRow1 (rskRun w).1 x).2 = some y := by rw [hb]
        obtain ⟨p, s, hr1, hp, hxy, hr1'⟩ := bumpRow1_some_split hsome
        rw [hb] at hr1'; dsimp only at hr1'
        subst hr1'
        refine ⟨pairwise_of_bump_some (hr1 ▸ h1pw) hp hxy, by simp [hqlen],
          by simp [hqf, hr1], by simp [hqt], ?_, ?_⟩
        · have hps : ((p ++ x :: s) ++ ((rskRun w).2.1 ++ [y])).Perm
              (((p ++ y :: s) ++ (rskRun w).2.1) ++ [x]) := by
            have h1 : ((p ++ x :: s) ++ ((rskRun w).2.1 ++ [y])).Perm
                (x :: (p ++ s ++ (rskRun w).2.1 ++ [y])) := by
              have ha := List.perm_middle (l₁ := p) (l₂ := s ++ ((rskRun w).2.1 ++ [y])) (a := x)
              simpa only [List.append_assoc, List.cons_append] using ha
            have h2 : (((p ++ y :: s) ++ (rskRun w).2.1) ++ [x]).Perm
                (y :: (p ++ s ++ (rskRun w).2.1 ++ [x])) := by
              have ha := List.perm_middle (l₁ := p) (l₂ := s ++ (rskRun w).2.1 ++ [x]) (a := y)
              simpa only [List.append_assoc, List.cons_append] using ha
            refine h1.trans (List.Perm.trans ?_ h2.symm)
            have h3 : (x :: (p ++ s ++ (rskRun w).2.1 ++ [y])).Perm
                (x :: y :: (p ++ s ++ (rskRun w).2.1)) :=
              List.Perm.cons x List.perm_append_comm
            have h4 : (y :: (p ++ s ++ (rskRun w).2.1 ++ [x])).Perm
                (y :: x :: (p ++ s ++ (rskRun w).2.1)) :=
              List.Perm.cons y List.perm_append_comm
            exact h3.trans ((List.Perm.swap y x _).trans h4.symm)
          rw [← hr1] at hps
          exact hps.trans (hperm.append_right [x])
        · intro u hu
          simp only [List.mem_append, List.mem_cons] at hu
          rcases hu with hup | rfl | hus
          · have hu1 : u ∈ (rskRun w).1 := by rw [hr1]; simp [hup]
            obtain ⟨i, hi, hwi⟩ := hmem1 u hu1
            exact ⟨i, by simp; omega, by rw [List.getElem_append_left hi]; exact hwi⟩
          · exact ⟨w.length, by simp, by simp⟩
          · have hu1 : u ∈ (rskRun w).1 := by rw [hr1]; simp [hus]
            obtain ⟨i, hi, hwi⟩ := hmem1 u hu1
            exact ⟨i, by simp; omega, by rw [List.getElem_append_left hi]; exact hwi⟩

/-- Key 2-row invariant linking `Avoids321` to row 2 being weakly increasing and column-strict. -/
lemma rskRun_forward_inv (w : List ℕ) (hav : Avoids321 w) :
    IsSSYT2' (rskRun w).1 (rskRun w).2.1 ∧
    IsBallot (rskRun w).2.2 ∧
    (∀ z ∈ (rskRun w).2.1,
      ∃ r s : ℕ, ∃ hr : r < w.length, ∃ hs : s < w.length, r < s ∧
        w[r]'hr = z ∧ w[s]'hs < z ∧
        ∀ y ∈ (rskRun w).1, y < z →
          y ≤ w[s]'hs ∨ ∃ j : ℕ, ∃ hj : j < w.length, s < j ∧ w[j]'hj = y) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨⟨by simp [rskRun_nil], by simp [rskRun_nil], by simp [rskRun_nil], by simp [rskRun_nil]⟩,
      fun m => by simp [rskRun_nil], by simp [rskRun_nil]⟩
  | append_singleton w x ih =>
    have hav_w : Avoids321 w := by
      intro i j k hi hj hk hij hjk
      have := hav i j k (by simp; omega) (by simp; omega) (by simp; omega) hij hjk
      rwa [List.getElem_append_left hi, List.getElem_append_left hj, List.getElem_append_left hk] at this
    obtain ⟨⟨h1pw, h2pw, hlen, hcol⟩, hbal, hinv⟩ := ih hav_w
    have hbas := rskRun_basic w
    rw [rskRun_append_singleton]
    dsimp only [rskStep]
    cases hb : bumpRow1 (rskRun w).1 x with
    | mk r1' opt =>
      cases opt with
      | none =>
        dsimp only
        have hnone : (bumpRow1 (rskRun w).1 x).2 = none := by rw [hb]
        have hr1' : r1' = (rskRun w).1 ++ [x] := by
          have := bumpRow1_eq_append_of_none hnone; rw [hb] at this; exact this
        have hall : ∀ a ∈ (rskRun w).1, a ≤ x := (bumpRow1_none_iff _ _).mp hnone
        subst hr1'
        refine ⟨⟨pairwise_of_bump_none h1pw hall, h2pw, by simp; omega, ?_⟩, ?_, ?_⟩
        · intro j hj1 hj2
          have hj1' : j < (rskRun w).1.length := lt_of_lt_of_le hj2 hlen
          rw [List.getElem_append_left hj1']
          exact hcol j hj1' hj2
        · rw [isBallot_append_iff]; exact ⟨hbal, by simp⟩
        · intro z hz
          obtain ⟨r, s, hr, hs, hrs, hwr, hws, htail⟩ := hinv z hz
          refine ⟨r, s, by simp; omega, by simp; omega, hrs,
            by rw [List.getElem_append_left hr]; exact hwr,
            by rw [List.getElem_append_left hs]; exact hws, ?_⟩
          intro y hy hyz
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy1 | rfl
          · rcases htail y hy1 hyz with hle | ⟨j, hj, hsj, hwj⟩
            · left; rw [List.getElem_append_left hs]; exact hle
            · right; exact ⟨j, by simp; omega, hsj, by rw [List.getElem_append_left hj]; exact hwj⟩
          · right; exact ⟨w.length, by simp, hs, by simp⟩
      | some y =>
        dsimp only
        have hsome : (bumpRow1 (rskRun w).1 x).2 = some y := by rw [hb]
        obtain ⟨p, s, hr1, hp, hxy, hr1'⟩ := bumpRow1_some_split hsome
        rw [hb] at hr1'; dsimp only at hr1'
        subst hr1'
        have hzy : ∀ z ∈ (rskRun w).2.1, z ≤ y := by
          intro z hz
          by_contra! hyz
          obtain ⟨r, s0, hr, hs0, hrs0, hwr, hws0, htail⟩ := hinv z hz
          have hy1 : y ∈ (rskRun w).1 := by rw [hr1]; simp
          rcases htail y hy1 hyz with hle | ⟨j, hj, hsj, hwj⟩
          · have hbad := hav r s0 w.length (by simp; omega) (by simp; omega) (by simp) hrs0 hs0
            rw [List.getElem_append_left hr, List.getElem_append_left hs0,
                List.getElem_append_right (le_refl _)] at hbad
            simp only [Nat.sub_self, List.getElem_singleton] at hbad
            exact hbad ⟨by omega, by omega⟩
          · have hbad := hav r j w.length (by simp; omega) (by simp; omega) (by simp)
              (lt_trans hrs0 hsj) hj
            rw [List.getElem_append_left hr, List.getElem_append_left hj,
                List.getElem_append_right (le_refl _)] at hbad
            simp only [Nat.sub_self, List.getElem_singleton] at hbad
            exact hbad ⟨by omega, by omega⟩
        have hr2_le_p : (rskRun w).2.1.length ≤ p.length := by
          by_contra! hlt
          have h1 : p.length < (rskRun w).1.length := by rw [hr1]; simp
          have hcol_p := hcol p.length h1 hlt
          have hr1_p : (rskRun w).1[p.length]'h1 = y := by
            simp [hr1]
          have hz_mem : (rskRun w).2.1[p.length]'hlt ∈ (rskRun w).2.1 := List.getElem_mem _
          have hle := hzy _ hz_mem
          omega
        have hlen' : ((rskRun w).2.1 ++ [y]).length ≤ (p ++ x :: s).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        refine ⟨⟨pairwise_of_bump_some (hr1 ▸ h1pw) hp hxy,
            pairwise_of_bump_none h2pw hzy, hlen', ?_⟩, ?_, ?_⟩
        · intro j hj1 hj2
          simp only [List.length_append, List.length_singleton] at hj2
          by_cases hjlt : j < (rskRun w).2.1.length
          · rw [List.getElem_append_left hjlt]
            have hjp : j < p.length := lt_of_lt_of_le hjlt hr2_le_p
            have hj1_old : j < (rskRun w).1.length := lt_of_lt_of_le hjlt hlen
            have hcol_j := hcol j hj1_old hjlt
            have heq1 : (p ++ x :: s)[j]'hj1 = p[j]'hjp := List.getElem_append_left hjp
            have heq2 : (rskRun w).1[j]'hj1_old = p[j]'hjp := by
              simp only [hr1]; exact List.getElem_append_left hjp
            omega
          · have hjeq : j = (rskRun w).2.1.length := by omega
            subst hjeq
            rw [List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self, List.getElem_singleton]
            by_cases hltp : (rskRun w).2.1.length < p.length
            · rw [List.getElem_append_left hltp]
              exact lt_of_le_of_lt (hp _ (List.getElem_mem hltp)) hxy
            · have heqp : (rskRun w).2.1.length = p.length := by omega
              simp [heqp, hxy]
        · rw [isBallot_append_iff]
          refine ⟨hbal, fun _ => ?_⟩
          rw [hbas.2.2.1, hbas.2.2.2.1, hr1]
          simp only [List.length_append, List.length_cons]
          omega
        · intro z hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz2 | hzy_eq
          · obtain ⟨r, s0, hr, hs0, hrs0, hwr, hws0, htail⟩ := hinv z hz2
            refine ⟨r, s0, by simp; omega, by simp; omega, hrs0,
              by rw [List.getElem_append_left hr]; exact hwr,
              by rw [List.getElem_append_left hs0]; exact hws0, ?_⟩
            intro u hu huz
            simp only [List.mem_append, List.mem_cons] at hu
            rcases hu with hup | rfl | hus
            · have hu1 : u ∈ (rskRun w).1 := by rw [hr1]; simp [hup]
              rcases htail u hu1 huz with hle | ⟨j, hj, hsj, hwj⟩
              · left; rw [List.getElem_append_left hs0]; exact hle
              · right; exact ⟨j, by simp; omega, hsj, by rw [List.getElem_append_left hj]; exact hwj⟩
            · right; exact ⟨w.length, by simp, hs0, by simp⟩
            · have hu1 : u ∈ (rskRun w).1 := by rw [hr1]; simp [hus]
              rcases htail u hu1 huz with hle | ⟨j, hj, hsj, hwj⟩
              · left; rw [List.getElem_append_left hs0]; exact hle
              · right; exact ⟨j, by simp; omega, hsj, by rw [List.getElem_append_left hj]; exact hwj⟩
          · subst z
            have hy1 : y ∈ (rskRun w).1 := by rw [hr1]; simp
            obtain ⟨r, hr, hwr⟩ := hbas.2.2.2.2.2 y hy1
            refine ⟨r, w.length, by simp; omega, by simp, hr,
              by rw [List.getElem_append_left hr]; exact hwr,
              by simp [hxy], ?_⟩
            intro u hu huy
            left
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
            simp only [List.mem_append, List.mem_cons] at hu
            rcases hu with hup | hux | hus
            · exact hp u hup
            · rw [hux]
            · have hpw : (p ++ y :: s).Pairwise (· ≤ ·) := hr1 ▸ h1pw
              rw [List.pairwise_append, List.pairwise_cons] at hpw
              have := hpw.2.1.1 u hus
              omega

/-! ### Converse: `r2` weakly increasing implies `Avoids321` -/

lemma rskRun_contains_le_or_r2 (w : List ℕ) (a : ℕ) (ha : a < w.length) :
    (w[a]'ha ∈ (rskRun w).1) ∨ (w[a]'ha ∈ (rskRun w).2.1) := by
  have hperm := (rskRun_basic w).2.2.2.2.1
  have hmem : w[a]'ha ∈ (rskRun w).1 ++ (rskRun w).2.1 := hperm.mem_iff.mpr (List.getElem_mem ha)
  exact List.mem_append.mp hmem

lemma rskRun_prefix_r2_sub (w v : List ℕ) :
    ∃ suf : List ℕ, (rskRun (w ++ v)).2.1 = (rskRun w).2.1 ++ suf := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton v x ih =>
    obtain ⟨suf, hsuf⟩ := ih
    rw [← List.append_assoc, rskRun_append_singleton]
    dsimp only [rskStep]
    cases bumpRow1 (rskRun (w ++ v)).1 x with
    | mk r1' opt =>
      cases opt with
      | none => dsimp only; exact ⟨suf, hsuf⟩
      | some y => dsimp only; exact ⟨suf ++ [y], by rw [hsuf, List.append_assoc]⟩

lemma rskRun_r2_pairwise_implies_avoids321 (w : List ℕ)
    (h2pw : (rskRun w).2.1.Pairwise (· ≤ ·)) : Avoids321 w := by
  intro i j k hi hj hk hij hjk ⟨hji, hkj⟩
  -- Split w at j + 1 and k!
  have htake_j : w = w.take (j + 1) ++ w.drop (j + 1) := (List.take_append_drop (j + 1) w).symm
  -- Step 1: After processing w.take (j + 1), there is z ∈ r2 with w[j] < z!
  have hz_after_j : ∃ z ∈ (rskRun (w.take (j + 1))).2.1, w[j]'hj < z := by
    have htj : w.take (j + 1) = w.take j ++ [w[j]'hj] := List.take_succ_eq_append_getElem hj
    rw [htj, rskRun_append_singleton]
    have hi_j : i < (w.take j).length := by simp; omega
    have hwi : (w.take j)[i]'hi_j = w[i]'hi := by simp
    rcases rskRun_contains_le_or_r2 (w.take j) i hi_j with hin1 | hin2
    · rw [hwi] at hin1
      dsimp only [rskStep]
      cases hb : bumpRow1 (rskRun (w.take j)).1 (w[j]'hj) with
      | mk r1' opt =>
        cases opt with
        | none =>
          have hall := (bumpRow1_none_iff _ _).mp (by rw [hb])
          have := hall (w[i]'hi) hin1
          omega
        | some y =>
          have hsome : (bumpRow1 (rskRun (w.take j)).1 (w[j]'hj)).2 = some y := by rw [hb]
          obtain ⟨_, _, _, _, hxy, _⟩ := bumpRow1_some_split hsome
          exact ⟨y, by simp, hxy⟩
    · rw [hwi] at hin2
      dsimp only [rskStep]
      cases bumpRow1 (rskRun (w.take j)).1 (w[j]'hj) with
      | mk r1' opt =>
        cases opt with
        | none => exact ⟨w[i]'hi, hin2, hji⟩
        | some y => exact ⟨w[i]'hi, by simp [hin2], hji⟩
  obtain ⟨z, hz_mem, hwjz⟩ := hz_after_j
  -- Step 2: Check whether w[j] is still in r1 at w.take k, or was bumped into r2 between j+1 and k!
  have htk : w.take k = w.take (j + 1) ++ (w.take k).drop (j + 1) := by
    have h1 := List.take_append_drop (j + 1) (w.take k)
    rw [List.take_take, Nat.min_eq_left (by omega)] at h1
    exact h1.symm
  have hwk_drop : w = w.take (k + 1) ++ w.drop (k + 1) := (List.take_append_drop (k + 1) w).symm
  have htk1 : w.take (k + 1) = w.take k ++ [w[k]'hk] := List.take_succ_eq_append_getElem hk
  -- Any pairwise violation in r2 of w.take (k + 1) contradicts h2pw (since r2(w.take(k+1)) is a prefix of r2(w))!
  obtain ⟨suf_end, hsuf_end⟩ := rskRun_prefix_r2_sub (w.take (k + 1)) (w.drop (k + 1))
  rw [← hwk_drop] at hsuf_end
  have h2pw_k1 : (rskRun (w.take (k + 1))).2.1.Pairwise (· ≤ ·) := by
    rw [hsuf_end, List.pairwise_append] at h2pw
    exact h2pw.1
  -- Also r2(w.take(j+1)) is a prefix of r2(w.take k)!
  obtain ⟨suf_mid, hsuf_mid⟩ := rskRun_prefix_r2_sub (w.take (j + 1)) ((w.take k).drop (j + 1))
  rw [← htk] at hsuf_mid
  -- Does w[j] stay in r1 at w.take k?
  by_cases hj_in_r1 : w[j]'hj ∈ (rskRun (w.take k)).1
  · -- At step k, w[k] < w[j] ∈ r1(w.take k), so w[k] bumps some y ≤ w[j] < z!
    rw [htk1, rskRun_append_singleton] at h2pw_k1
    dsimp only [rskStep] at h2pw_k1
    cases hb : bumpRow1 (rskRun (w.take k)).1 (w[k]'hk) with
    | mk r1' opt =>
      cases opt with
      | none =>
        have hall := (bumpRow1_none_iff _ _).mp (by rw [hb])
        have := hall (w[j]'hj) hj_in_r1
        omega
      | some y =>
        rw [hb] at h2pw_k1
        dsimp only at h2pw_k1
        have hsome : (bumpRow1 (rskRun (w.take k)).1 (w[k]'hk)).2 = some y := by rw [hb]
        obtain ⟨p, s, hr1, hp, hky, _⟩ := bumpRow1_some_split hsome
        have h1pw := (rskRun_basic (w.take k)).1
        -- Show y ≤ w[j] (since w[j] ∈ p ++ y :: s and w[j] > w[k], so w[j] ∉ p!)
        have hy_le_wj : y ≤ w[j]'hj := by
          rw [hr1] at hj_in_r1 h1pw
          simp only [List.mem_append, List.mem_cons] at hj_in_r1
          rcases hj_in_r1 with hjp | rfl | hjs
          · have := hp _ hjp; omega
          · exact le_refl _
          · rw [List.pairwise_append, List.pairwise_cons] at h1pw
            exact h1pw.2.1.1 _ hjs
        -- Now z ∈ (rskRun (w.take k)).2.1 and y is appended after it, violating h2pw_k1!
        rw [List.pairwise_append] at h2pw_k1
        have hz_k : z ∈ (rskRun (w.take k)).2.1 := by rw [hsuf_mid]; simp [hz_mem]
        have hzy := h2pw_k1.2.2 z hz_k y (by simp)
        omega
  · -- w[j] was NOT in r1(w.take k), so it must be in suf_mid (bumped AFTER j+1)!
    -- Wait: at w.take (j+1), w[j] WAS in r1(w.take (j+1))!
    have hj_in_r1_j1 : w[j]'hj ∈ (rskRun (w.take (j + 1))).1 := by
      have htj : w.take (j + 1) = w.take j ++ [w[j]'hj] := List.take_succ_eq_append_getElem hj
      rw [htj, rskRun_append_singleton]
      dsimp only [rskStep]
      cases hb : bumpRow1 (rskRun (w.take j)).1 (w[j]'hj) with
      | mk r1' opt =>
        cases opt with
        | none =>
          have := bumpRow1_eq_append_of_none (by rw [hb]); rw [hb] at this; subst this; simp
        | some y =>
          obtain ⟨p, s, _, _, _, hr1'⟩ := bumpRow1_some_split (by rw [hb])
          rw [hb] at hr1'; dsimp only at hr1'; subst hr1'; simp
    -- Compare counts of w[j] in (r1 ++ r2) at w.take(j+1) vs w.take k:
    -- Since w[j] ∈ r1(w.take(j+1)) and w[j] ∉ r1(w.take k), count of w[j] in r2 strictly increased, so w[j] ∈ suf_mid!
    have hj_in_suf : w[j]'hj ∈ suf_mid := by
      have hperm1 := (rskRun_basic (w.take (j + 1))).2.2.2.2.1
      have hperm2 := (rskRun_basic (w.take k)).2.2.2.2.1
      have hc1 : ((rskRun (w.take (j + 1))).1 ++ (rskRun (w.take (j + 1))).2.1).count (w[j]'hj) =
          (w.take (j + 1)).count (w[j]'hj) := hperm1.count_eq (w[j]'hj)
      have hc2 : ((rskRun (w.take k)).1 ++ (rskRun (w.take k)).2.1).count (w[j]'hj) =
          (w.take k).count (w[j]'hj) := hperm2.count_eq (w[j]'hj)
      have hle_w : (w.take (j + 1)).count (w[j]'hj) ≤ (w.take k).count (w[j]'hj) := by
        rw [htk, List.count_append]; omega
      rw [List.count_append] at hc1 hc2
      rw [hsuf_mid, List.count_append] at hc2
      have hpos1 : 0 < (rskRun (w.take (j + 1))).1.count (w[j]'hj) :=
        List.count_pos_iff.mpr hj_in_r1_j1
      have hzero2 : (rskRun (w.take k)).1.count (w[j]'hj) = 0 :=
        List.count_eq_zero.mpr hj_in_r1
      have hpos_suf : 0 < suf_mid.count (w[j]'hj) := by omega
      exact List.count_pos_iff.mp hpos_suf
    -- Now z ∈ r2(w.take(j+1)) and w[j] ∈ suf_mid, violating pairwise of r2(w.take k)!
    obtain ⟨suf_k, hsuf_k⟩ := rskRun_prefix_r2_sub (w.take k) [w[k]'hk]
    rw [← htk1] at hsuf_k
    have h2pw_k : (rskRun (w.take k)).2.1.Pairwise (· ≤ ·) := by
      rw [hsuf_k, List.pairwise_append] at h2pw_k1
      exact h2pw_k1.1
    rw [hsuf_mid, List.pairwise_append] at h2pw_k
    have := h2pw_k.2.2 z hz_mem (w[j]'hj) hj_in_suf
    omega

/-! ### Round-trip bijectivity of `rskRun` and `rskUnrun` -/

private lemma getLastD_append_singleton {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getLastD d = a := by simp

lemma rskUnstep_rskStep {r1 r2 : List ℕ} {q : List Bool} {x : ℕ}
    (h1pw : r1.Pairwise (· ≤ ·)) :
    let st := rskStep (r1, r2, q) x
    rskUnstep st.1 st.2.1 (st.2.2.getLastD false) = (r1, r2, x) := by
  dsimp only [rskStep]
  cases hb : bumpRow1 r1 x with
  | mk r1' opt =>
    cases opt with
    | none =>
      dsimp only
      have hr1' : r1' = r1 ++ [x] := by
        have := bumpRow1_eq_append_of_none (by rw [hb]); rw [hb] at this; exact this
      subst hr1'
      simp [rskUnstep]
    | some y =>
      dsimp only
      obtain ⟨p, s, hr1, hp, hxy, hr1'⟩ := bumpRow1_some_split (by rw [hb])
      rw [hb] at hr1'; dsimp only at hr1'
      subst hr1'
      have hs : ∀ b ∈ s, y ≤ b := by
        rw [hr1, List.pairwise_append, List.pairwise_cons] at h1pw
        exact h1pw.2.1.1
      simp only [getLastD_append_singleton, rskUnstep, ↓reduceIte, List.dropLast_concat]
      rw [unbumpRow1_of_split hs hxy, ← hr1]

lemma rskUnrun_rskRun (w : List ℕ) :
    let st := rskRun w
    rskUnrun st.1 st.2.1 st.2.2 = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    have h1pw := (rskRun_basic w).1
    rw [rskRun_append_singleton]
    have hstep := rskUnstep_rskStep (r2 := (rskRun w).2.1) (q := (rskRun w).2.2) (x := x) h1pw
    dsimp only [rskStep] at hstep ⊢
    cases hb : bumpRow1 (rskRun w).1 x with
    | mk r1' opt =>
      rw [hb] at hstep
      cases opt with
      | none =>
        dsimp only at hstep ⊢
        rw [getLastD_append_singleton] at hstep
        simp only [rskUnrun_append_singleton]
        rw [hstep]
        simpa using ih
      | some y =>
        dsimp only at hstep ⊢
        rw [getLastD_append_singleton] at hstep
        simp only [rskUnrun_append_singleton]
        rw [hstep]
        simpa using ih

lemma rskStep_rskUnstep {r1 r2 : List ℕ} {q : List Bool} {b : Bool}
    (hssyt : IsSSYT2' r1 r2) (hbal : IsBallot (q ++ [b]))
    (hqf : (q ++ [b]).count false = r1.length)
    (hqt : (q ++ [b]).count true = r2.length) :
    let u := rskUnstep r1 r2 b
    IsSSYT2' u.1 u.2.1 ∧ IsBallot q ∧
      q.count false = u.1.length ∧ q.count true = u.2.1.length ∧
      rskStep (u.1, u.2.1, q) u.2.2 = (r1, r2, q ++ [b]) := by
  obtain ⟨h1pw, h2pw, hlen, hcol⟩ := hssyt
  rw [isBallot_append_iff] at hbal
  cases b with
  | false =>
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at hqf hqt
    have hr1_ne : r1 ≠ [] := by intro h; simp [h] at hqf
    obtain ⟨r1', x, rfl⟩ : ∃ r1' x, r1 = r1' ++ [x] :=
      ⟨r1.dropLast, r1.getLast hr1_ne, (List.dropLast_append_getLast hr1_ne).symm⟩
    have hlast : (r1' ++ [x]).getLastD 0 = x := by simp
    have h1pw' : r1'.Pairwise (· ≤ ·) ∧ ∀ a ∈ r1', a ≤ x := by
      rw [List.pairwise_append] at h1pw
      exact ⟨h1pw.1, fun a ha => h1pw.2.2 a ha x (by simp)⟩
    have hq_bal : q.count true ≤ q.count false := by simpa using hbal.1 q.length
    have hlen' : r2.length ≤ r1'.length := by simp at hqf hqt; omega
    have hnone : bumpRow1 r1' x = (r1' ++ [x], none) := by
      have h2 := (bumpRow1_none_iff r1' x).mpr h1pw'.2
      have h1 := bumpRow1_eq_append_of_none h2
      exact Prod.ext h1 h2
    simp only [rskUnstep, Bool.false_eq_true, ↓reduceIte, List.dropLast_concat, hlast]
    refine ⟨⟨h1pw'.1, h2pw, hlen', ?_⟩, hbal.1, by simp at hqf; omega, by simp at hqt; omega, ?_⟩
    · intro j hj1 hj2
      have hj1_old : j < (r1' ++ [x]).length := by simp; omega
      have := hcol j hj1_old hj2
      rwa [List.getElem_append_left hj1] at this
    · simp [rskStep, hnone]
  | true =>
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at hqf hqt
    have hr2_ne : r2 ≠ [] := by intro h; simp [h] at hqt
    obtain ⟨r2', y, rfl⟩ : ∃ r2' y, r2 = r2' ++ [y] :=
      ⟨r2.dropLast, r2.getLast hr2_ne, (List.dropLast_append_getLast hr2_ne).symm⟩
    have hlast : (r2' ++ [y]).getLastD 0 = y := by simp
    have hr2'_lt : r2'.length < r1.length := by simp at hlen; omega
    have hcol_last : r1[r2'.length]'hr2'_lt < y := by
      have := hcol r2'.length hr2'_lt (by simp)
      simpa using this
    have hex : ∃ a ∈ r1, a < y := ⟨r1[r2'.length]'hr2'_lt, List.getElem_mem hr2'_lt, hcol_last⟩
    obtain ⟨p, s, x, hr1, hs, hxy, hunb⟩ := unbumpRow1_split hex
    have hp : ∀ a ∈ p, a ≤ x := by
      rw [hr1, List.pairwise_append] at h1pw
      exact fun a ha => h1pw.2.2 a ha x (by simp)
    have hr2'_le_p : r2'.length ≤ p.length := by
      by_contra! hlt
      have hge : y ≤ r1[r2'.length]'hr2'_lt := by
        have hmem : r1[r2'.length]'hr2'_lt ∈ s := by
          have heq : r1[r2'.length]'hr2'_lt = (p ++ x :: s)[r2'.length]'(by rw [← hr1]; exact hr2'_lt) := by
            simp [hr1]
          rw [heq, List.getElem_append_right (by omega)]
          have hk : r2'.length - p.length - 1 < s.length := by
            rw [hr1] at hr2'_lt; simp at hr2'_lt; omega
          have hget : (x :: s)[r2'.length - p.length]'(by rw [hr1] at hr2'_lt; simp at hr2'_lt ⊢; omega) =
              s[r2'.length - p.length - 1]'hk := by
            have h1 : (x :: s)[(r2'.length - p.length - 1) + 1]'(by simp; omega) =
                s[r2'.length - p.length - 1]'hk := rfl
            rw [← h1]; congr 1; omega
          rw [hget]
          exact List.getElem_mem hk
        exact hs _ hmem
      omega
    have h2pw' : r2'.Pairwise (· ≤ ·) := by
      rw [List.pairwise_append] at h2pw; exact h2pw.1
    simp only [rskUnstep, ↓reduceIte, hlast, hunb, List.dropLast_concat]
    refine ⟨⟨pairwise_of_unbump (hr1 ▸ h1pw) hs hxy, h2pw', by rw [hr1] at hlen; simp at hlen ⊢; omega, ?_⟩,
      hbal.1, by rw [hr1] at hqf; simp at hqf ⊢; omega, by simp at hqt; omega, ?_⟩
    · intro j hj1 hj2
      have hjp : j < p.length := lt_of_lt_of_le hj2 hr2'_le_p
      have hj1_old : j < r1.length := by rw [hr1]; simp; omega
      have hcol_j := hcol j hj1_old (by simp; omega)
      rw [List.getElem_append_left hj2] at hcol_j
      have heq1 : (p ++ y :: s)[j]'hj1 = p[j]'hjp := List.getElem_append_left hjp
      have heq2 : r1[j]'hj1_old = p[j]'hjp := by simp only [hr1]; exact List.getElem_append_left hjp
      omega
    · simp only [rskStep, bumpRow1_of_split hp hxy, ← hr1]

lemma rskRun_rskUnrun (r1 r2 : List ℕ) (q : List Bool)
    (hssyt : IsSSYT2' r1 r2) (hbal : IsBallot q)
    (hqf : q.count false = r1.length) (hqt : q.count true = r2.length) :
    rskRun (rskUnrun r1 r2 q) = (r1, r2, q) := by
  induction q using List.reverseRecOn generalizing r1 r2 with
  | nil =>
    have hr1 : r1 = [] := List.eq_nil_of_length_eq_zero (by simpa using hqf.symm)
    have hr2 : r2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hqt.symm)
    subst hr1; subst hr2
    rfl
  | append_singleton q b ih =>
    obtain ⟨hssyt', hbal', hqf', hqt', hstep⟩ := rskStep_rskUnstep hssyt hbal hqf hqt
    rw [rskUnrun_append_singleton, rskRun_append_singleton]
    rw [ih _ _ hssyt' hbal' hqf' hqt']
    exact hstep

/-! ### Explicit Finsets for Ballot Paths and 2-Row SSYTs -/

def ballotFinset : ℕ → ℕ → Finset (List Bool)
  | 0, d => if d = 0 then {[]} else ∅
  | N + 1, d =>
    (if d = 0 then ∅ else (ballotFinset N (d - 1)).image (· ++ [false])) ∪
    (ballotFinset N (d + 1)).image (· ++ [true])

lemma mem_ballotFinset (N d : ℕ) (q : List Bool) :
    q ∈ ballotFinset N d ↔
      q.length = N ∧ IsBallot q ∧ q.count false = q.count true + d := by
  induction N generalizing d q with
  | zero =>
    simp only [ballotFinset]
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte, mem_singleton, Nat.add_zero]
      constructor
      · rintro rfl; exact ⟨rfl, fun _ => by simp, rfl⟩
      · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    · simp only [hd, ↓reduceIte, notMem_empty, false_iff]
      rintro ⟨hlen, _, hcnt⟩
      have hq := List.eq_nil_of_length_eq_zero hlen
      subst hq; simp at hcnt; omega
  | succ N ih =>
    simp only [ballotFinset, mem_union, mem_image]
    constructor
    · rintro (h1 | ⟨q', hq', rfl⟩)
      · split_ifs at h1 with hd
        · simp at h1
        · obtain ⟨q', hq', rfl⟩ := mem_image.mp h1
          obtain ⟨hlen, hbal, hcnt⟩ := (ih (d - 1) q').mp hq'
          refine ⟨by simp [hlen], (isBallot_append_iff _ _).mpr ⟨hbal, by simp⟩, ?_⟩
          simp; omega
      · obtain ⟨hlen, hbal, hcnt⟩ := (ih (d + 1) q').mp hq'
        refine ⟨by simp [hlen], (isBallot_append_iff _ _).mpr ⟨hbal, fun _ => by omega⟩, ?_⟩
        simp; omega
    · rintro ⟨hlen, hbal, hcnt⟩
      have hne : q ≠ [] := by intro h; simp [h] at hlen
      obtain ⟨q', b, rfl⟩ : ∃ q' b, q = q' ++ [b] :=
        ⟨q.dropLast, q.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      rw [isBallot_append_iff] at hbal
      cases b with
      | false =>
        left
        have hq'le : q'.count true ≤ q'.count false := by simpa using hbal.1 q'.length
        have hd : d ≠ 0 := by simp at hcnt; omega
        rw [if_neg hd, mem_image]
        refine ⟨q', (ih (d - 1) q').mpr ⟨by simp at hlen; omega, hbal.1, by simp at hcnt; omega⟩, rfl⟩
      | true =>
        right
        refine ⟨q', (ih (d + 1) q').mpr ⟨by simp at hlen; omega, hbal.1, by simp at hcnt; omega⟩, rfl⟩

lemma card_ballotFinset (N d : ℕ) : (ballotFinset N d).card = Q N d := by
  induction N generalizing d with
  | zero =>
    simp only [ballotFinset, Q]; split_ifs <;> simp
  | succ N ih =>
    simp only [ballotFinset, Q]
    have hdisj : Disjoint
        (if d = 0 then (∅ : Finset (List Bool)) else (ballotFinset N (d - 1)).image (· ++ [false]))
        ((ballotFinset N (d + 1)).image (· ++ [true])) := by
      split_ifs
      · exact Finset.disjoint_empty_left _
      · rw [Finset.disjoint_left]
        intro q h1 h2
        obtain ⟨a, _, rfl⟩ := mem_image.mp h1
        obtain ⟨b, _, hab⟩ := mem_image.mp h2
        have := congrArg (fun l => l.getLastD false) hab
        simp at this
    rw [Finset.card_union_of_disjoint hdisj]
    have hinj1 : Function.Injective (fun l : List Bool => l ++ [false]) :=
      fun a b h => (List.append_cancel_right_eq _ _ _).mp h
    have hinj2 : Function.Injective (fun l : List Bool => l ++ [true]) :=
      fun a b h => (List.append_cancel_right_eq _ _ _).mp h
    rw [Finset.card_image_of_injective _ hinj2, ih (d + 1)]
    split_ifs with hd
    · simp
    · rw [Finset.card_image_of_injective _ hinj1, ih (d - 1)]

def appendN (n k : ℕ) (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (p.1 ++ List.replicate k n, p.2 ++ List.replicate (3 - k) n)

def ssyt2Finset : ℕ → ℕ → Finset (List ℕ × List ℕ)
  | 0, d => if d = 0 then {([], [])} else ∅
  | n + 1, d =>
    (ssyt2Finset n (d + 3)).image (appendN n 0) ∪
    (if 1 ≤ d then (ssyt2Finset n (d + 1)).image (appendN n 1) else ∅) ∪
    (if 2 ≤ d then (ssyt2Finset n (d - 1)).image (appendN n 2) else ∅) ∪
    (if 3 ≤ d then (ssyt2Finset n (d - 3)).image (appendN n 3) else ∅)

lemma pairwise_append_replicate_iff {r : List ℕ} {n k : ℕ} (h : ∀ x ∈ r, x < n) :
    (r ++ List.replicate k n).Pairwise (· ≤ ·) ↔ r.Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  constructor
  · intro hp; exact hp.1
  · intro hr
    refine ⟨hr, List.pairwise_replicate.mpr (Or.inr (le_refl _)), fun a ha b hb => ?_⟩
    rcases List.mem_replicate.mp hb with ⟨_, rfl⟩
    exact le_of_lt (h a ha)

lemma sorted_split_max {r : List ℕ} {n : ℕ} (hr : r.Pairwise (· ≤ ·)) (hlt : ∀ x ∈ r, x < n + 1) :
    ∃ r' : List ℕ, (∀ x ∈ r', x < n) ∧ r = r' ++ List.replicate (r.count n) n := by
  induction r with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a as ih =>
    rw [List.pairwise_cons] at hr
    have hlt_as : ∀ x ∈ as, x < n + 1 := fun x hx => hlt x (by simp [hx])
    have ha : a < n + 1 := hlt a (by simp)
    by_cases han : a = n
    · subst a
      have hall_n : ∀ x ∈ as, x = n := fun x hx => by
        have h1 := hr.1 x hx
        have h2 := hlt_as x hx
        omega
      have has_rep : as = List.replicate as.length n := List.eq_replicate_iff.mpr ⟨rfl, hall_n⟩
      refine ⟨[], by simp, ?_⟩
      rw [has_rep, List.count_cons_self, List.count_replicate_self, List.nil_append, List.replicate_succ]
    · obtain ⟨r', hr', has⟩ := ih hr.2 hlt_as
      refine ⟨a :: r', ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hr' x hx'
      · simp only [List.count_cons, beq_iff_eq, han, ↓reduceIte, Nat.add_zero, List.cons_append]
        exact congrArg (a :: ·) has

lemma appendN_mem_helper {n k d : ℕ} {r1 r2 : List ℕ}
    (hk : k ≤ 3) (hkd : k ≤ d)
    (hssyt : IsSSYT2' r1 r2) (hcont : HasContent n (r1 ++ r2))
    (hdiff : r1.length = r2.length + (d + 3 - 2 * k)) :
    let p := appendN n k (r1, r2)
    IsSSYT2' p.1 p.2 ∧ HasContent (n + 1) (p.1 ++ p.2) ∧ p.1.length = p.2.length + d := by
  obtain ⟨h1pw, h2pw, hlen, hcol⟩ := hssyt
  obtain ⟨hlt, hcnt⟩ := hcont
  have hlt1 : ∀ x ∈ r1, x < n := fun x hx => hlt x (by simp [hx])
  have hlt2 : ∀ x ∈ r2, x < n := fun x hx => hlt x (by simp [hx])
  dsimp only [appendN]
  have hlen12 : (r2 ++ List.replicate (3 - k) n).length ≤ r1.length := by
    simp only [List.length_append, List.length_replicate]; omega
  refine ⟨⟨(pairwise_append_replicate_iff hlt1).mpr h1pw,
      (pairwise_append_replicate_iff hlt2).mpr h2pw,
      by simp only [List.length_append, List.length_replicate]; omega, ?_⟩,
    ⟨?_, ?_⟩, by simp only [List.length_append, List.length_replicate]; omega⟩
  · intro j hj1 hj2
    have hj1' : j < r1.length := lt_of_lt_of_le hj2 hlen12
    rw [List.getElem_append_left hj1']
    by_cases hj2' : j < r2.length
    · rw [List.getElem_append_left hj2']
      exact hcol j hj1' hj2'
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_replicate]
      exact hlt1 _ (List.getElem_mem hj1')
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (hx | ⟨_, rfl⟩) | (hx | ⟨_, rfl⟩)
    · exact Nat.lt_succ_of_lt (hlt1 x hx)
    · omega
    · exact Nat.lt_succ_of_lt (hlt2 x hx)
    · omega
  · intro a ha
    rw [List.count_append, List.count_append, List.count_append]
    by_cases han : a = n
    · subst a
      have hc1 : r1.count n = 0 := List.count_eq_zero.mpr (fun hm => by have := hlt1 n hm; omega)
      have hc2 : r2.count n = 0 := List.count_eq_zero.mpr (fun hm => by have := hlt2 n hm; omega)
      rw [hc1, hc2, List.count_replicate_self, List.count_replicate_self]
      omega
    · have ha' : a < n := by omega
      have hrep1 : (List.replicate k n).count a = 0 := by
        simp [List.count_replicate, Ne.symm han]
      have hrep2 : (List.replicate (3 - k) n).count a = 0 := by
        simp [List.count_replicate, Ne.symm han]
      rw [hrep1, hrep2]
      have := hcnt a ha'
      rw [List.count_append] at this
      omega

lemma mem_ssyt2Finset (n d : ℕ) (p : List ℕ × List ℕ) :
    p ∈ ssyt2Finset n d ↔
      IsSSYT2' p.1 p.2 ∧ HasContent n (p.1 ++ p.2) ∧ p.1.length = p.2.length + d := by
  induction n generalizing d p with
  | zero =>
    simp only [ssyt2Finset]
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte, mem_singleton]
      constructor
      · rintro rfl
        exact ⟨⟨by simp, by simp, by simp, by simp⟩, ⟨by simp, by simp⟩, rfl⟩
      · rintro ⟨_, ⟨hlt, _⟩, _⟩
        rcases p with ⟨r1, r2⟩
        have hr1 : r1 = [] := by
          cases r1 with
          | nil => rfl
          | cons a _ => exact absurd (hlt a (by simp)) (by omega)
        have hr2 : r2 = [] := by
          cases r2 with
          | nil => rfl
          | cons a _ => exact absurd (hlt a (by simp)) (by omega)
        simp [hr1, hr2]
    · simp only [hd, ↓reduceIte, notMem_empty, false_iff]
      rintro ⟨_, ⟨hlt, _⟩, hdiff⟩
      rcases p with ⟨r1, r2⟩
      have hr1 : r1 = [] := by
        cases r1 with
        | nil => rfl
        | cons a _ => exact absurd (hlt a (by simp)) (by omega)
      simp [hr1] at hdiff; omega
  | succ n ih =>
    simp only [ssyt2Finset, mem_union]
    constructor
    · rintro (((h0 | h1) | h2) | h3)
      · obtain ⟨⟨r1, r2⟩, hm, rfl⟩ := mem_image.mp h0
        obtain ⟨hs, hc, hd⟩ := (ih (d + 3) (r1, r2)).mp hm
        exact appendN_mem_helper (by omega) (by omega) hs hc (by simpa using hd)
      · split_ifs at h1 with hd1
        · obtain ⟨⟨r1, r2⟩, hm, rfl⟩ := mem_image.mp h1
          obtain ⟨hs, hc, hd⟩ := (ih (d + 1) (r1, r2)).mp hm
          exact appendN_mem_helper (by omega) hd1 hs hc (by simpa [show d + 3 - 2 * 1 = d + 1 by omega] using hd)
        · simp at h1
      · split_ifs at h2 with hd2
        · obtain ⟨⟨r1, r2⟩, hm, rfl⟩ := mem_image.mp h2
          obtain ⟨hs, hc, hd⟩ := (ih (d - 1) (r1, r2)).mp hm
          exact appendN_mem_helper (by omega) hd2 hs hc (by simpa [show d + 3 - 2 * 2 = d - 1 by omega] using hd)
        · simp at h2
      · split_ifs at h3 with hd3
        · obtain ⟨⟨r1, r2⟩, hm, rfl⟩ := mem_image.mp h3
          obtain ⟨hs, hc, hd⟩ := (ih (d - 3) (r1, r2)).mp hm
          exact appendN_mem_helper (by omega) hd3 hs hc (by simpa [show d + 3 - 2 * 3 = d - 3 by omega] using hd)
        · simp at h3
    · rintro ⟨⟨h1pw, h2pw, hlen, hcol⟩, ⟨hlt, hcnt⟩, hdiff⟩
      rcases p with ⟨r1, r2⟩
      dsimp only at h1pw h2pw hlen hcol hlt hcnt hdiff
      have hlt1 : ∀ x ∈ r1, x < n + 1 := fun x hx => hlt x (by simp [hx])
      have hlt2 : ∀ x ∈ r2, x < n + 1 := fun x hx => hlt x (by simp [hx])
      obtain ⟨r1', hr1'lt, hr1eq⟩ := sorted_split_max h1pw hlt1
      obtain ⟨r2', hr2'lt, hr2eq⟩ := sorted_split_max h2pw hlt2
      obtain ⟨k, hk_def⟩ : ∃ k, r1.count n = k := ⟨r1.count n, rfl⟩
      have hcnt_n : r1.count n + r2.count n = 3 := by
        have := hcnt n (by omega); rwa [List.count_append] at this
      have hk3 : k ≤ 3 := by omega
      have hr2cnt : r2.count n = 3 - k := by omega
      rw [hk_def] at hr1eq
      rw [hr2cnt] at hr2eq
      have hr2_le_r1' : r2.length ≤ r1'.length := by
        by_contra! hlt_len
        have hj1 : r1'.length < r1.length := lt_of_lt_of_le hlt_len hlen
        have hcol_r := hcol r1'.length hj1 hlt_len
        have hr1_at : r1[r1'.length]'hj1 = n := by
          have : (r1' ++ List.replicate k n)[r1'.length]'(by rw [← hr1eq]; exact hj1) = n := by
            rw [List.getElem_append_right (le_refl _)]; simp
          simp only [hr1eq]; exact this
        have hr2_at : r2[r1'.length]'hlt_len < n + 1 := hlt2 _ (List.getElem_mem hlt_len)
        omega
      have hkd : k ≤ d := by
        have h1 : r1.length = r1'.length + k := by rw [hr1eq]; simp
        omega
      have hssyt' : IsSSYT2' r1' r2' := by
        refine ⟨(pairwise_append_replicate_iff hr1'lt).mp (hr1eq ▸ h1pw),
          (pairwise_append_replicate_iff hr2'lt).mp (hr2eq ▸ h2pw),
          by rw [hr2eq] at hr2_le_r1'; simp at hr2_le_r1'; omega, ?_⟩
        intro j hj1 hj2
        have hj1_old : j < r1.length := by rw [hr1eq]; simp; omega
        have hj2_old : j < r2.length := by rw [hr2eq]; simp; omega
        have hcol_j := hcol j hj1_old hj2_old
        have heq1 : r1[j]'hj1_old = r1'[j]'hj1 := by simp only [hr1eq]; exact List.getElem_append_left hj1
        have heq2 : r2[j]'hj2_old = r2'[j]'hj2 := by simp only [hr2eq]; exact List.getElem_append_left hj2
        omega
      have hcont' : HasContent n (r1' ++ r2') := by
        refine ⟨fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact hr1'lt x h
          · exact hr2'lt x h, fun a ha => ?_⟩
        have hca := hcnt a (by omega)
        rw [List.count_append, hr1eq, hr2eq, List.count_append, List.count_append] at hca
        simp only [List.count_replicate, beq_iff_eq, show ¬ n = a by omega, ↓reduceIte] at hca
        rw [List.count_append]; omega
      have hdiff' : r1'.length = r2'.length + (d + 3 - 2 * k) := by
        have h1 : r1.length = r1'.length + k := by rw [hr1eq]; simp
        have h2 : r2.length = r2'.length + (3 - k) := by rw [hr2eq]; simp
        omega
      have hpair : appendN n k (r1', r2') = (r1, r2) := by
        simp only [appendN, ← hr1eq, ← hr2eq]
      interval_cases k
      · left; left; left
        exact mem_image.mpr ⟨(r1', r2'), (ih (d + 3) (r1', r2')).mpr ⟨hssyt', hcont', hdiff'⟩, hpair⟩
      · left; left; right
        rw [if_pos (by omega)]
        exact mem_image.mpr ⟨(r1', r2'), (ih (d + 1) (r1', r2')).mpr ⟨hssyt', hcont', hdiff'⟩, hpair⟩
      · left; right
        rw [if_pos (by omega)]
        exact mem_image.mpr ⟨(r1', r2'), (ih (d - 1) (r1', r2')).mpr ⟨hssyt', hcont', hdiff'⟩, hpair⟩
      · right
        rw [if_pos (by omega)]
        exact mem_image.mpr ⟨(r1', r2'), (ih (d - 3) (r1', r2')).mpr ⟨hssyt', hcont', hdiff'⟩, hpair⟩

lemma appendN_injective (n k : ℕ) : Function.Injective (appendN n k) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [appendN, Prod.mk.injEq] at h
  exact Prod.ext ((List.append_cancel_right_eq _ _ _).mp h.1)
    ((List.append_cancel_right_eq _ _ _).mp h.2)

lemma card_ssyt2Finset (n d : ℕ) : (ssyt2Finset n d).card = P n d := by
  induction n generalizing d with
  | zero =>
    simp only [ssyt2Finset, P]; split_ifs <;> simp
  | succ n ih =>
    simp only [ssyt2Finset, P]
    have hcount_k : ∀ k d' p, p ∈ (ssyt2Finset n d').image (appendN n k) → p.1.count n = k := by
      intro k d' p hp
      obtain ⟨⟨r1, r2⟩, hm, rfl⟩ := mem_image.mp hp
      obtain ⟨_, ⟨hlt, _⟩, _⟩ := (mem_ssyt2Finset n d' (r1, r2)).mp hm
      have h0 : r1.count n = 0 := List.count_eq_zero.mpr (fun h => by have := hlt n (by simp [h]); omega)
      simp [appendN, List.count_append, h0, List.count_replicate_self]
    have hdisj : ∀ (k1 k2 d1 d2 : ℕ), k1 ≠ k2 →
        Disjoint ((ssyt2Finset n d1).image (appendN n k1))
          ((ssyt2Finset n d2).image (appendN n k2)) := by
      intro k1 k2 d1 d2 hne
      rw [Finset.disjoint_left]
      intro p h1 h2
      have c1 := hcount_k k1 d1 p h1
      have c2 := hcount_k k2 d2 p h2
      omega
    have hdisj_ite : ∀ (Qprop : Prop) [Decidable Qprop] (s t : Finset (List ℕ × List ℕ)),
        Disjoint s t → Disjoint s (if Qprop then t else ∅) := by
      intro Qprop _ s t h; split_ifs; exact h; exact Finset.disjoint_empty_right _
    have hdisj_ite_left : ∀ (Qprop : Prop) [Decidable Qprop] (s t : Finset (List ℕ × List ℕ)),
        Disjoint s t → Disjoint (if Qprop then s else ∅) t := by
      intro Qprop _ s t h; split_ifs; exact h; exact Finset.disjoint_empty_left _
    have hd1 : Disjoint ((ssyt2Finset n (d + 3)).image (appendN n 0))
        (if 1 ≤ d then (ssyt2Finset n (d + 1)).image (appendN n 1) else ∅) :=
      hdisj_ite _ _ _ (hdisj 0 1 _ _ (by omega))
    have hd2 : Disjoint
        ((ssyt2Finset n (d + 3)).image (appendN n 0) ∪
          if 1 ≤ d then (ssyt2Finset n (d + 1)).image (appendN n 1) else ∅)
        (if 2 ≤ d then (ssyt2Finset n (d - 1)).image (appendN n 2) else ∅) :=
      hdisj_ite _ _ _ (Finset.disjoint_union_left.mpr
        ⟨hdisj 0 2 _ _ (by omega), hdisj_ite_left _ _ _ (hdisj 1 2 _ _ (by omega))⟩)
    have hd3 : Disjoint
        (((ssyt2Finset n (d + 3)).image (appendN n 0) ∪
          if 1 ≤ d then (ssyt2Finset n (d + 1)).image (appendN n 1) else ∅) ∪
          if 2 ≤ d then (ssyt2Finset n (d - 1)).image (appendN n 2) else ∅)
        (if 3 ≤ d then (ssyt2Finset n (d - 3)).image (appendN n 3) else ∅) :=
      hdisj_ite _ _ _ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hdisj 0 3 _ _ (by omega), hdisj_ite_left _ _ _ (hdisj 1 3 _ _ (by omega))⟩,
          hdisj_ite_left _ _ _ (hdisj 2 3 _ _ (by omega))⟩)
    have hcard_ite : ∀ (Qprop : Prop) [Decidable Qprop] (k d' : ℕ),
        (if Qprop then (ssyt2Finset n d').image (appendN n k) else ∅).card =
          if Qprop then P n d' else 0 := by
      intro Qprop _ k d'; split_ifs
      · rw [Finset.card_image_of_injective _ (appendN_injective n k), ih d']
      · simp
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (appendN_injective n 0), ih (d + 3),
      hcard_ite, hcard_ite, hcard_ite]

/-! ### Main combinatorial bijection: `wordCount n = ∑ d ∈ range (3*n + 1), Q (3*n) d * P n d` -/

private lemma count_ofFn {m : ℕ} (f : Fin m → ℕ) (a : ℕ) :
    (List.ofFn f).count a = (Finset.univ.filter (fun i : Fin m => f i = a)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => f i.succ)]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp [beq_iff_eq, add_comm]

private lemma toList_props (n : ℕ) (w : Fin (3 * n) → Fin n) :
    let toList := List.ofFn (fun i : Fin (3 * n) => (w i.rev).val)
    toList.length = 3 * n ∧
    (∀ x ∈ toList, x < n) ∧
    ((∀ a : Fin n, (Finset.univ.filter (fun i => w i = a)).card = 3) ↔ HasContent n toList) ∧
    ((¬ ∃ i j k : Fin (3 * n), i < j ∧ j < k ∧ w i < w j ∧ w j < w k) ↔ Avoids321 toList) := by
  intro toList
  have hlen : toList.length = 3 * n := by simp [toList]
  have hlt : ∀ x ∈ toList, x < n := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (w i.rev).isLt
  have hcard_eq : ∀ (a : ℕ) (ha : a < n),
      toList.count a = (Finset.univ.filter (fun i : Fin (3 * n) => w i = ⟨a, ha⟩)).card := by
    intro a ha
    rw [count_ofFn]
    refine Finset.card_bij (fun i _ => i.rev) ?_ ?_ ?_
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact Fin.ext hi
    · intro i _ j _ h; exact Fin.rev_injective h
    · intro j hj; refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢; simp [hj]
  refine ⟨hlen, hlt, ?_, ?_⟩
  · constructor
    · intro hcnt
      exact ⟨hlt, fun a ha => by rw [hcard_eq a ha]; exact hcnt ⟨a, ha⟩⟩
    · rintro ⟨_, hcnt⟩ ⟨a, ha⟩
      rw [← hcard_eq a ha]; exact hcnt a ha
  · constructor
    · intro hno i j k hi hj hk hij hjk ⟨hji, hkj⟩
      apply hno
      have hi' : i < 3 * n := by simpa [hlen] using hi
      have hj' : j < 3 * n := by simpa [hlen] using hj
      have hk' : k < 3 * n := by simpa [hlen] using hk
      refine ⟨(⟨k, hk'⟩ : Fin (3 * n)).rev, (⟨j, hj'⟩ : Fin (3 * n)).rev, (⟨i, hi'⟩ : Fin (3 * n)).rev,
        ?_, ?_, ?_, ?_⟩
      · simp [Fin.lt_def, Fin.val_rev]; omega
      · simp [Fin.lt_def, Fin.val_rev]; omega
      · simp only [toList, List.getElem_ofFn] at hkj; exact hkj
      · simp only [toList, List.getElem_ofFn] at hji; exact hji
    · rintro hav ⟨i, j, k, hij, hjk, hwij, hwjk⟩
      have hbad := hav k.rev.val j.rev.val i.rev.val
        (by rw [hlen]; exact k.rev.isLt) (by rw [hlen]; exact j.rev.isLt) (by rw [hlen]; exact i.rev.isLt)
        (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
      simp only [toList, List.getElem_ofFn, Fin.eta, Fin.rev_rev] at hbad
      exact hbad ⟨hwjk, hwij⟩

lemma wordCount_eq_sum_Q_mul_P (n : ℕ) :
    wordCount n = ∑ d ∈ Finset.range (3 * n + 1), Q (3 * n) d * P n d := by
  classical
  unfold wordCount
  have hrhs : (∑ d ∈ Finset.range (3 * n + 1), Q (3 * n) d * P n d) =
      ((Finset.range (3 * n + 1)).sigma fun d => ballotFinset (3 * n) d ×ˢ ssyt2Finset n d).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_product, card_ballotFinset, card_ssyt2Finset]
  rw [hrhs]
  let toList : (Fin (3 * n) → Fin n) → List ℕ := fun w => List.ofFn (fun i : Fin (3 * n) => (w i.rev).val)
  let fwd : (Fin (3 * n) → Fin n) → Σ _ : ℕ, List Bool × (List ℕ × List ℕ) := fun w =>
    let st := rskRun (toList w)
    ⟨st.1.length - st.2.1.length, (st.2.2, (st.1, st.2.1))⟩
  refine Finset.card_bij (fun w _ => fwd w) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨hlen, _, hcont_iff, hav_iff⟩ := toList_props n w
    have hcont := hcont_iff.mp hw.1
    have hav := hav_iff.mp hw.2
    have hbas := rskRun_basic (toList w)
    obtain ⟨hssyt, hbal, _⟩ := rskRun_forward_inv (toList w) hav
    have hle := hssyt.2.2.1
    simp only [fwd, mem_sigma, mem_range, mem_product, mem_ballotFinset, mem_ssyt2Finset]
    have hlen12 : (rskRun (toList w)).1.length + (rskRun (toList w)).2.1.length = 3 * n := by
      have := hbas.2.2.2.2.1.length_eq
      rw [List.length_append, hlen] at this
      exact this
    have hperm := hbas.2.2.2.2.1
    have hcont_r : HasContent n ((rskRun (toList w)).1 ++ (rskRun (toList w)).2.1) := by
      refine ⟨fun x hx => hcont.1 x (hperm.mem_iff.mp hx),
        fun a ha => by rw [hperm.count_eq]; exact hcont.2 a ha⟩
    refine ⟨by omega, ⟨by rw [hbas.2.1, hlen], hbal, by rw [hbas.2.2.1, hbas.2.2.2.1]; omega⟩,
      ⟨hssyt, hcont_r, by omega⟩⟩
  · intro w1 _ w2 _ heq
    have h1 := rskUnrun_rskRun (toList w1)
    have h2 := rskUnrun_rskRun (toList w2)
    have hst : rskRun (toList w1) = rskRun (toList w2) := by
      simp only [fwd, Sigma.mk.inj_iff] at heq
      have hheq := eq_of_heq heq.2
      simp only [Prod.mk.injEq] at hheq
      exact Prod.ext hheq.2.1 (Prod.ext hheq.2.2 hheq.1)
    have hlist : toList w1 = toList w2 := by
      rw [← h1, ← h2, hst]
    ext i
    have hi : i.rev.val < (toList w1).length := by rw [List.length_ofFn]; exact i.rev.isLt
    have hget : (toList w1)[i.rev.val]'hi = (toList w2)[i.rev.val]'(hlist ▸ hi) := by
      simp [hlist]
    simp only [toList, List.getElem_ofFn, Fin.eta, Fin.rev_rev] at hget
    exact hget
  · rintro ⟨d, ⟨q, ⟨r1, r2⟩⟩⟩ hmem
    simp only [mem_sigma, mem_range, mem_product, mem_ballotFinset, mem_ssyt2Finset] at hmem
    obtain ⟨hd, ⟨hqlen, hbal, hqcnt⟩, ⟨hssyt, hcont, hdiff⟩⟩ := hmem
    have hlen12 : r1.length + r2.length = 3 * n := by
      have hsum : (r1 ++ r2).length = 3 * n := by
        have htot : (r1 ++ r2).length = ∑ a ∈ Finset.range n, (r1 ++ r2).count a := by
          have : ∀ l : List ℕ, (∀ x ∈ l, x < n) → l.length = ∑ a ∈ Finset.range n, l.count a := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ih =>
              have hx : x < n := hl x (by simp)
              rw [List.length_cons, ih (fun y hy => hl y (by simp [hy]))]
              have hsplit : ∑ a ∈ Finset.range n, (x :: xs).count a =
                  ∑ a ∈ Finset.range n, ((if a = x then 1 else 0) + xs.count a) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [List.count_cons, add_comm]
                congr 1
                by_cases h : a = x
                · simp [h]
                · simp [h, Ne.symm h]
              rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ _]
              simp [hx]; omega
          exact this (r1 ++ r2) hcont.1
        rw [htot]
        have : ∑ a ∈ Finset.range n, (r1 ++ r2).count a = ∑ _a ∈ Finset.range n, 3 :=
          Finset.sum_congr rfl fun a ha => hcont.2 a (Finset.mem_range.mp ha)
        rw [this]; simp; omega
      simpa [List.length_append] using hsum
    have hq_sum : q.count false + q.count true = q.length := by
      have : ∀ l : List Bool, l.count false + l.count true = l.length := by
        intro l; induction l with
        | nil => simp
        | cons b bs ih => cases b <;> simp <;> omega
      exact this q
    have hqf : q.count false = r1.length := by omega
    have hqt : q.count true = r2.length := by omega
    let l := rskUnrun r1 r2 q
    have hrun : rskRun l = (r1, r2, q) := rskRun_rskUnrun r1 r2 q hssyt hbal hqf hqt
    have hbas := rskRun_basic l
    rw [hrun] at hbas
    have hl_len : l.length = 3 * n := by
      have := hbas.2.1; dsimp only at this; omega
    have hperm : (r1 ++ r2).Perm l := hbas.2.2.2.2.1
    have hl_lt : ∀ x ∈ l, x < n := fun x hx => hcont.1 x (hperm.mem_iff.mpr hx)
    have hl_cont : HasContent n l :=
      ⟨hl_lt, fun a ha => by rw [← hperm.count_eq]; exact hcont.2 a ha⟩
    have hl_av : Avoids321 l := rskRun_r2_pairwise_implies_avoids321 l (by rw [hrun]; exact hssyt.2.1)
    let w : Fin (3 * n) → Fin n := fun i =>
      ⟨l[i.rev.val]'(by rw [hl_len]; exact i.rev.isLt), hl_lt _ (List.getElem_mem _)⟩
    have hwl : toList w = l := by
      refine List.ext_getElem (by simp [toList, hl_len]) fun i hi1 hi2 => ?_
      simp only [toList, w, List.getElem_ofFn, Fin.rev_rev]
    refine ⟨w, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      obtain ⟨_, _, hcont_iff, hav_iff⟩ := toList_props n w
      dsimp only [toList] at hwl
      rw [hwl] at hcont_iff hav_iff
      exact ⟨hcont_iff.mpr hl_cont, hav_iff.mpr hl_av⟩
    · simp only [fwd, hwl, hrun]
      have hd_eq : r1.length - r2.length = d := by omega
      subst hd_eq
      rfl

end OMA.A266736

theorem OMA.solution : type_of% @OMA.S_oeis_a266736.main := by
  intro n
  refine ⟨?_, OMA.A266736.moment_eq_catalan_gauss n⟩
  rw [← OMA.A266736.sum_Q_mul_P_eq_moment n, OMA.A266736.wordCount_eq_sum_Q_mul_P n]
  push_cast
  rfl
