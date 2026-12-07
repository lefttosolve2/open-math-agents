import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Reduction of the short-interval prime-multiple density estimate in
Konyagin's proof of Erdős Problem 1095 to two standard Chebyshev psi bounds
in short intervals of length at least x^(7/10): a lower bound for
psi(x + y) - psi(x) (Hoheisel-Ingham-Huxley) and an upper bound showing
that higher prime powers contribute negligibly. -/

namespace OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H2_R1

open Filter
open scoped BigOperators

section Helpers

private lemma harmonic_lower (M : ℕ) (hM : 2 ≤ M) :
    Real.log (M + 1 : ℝ) - Real.log 2 ≤ ∑ w ∈ Finset.Icc 2 M, (1 : ℝ) / (w : ℝ) := by
  have htel :
      ∑ w ∈ Finset.Icc 2 M, (Real.log ((w : ℝ) + 1) - Real.log (w : ℝ)) =
        Real.log (M + 1 : ℝ) - Real.log 2 := by
    induction M, hM using Nat.le_induction with
    | base =>
      simp
    | succ m hm ih =>
      have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      rw [ih]
      push_cast
      ring
  rw [← htel]
  refine Finset.sum_le_sum fun w hw => ?_
  have hw2 : 2 ≤ w := (Finset.mem_Icc.mp hw).1
  have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
  have hw1pos : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hdiv : Real.log ((w : ℝ) + 1) - Real.log (w : ℝ) = Real.log (((w : ℝ) + 1) / (w : ℝ)) := by
    rw [Real.log_div (ne_of_gt hw1pos) (ne_of_gt hwpos)]
  rw [hdiv]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hw1pos hwpos)
  have hsub : ((w : ℝ) + 1) / (w : ℝ) - 1 = (1 : ℝ) / (w : ℝ) := by
    field_simp
    ring
  linarith

private lemma rpow_le_rpow_of_exponent_le' {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

private lemma short_interval_primes
    {c X : ℝ} (hX : 4 ≤ X)
    (hpsi : ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (7 / 10 : ℝ) ≤ y → y ≤ x →
      c * y ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊, ArithmeticFunction.vonMangoldt n)
    (hpow : ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (7 / 10 : ℝ) ≤ y → y ≤ x →
      ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n ≤ (c / 2) * y)
    {x y : ℝ} (hx : X ≤ x) (hy1 : x ^ (7 / 10 : ℝ) ≤ y) (hy2 : y ≤ x) :
    (c / 2) * y / Real.log (2 * x) ≤
      (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) := by
  have hxpos : 0 < x := by linarith
  have h2x1 : 1 < 2 * x := by linarith
  have hlogpos : 0 < Real.log (2 * x) := Real.log_pos h2x1
  rw [div_le_iff₀ hlogpos]
  have hsplit :
      (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hprime_lb :
      (c / 2) * y ≤
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n := by
    have h1 := hpsi x hx y hy1 hy2
    have h2 := hpow x hx y hy1 hy2
    linarith
  have hprime_ub :
      ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n ≤
        (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) * Real.log (2 * x) := by
    calc
      ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n
          ≤ ∑ _n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, Real.log (2 * x) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.mem_filter.mp hp
        have hprime : p.Prime := hp'.2
        rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
        have hy0 : 0 ≤ y := le_trans (by positivity) hy1
        have hple : (p : ℝ) ≤ 2 * x := by
          have h1 : p ≤ ⌊x + y⌋₊ := (Finset.mem_Ioc.mp hp'.1).2
          have h2 : (p : ℝ) ≤ x + y := (Nat.le_floor_iff (by linarith)).mp h1
          linarith
        exact Real.log_le_log hppos hple
      _ = (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) * Real.log (2 * x) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  exact le_trans hprime_lb hprime_ub

private lemma nat_div_add_one_eq {k p w : ℕ} (hp : 0 < p) (hw : 2 ≤ w)
    (hlt : k < w * p) (hle : (w - 1) * p ≤ k) :
    k / p + 1 = w := by
  have hdiv : k / p = w - 1 := by
    apply le_antisymm
    · exact Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hlt))
    · exact (Nat.le_div_iff_mul_le hp).mpr hle
  omega

end Helpers

/-- Hoheisel-Ingham-Huxley lower bound for the Chebyshev psi function in short intervals. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
    x ^ (7 / 10 : ℝ) ≤ y → y ≤ x →
    c * y ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊, ArithmeticFunction.vonMangoldt n

/-- Higher prime powers contribute negligibly to the Chebyshev psi function in short intervals. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
    x ^ (7 / 10 : ℝ) ≤ y → y ≤ x →
    ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n ≤ ε * y

theorem main : H1 → H2 → OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H2 := by
  intro h1 h2
  obtain ⟨c, hc, hpsi_ev⟩ := h1
  have hpow_ev := h2 (c / 2) (by linarith)
  rw [Filter.eventually_atTop] at hpsi_ev hpow_ev
  obtain ⟨X₁, hX₁⟩ := hpsi_ev
  obtain ⟨X₂, hX₂⟩ := hpow_ev
  let X : ℝ := max (max X₁ X₂) 4
  have hX4 : 4 ≤ X := le_max_right _ _
  have hXpos : 0 < X := by linarith
  have hpsi : ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (7 / 10 : ℝ) ≤ y → y ≤ x →
      c * y ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊, ArithmeticFunction.vonMangoldt n :=
    fun x hx => hX₁ x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
  have hpow : ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (7 / 10 : ℝ) ≤ y → y ≤ x →
      ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n ≤ (c / 2) * y :=
    fun x hx => hX₂ x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  refine ⟨c / 320, by positivity, ?_⟩
  let K : ℕ := max (2 ^ 160) ⌈X ^ (2 : ℕ)⌉₊
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  have hk_pow : (2 : ℝ) ^ (160 : ℕ) ≤ (k : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) hk
  have hk_X2 : X ^ (2 : ℕ) ≤ (k : ℝ) := by
    have h1 : ⌈X ^ (2 : ℕ)⌉₊ ≤ k := le_trans (le_max_right _ _) hk
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (160 : ℕ) := by norm_num
    linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (160 : ℕ) := by norm_num
    linarith
  let M : ℕ := ⌊(k : ℝ) ^ (1 / 40 : ℝ)⌋₊
  have hM2 : 2 ≤ M := by
    apply Nat.le_floor
    have h16 : (16 : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (160 : ℕ)) ^ (1 / 40 : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hk_pow (by norm_num)
      have h2 : ((2 : ℝ) ^ (160 : ℕ)) ^ (1 / 40 : ℝ) = (16 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    linarith
  let P : ℕ → Finset ℕ := fun w =>
    (Finset.Ioc ⌊(k : ℝ) / (w : ℝ)⌋₊ ⌊(k : ℝ) / (w : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) / (w : ℝ)⌋₊).filter
      Nat.Prime
  let U : Finset ℕ := (Finset.Icc 2 M).biUnion fun w => (P w).image (fun p => w * p)
  have hw_le_rpow : ∀ w ∈ Finset.Icc 2 M, (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) := by
    intro w hw
    have hwM : w ≤ M := (Finset.mem_Icc.mp hw).2
    exact le_trans (by exact_mod_cast hwM) (Nat.floor_le (by positivity))
  have hw_pos : ∀ w ∈ Finset.Icc 2 M, (0 : ℝ) < (w : ℝ) := by
    intro w hw
    have hw2 : 2 ≤ w := (Finset.mem_Icc.mp hw).1
    positivity
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 M : Set ℕ)
      (fun w => (P w).image (fun p => w * p)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [Finset.mem_image] at hu₁ hu₂
    obtain ⟨p₁, hp₁, rfl⟩ := hu₁
    obtain ⟨p₂, hp₂, heq⟩ := hu₂
    have hp₁_prime : p₁.Prime := (Finset.mem_filter.mp hp₁).2
    have hp₂_prime : p₂.Prime := (Finset.mem_filter.mp hp₂).2
    have hp₁_gt : (k : ℝ) / (w₁ : ℝ) < (p₁ : ℝ) := by
      have h1 : ⌊(k : ℝ) / (w₁ : ℝ)⌋₊ < p₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).1
      exact Nat.lt_of_floor_lt h1
    have hw₁_le : (w₁ : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) := hw_le_rpow w₁ hw₁
    have hw₂_le : (w₂ : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) := hw_le_rpow w₂ hw₂
    have hw₁_pos : (0 : ℝ) < (w₁ : ℝ) := hw_pos w₁ hw₁
    have hw₂_lt_p₁ : (w₂ : ℝ) < (p₁ : ℝ) := by
      have hpow_lt : (k : ℝ) ^ (1 / 40 : ℝ) < (k : ℝ) ^ (39 / 40 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      have hdiv : (k : ℝ) ^ (39 / 40 : ℝ) ≤ (k : ℝ) / (w₁ : ℝ) := by
        rw [le_div_iff₀ hw₁_pos]
        calc
          (k : ℝ) ^ (39 / 40 : ℝ) * (w₁ : ℝ)
              ≤ (k : ℝ) ^ (39 / 40 : ℝ) * (k : ℝ) ^ (1 / 40 : ℝ) :=
            mul_le_mul_of_nonneg_left hw₁_le (by positivity)
          _ = (k : ℝ) ^ ((39 / 40 : ℝ) + (1 / 40 : ℝ)) := by
            rw [← Real.rpow_add hkpos]
          _ = (k : ℝ) := by norm_num
      linarith
    have hw₂_lt_p₁_nat : w₂ < p₁ := by exact_mod_cast hw₂_lt_p₁
    have hdvd : p₁ ∣ w₂ * p₂ := ⟨w₁, by linarith⟩
    have hcases := hp₁_prime.dvd_mul.mp hdvd
    have hnotdvd : ¬ p₁ ∣ w₂ := by
      intro hd
      have hw₂pos : 0 < w₂ := by
        have := (Finset.mem_Icc.mp hw₂).1
        omega
      exact not_lt_of_ge (Nat.le_of_dvd hw₂pos hd) hw₂_lt_p₁_nat
    have hp12 : p₁ = p₂ := by
      rcases hcases with h | h
      · exact (hnotdvd h).elim
      · exact (Nat.prime_dvd_prime_iff_eq hp₁_prime hp₂_prime).mp h
    subst hp12
    have hw12 : w₁ = w₂ := Nat.eq_of_mul_eq_mul_right hp₁_prime.pos heq.symm
    exact hne hw12
  refine ⟨U, ?_, ?_⟩
  · have hcard : (U.card : ℝ) = ∑ w ∈ Finset.Icc 2 M, ((P w).card : ℝ) := by
      have h1 : U.card = ∑ w ∈ Finset.Icc 2 M, ((P w).image (fun p => w * p)).card :=
        Finset.card_biUnion hdisj
      rw [h1, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwpos_nat : 0 < w := by
        have := (Finset.mem_Icc.mp hw).1
        omega
      rw [Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hwpos_nat hab)]
    rw [hcard]
    have hterm : ∀ w ∈ Finset.Icc 2 M,
        (c / (4 * Real.log (k : ℝ))) * (k : ℝ) ^ (3 / 4 : ℝ) * ((1 : ℝ) / (w : ℝ)) ≤
          ((P w).card : ℝ) := by
      intro w hw
      have hwpos : (0 : ℝ) < (w : ℝ) := hw_pos w hw
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := by
        have := (Finset.mem_Icc.mp hw).1
        exact_mod_cast (show 1 ≤ w by omega)
      have hwle : (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) := hw_le_rpow w hw
      let x : ℝ := (k : ℝ) / (w : ℝ)
      let y : ℝ := (k : ℝ) ^ (3 / 4 : ℝ) / (w : ℝ)
      have hxX : X ≤ x := by
        have h39 : (k : ℝ) ^ (39 / 40 : ℝ) ≤ x := by
          dsimp [x]
          rw [le_div_iff₀ hwpos]
          calc
            (k : ℝ) ^ (39 / 40 : ℝ) * (w : ℝ)
                ≤ (k : ℝ) ^ (39 / 40 : ℝ) * (k : ℝ) ^ (1 / 40 : ℝ) :=
              mul_le_mul_of_nonneg_left hwle (by positivity)
            _ = (k : ℝ) ^ ((39 / 40 : ℝ) + (1 / 40 : ℝ)) := by
              rw [← Real.rpow_add hkpos]
            _ = (k : ℝ) := by norm_num
        have hX39 : X ≤ (k : ℝ) ^ (39 / 40 : ℝ) := by
          calc
            X = (X ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hXpos)]
              norm_num
            _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hk_X2 (by norm_num)
            _ ≤ (k : ℝ) ^ (39 / 40 : ℝ) :=
              rpow_le_rpow_of_exponent_le' hk1 (by norm_num)
        exact le_trans hX39 h39
      have hy1 : x ^ (7 / 10 : ℝ) ≤ y := by
        dsimp [x, y]
        rw [Real.div_rpow (le_of_lt hkpos) (le_of_lt hwpos)]
        rw [div_le_div_iff₀ (by positivity) hwpos]
        have hw310 : (w : ℝ) ^ (3 / 10 : ℝ) ≤ (k : ℝ) ^ (1 / 20 : ℝ) := by
          calc
            (w : ℝ) ^ (3 / 10 : ℝ)
                ≤ ((k : ℝ) ^ (1 / 40 : ℝ)) ^ (3 / 10 : ℝ) :=
              Real.rpow_le_rpow (le_of_lt hwpos) hwle (by norm_num)
            _ = (k : ℝ) ^ (3 / 400 : ℝ) := by
              rw [← Real.rpow_mul (le_of_lt hkpos)]
              norm_num
            _ ≤ (k : ℝ) ^ (1 / 20 : ℝ) :=
              rpow_le_rpow_of_exponent_le' hk1 (by norm_num)
        calc
          (k : ℝ) ^ (7 / 10 : ℝ) * (w : ℝ)
              = (k : ℝ) ^ (7 / 10 : ℝ) * ((w : ℝ) ^ (3 / 10 : ℝ) * (w : ℝ) ^ (7 / 10 : ℝ)) := by
            rw [← Real.rpow_add hwpos]
            norm_num
          _ = ((k : ℝ) ^ (7 / 10 : ℝ) * (w : ℝ) ^ (3 / 10 : ℝ)) * (w : ℝ) ^ (7 / 10 : ℝ) := by
            ring
          _ ≤ ((k : ℝ) ^ (7 / 10 : ℝ) * (k : ℝ) ^ (1 / 20 : ℝ)) * (w : ℝ) ^ (7 / 10 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw310 (by positivity)) (by positivity)
          _ = (k : ℝ) ^ (3 / 4 : ℝ) * (w : ℝ) ^ (7 / 10 : ℝ) := by
            rw [← Real.rpow_add hkpos]
            norm_num
      have hy2 : y ≤ x := by
        dsimp [x, y]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hwpos)
        calc
          (k : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le' hk1 (by norm_num)
          _ = (k : ℝ) := Real.rpow_one _
      have hsp := short_interval_primes hX4 hpsi hpow hxX hy1 hy2
      have hlog_ub : Real.log (2 * x) ≤ 2 * Real.log (k : ℝ) := by
        have h2x_le : 2 * x ≤ (k : ℝ) * (k : ℝ) := by
          dsimp [x]
          have h1 : (k : ℝ) / (w : ℝ) ≤ (k : ℝ) := div_le_self (le_of_lt hkpos) hw1
          nlinarith
        have h2xpos : 0 < 2 * x := by
          have : 0 < x := by linarith
          linarith
        calc
          Real.log (2 * x) ≤ Real.log ((k : ℝ) * (k : ℝ)) := Real.log_le_log h2xpos h2x_le
          _ = 2 * Real.log (k : ℝ) := by
            rw [Real.log_mul (ne_of_gt hkpos) (ne_of_gt hkpos)]
            ring
      have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
      have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
      have hcomp :
          (c / (4 * Real.log (k : ℝ))) * (k : ℝ) ^ (3 / 4 : ℝ) * ((1 : ℝ) / (w : ℝ)) ≤
            (c / 2) * y / Real.log (2 * x) := by
        have hnum :
            (c / (4 * Real.log (k : ℝ))) * (k : ℝ) ^ (3 / 4 : ℝ) * ((1 : ℝ) / (w : ℝ)) =
              ((c / 2) * y) / (2 * Real.log (k : ℝ)) := by
          dsimp [y]
          field_simp
          ring
        rw [hnum]
        exact div_le_div_of_nonneg_left (by positivity) hlog2x_pos hlog_ub
      exact le_trans hcomp hsp
    have hsum_lb :
        (c / (4 * Real.log (k : ℝ))) * (k : ℝ) ^ (3 / 4 : ℝ) *
          (∑ w ∈ Finset.Icc 2 M, (1 : ℝ) / (w : ℝ)) ≤
        ∑ w ∈ Finset.Icc 2 M, ((P w).card : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hharm : (1 / 80 : ℝ) * Real.log (k : ℝ) ≤ ∑ w ∈ Finset.Icc 2 M, (1 : ℝ) / (w : ℝ) := by
      have h1 := harmonic_lower M hM2
      have hM1 : (k : ℝ) ^ (1 / 40 : ℝ) ≤ (M + 1 : ℝ) := by
        have := Nat.lt_floor_add_one ((k : ℝ) ^ (1 / 40 : ℝ))
        exact_mod_cast le_of_lt this
      have hlogM : (1 / 40 : ℝ) * Real.log (k : ℝ) ≤ Real.log (M + 1 : ℝ) := by
        calc
          (1 / 40 : ℝ) * Real.log (k : ℝ) = Real.log ((k : ℝ) ^ (1 / 40 : ℝ)) := by
            rw [Real.log_rpow hkpos]
          _ ≤ Real.log (M + 1 : ℝ) := Real.log_le_log (by positivity) hM1
      have hlog2 : Real.log 2 ≤ (1 / 80 : ℝ) * Real.log (k : ℝ) := by
        have h160 : (160 : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
          calc
            (160 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (160 : ℕ)) := by
              rw [Real.log_pow]
              norm_num
            _ ≤ Real.log (k : ℝ) := Real.log_le_log (by positivity) hk_pow
        have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith
      linarith
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    calc
      (c / 320) * (k : ℝ) ^ (3 / 4 : ℝ)
          = (c / (4 * Real.log (k : ℝ))) * (k : ℝ) ^ (3 / 4 : ℝ) *
              ((1 / 80 : ℝ) * Real.log (k : ℝ)) := by
        field_simp
        ring
      _ ≤ (c / (4 * Real.log (k : ℝ))) * (k : ℝ) ^ (3 / 4 : ℝ) *
            (∑ w ∈ Finset.Icc 2 M, (1 : ℝ) / (w : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hharm (by positivity)
      _ ≤ ∑ w ∈ Finset.Icc 2 M, ((P w).card : ℝ) := hsum_lb
  · intro u hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨w, hw, huw⟩ := hu
    rw [Finset.mem_image] at huw
    obtain ⟨p, hp, rfl⟩ := huw
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hw2 : 2 ≤ w := (Finset.mem_Icc.mp hw).1
    have hwpos : (0 : ℝ) < (w : ℝ) := hw_pos w hw
    have hwle : (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) := hw_le_rpow w hw
    have hp_gt : (k : ℝ) / (w : ℝ) < (p : ℝ) := Nat.lt_of_floor_lt hp_ioc.1
    have hp_le : (p : ℝ) ≤ (k : ℝ) / (w : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) / (w : ℝ) :=
      (Nat.le_floor_iff (by positivity)).mp hp_ioc.2
    have hk_lt_wp_real : (k : ℝ) < (w : ℝ) * (p : ℝ) := by
      have := (div_lt_iff₀ hwpos).mp hp_gt
      linarith
    have hk_lt_wp : k < w * p := by exact_mod_cast hk_lt_wp_real
    have hwp_le_real : ((w * p : ℕ) : ℝ) ≤ (k : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) := by
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hp_le (le_of_lt hwpos)
      have h2 : (w : ℝ) * ((k : ℝ) / (w : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) / (w : ℝ)) =
          (k : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) := by
        field_simp
      linarith
    have hp_le_k : p ≤ k := by
      have hk34 : (k : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ) := by
        calc
          (k : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le' hk1 (by norm_num)
          _ = (k : ℝ) := Real.rpow_one _
      have h2p : (2 : ℝ) * (p : ℝ) ≤ (w : ℝ) * (p : ℝ) := by
        have hw2r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
        exact mul_le_mul_of_nonneg_right hw2r (by positivity)
      have hpr : (p : ℝ) ≤ (k : ℝ) := by
        have hwp' : (w : ℝ) * (p : ℝ) ≤ (k : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) := by
          exact_mod_cast hwp_le_real
        linarith
      exact_mod_cast hpr
    have hdiv_eq : k / p + 1 = w := by
      apply nat_div_add_one_eq hp_prime.pos hw2 hk_lt_wp
      have hsub_real : ((w - 1 : ℕ) : ℝ) * (p : ℝ) ≤ (k : ℝ) := by
        have hcast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          norm_num
        rw [hcast]
        have hwp' : (w : ℝ) * (p : ℝ) ≤ (k : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) := by
          exact_mod_cast hwp_le_real
        have hk34_le : (k : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ) / (w : ℝ) := by
          rw [le_div_iff₀ hwpos]
          calc
            (k : ℝ) ^ (3 / 4 : ℝ) * (w : ℝ)
                ≤ (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (1 / 40 : ℝ) :=
              mul_le_mul_of_nonneg_left hwle (by positivity)
            _ = (k : ℝ) ^ (31 / 40 : ℝ) := by
              rw [← Real.rpow_add hkpos]
              norm_num
            _ ≤ (k : ℝ) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le' hk1 (by norm_num)
            _ = (k : ℝ) := Real.rpow_one _
        linarith
      exact_mod_cast hsub_real
    exact ⟨hk_lt_wp, hwp_le_real, p, w, hp_prime, hp_le_k, hw2, hwle, rfl, hdiv_eq⟩

end OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H2_R1
