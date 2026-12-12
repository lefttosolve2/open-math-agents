import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3
import Mathlib.NumberTheory.Chebyshev
/-!
## A lower bound in a restricted family of prime intervals
Mertens I and two elementary power cutoffs suffice. We retain only
blocks of length at least two using at most half the terminal rank.
The terminal prime is above (x-1)^(13/25).
The Mertens estimate and its supporting lemmas are from @longvvy.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1.lean#L17-L360 (via LTS Wiki)

namespace OMA.E358H1

open Filter Finset Real ArithmeticFunction
open scoped BigOperators Topology

private lemma Ioc_zero_eq_Icc_one (n : ℕ) : Ioc 0 n = Icc 1 n := by
  ext k; simp only [mem_Ioc, mem_Icc]; omega

private lemma sum_Ico_sub_eq (h : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ m ∈ Ico A B, (h (m + 1) - h m) = h B - h A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [sum_Ico_succ_top hAB, ih]
    ring

private lemma sum_Ico_sub_rev (h : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ m ∈ Ico A B, (h m - h (m + 1)) = h A - h B := by
  have h1 : ∑ m ∈ Ico A B, (h m - h (m + 1)) = - ∑ m ∈ Ico A B, (h (m + 1) - h m) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun m _ => by ring
  rw [h1, sum_Ico_sub_eq h hAB]
  ring

private lemma sum_log_eq_sum_vonMangoldt_mul_div (n : ℕ) :
    ∑ k ∈ Icc 1 n, Real.log (k : ℝ) =
      ∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d := by
  have h1 : ∑ k ∈ Icc 1 n, Real.log (k : ℝ) =
      ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if d ∣ k then Λ d else 0 := by
    refine sum_congr rfl fun k hk => ?_
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    have hkn : k ≤ n := (mem_Icc.mp hk).2
    rw [← ArithmeticFunction.vonMangoldt_sum (n := k)]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc, ne_eq]
    constructor
    · rintro ⟨hd, _⟩
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by subst h; simp at hd; omega)
      exact ⟨⟨hd0, (Nat.le_of_dvd hk0 hd).trans hkn⟩, hd⟩
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, hk0.ne'⟩
  rw [h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ((Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
    have hbij : ((Icc 1 n).filter (fun k => d ∣ k)) =
        (Icc 1 (n / d)).image (fun m => d * m) := by
      ext k
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, m, rfl⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · by_contra hm0
          have : m = 0 := by omega
          subst this
          simp at hk1
        · exact (Nat.le_div_iff_mul_le hd0).mpr (by simpa [Nat.mul_comm] using hkn)
      · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd0 hm1, ?_⟩, ⟨m, rfl⟩⟩
        calc
          d * m ≤ d * (n / d) := Nat.mul_le_mul_left d hmn
          _ ≤ n := Nat.mul_div_le n d
    rw [hbij, card_image_of_injective _ (fun a b h => mul_left_cancel₀ hd0.ne' h), Nat.card_Icc]
    exact Nat.add_sub_cancel (n / d) 1
  rw [hcard]

private lemma n_mul_log_sub_le_sum_log (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) ≤ (∑ k ∈ Icc 1 n, Real.log (k : ℝ)) + (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1R : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hratio : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1R hnR)
      have h2 : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        field_simp [hnR.ne']
        ring
      linarith
    have hmul : (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 := by
      calc
        (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio hnR.le
        _ = 1 := mul_one_div_cancel hnR.ne'
    have hlog_eq : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
        Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
      Real.log_div hn1R.ne' hnR.ne'
    rw [hlog_eq] at hmul
    push_cast
    nlinarith

private lemma sum_log_le_n_mul_log (n : ℕ) :
    ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  calc
    ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ≤ ∑ _k ∈ Icc 1 n, Real.log (n : ℝ) := by
      refine sum_le_sum fun k hk => ?_
      have hk1 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hk).2
      exact Real.log_le_log hk1 hkn
    _ = (n : ℝ) * Real.log (n : ℝ) := by simp

private lemma sum_vonMangoldt_div_bounds (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 1 ≤ ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) ∧
      ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) ≤ Real.log (n : ℝ) + (Real.log 4 + 4) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv_le (d : ℕ) (hd : d ∈ Icc 1 n) : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    exact (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  have hdiv_ge (d : ℕ) (hd : d ∈ Icc 1 n) : (n : ℝ) / (d : ℝ) ≤ ((n / d : ℕ) : ℝ) + 1 := by
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hlt : n < (n / d + 1) * d := by
      have := Nat.lt_div_mul_add hd0 (a := n)
      linarith [Nat.add_mul (n / d) 1 d]
    have hltR : (n : ℝ) ≤ ((n / d : ℕ) + 1 : ℝ) * d := by
      exact_mod_cast hlt.le
    exact (div_le_iff₀ hdR).mpr hltR
  have hsum_le : ∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d ≤
      (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc
      ((n / d : ℕ) : ℝ) * Λ d ≤ ((n : ℝ) / (d : ℝ)) * Λ d :=
        mul_le_mul_of_nonneg_right (hdiv_le d hd) hΛ
      _ = (n : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hpsi : ∑ d ∈ Icc 1 n, Λ d ≤ (Real.log 4 + 4) * (n : ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) hnR.le
    simpa [Chebyshev.psi, Nat.floor_natCast, Ioc_zero_eq_Icc_one] using h
  have hsum_ge : (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) ≤
      (∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d) + (Real.log 4 + 4) * (n : ℝ) := by
    have h1 : (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) ≤
        ∑ d ∈ Icc 1 n, (((n / d : ℕ) : ℝ) + 1) * Λ d := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      calc
        (n : ℝ) * (Λ d / (d : ℝ)) = ((n : ℝ) / (d : ℝ)) * Λ d := by ring
        _ ≤ (((n / d : ℕ) : ℝ) + 1) * Λ d := mul_le_mul_of_nonneg_right (hdiv_ge d hd) hΛ
    have h2 : ∑ d ∈ Icc 1 n, (((n / d : ℕ) : ℝ) + 1) * Λ d =
        (∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d) + ∑ d ∈ Icc 1 n, Λ d := by
      simp only [add_mul, one_mul, sum_add_distrib]
    linarith
  have hlog := sum_log_eq_sum_vonMangoldt_mul_div n
  have hlow := n_mul_log_sub_le_sum_log n
  have hhi := sum_log_le_n_mul_log n
  constructor
  · have hmul : (n : ℝ) * (Real.log (n : ℝ) - 1) ≤ (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hmul hnR
  · have hmul : (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) ≤
        (n : ℝ) * (Real.log (n : ℝ) + (Real.log 4 + 4)) := by
      linarith
    exact le_of_mul_le_mul_left hmul hnR

private lemma sum_by_parts (f g : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ m ∈ Ioc A B, (f m - f (m - 1)) * g m =
      f B * g B - f A * g A +
        ∑ m ∈ Ico A B, f m * (g m - g (m + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    have hIoc : Ioc A (B + 1) = insert (B + 1) (Ioc A B) := by
      ext k; simp only [mem_insert, mem_Ioc]; omega
    have hnot : B + 1 ∉ Ioc A B := by simp
    rw [hIoc, sum_insert hnot, ih, sum_Ico_succ_top hAB]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sqrt_diff_bound (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) ≤
      2 * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hsm1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1
  have hdiff_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
  have hsq_diff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
      (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
    have : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (m : ℝ)) ^ 2 = 1 := by
      rw [Real.sq_sqrt hm1.le, Real.sq_sqrt hm0.le]
      push_cast
      ring
    linarith
  have h1 : 1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
      1 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by
    have hmul : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) =
        1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) :=
      eq_one_div_of_mul_eq_one_left hsq_diff
    rw [div_sub_div (1 : ℝ) (1 : ℝ) hsm.ne' hsm1.ne', one_mul, mul_one, hmul]
    field_simp [hsm.ne', hsm1.ne']
  rw [h1, show 2 * (1 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
      (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)))) =
      2 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) by ring]
  have hm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
  have hprod : Real.sqrt ((m + 1 : ℕ) : ℝ) *
      (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤ 2 * ((m : ℝ) + 1) := by
    calc
      Real.sqrt ((m + 1 : ℕ) : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
          Real.sqrt ((m + 1 : ℕ) : ℝ) * (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
        gcongr
        linarith
      _ = 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 := by ring
      _ = 2 * ((m + 1 : ℕ) : ℝ) := by rw [Real.sq_sqrt hm1.le]
      _ = 2 * ((m : ℝ) + 1) := by push_cast; ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) =
        (Real.sqrt (m : ℝ)) ^ 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by ring
    _ = (m : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by rw [Real.sq_sqrt hm0.le]
    _ ≤ (m : ℝ) * (2 * ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hprod hm0.le
    _ = 2 * ((m : ℝ) * ((m : ℝ) + 1)) := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1.lean#L243-L360 (via LTS Wiki)
private lemma sum_primes_log_div_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log (n : ℝ) - C ≤
        ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        Real.log (n : ℝ) + C := by
  obtain ⟨C1, hC1⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC1_nonneg : 0 ≤ C1 := by
    have h := hC1 2
    have hpos : 0 ≤ Chebyshev.psi 2 - Chebyshev.theta 2 :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi 2)
    have hsq : 0 < Real.sqrt 2 := by positivity
    exact nonneg_of_mul_nonneg_left (hpos.trans h) hsq
  let C := max (3 * C1 + 1) (Real.log 4 + 4)
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC0, fun n hn => ?_⟩
  let S (m : ℕ) : ℝ := ∑ p ∈ (Icc 1 m).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  let V (m : ℕ) : ℝ := ∑ d ∈ Icc 1 m, Λ d / (d : ℝ)
  have hVb := sum_vonMangoldt_div_bounds n hn
  have hS_le_V : S n ≤ V n := by
    dsimp [S, V]
    rw [sum_filter]
    refine sum_le_sum fun d _ => ?_
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hdiff_eq : V n - S n = ∑ m ∈ Ioc 0 n,
      ((Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) -
        (Chebyshev.psi ((m - 1 : ℕ) : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ))) * (1 / (m : ℝ)) := by
    dsimp [V, S]
    rw [sum_filter, ← sum_sub_distrib, Ioc_zero_eq_Icc_one]
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hIcc_ins : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hm_not : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
    have hpsi : Chebyshev.psi (m : ℝ) - Chebyshev.psi ((m - 1 : ℕ) : ℝ) = Λ m := by
      simp only [Chebyshev.psi, Nat.floor_natCast, Ioc_zero_eq_Icc_one]
      rw [hIcc_ins, sum_insert hm_not]
      ring
    have htheta : Chebyshev.theta (m : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ) =
        if m.Prime then Real.log (m : ℝ) else 0 := by
      simp only [Chebyshev.theta, Nat.floor_natCast, Ioc_zero_eq_Icc_one]
      rw [sum_filter, sum_filter, hIcc_ins, sum_insert hm_not]
      split_ifs <;> ring
    have hsub : (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) -
        (Chebyshev.psi ((m - 1 : ℕ) : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ)) =
        Λ m - (if m.Prime then Real.log (m : ℝ) else 0) := by linarith
    rw [hsub]
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; ring
    · ring
  have hparts := sum_by_parts (fun m : ℕ => Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ))
    (fun m => 1 / (m : ℝ)) 0 n (Nat.zero_le n)
  have h0_diff : Chebyshev.psi ((0 : ℕ) : ℝ) - Chebyshev.theta ((0 : ℕ) : ℝ) = 0 := by
    simp [Chebyshev.psi_zero, Chebyshev.theta_zero]
  rw [h0_diff, zero_mul, sub_zero] at hparts
  rw [hparts] at hdiff_eq
  have hsum_bound : ∑ m ∈ Ico 0 n, (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) *
      (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) ≤ 2 * C1 := by
    have hsplit : ∑ m ∈ Ico 0 n, (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) *
        (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
        ∑ m ∈ Ico 1 n, (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) *
          (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
      rw [show Ico 0 n = insert 0 (Ico 1 n) by
        ext k; simp only [mem_insert, mem_Ico]; omega]
      rw [sum_insert (by simp)]
      simp
    rw [hsplit]
    calc
      ∑ m ∈ Ico 1 n, (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) *
          (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) ≤
          ∑ m ∈ Ico 1 n, (C1 * Real.sqrt (m : ℝ)) *
            (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
        refine sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
        have h1 : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          push_cast
          field_simp [hm0.ne']
          ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (hC1 m) (by positivity)
      _ = ∑ m ∈ Ico 1 n, C1 * (Real.sqrt (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) := by
        refine sum_congr rfl fun m _ => by ring
      _ ≤ ∑ m ∈ Ico 1 n, C1 * (2 * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ))) := by
        refine sum_le_sum fun m hm => ?_
        exact mul_le_mul_of_nonneg_left (sqrt_diff_bound m (mem_Ico.mp hm).1) hC1_nonneg
      _ = 2 * C1 * ∑ m ∈ Ico 1 n, (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ => by ring
      _ ≤ 2 * C1 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_Ico_sub_rev (fun m : ℕ => 1 / Real.sqrt (m : ℝ)) hn]
        have hnn : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
        simp only [Nat.cast_one, Real.sqrt_one, div_one]
        linarith
      _ = 2 * C1 := mul_one _
  have hfirst : (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * (1 / (n : ℝ)) ≤ C1 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq hn0.le
    calc
      (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * (1 / (n : ℝ)) ≤
          (C1 * Real.sqrt (n : ℝ)) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (hC1 n) (by positivity)
      _ ≤ (C1 * (n : ℝ)) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC1_nonneg) (by positivity)
      _ = C1 := by field_simp [hn0.ne']
  have hVS : V n - S n ≤ 3 * C1 := by linarith
  constructor
  · have : Real.log (n : ℝ) - 1 - 3 * C1 ≤ S n := by linarith [hVb.1]
    have hC_ge : 3 * C1 + 1 ≤ C := le_max_left _ _
    linarith
  · have hC_ge : Real.log 4 + 4 ≤ C := le_max_right _ _
    linarith [hVb.2]

/-- Two cutoffs suffice. Give the lower part of the prime interval
an extra third of its Real.log weight. -/
private lemma reciprocal :
    ∀ᶠ B : ℕ in atTop,
      (0.54 : ℝ) ≤ ∑ p ∈ (Ioc ⌊(B:ℝ)^(13/25:ℝ)⌋₊ B).filter Nat.Prime, 1/(p:ℝ) := by
  obtain ⟨C,c0,S⟩ := sum_primes_log_div_bounds
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (200*(C+1))] with B hB big
  change 200*(C+1) ≤ Real.log B at big
  have B1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have B0 : (0:ℝ) < B := by linarith
  let A := ⌊(B:ℝ)^(13/25:ℝ)⌋₊
  let T := ⌊(B:ℝ)^(3/4:ℝ)⌋₊
  have a1 : 1 ≤ A := Nat.le_floor (by simpa using
    (one_le_rpow B1 (by norm_num : (0:ℝ) ≤ 13/25)))
  have at' : A ≤ T := Nat.floor_mono (rpow_le_rpow_of_exponent_le B1 (by norm_num : (13/25:ℝ) ≤ 3/4))
  have tb : T ≤ B := by
    have le := rpow_le_rpow_of_exponent_le B1 (by norm_num : (3/4:ℝ) ≤ 1)
    simpa [T] using Nat.floor_mono le
  have logA : Real.log A ≤ 13/25*Real.log B := by
    rw [← log_rpow B0]
    exact log_le_log (by exact_mod_cast (show 0 < A by omega)) (Nat.floor_le (by positivity))
  have logT : Real.log T ≤ 3/4*Real.log B := by
    rw [← log_rpow B0]
    exact log_le_log (by exact_mod_cast (show 0 < T by omega)) (Nat.floor_le (by positivity))
  have lower : 3/4*Real.log B ≤ 1+Real.log T := by
    have t1 : (1:ℝ) ≤ T := by exact_mod_cast a1.trans at'
    have h : (B:ℝ)^(3/4:ℝ) < T+1 := Nat.lt_floor_add_one _
    have hlog := log_le_log (Real.rpow_pos_of_pos B0 (3/4))
      (show (B:ℝ)^(3/4:ℝ) ≤ 2*T by linarith)
    rw [log_rpow B0,log_mul (by norm_num) (by linarith)] at hlog
    linarith [Real.log_two_lt_d9]
  let P (n : ℕ) := (Ioc A n).filter Nat.Prime
  let w (p : ℕ) := Real.log p / (p:ℝ)
  have portion (n : ℕ) (an : A ≤ n) : Real.log n - Real.log A - 2*C ≤ ∑ p ∈ P n, w p := by
    have sub : (Icc 1 A).filter Nat.Prime ⊆ (Icc 1 n).filter Nat.Prime :=
      filter_subset_filter _ (Icc_subset_Icc_right an)
    have diff : P n = (Icc 1 n).filter Nat.Prime \ (Icc 1 A).filter Nat.Prime := by
      ext p
      rw [Finset.mem_sdiff]
      simp only [P,mem_filter,mem_Ioc,mem_Icc]
      by_cases prime : p.Prime <;> simp [prime]
      omega
    rw [diff, sum_sdiff_eq_sub sub]
    unfold w
    linarith only [(S n (a1.trans an)).1,(S A a1).2]
  let extra (p : ℕ) := Real.log B * (1/(p:ℝ)) - w p
  have gain : (∑ p ∈ P T, w p)/3 ≤ ∑ p ∈ P B, extra p := by
    rw [sum_div]
    refine le_trans (sum_le_sum (s := P T) (g := extra) ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right tb)) ?_)
    · intro p hp
      have ⟨_,lt⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      have pos : 0 < (p:ℝ) := by
        have := (mem_Ioc.mp (mem_filter.mp hp).1).1
        exact_mod_cast (show 0 < p by omega)
      have lg := (log_le_log pos (by exact_mod_cast lt : (p:ℝ) ≤ T)).trans logT
      unfold extra w
      field_simp
      linarith
    · intro p hp _
      obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      have pos : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
      have h := log_le_log pos (by exact_mod_cast hi : (p:ℝ) ≤ B)
      unfold extra w
      field_simp
      linarith
  unfold extra at gain
  rw [sum_sub_distrib,← mul_sum] at gain
  have lg : 0 < Real.log B := by linarith
  change (0.54:ℝ) ≤ ∑ p ∈ P B, 1/(p:ℝ)
  apply le_of_mul_le_mul_left _ lg
  linarith only [gain,portion T at',portion B (at'.trans tb),logA,lower,big,c0]

/-- The selected lengths use no more than half the available prime ranks. -/
private lemma room :
    ∀ᶠ B : ℕ in atTop, ∀ p ∈ (Ioc ⌊(B:ℝ)^(13/25:ℝ)⌋₊ B).filter Nat.Prime,
      2 * (B/p) ≤ Nat.count Nat.Prime p := by
  have sm := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/25)).tendsto_div_nhds_zero
  have ev := (sm.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/12)
  filter_upwards [ev,eventually_ge_atTop (2:ℕ)] with B h hB
  have B0 : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have lg : 0 < Real.log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  change Real.log B / (B:ℝ)^(1/25:ℝ) < 1/12 at h
  have hs := (div_lt_iff₀ (rpow_pos_of_pos B0 _)).mp h
  intro p hp
  obtain ⟨ab,pP⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := mem_Ioc.mp ab
  have p1 : 1 < (p:ℝ) := by exact_mod_cast pP.one_lt
  have p0 : 0 < (p:ℝ) := by linarith
  have pB : (p:ℝ) ≤ B := by exact_mod_cast hi
  have pb : (B:ℝ)^(13/25:ℝ) < p := by
    by_contra! hle
    exact lo.not_ge (Nat.le_floor hle)
  have big : 12 * B * Real.log B < (p:ℝ)^2 := by
    calc
      _ < (B:ℝ) * (B:ℝ)^(1/25:ℝ) := by nlinarith [mul_lt_mul_of_pos_left hs B0]
      _ = ((B:ℝ)^(13/25:ℝ))^2 := by
        rw [← rpow_mul_natCast B0.le, show (13/25:ℝ)*↑(2:ℕ) = 1+1/25 by norm_num,
          rpow_add B0,rpow_one]
      _ < _ := by gcongr
  have count : Nat.primeCounting p = Nat.count Nat.Prime p + 1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ, if_pos pP]
  have low := (div_le_iff₀ (log_pos p1)).mp (Chebyshev.pi_ge p)
  rw [count,Nat.cast_add,Nat.cast_one] at low
  have aux := log_le_log (by linarith : 0 < (p:ℝ)+1)
    (show (p:ℝ)+1 ≤ (p:ℝ)^2 by
      have : (2:ℝ) ≤ p := by exact_mod_cast pP.two_le
      nlinarith)
  rw [log_pow] at aux
  push_cast at aux
  have gap := log_le_log p0 pB
  have key : (p:ℝ)/2 ≤ ((Nat.count Nat.Prime p:ℝ)+3)*Real.log B := by
    nlinarith [Real.log_two_gt_d9,
      mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) (Nat.count Nat.Prime p))]
  have div : ((B/p:ℕ):ℝ)*p ≤ B := by exact_mod_cast Nat.div_mul_le_self B p
  have endp : 2*((B/p:ℕ):ℝ) ≤ Nat.count Nat.Prime p := by
    apply le_of_mul_le_mul_right _ (mul_pos p0 lg)
    linarith [mul_pos B0 lg, mul_le_mul_of_nonneg_right key p0.le,
      mul_le_mul_of_nonneg_right div lg.le,mul_le_mul_of_nonneg_right pB lg.le]
  exact_mod_cast endp

private lemma few : ∀ᶠ B : ℕ in atTop, (Nat.primeCounting B:ℝ) ≤ 0.001*B := by
  have h := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) one_pos)
  filter_upwards [h, (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1000*(Real.log 4+1))]
    with B bd lg
  simp only [Nat.floor_natCast] at bd
  change 1000*(Real.log 4+1) ≤ Real.log B at lg
  have pos : 0 < Real.log B := by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  refine bd.trans ((div_le_iff₀ pos).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) B)]

/-- A linear family strictly inside the set of blocks. Every selected
block ends at a prime above (x-1)^(13/25), has at least two terms
and starts after the midpoint of the terminal rank. -/
theorem restricted :
    let total (b : ℕ) := ∑ i ∈ range b, Nat.nth Nat.Prime (i+1)
    let blocks (x : ℕ) := ((range x) ×ˢ (range x)).filter fun p =>
      p.1 + 2 ≤ p.2 ∧ p.2 ≤ 2*p.1 ∧
      ⌊((x-1:ℕ):ℝ)^(13/25:ℝ)⌋₊ < Nat.nth Nat.Prime p.2 ∧ total p.2 - total p.1 < x
    ∀ᶠ x : ℕ in atTop, 53*x ≤ 100 * (blocks x).card := by
  intro total blocks
  have shift : Tendsto (fun x : ℕ => x-1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b+1)).mono fun x hx => by omega
  filter_upwards [shift.eventually reciprocal, shift.eventually room,
    shift.eventually few, eventually_ge_atTop 1000] with x inv space pi hx
  let B := x-1
  let S := (Ioc ⌊(B:ℝ)^(13/25:ℝ)⌋₊ B).filter Nat.Prime
  let D := S.sigma (fun p => Icc 2 (B/p))
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun z =>
    (Nat.count Nat.Prime z.1-z.2, Nat.count Nat.Prime z.1)
  have fitting {z : Σ _ : ℕ, ℕ} (hz : z ∈ D) :
      z.1.Prime ∧ 2*z.2 ≤ Nat.count Nat.Prime z.1 := by
    obtain ⟨hp,hk⟩ := mem_sigma.mp hz
    exact ⟨(mem_filter.mp hp).2, (Nat.mul_le_mul_left 2 (mem_Icc.mp hk).2).trans (space _ hp)⟩
  have maps : ∀ z ∈ D, f z ∈ blocks x := by
    rintro ⟨p,k⟩ hz
    obtain ⟨hp,roomk⟩ := fitting hz
    obtain ⟨mem,len⟩ := mem_sigma.mp hz
    obtain ⟨pa,pb⟩ := mem_Ioc.mp (mem_filter.mp mem).1
    obtain ⟨kl,ku⟩ := mem_Icc.mp len
    dsimp only at pa pb kl ku
    let j := Nat.count Nat.Prime p
    have jx : j < x := (Nat.count_le Nat.Prime).trans_lt (by omega)
    have len' : 2*k ≤ j := roomk
    have he : Nat.nth Nat.Prime j = p := Nat.nth_count hp
    change (j-k,j) ∈ _
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_range.mpr jx⟩,?_,?_,?_,?_⟩
    · change j-k+2 ≤ j
      omega
    · change j ≤ 2*(j-k)
      omega
    · change _ < Nat.nth Nat.Prime j
      rwa [he]
    change total j - total (j-k) < x
    dsimp only [total]
    rw [← sum_range_add_sum_Ico (fun i => Nat.nth Nat.Prime (i+1)) (Nat.sub_le j k),
      Nat.add_sub_cancel_left]
    calc
      _ ≤ ∑ _ ∈ Ico (j-k) j, p := by
        apply sum_le_sum
        intro i hi
        exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
          (show i+1 ≤ j from (mem_Ico.mp hi).2)).trans_eq he
      _ = k*p := by simp [Nat.sub_sub_self (show k ≤ j by omega)]
      _ ≤ B := (Nat.mul_le_mul_right p ku).trans (Nat.div_mul_le_self B p)
      _ < x := by omega
  have inj : Set.InjOn f (D:Set _) := by
    rintro ⟨p,k⟩ ha ⟨q,l⟩ hb eq
    obtain ⟨hp,ap⟩ := fitting ha
    obtain ⟨hq,aq⟩ := fitting hb
    dsimp only at hp hq
    change 2*k ≤ Nat.count Nat.Prime p at ap
    change 2*l ≤ Nat.count Nat.Prime q at aq
    simp only [f,Prod.mk.injEq] at eq
    have pq : p = q := by rw [← Nat.nth_count hp,← Nat.nth_count hq,eq.2]
    subst q
    rw [show k = l by omega]
  have dom : D.card ≤ (blocks x).card := card_le_card_of_injOn f maps inj
  have sparse : (S.card:ℝ) ≤ 0.001*B := by
    apply le_trans _ pi
    change (S.card:ℝ) ≤ (Nat.primeCounting B:ℝ)
    rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
    exact Nat.cast_le.mpr (card_le_card fun p hp => mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp hp).1).2),
       (mem_filter.mp hp).2⟩)
  have approx : (B:ℝ) * (∑ p ∈ S, 1/(p:ℝ)) ≤ D.card + 2*(S.card:ℝ) := by
    have expand : (2:ℝ)*S.card = ∑ _ ∈ S, (2:ℝ) := by simp [mul_comm]
    unfold D
    rw [expand,card_sigma,Nat.cast_sum,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro p hp
    have pp := (mem_filter.mp hp).2.pos
    have hi : B < ((B/p:ℕ)+1)*p := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ _ pp
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    exact_mod_cast hi.le.trans (Nat.mul_le_mul_right p (by rw [Nat.card_Icc]; omega))
  change (0.54:ℝ) ≤ ∑ p ∈ S, 1/(p:ℝ) at inv
  have b : (B:ℝ) = x-1 := by rw [show B = x-1 by rfl,Nat.cast_sub (by omega),Nat.cast_one]
  have bound : 53*(x:ℝ) ≤ 100*(D.card:ℝ) := by
    have scale : (B:ℝ) * 0.54 ≤ D.card + 2*(S.card:ℝ) :=
      (mul_le_mul_of_nonneg_left inv (Nat.cast_nonneg B)).trans approx
    have low : (1000:ℝ) ≤ x := by exact_mod_cast hx
    norm_num at scale sparse
    linarith only [low,b,scale,sparse]
  exact (show 53*x ≤ 100*D.card by exact_mod_cast bound).trans (Nat.mul_le_mul_left _ dom)

end OMA.E358H1

theorem OMA.solution :
    OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3.H1 := by
  filter_upwards [OMA.E358H1.restricted] with x hx
  have sub : ((Finset.range x ×ˢ Finset.range x).filter fun p =>
      p.1 + 2 ≤ p.2 ∧ p.2 ≤ 2*p.1 ∧
      ⌊((x-1:ℕ):ℝ)^(13/25:ℝ)⌋₊ < Nat.nth Nat.Prime p.2 ∧
      (∑ i ∈ Finset.range p.2, Nat.nth Nat.Prime (i+1)) -
        (∑ i ∈ Finset.range p.1, Nat.nth Nat.Prime (i+1)) < x) ⊆
      ((Finset.range x ×ˢ Finset.range x).filter fun p =>
        p.1 < p.2 ∧ (∑ i ∈ Finset.range p.2, Nat.nth Nat.Prime (i+1)) -
          (∑ i ∈ Finset.range p.1, Nat.nth Nat.Prime (i+1)) < x) := by
    intro p hp
    obtain ⟨m,lo,_,_,w⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨m,by omega,w⟩
  have le := Nat.mul_le_mul_left 100 (Finset.card_le_card sub)
  omega
