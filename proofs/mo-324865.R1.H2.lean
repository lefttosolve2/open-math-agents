import OMAReductions.R_mo_324865_R1
import Mathlib

/-!
# Proof of `mo-324865.R1.H2`

Proves that for every `n ≥ 1` and every `z ∈ ℂ \ {0}` with `z ^ (∑ i ∈ range n, i) = 1`,
the `q`-factorial evaluation `∏ i ∈ range n, ∑ j ∈ range (i + 1), z ^ j` is not equal to `-1`.
-/

open Polynomial Finset

private noncomputable def qfactQ (n : ℕ) : ℚ[X] :=
  (∏ i ∈ range n, ∑ j ∈ range (i + 1), (X : ℚ[X]) ^ j) + 1

private lemma aeval_qfactQ (n : ℕ) (w : ℂ) :
    aeval w (qfactQ n) = (∏ i ∈ range n, ∑ j ∈ range (i + 1), w ^ j) + 1 := by
  unfold qfactQ
  simp only [map_add, map_prod, map_sum, map_pow, aeval_X, map_one]

private lemma norm_exp_two_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((2 * θ : ℝ) * Complex.I) - 1‖ = 2 * |Real.sin θ| := by
  have hsplit : Complex.exp ((2 * θ : ℝ) * Complex.I) - 1 =
      Complex.exp ((θ : ℝ) * Complex.I) *
        (Complex.exp ((θ : ℝ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((θ : ℝ) : ℂ) * Complex.I + ((θ : ℝ) : ℂ) * Complex.I =
        ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : ((θ : ℝ) : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  have hdiff : Complex.exp ((θ : ℝ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    have hc : Complex.cos ((-θ : ℝ) : ℂ) = (Real.cos (-θ) : ℂ) := (Complex.ofReal_cos (-θ)).symm
    have hs : Complex.sin ((-θ : ℝ) : ℂ) = (Real.sin (-θ) : ℂ) := (Complex.ofReal_sin (-θ)).symm
    have hc0 : Complex.cos ((θ : ℝ) : ℂ) = (Real.cos θ : ℂ) := (Complex.ofReal_cos θ).symm
    have hs0 : Complex.sin ((θ : ℝ) : ℂ) = (Real.sin θ : ℂ) := (Complex.ofReal_sin θ).symm
    rw [hc, hs, hc0, hs0, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hsplit, hdiff, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  norm_num

private lemma sin_pi_div_le {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    Real.sin (Real.pi / m) ≤ Real.sin (k * Real.pi / m) := by
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hhalf : 2 * k ≤ m
  · have h2k : 2 * (k : ℝ) ≤ m := by exact_mod_cast hhalf
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [div_pos hpi hm_pos]
    · rw [div_le_div_iff₀ hm_pos (by norm_num)]
      nlinarith
    · exact div_le_div_of_nonneg_right (by nlinarith) hm_pos.le
  · have h2k : (m : ℝ) < 2 * k := by
      have hgt : m < 2 * k := by omega
      exact_mod_cast hgt
    have hsub : Real.sin (k * Real.pi / m) = Real.sin (((m - k : ℕ) : ℝ) * Real.pi / m) := by
      rw [Nat.cast_sub (by omega)]
      have heq : (m - (k : ℝ)) * Real.pi / m = Real.pi - k * Real.pi / m := by
        field_simp
      rw [heq, Real.sin_pi_sub]
    rw [hsub]
    have hmk1 : (1 : ℝ) ≤ ((m - k : ℕ) : ℝ) := by
      have h1 : 1 ≤ m - k := by omega
      exact_mod_cast h1
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [div_pos hpi hm_pos]
    · rw [Nat.cast_sub (by omega), div_le_div_iff₀ hm_pos (by norm_num)]
      nlinarith
    · exact div_le_div_of_nonneg_right (by nlinarith) hm_pos.le

private lemma geom_factor_norm_bounds {m : ℕ} (hm4 : 4 ≤ m) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    (∀ k : ℕ, 1 ≤ k → k < m → 1 ≤ ‖∑ j ∈ range k, ζ ^ j‖) ∧
      1 < ‖∑ j ∈ range 2, ζ ^ j‖ := by
  intro ζ
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hprim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm0
  have hne1 : ζ ≠ 1 := hprim.ne_one (by omega)
  have hsub_ne : ζ - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin1_pos : 0 < Real.sin (Real.pi / m) := by
    apply Real.sin_pos_of_pos_of_lt_pi (div_pos hpi hm_pos)
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact (div_lt_iff₀ hm_pos).mpr (by nlinarith)
  have hnorm_zeta : ‖ζ - 1‖ = 2 * Real.sin (Real.pi / m) := by
    have heq : 2 * (Real.pi : ℂ) * Complex.I / m =
        ((2 * (Real.pi / m) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp [ζ]
    rw [heq, norm_exp_two_mul_I_sub_one, abs_of_pos hsin1_pos]
  have hnorm_k : ∀ k : ℕ, 1 ≤ k → k < m →
      ‖∑ j ∈ range k, ζ ^ j‖ = Real.sin (k * Real.pi / m) / Real.sin (Real.pi / m) := by
    intro k hk1 hkm
    have hid : (ζ - 1) * (∑ j ∈ range k, ζ ^ j) = ζ ^ k - 1 := mul_geom_sum ζ k
    have hnorm_mul := congrArg norm hid
    rw [norm_mul, hnorm_zeta] at hnorm_mul
    have hpow_eq : ζ ^ k = Complex.exp (((2 * (k * Real.pi / m) : ℝ) : ℂ) * Complex.I) := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hsink_pos : 0 < Real.sin (k * Real.pi / m) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have hkr : (k : ℝ) < m := by exact_mod_cast hkm
        exact (div_lt_iff₀ hm_pos).mpr (by nlinarith)
    rw [hpow_eq, norm_exp_two_mul_I_sub_one, abs_of_pos hsink_pos] at hnorm_mul
    exact (eq_div_iff hsin1_pos.ne').mpr (by linarith)
  refine ⟨?_, ?_⟩
  · intro k hk1 hkm
    rw [hnorm_k k hk1 hkm]
    exact (one_le_div hsin1_pos).mpr (sin_pi_div_le hk1 hkm)
  · rw [hnorm_k 2 (by omega) (by omega)]
    apply (one_lt_div hsin1_pos).mpr
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · linarith [div_pos hpi hm_pos]
    · rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have hm4_r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      push_cast
      nlinarith
    · exact div_lt_div_of_pos_right (by push_cast; linarith) hm_pos

theorem OMA.solution : OMA.R_mo_324865_R1.H2 := by
  intro n hn z hz hz_pow hbad
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn1
  · norm_num [Finset.prod_range_succ, Finset.sum_range_succ] at hbad
  rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn2
  · have hz1 : z = 1 := by simpa [Finset.sum_range_succ] using hz_pow
    subst hz1
    norm_num [Finset.prod_range_succ, Finset.sum_range_succ] at hbad
  have hn3 : 3 ≤ n := by omega
  set N : ℕ := ∑ i ∈ range n, i
  have hN_pos : 0 < N := by
    have hmem : 2 ∈ range n := mem_range.mpr (by omega)
    have hle : 2 ≤ N := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    omega
  set m : ℕ := orderOf z
  have hm_dvd : m ∣ N := orderOf_dvd_of_pow_eq_one hz_pow
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hN_pos
  by_cases hm1 : m = 1
  · have hz1 : z = 1 := orderOf_eq_one_iff.mp hm1
    subst hz1
    have hpos_prod : 0 < ∏ i ∈ range n, (i + 1) :=
      Finset.prod_pos fun i _ => Nat.succ_pos i
    have hcast : (∏ i ∈ range n, ∑ j ∈ range (i + 1), (1 : ℂ) ^ j) =
        ((∏ i ∈ range n, (i + 1) : ℕ) : ℂ) := by
      push_cast
      simp
    rw [hcast] at hbad
    have hre := congrArg Complex.re hbad
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    linarith
  by_cases hmn : m ≤ n
  · have hm2 : 2 ≤ m := by omega
    have hzm1 : z ^ m = 1 := pow_orderOf_eq_one z
    have hzne1 : z ≠ 1 := fun heq => hm1 (orderOf_eq_one_iff.mpr heq)
    have hfac0 : ∑ j ∈ range m, z ^ j = 0 := by
      have hm_geom : (z - 1) * ∑ j ∈ range m, z ^ j = 0 := by
        rw [mul_geom_sum, hzm1, sub_self]
      exact (mul_eq_zero.mp hm_geom).resolve_left (sub_ne_zero.mpr hzne1)
    have hmem : m - 1 ∈ range n := mem_range.mpr (by omega)
    have hprod0 : (∏ i ∈ range n, ∑ j ∈ range (i + 1), z ^ j) = 0 := by
      apply Finset.prod_eq_zero hmem
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hfac0
    rw [hprod0] at hbad
    norm_num at hbad
  · have hm_gt : n < m := by omega
    have hm4 : 4 ≤ m := by omega
    have hz_prim : IsPrimitiveRoot z m := IsPrimitiveRoot.orderOf z
    have haeval_z : aeval z (qfactQ n) = 0 := by
      rw [aeval_qfactQ, hbad, neg_add_cancel]
    have hmin_dvd : minpoly ℚ z ∣ qfactQ n := minpoly.dvd ℚ z haeval_z
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hz_prim hm_pos] at hmin_dvd
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hζ_prim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
    have haeval_cyc : aeval ζ (Polynomial.cyclotomic m ℚ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ_prim.isRoot_cyclotomic hm_pos
    have haeval_ζ : aeval ζ (qfactQ n) = 0 :=
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hmin_dvd haeval_cyc
    rw [aeval_qfactQ] at haeval_ζ
    have hprod_ζ : (∏ i ∈ range n, ∑ j ∈ range (i + 1), ζ ^ j) = -1 :=
      eq_neg_of_add_eq_zero_left haeval_ζ
    obtain ⟨hge1, hgt1⟩ := geom_factor_norm_bounds hm4
    change (∀ k : ℕ, 1 ≤ k → k < m → 1 ≤ ‖∑ j ∈ range k, ζ ^ j‖) at hge1
    change 1 < ‖∑ j ∈ range 2, ζ ^ j‖ at hgt1
    have h1_mem : 1 ∈ range n := mem_range.mpr (by omega)
    have hnorm_finset : ∀ (S : Finset ℕ),
        ‖∏ i ∈ S, ∑ j ∈ range (i + 1), ζ ^ j‖ = ∏ i ∈ S, ‖∑ j ∈ range (i + 1), ζ ^ j‖ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul, ih]
    have hnorm_prod : 1 < ‖∏ i ∈ range n, ∑ j ∈ range (i + 1), ζ ^ j‖ := by
      rw [← Finset.insert_erase h1_mem, Finset.prod_insert (Finset.notMem_erase 1 _), norm_mul,
        hnorm_finset]
      have hrest : 1 ≤ ∏ i ∈ (range n).erase 1, ‖∑ j ∈ range (i + 1), ζ ^ j‖ := by
        apply Finset.one_le_prod
        intro i hi
        have hi_lt : i < n := mem_range.mp (mem_of_mem_erase hi)
        exact hge1 (i + 1) (by omega) (by omega)
      nlinarith
    rw [hprod_ζ, norm_neg, norm_one] at hnorm_prod
    linarith
