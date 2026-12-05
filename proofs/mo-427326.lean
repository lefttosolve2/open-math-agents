import OMAStatements.S_mo_427326

-- Problem: Reshuffling power series (aka Melvin–Morton expansion in knot theory)
-- Upstream: formal-conjectures statements/mo-427326.lean:0 (declaration OMA.S_mo_427326.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Proof of OMA.S_mo_427326.main: all five parts hold; part 1 uses Irrational (π ^ 2),
-- proved below by adapting Cartwright's proof from Mathlib.

/-!
`Real.pi ^ 2` is irrational.

Adapted from Mathlib's `Mathlib/Analysis/Real/Pi/Irrational.lean` (Cartwright's proof,
by Bhavik Mehta). The sine polynomial only involves even powers of `θ`, so we write it as a
polynomial in `θ ^ 2` and run the same argument with `(π / 2) ^ 2 = a / (4 b)`.
-/

namespace OMA.PiSqAux

noncomputable section

open intervalIntegral MeasureTheory.MeasureSpace Set Polynomial Real
open scoped Nat

/-- The sequence of integrals used for Cartwright's proof. -/
def pisq_I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

lemma pisq_I_zero (θ : ℝ) : pisq_I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, pisq_I]
  simp [mul_integral_comp_mul_right, two_mul]

lemma pisq_recursion' (θ : ℝ) (n : ℕ) :
    pisq_I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * pisq_I n θ - 4 * (n + 1) * n * pisq_I (n - 1) θ := by
  rw [pisq_I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert! (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert! (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert! (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma pisq_recursion (θ : ℝ) (n : ℕ) :
    pisq_I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * pisq_I (n + 1) θ - 4 * (n + 2) * (n + 1) * pisq_I n θ := by
  rw [pisq_recursion' θ (n + 1)]
  push_cast
  ring

lemma pisq_I_one (θ : ℝ) : pisq_I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, pisq_recursion' θ 0, sub_mul, add_mul,
    mul_assoc _ (pisq_I 0 θ), pisq_I_zero]
  ring

/-- The sine polynomial, written as a polynomial in `t = θ ^ 2`. -/
def pisq_sinPoly : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • pisq_sinPoly (n + 1) + monomial 1 (-4) * pisq_sinPoly n

/-- The cosine polynomial (in `θ`). -/
def pisq_cosPoly : ℕ → ℤ[X]
  | 0 => 0
  | 1 => monomial 1 (-4)
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • pisq_cosPoly (n + 1) + monomial 2 (-4) * pisq_cosPoly n

lemma pisq_sinPoly_natDegree_le : ∀ n : ℕ, (pisq_sinPoly n).natDegree ≤ n
  | 0
  | 1 => by simp [pisq_sinPoly]
  | n + 2 => by
    rw [pisq_sinPoly]
    refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
    · exact (pisq_sinPoly_natDegree_le (n + 1)).trans (by simp)
    refine natDegree_mul_le.trans ?_
    have := pisq_sinPoly_natDegree_le n
    have h1 : (monomial 1 (-4 : ℤ)).natDegree ≤ 1 := natDegree_monomial_le _
    omega

lemma pisq_sinPoly_add_cosPoly_eval (θ : ℝ) :
    ∀ n : ℕ,
      pisq_I n θ * θ ^ (2 * n + 1) =
        n ! * ((pisq_sinPoly n).eval₂ (Int.castRingHom _) (θ ^ 2) * sin θ +
        (pisq_cosPoly n).eval₂ (Int.castRingHom _) θ * cos θ)
  | 0 => by simp [pisq_sinPoly, pisq_cosPoly, pisq_I_zero]
  | 1 => by simp [pisq_I_one, pisq_sinPoly, pisq_cosPoly, sub_eq_add_neg]
  | n + 2 => by
      calc pisq_I (n + 2) θ * θ ^ (2 * (n + 2) + 1)
            = pisq_I (n + 2) θ * θ ^ 2 * θ ^ (2 * n + 3) := by ring
        _ = 2 * (n + 2) * (2 * n + 3) * (pisq_I (n + 1) θ * θ ^ (2 * (n + 1) + 1)) -
            4 * (n + 2) * (n + 1) * θ ^ 2 * (pisq_I n θ * θ ^ (2 * n + 1)) := by
              rw [pisq_recursion]; ring
        _ = _ := by
              simp [pisq_sinPoly_add_cosPoly_eval, pisq_sinPoly, pisq_cosPoly,
                Nat.factorial_succ]
              ring

lemma pisq_is_integer {p : ℤ[X]} (a b : ℤ) {k : ℕ} (hp : p.natDegree ≤ k) :
    ∃ z : ℤ, p.eval₂ (Int.castRingHom ℝ) (a / b) * b ^ k = z := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨p.coeff 0, by simp⟩
    exact ⟨0, by simp [hk.ne']⟩
  refine ⟨∑ i ∈ p.support, p.coeff i * a ^ i * b ^ (k - i), ?_⟩
  conv => lhs; rw [← sum_monomial_eq p]
  rw [eval₂_sum, sum, Finset.sum_mul, Int.cast_sum]
  simp only [eval₂_monomial, eq_intCast, div_pow, Int.cast_mul, Int.cast_pow]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have ik := (le_natDegree_of_mem_supp i hi).trans hp
  rw [mul_assoc, div_mul_comm, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_pow,
    ← pow_sub_mul_pow b ik, ← Int.cast_div_charZero, Int.mul_ediv_cancel _ (pow_ne_zero _ hb),
    ← mul_assoc, mul_right_comm, ← Int.cast_pow]
  exact dvd_mul_left _ _

open Filter

lemma pisq_I_pos (n : ℕ) : 0 < pisq_I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]

lemma pisq_I_le (n : ℕ) : pisq_I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg (pisq_I_pos n).le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ?_) (abs_nonneg _) (abs_cos_le_one _)
  rw [abs_le]
  constructor <;> nlinarith

lemma pisq_not_irrational_exists_rep {x : ℝ} :
    ¬Irrational x → ∃ (a : ℤ) (b : ℕ), 0 < b ∧ x = a / b := by
  rw [Irrational, not_not, mem_range]
  rintro ⟨q, rfl⟩
  exact ⟨q.num, q.den, q.pos, by exact_mod_cast (Rat.num_div_den _).symm⟩

theorem irrational_pi_sq_aux : Irrational (Real.pi ^ 2) := by
  by_contra h'
  obtain ⟨a, b, hb, h⟩ := pisq_not_irrational_exists_rep h'
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have ha : (0 : ℝ) < a := by
    have : 0 < (a : ℝ) / b := h ▸ by positivity
    rwa [lt_div_iff₀ hbR, zero_mul] at this
  have h4b : ((4 * b : ℤ) : ℝ) = 4 * (b : ℝ) := by push_cast; ring
  have hc : (π / 2) ^ 2 = (a : ℝ) / ((4 * b : ℤ) : ℝ) := by
    rw [h4b, div_pow, h]
    field_simp
    ring
  have j : ∀ᶠ n : ℕ in atTop, (a : ℝ) ^ n / n ! < 1 / 4 :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)).eventually_lt_const (by norm_num)
  obtain ⟨n, hn⟩ := j.exists
  obtain ⟨z, hz⟩ := pisq_is_integer (p := pisq_sinPoly n) a (4 * b) (pisq_sinPoly_natDegree_le n)
  rw [← hc] at hz
  have e := pisq_sinPoly_add_cosPoly_eval (π / 2) n
  rw [cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one, add_zero] at e
  have hf : (0 : ℝ) < n ! := by positivity
  have hA : (a : ℝ) = (π / 2) ^ 2 * ((4 * b : ℤ) : ℝ) := by
    rw [hc, h4b]
    field_simp
  have key : (z : ℝ) = pisq_I n (π / 2) * (π / 2) * ((a : ℝ) ^ n / n !) := by
    rw [← hz, hA, mul_pow, ← pow_mul]
    have e' : pisq_I n (π / 2) * ((π / 2) ^ (2 * n) * (π / 2)) =
        n ! * eval₂ (Int.castRingHom ℝ) ((π / 2) ^ 2) (pisq_sinPoly n) := by
      rw [← e, pow_succ]
    rw [← mul_div_assoc, eq_div_iff hf.ne']
    linear_combination (((4 * b : ℤ) : ℝ) ^ n) * e'.symm
  have hIp := pisq_I_pos n
  have hIl := pisq_I_le n
  have h1 : (0 : ℝ) < z := by
    rw [key]
    have : (0 : ℝ) < (a : ℝ) ^ n / n ! := by positivity
    have : (0 : ℝ) < π / 2 := by positivity
    positivity
  have h2 : (z : ℝ) < 1 := by
    rw [key]
    have hpi : π / 2 ≤ 2 := by linarith [pi_le_four]
    have hq : (0 : ℝ) < (a : ℝ) ^ n / n ! := by positivity
    have : pisq_I n (π / 2) * (π / 2) ≤ 2 * 2 :=
      mul_le_mul hIl hpi (by positivity) (by norm_num)
    nlinarith
  norm_cast at h1 h2
  omega

end

end OMA.PiSqAux

namespace OMA.S_mo_427326

section

theorem my_V1_V3 (D : ℕ → ℕ → ℚ) :
    seriesV1 D = seriesV3 D ↔ ∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0 := by
  constructor
  · intro h m n hmn hn
    have h1 := congrArg (fun f => (PowerSeries.coeff n f).coeff (2 * m)) h
    simp only [seriesV1, seriesV3, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow] at h1
    have e : ∀ x, (2 * m = 2 * x) ↔ (m = x) := by intro x; omega
    simp only [e, Finset.sum_ite_eq, Finset.mem_range] at h1
    rw [if_pos (by omega), if_neg (by omega)] at h1
    exact h1
  · intro h
    ext n : 1
    simp only [seriesV1, seriesV3, PowerSeries.coeff_mk]
    symm
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro x hx hx'
      simp only [Finset.mem_range] at hx hx'
      rw [h x n (by omega) (by omega)]
      simp

theorem my_constA : PowerSeries.constantCoeff twoArsinhHalf = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [twoArsinhHalf]

theorem my_hasSubstA : PowerSeries.HasSubst twoArsinhHalf :=
  PowerSeries.HasSubst.of_constantCoeff_zero' my_constA

theorem my_coeff_A_pow_eq_zero {j d : ℕ} (h : d < j) :
    PowerSeries.coeff d (twoArsinhHalf ^ j) = 0 := by
  have hX : PowerSeries.X ∣ twoArsinhHalf := by
    rw [PowerSeries.X_dvd_iff]; exact my_constA
  obtain ⟨g, hg⟩ := pow_dvd_pow_of_dvd hX j
  rw [hg, PowerSeries.coeff_X_pow_mul']
  simp [show ¬ j ≤ d by omega]

theorem my_const_reshuffled (D : ℕ → ℕ → ℚ) :
    PowerSeries.constantCoeff (reshuffledV D) = (diagSeriesH D).subst twoArsinhHalf := by
  ext d
  rw [PowerSeries.coeff_subst' my_hasSubstA]
  have hL : PowerSeries.constantCoeff log1pDivH = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [log1pDivH]
  have hL' : ∀ k, PowerSeries.coeff 0 (log1pDivH⁻¹ ^ k) = 1 := by
    intro k
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, PowerSeries.constantCoeff_inv, hL]
    simp
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d + 1))]
  swap
  · intro j hj
    simp only [Function.mem_support] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    exact hj (by rw [my_coeff_A_pow_eq_zero (by omega)]; simp)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [reshuffledV, PowerSeries.coeff_mk, Finset.range_one, Finset.sum_singleton,
    zero_add, Nat.sub_zero, hL', mul_one, diagSeriesH, smul_eq_mul]
  symm
  rw [← Finset.sum_subset (s₁ := (Finset.range (d / 2 + 1)).image (fun m => 2 * m))]
  · rw [Finset.sum_image (by intro a _ b _ hab; simpa using hab)]
    apply Finset.sum_congr rfl
    intro m _
    have h1 : 2 * m % 2 = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    rw [if_pos h1, h2]
  · intro j hj
    simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
    omega
  · intro j hj hj'
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hj hj'
    have hodd : ¬ j % 2 = 0 := by
      intro h0
      exact hj' (j / 2) (by omega) (by omega)
    rw [if_neg hodd, zero_mul]

theorem my_constS : PowerSeries.constantCoeff (twoSinh (1 / 2 : ℚ)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [twoSinh, expScaled]

theorem my_hasSubstS : PowerSeries.HasSubst (twoSinh (1 / 2 : ℚ)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' my_constS

theorem my_hom_aeval {A B F : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    [FunLike F A B] [RingHomClass F A B] (φ : F) (x : A)
    (p : Polynomial ℤ) : φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, eq_intCast,
    map_sum, map_mul, map_intCast, map_pow]

theorem my_subst_inv {f a : PowerSeries ℚ} (ha : PowerSeries.HasSubst a)
    (hf : PowerSeries.constantCoeff f ≠ 0) : (f⁻¹).subst a = (f.subst a)⁻¹ := by
  have h1 : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf
  have h2 : f.subst a * (f⁻¹).subst a = 1 := by
    rw [← PowerSeries.subst_mul ha, h1, ← PowerSeries.coe_substAlgHom ha, map_one]
  have h3 : PowerSeries.constantCoeff (f.subst a) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  rw [PowerSeries.eq_inv_iff_mul_eq_one h3, mul_comm, h2]

theorem my_constP (p : Polynomial ℤ) (hp : IsConwayPoly p) :
    PowerSeries.constantCoeff (evalPolySeries p (PowerSeries.X : PowerSeries ℚ)) ≠ 0 := by
  rw [evalPolySeries, my_hom_aeval (PowerSeries.constantCoeff (R := ℚ))]
  simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hp.1]

theorem my_invConway_eq (p : Polynomial ℤ) (hp : IsConwayPoly p) :
    invConway p (1 / 2 : ℚ) =
      ((evalPolySeries p (PowerSeries.X : PowerSeries ℚ))⁻¹).subst (twoSinh (1 / 2 : ℚ)) := by
  rw [my_subst_inv my_hasSubstS (my_constP p hp), invConway]
  congr 1
  rw [evalPolySeries, evalPolySeries, ← PowerSeries.coe_substAlgHom my_hasSubstS]
  rw [my_hom_aeval (PowerSeries.substAlgHom my_hasSubstS)]
  simp only [PowerSeries.coe_substAlgHom, PowerSeries.subst_X my_hasSubstS]

theorem my_part4 (hSA : (twoSinh (1 / 2 : ℚ)).subst twoArsinhHalf = PowerSeries.X)
    (hAS : twoArsinhHalf.subst (twoSinh (1 / 2 : ℚ)) = PowerSeries.X) :
    ∀ (D : ℕ → ℕ → ℚ) (p : Polynomial ℤ), IsConwayPoly p →
      (PowerSeries.constantCoeff (reshuffledV D) =
          (evalPolySeries p (PowerSeries.X : PowerSeries ℚ))⁻¹ ↔
        diagSeriesH D = invConway p (1 / 2 : ℚ)) := by
  intro D p hp
  rw [my_const_reshuffled, my_invConway_eq p hp]
  constructor
  · intro h
    rw [← h, PowerSeries.subst_comp_subst_apply my_hasSubstA my_hasSubstS, hAS,
      PowerSeries.X_subst]
  · intro h
    rw [h, PowerSeries.subst_comp_subst_apply my_hasSubstS my_hasSubstA, hSA,
      PowerSeries.X_subst]

end

section

theorem p5_expSubOne_eq : expSubOne =
    PowerSeries.X * PowerSeries.mk (fun k => (1 : ℚ) / ((k + 1).factorial : ℚ)) := by
  ext k
  rcases k with _ | k
  · simp [expSubOne, expScaled]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp [expSubOne, expScaled]

theorem p5_e (n j : ℕ) : PowerSeries.coeff j (expSubOne ^ n) =
    if n ≤ j then PowerSeries.coeff (j - n)
      ((PowerSeries.mk (fun k => (1 : ℚ) / ((k + 1).factorial : ℚ))) ^ n) else 0 := by
  rw [p5_expSubOne_eq, mul_pow, PowerSeries.coeff_X_pow_mul']

theorem p5_e_lt {n j : ℕ} (h : j < n) : PowerSeries.coeff j (expSubOne ^ n) = 0 := by
  rw [p5_e, if_neg (by omega)]

theorem p5_e_diag (n : ℕ) : PowerSeries.coeff n (expSubOne ^ n) = 1 := by
  rw [p5_e, if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
  simp

theorem p5_hasSubst : PowerSeries.HasSubst (expSubOne.map Polynomial.C) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  simp [expSubOne, expScaled]

theorem p5_coeff_b_pow (n j : ℕ) : PowerSeries.coeff j ((expSubOne.map Polynomial.C) ^ n) =
    Polynomial.C (PowerSeries.coeff j (expSubOne ^ n)) := by
  rw [← map_pow, PowerSeries.coeff_map]

theorem p5_coeff_Vhbar (D : ℕ → ℕ → ℚ) (j : ℕ) : PowerSeries.coeff j (seriesVhbar D) =
    ∑ n ∈ Finset.range (j + 1),
      PowerSeries.coeff n (seriesV1 D) * Polynomial.C (PowerSeries.coeff j (expSubOne ^ n)) := by
  rw [seriesVhbar, PowerSeries.coeff_subst' p5_hasSubst]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))]
  · apply Finset.sum_congr rfl
    intro n _
    rw [p5_coeff_b_pow, smul_eq_mul]
  · intro n hn
    rw [Function.mem_support] at hn
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    apply hn
    rw [p5_coeff_b_pow, p5_e_lt (by omega), map_zero, smul_zero]

theorem p5_aCoeff (D : ℕ → ℕ → ℚ) (i j : ℕ) : aCoeff D i j =
    ∑ n ∈ Finset.range (j + 1),
      (PowerSeries.coeff n (seriesV1 D)).coeff i * PowerSeries.coeff j (expSubOne ^ n) := by
  rw [aCoeff, p5_coeff_Vhbar, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro n _
  rw [Polynomial.coeff_mul_C]

theorem p5_g (D : ℕ → ℕ → ℚ) (i n : ℕ) : (PowerSeries.coeff n (seriesV1 D)).coeff i =
    if i % 2 = 0 ∧ i / 2 ≤ n then D (i / 2) n else 0 := by
  rw [seriesV1, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (i / 2)]
    · rw [if_pos (by omega)]
    · intro b _ hb
      rw [if_neg (by omega)]
    · intro hb
      rw [Finset.mem_range] at hb
      omega
  · apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    rw [if_neg (by omega)]

theorem p5_bound_iff_g (D : ℕ → ℕ → ℚ) :
    (∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) ↔
      ∀ i n : ℕ, n < i → (PowerSeries.coeff n (seriesV1 D)).coeff i = 0 := by
  constructor
  · intro H i n hn
    rw [p5_g]
    split_ifs with h
    · exact H _ _ h.2 (by omega)
    · rfl
  · intro G m n h1 h2
    have h := G (2 * m) n h2
    have e : 2 * m / 2 = m := by omega
    rw [p5_g, if_pos (by omega), e] at h
    exact h

theorem p5_g_iff_a (D : ℕ → ℕ → ℚ) :
    (∀ i n : ℕ, n < i → (PowerSeries.coeff n (seriesV1 D)).coeff i = 0) ↔
      ∀ i j : ℕ, j < i → aCoeff D i j = 0 := by
  constructor
  · intro G i j hij
    rw [p5_aCoeff]
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_range] at hn
    rw [G i n (by omega), zero_mul]
  · intro A i n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have h := A i n hn
      have hs : ∑ k ∈ Finset.range n,
          (PowerSeries.coeff k (seriesV1 D)).coeff i * PowerSeries.coeff n (expSubOne ^ k) = 0 :=
        Finset.sum_eq_zero (fun k hk => by
          rw [Finset.mem_range] at hk
          rw [ih k hk (by omega), zero_mul])
      rw [p5_aCoeff, Finset.sum_range_succ, hs, p5_e_diag, mul_one, zero_add] at h
      exact h

theorem p5_diag (D : ℕ → ℕ → ℚ) (H : ∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) :
    diagSeriesHbar D = diagSeriesH D := by
  have G := (p5_bound_iff_g D).1 H
  ext i
  have hs : ∑ k ∈ Finset.range i,
      (PowerSeries.coeff k (seriesV1 D)).coeff i * PowerSeries.coeff i (expSubOne ^ k) = 0 :=
    Finset.sum_eq_zero (fun k hk => by
      rw [Finset.mem_range] at hk
      rw [G i k hk, zero_mul])
  rw [diagSeriesHbar, diagSeriesH, PowerSeries.coeff_mk, PowerSeries.coeff_mk, p5_aCoeff,
    Finset.sum_range_succ, hs, zero_add, p5_e_diag, mul_one, p5_g]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

theorem p5_main : ∀ D : ℕ → ℕ → ℚ,
      ((∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) ↔ (∀ i j : ℕ, j < i → aCoeff D i j = 0)) ∧
      ((∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) →
        diagSeriesHbar D = diagSeriesH D ∧
        ∀ p : Polynomial ℤ, IsConwayPoly p →
          (diagSeriesHbar D = invConway p (1 / 2 : ℚ) ↔
            diagSeriesH D = invConway p (1 / 2 : ℚ))) := by
  intro D
  refine ⟨(p5_bound_iff_g D).trans (p5_g_iff_a D), fun H => ⟨p5_diag D H, fun p _ => ?_⟩⟩
  rw [p5_diag D H]

end

section

section p12

open PowerSeries

theorem p12_hom_aeval {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B) (a : A) (p : Polynomial ℤ) :
    φ (Polynomial.aeval a p) = Polynomial.aeval (φ a) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    RingHom.ext_int (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

theorem p12_inv_eq_of_mul_eq_one {k : Type*} [Field k] {f g : PowerSeries k}
    (h : f * g = 1) : g = f⁻¹ := by
  have hf : constantCoeff f ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  rw [PowerSeries.eq_inv_iff_mul_eq_one hf, mul_comm, h]

theorem p12_hom_inv {k l : Type*} [Field k] [Field l] (φ : PowerSeries k →+* PowerSeries l)
    (f : PowerSeries k) (hf : constantCoeff f ≠ 0) : φ f⁻¹ = (φ f)⁻¹ :=
  p12_inv_eq_of_mul_eq_one (by rw [← map_mul, PowerSeries.mul_inv_cancel _ hf, map_one])

theorem p12_coeff_twoSinh {R : Type*} [Field R] [CharZero R] (c : R) (n : ℕ) :
    coeff n (twoSinh c) = (c ^ n - (-c) ^ n) / (n.factorial : R) := by
  simp [twoSinh, expScaled, sub_div]

theorem p12_constantCoeff_twoSinh {R : Type*} [Field R] [CharZero R] (c : R) :
    constantCoeff (twoSinh c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, p12_coeff_twoSinh]
  simp

theorem p12_hom_eval {R S : Type*} [CommRing R] [CommRing S]
    (φ : PowerSeries R →+* PowerSeries S) (s : PowerSeries R) (p : Polynomial ℤ) :
    φ (evalPolySeries p s) = evalPolySeries p (φ s) := by
  unfold evalPolySeries
  exact p12_hom_aeval φ s p

theorem p12_constantCoeff_eval {R : Type*} [CommRing R] (p : Polynomial ℤ)
    (hp : p.coeff 0 = 1) (s : PowerSeries R) (hs : constantCoeff s = 0) :
    constantCoeff (evalPolySeries p s) = 1 := by
  unfold evalPolySeries
  rw [p12_hom_aeval, hs, Polynomial.aeval_def, Polynomial.eval₂_at_zero, hp, map_one]

theorem p12_coeff_pow_lt {R : Type*} [CommRing R] (s : PowerSeries R)
    (hs : constantCoeff s = 0) {n i : ℕ} (h : n < i) : coeff n (s ^ i) = 0 := by
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr hs
  rw [hu, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

theorem p12_coeff_intCast_mul {R : Type*} [CommRing R] (z : ℤ) (f : PowerSeries R) (n : ℕ) :
    coeff n ((z : PowerSeries R) * f) = (z : R) * coeff n f := by
  rw [← map_intCast (PowerSeries.C (R := R)) z, coeff_C_mul]

theorem p12_coeff_aeval_low {R : Type*} [CommRing R] (p : Polynomial ℤ) (s : PowerSeries R)
    (hs : constantCoeff s = 0) (n : ℕ) (hn : n < 3) :
    coeff n (Polynomial.aeval s p) =
      ∑ i ∈ Finset.range 3, (p.coeff i : R) * coeff n (s ^ i) := by
  rw [Polynomial.aeval_eq_sum_range' (show p.natDegree < 3 + p.natDegree by omega),
    Finset.sum_range_add, map_add, map_sum, map_sum]
  simp only [Algebra.smul_def, eq_intCast, p12_coeff_intCast_mul]
  rw [Finset.sum_eq_zero (s := Finset.range p.natDegree), add_zero]
  intro x _
  rw [p12_coeff_pow_lt s hs (by omega), mul_zero]

theorem p12_eval_coeffs {R : Type*} [Field R] [CharZero R] (p : Polynomial ℤ)
    (hp : IsConwayPoly p) (c : R) :
    coeff 0 (evalPolySeries p (twoSinh c)) = 1 ∧ coeff 1 (evalPolySeries p (twoSinh c)) = 0 ∧
    coeff 2 (evalPolySeries p (twoSinh c)) = 4 * (p.coeff 2 : R) * c ^ 2 := by
  have hs := p12_constantCoeff_twoSinh c
  have h1 : p.coeff 1 = 0 := hp.2 0
  have hs0 : coeff 0 (twoSinh c) = 0 := by rw [coeff_zero_eq_constantCoeff_apply, hs]
  have hs1 : coeff 1 (twoSinh c) = 2 * c := by rw [p12_coeff_twoSinh]; simp; ring
  have h12 : coeff 1 (twoSinh c ^ 2) = 0 := p12_coeff_pow_lt _ hs (by norm_num)
  have h02 : coeff 0 (twoSinh c ^ 2) = 0 := p12_coeff_pow_lt _ hs (by norm_num)
  have h22 : coeff 2 (twoSinh c ^ 2) = 4 * c ^ 2 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp [hs0, hs1]
    ring
  unfold evalPolySeries
  refine ⟨?_, ?_, ?_⟩
  · rw [p12_coeff_aeval_low p _ hs _ (by norm_num)]
    simp [Finset.sum_range_succ, hp.1, h1, hs]
  · rw [p12_coeff_aeval_low p _ hs _ (by norm_num)]
    simp [Finset.sum_range_succ, hp.1, h1, h12]
  · rw [p12_coeff_aeval_low p _ hs _ (by norm_num)]
    simp [Finset.sum_range_succ, hp.1, h1, h22]
    ring

theorem p12_coeff_two_of_mul_eq_one {R : Type*} [Field R] (f g : PowerSeries R)
    (h : f * g = 1) (h0 : coeff 0 f = 1) (h1 : coeff 1 f = 0) : coeff 2 g = -coeff 2 f := by
  have e0 := congrArg (coeff 0) h
  have e1 := congrArg (coeff 1) h
  have e2 := congrArg (coeff 2) h
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, coeff_one, h0, h1] at e0 e1 e2
  norm_num at e0 e1 e2
  rw [e0] at e2
  linear_combination e2

theorem p12_coeff_two_invConway {R : Type*} [Field R] [CharZero R] (p : Polynomial ℤ)
    (hp : IsConwayPoly p) (c : R) :
    coeff 2 (invConway p c) = -(4 * (p.coeff 2 : R) * c ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := p12_eval_coeffs p hp c
  have hne : constantCoeff (evalPolySeries p (twoSinh c)) ≠ 0 := by
    rw [p12_constantCoeff_eval p hp.1 _ (p12_constantCoeff_twoSinh c)]; exact one_ne_zero
  rw [invConway, p12_coeff_two_of_mul_eq_one _ _ (PowerSeries.mul_inv_cancel _ hne) h0 h1, h2]

theorem p12_part1 (hirr : Irrational (Real.pi ^ 2)) :
    ∀ p : Polynomial ℤ, IsConwayPoly p → p.coeff 2 ≠ 0 →
      PowerSeries.coeff 2 (invConway p (Complex.I * (Real.pi : ℂ))) =
        ((4 * (p.coeff 2 : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) ∧
      ¬ ∃ D : ℕ → ℚ,
        PowerSeries.mk (fun n => if n % 2 = 0 then (D (n / 2) : ℂ) else 0) =
          invConway p (Complex.I * (Real.pi : ℂ)) := by
  intro p hp hp2
  have key : PowerSeries.coeff 2 (invConway p (Complex.I * (Real.pi : ℂ))) =
      ((4 * (p.coeff 2 : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [p12_coeff_two_invConway p hp]
    push_cast
    linear_combination (-4 * (p.coeff 2 : ℂ) * (Real.pi : ℂ) ^ 2) * Complex.I_sq
  refine ⟨key, ?_⟩
  rintro ⟨D, hD⟩
  have h := congrArg (PowerSeries.coeff 2) hD
  rw [key, coeff_mk] at h
  norm_num at h
  have h' : ((D 1 : ℝ) : ℂ) = ((4 * (p.coeff 2 : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact h
  have h'' := Complex.ofReal_injective h'
  apply hirr
  refine ⟨D 1 / (4 * (p.coeff 2 : ℚ)), ?_⟩
  have hp2' : (p.coeff 2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp2
  push_cast
  rw [h'']
  field_simp

theorem p12_rescale_neg_twoSinh {R : Type*} [Field R] [CharZero R] (c : R) :
    rescale (-1 : R) (twoSinh c) = -twoSinh c := by
  ext n
  rw [coeff_rescale, map_neg, p12_coeff_twoSinh]
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_pow c, sub_self, zero_div, mul_zero, neg_zero]
  · rw [ho.neg_one_pow, ho.neg_pow]
    ring

theorem p12_aeval_neg {A : Type*} [CommRing A] [Algebra ℤ A] (p : Polynomial ℤ)
    (hp : ∀ k : ℕ, p.coeff (2 * k + 1) = 0) (a : A) :
    Polynomial.aeval (-a) p = Polynomial.aeval a p := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases Nat.even_or_odd i with he | ⟨k, hk⟩
  · rw [he.neg_pow]
  · rw [hk, hp k, Algebra.smul_def, Algebra.smul_def, map_zero, zero_mul, zero_mul]

theorem p12_rescale_neg_invConway {R : Type*} [Field R] [CharZero R] (p : Polynomial ℤ)
    (hp : IsConwayPoly p) (c : R) : rescale (-1 : R) (invConway p c) = invConway p c := by
  have hne : constantCoeff (evalPolySeries p (twoSinh c)) ≠ 0 := by
    rw [p12_constantCoeff_eval p hp.1 _ (p12_constantCoeff_twoSinh c)]; exact one_ne_zero
  rw [invConway, p12_hom_inv _ _ hne, p12_hom_eval, p12_rescale_neg_twoSinh, evalPolySeries,
    evalPolySeries, p12_aeval_neg p hp.2]

theorem p12_coeff_odd_invConway {R : Type*} [Field R] [CharZero R] (p : Polynomial ℤ)
    (hp : IsConwayPoly p) (c : R) (k : ℕ) : coeff (2 * k + 1) (invConway p c) = 0 := by
  have h := congrArg (coeff (2 * k + 1)) (p12_rescale_neg_invConway p hp c)
  rw [coeff_rescale, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul] at h
  have h2 : (2 : R) * coeff (2 * k + 1) (invConway p c) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem p12_twoSinh_scale :
    twoSinh (Complex.I * (Real.pi : ℂ)) =
      rescale (2 * (Real.pi : ℂ) * Complex.I) (map (Rat.castHom ℂ) (twoSinh (1 / 2 : ℚ))) := by
  ext n
  rw [coeff_rescale, coeff_map, p12_coeff_twoSinh, p12_coeff_twoSinh, Rat.coe_castHom]
  push_cast
  rw [mul_div_assoc', mul_sub, ← mul_pow, ← mul_pow]
  congr 1
  congr 1 <;> congr 1 <;> ring

theorem p12_invConway_scale (p : Polynomial ℤ) (hp : IsConwayPoly p) :
    invConway p (Complex.I * (Real.pi : ℂ)) =
      rescale (2 * (Real.pi : ℂ) * Complex.I)
        (map (Rat.castHom ℂ) (invConway p (1 / 2 : ℚ))) := by
  have hne : constantCoeff (evalPolySeries p (twoSinh (1 / 2 : ℚ))) ≠ 0 := by
    rw [p12_constantCoeff_eval p hp.1 _ (p12_constantCoeff_twoSinh _)]; exact one_ne_zero
  have h := p12_hom_inv
    ((rescale (2 * (Real.pi : ℂ) * Complex.I)).comp (map (Rat.castHom ℂ))) _ hne
  rw [RingHom.comp_apply, RingHom.comp_apply, p12_hom_eval, p12_hom_eval,
    ← p12_twoSinh_scale] at h
  rw [invConway, invConway, h]

theorem p12_explicit (S G : PowerSeries ℚ)
    (hS : ∀ n : ℕ, coeff n S = ((1 / 2 : ℚ) ^ n - (-(1 / 2 : ℚ)) ^ n) / (n.factorial : ℚ))
    (h : (1 + S * S) * G = 1) :
    coeff 0 G = 1 ∧ coeff 2 G = -1 ∧ coeff 4 G = 11 / 12 ∧ coeff 6 G = -301 / 360 := by
  have hS0 : coeff 0 S = 0 := by rw [hS]; norm_num
  have hS1 : coeff 1 S = 1 := by rw [hS]; norm_num
  have hS2 : coeff 2 S = 0 := by rw [hS]; norm_num
  have hS3 : coeff 3 S = 1 / 24 := by rw [hS]; norm_num [Nat.factorial]
  have hS4 : coeff 4 S = 0 := by rw [hS]; norm_num
  have hS5 : coeff 5 S = 1 / 1920 := by rw [hS]; norm_num [Nat.factorial]
  have hS6 : coeff 6 S = 0 := by rw [hS]; norm_num
  have hF : ∀ n : ℕ, coeff n (1 + S * S) = (if n = 0 then 1 else 0) +
      ∑ k ∈ Finset.range (n + 1), coeff k S * coeff (n - k) S := by
    intro n
    rw [map_add, coeff_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hF0 : coeff 0 (1 + S * S) = 1 := by rw [hF]; simp [hS0]
  have hF1 : coeff 1 (1 + S * S) = 0 := by rw [hF]; simp [Finset.sum_range_succ, hS0, hS1]
  have hF2 : coeff 2 (1 + S * S) = 1 := by
    rw [hF]; simp [Finset.sum_range_succ, hS0, hS1, hS2]
  have hF3 : coeff 3 (1 + S * S) = 0 := by
    rw [hF]; simp [Finset.sum_range_succ, hS0, hS1, hS2, hS3]
  have hF4 : coeff 4 (1 + S * S) = 1 / 12 := by
    rw [hF]; simp [Finset.sum_range_succ, hS0, hS1, hS2, hS3, hS4]; norm_num
  have hF5 : coeff 5 (1 + S * S) = 0 := by
    rw [hF]; simp [Finset.sum_range_succ, hS0, hS1, hS2, hS3, hS4, hS5]
  have hF6 : coeff 6 (1 + S * S) = 1 / 360 := by
    rw [hF]; simp [Finset.sum_range_succ, hS0, hS1, hS2, hS3, hS4, hS5, hS6]; norm_num
  have e : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), coeff k (1 + S * S) * coeff (n - k) G =
      if n = 0 then 1 else 0 := by
    intro n
    have := congrArg (coeff n) h
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at this
    exact this
  have e0 := e 0
  have e2 := e 2
  have e4 := e 4
  have e6 := e 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hF0, hF1, hF2, hF3, hF4, hF5, hF6,
    Nat.sub_zero, Nat.sub_self, zero_add, one_mul, zero_mul, add_zero, if_true,
    OfNat.ofNat_ne_zero, if_false] at e0 e2 e4 e6
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem p12_part2 :
    (∀ p : Polynomial ℤ, IsConwayPoly p →
      (∀ k : ℕ, PowerSeries.coeff (2 * k + 1) (invConway p (1 / 2 : ℚ)) = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n (invConway p (Complex.I * (Real.pi : ℂ))) =
        ((PowerSeries.coeff n (invConway p (1 / 2 : ℚ)) : ℚ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I) ^ n)) ∧
     let p₀ : Polynomial ℤ := 1 + Polynomial.X ^ 2
     PowerSeries.coeff 0 (invConway p₀ (1 / 2 : ℚ)) = 1 ∧
     PowerSeries.coeff 2 (invConway p₀ (1 / 2 : ℚ)) = -1 ∧
     PowerSeries.coeff 4 (invConway p₀ (1 / 2 : ℚ)) = 11 / 12 ∧
     PowerSeries.coeff 6 (invConway p₀ (1 / 2 : ℚ)) = -301 / 360 := by
  refine ⟨fun p hp => ⟨fun k => p12_coeff_odd_invConway p hp _ k, fun n => ?_⟩, ?_⟩
  · rw [p12_invConway_scale p hp, coeff_rescale, coeff_map, Rat.coe_castHom, mul_comm]
  · intro p₀
    have hE : evalPolySeries p₀ (twoSinh (1 / 2 : ℚ)) =
        1 + twoSinh (1 / 2 : ℚ) * twoSinh (1 / 2 : ℚ) := by
      simp [evalPolySeries, p₀, pow_two]
    have h0 : p₀.coeff 0 = 1 := by simp [p₀]
    have hne : constantCoeff (evalPolySeries p₀ (twoSinh (1 / 2 : ℚ))) ≠ 0 := by
      rw [p12_constantCoeff_eval p₀ h0 _ (p12_constantCoeff_twoSinh _)]; exact one_ne_zero
    have hm := PowerSeries.mul_inv_cancel _ hne
    rw [hE] at hm
    have key := p12_explicit _ _ (p12_coeff_twoSinh _) hm
    simp only [invConway, hE]
    exact key

end p12

end

section

open PowerSeries in
theorem comp_constCoeff_A : constantCoeff twoArsinhHalf = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [twoArsinhHalf]

open PowerSeries in
theorem comp_hasSubst_A : HasSubst twoArsinhHalf :=
  HasSubst.of_constantCoeff_zero' comp_constCoeff_A

open PowerSeries in
theorem comp_coeff_dA_even (k : ℕ) :
    coeff (2 * k) (d⁄dX ℚ twoArsinhHalf) =
      (-1 : ℚ) ^ k * ((2 * k).factorial : ℚ) / ((16 : ℚ) ^ k * (k.factorial : ℚ) ^ 2) := by
  rw [coeff_derivative, twoArsinhHalf, coeff_mk]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [h1, h2, if_true]
  push_cast
  field_simp

open PowerSeries in
theorem comp_coeff_dA_odd (k : ℕ) : coeff (2 * k + 1) (d⁄dX ℚ twoArsinhHalf) = 0 := by
  rw [coeff_derivative, twoArsinhHalf, coeff_mk]
  have h1 : ¬ (2 * k + 1 + 1) % 2 = 1 := by omega
  simp [h1]

open PowerSeries in
theorem comp_ode_coeff (m : ℕ) :
    coeff (m + 3) (d⁄dX ℚ twoArsinhHalf) * (4 * ((m : ℚ) + 3)) +
      coeff (m + 1) (d⁄dX ℚ twoArsinhHalf) * ((m : ℚ) + 2) = 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, comp_coeff_dA_odd, comp_coeff_dA_odd]
    ring
  · rw [show 2 * k + 1 + 3 = 2 * (k + 2) by omega, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      comp_coeff_dA_even, comp_coeff_dA_even]
    rw [show 2 * (k + 2) = (2 * (k + 1) + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ, show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ (k + 1)]
    push_cast
    field_simp
    ring

open PowerSeries in
theorem comp_ode :
    C (4 : ℚ) * d⁄dX ℚ (d⁄dX ℚ twoArsinhHalf) + X ^ 2 * d⁄dX ℚ (d⁄dX ℚ twoArsinhHalf) +
      X * d⁄dX ℚ twoArsinhHalf = 0 := by
  ext n
  rcases n with _ | _ | m
  · have := comp_coeff_dA_odd 0
    simp at this
    simp only [map_add, coeff_derivative, coeff_C_mul, coeff_X_pow_mul', coeff_zero_X_mul, this]
    simp
  · have h0 := comp_coeff_dA_even 0
    have h1 := comp_coeff_dA_even 1
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      coeff_zero_eq_constantCoeff_apply] at h0
    norm_num at h1
    generalize d⁄dX ℚ twoArsinhHalf = Q at *
    simp only [map_add, coeff_derivative, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul]
    simp [h0, h1]
    norm_num
  · have := comp_ode_coeff m
    generalize d⁄dX ℚ twoArsinhHalf = Q at *
    simp only [map_add, coeff_derivative, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul]
    simp
    linear_combination this

open PowerSeries in
theorem comp_dA_const : constantCoeff (d⁄dX ℚ twoArsinhHalf) = 1 := by
  have := comp_coeff_dA_even 0
  simpa using this

open PowerSeries in
theorem comp_Q_sq :
    (d⁄dX ℚ twoArsinhHalf) ^ 2 * (4 + X ^ 2) = 4 := by
  have hode := comp_ode
  have h0 := comp_dA_const
  generalize d⁄dX ℚ twoArsinhHalf = Q at *
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_pow, map_add, derivative_pow, derivative_X]
    simp only [smul_eq_mul, map_ofNat] at hode ⊢
    have h4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := by
      rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from (map_ofNat C 4).symm, derivative_C]
    rw [h4]
    norm_num
    linear_combination (2 * Q) * hode
  · simp [h0]

open PowerSeries in
theorem comp_deriv_expScaled (c : ℚ) : d⁄dX ℚ (expScaled c) = c • expScaled c := by
  ext n
  rw [coeff_derivative, coeff_smul, expScaled, coeff_mk, coeff_mk, Nat.factorial_succ]
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  rw [smul_eq_mul]
  field_simp
  ring

open PowerSeries in
theorem comp_constCoeff_subst_A (f : ℚ⟦X⟧) :
    constantCoeff (f.subst twoArsinhHalf : ℚ⟦X⟧) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' comp_hasSubst_A, finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, comp_constCoeff_A, zero_pow hd]

open PowerSeries in
theorem comp_expScaled_eq (c : ℚ) : expScaled c = rescale c (exp ℚ) := by
  ext n
  simp [expScaled, coeff_rescale, coeff_exp, div_eq_mul_inv]

open PowerSeries in
theorem comp_expScaled_mul_neg (c : ℚ) : expScaled c * expScaled (-c) = 1 := by
  rw [comp_expScaled_eq, comp_expScaled_eq, exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]
  simp

open PowerSeries in
theorem comp_EV (c : ℚ) :
    ((expScaled c).subst twoArsinhHalf : ℚ⟦X⟧) * (expScaled (-c)).subst twoArsinhHalf = 1 := by
  rw [← subst_mul comp_hasSubst_A, comp_expScaled_mul_neg, ← coe_substAlgHom comp_hasSubst_A,
    map_one]

open PowerSeries in
theorem comp_dE (c : ℚ) :
    d⁄dX ℚ ((expScaled c).subst twoArsinhHalf : ℚ⟦X⟧) =
      C c * (expScaled c).subst twoArsinhHalf * d⁄dX ℚ twoArsinhHalf := by
  rw [derivative_subst comp_hasSubst_A, comp_deriv_expScaled, subst_smul comp_hasSubst_A,
    smul_eq_C_mul]

open PowerSeries in
theorem comp_constCoeff_E (c : ℚ) :
    constantCoeff ((expScaled c).subst twoArsinhHalf : ℚ⟦X⟧) = 1 := by
  rw [comp_constCoeff_subst_A, ← coeff_zero_eq_constantCoeff_apply]
  simp [expScaled]

open PowerSeries in
theorem comp_half : (2 : ℚ⟦X⟧) * C (1 / 2 : ℚ) = 1 := by
  rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, ← map_mul]
  norm_num

open PowerSeries in
theorem comp_W_quad :
    (C (1 / 2 : ℚ) * X + C (1 / 2 : ℚ) ^ 2 * (4 + X ^ 2) * d⁄dX ℚ twoArsinhHalf) ^ 2 -
      X * (C (1 / 2 : ℚ) * X + C (1 / 2 : ℚ) ^ 2 * (4 + X ^ 2) * d⁄dX ℚ twoArsinhHalf) - 1 = 0 := by
  have hQ := comp_Q_sq
  have hh := comp_half
  generalize d⁄dX ℚ twoArsinhHalf = Q at *
  generalize C (1 / 2 : ℚ) = h at *
  linear_combination (h ^ 4 * (4 + X ^ 2)) * hQ +
    (X ^ 2 * h * (2 * h ^ 2 + h + 1) + h ^ 2 * X * (4 + X ^ 2) * Q + (2 * h + 1) * (4 * h ^ 2 + 1))
      * hh

open PowerSeries in
theorem comp_dW :
    d⁄dX ℚ (C (1 / 2 : ℚ) * X + C (1 / 2 : ℚ) ^ 2 * (4 + X ^ 2) * d⁄dX ℚ twoArsinhHalf) =
      C (1 / 2 : ℚ) * d⁄dX ℚ twoArsinhHalf *
        (C (1 / 2 : ℚ) * X + C (1 / 2 : ℚ) ^ 2 * (4 + X ^ 2) * d⁄dX ℚ twoArsinhHalf) := by
  have hQ := comp_Q_sq
  have hh := comp_half
  have hode := comp_ode
  have h4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := by
    rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from (map_ofNat C 4).symm, derivative_C]
  simp only [map_add, Derivation.leibniz, derivative_C, derivative_X, derivative_pow, smul_eq_mul,
    h4, map_ofNat] at hode ⊢
  generalize d⁄dX ℚ (d⁄dX ℚ twoArsinhHalf) = dQ at *
  generalize d⁄dX ℚ twoArsinhHalf = Q at *
  generalize C (1 / 2 : ℚ) = h at *
  norm_num
  linear_combination h ^ 2 * hode - h ^ 3 * hQ - h * (2 * h + 1) * hh

open PowerSeries in
theorem comp_WV :
    (C (1 / 2 : ℚ) * X + C (1 / 2 : ℚ) ^ 2 * (4 + X ^ 2) * d⁄dX ℚ twoArsinhHalf) *
      ((expScaled (-(1 / 2 : ℚ))).subst twoArsinhHalf : ℚ⟦X⟧) = 1 := by
  apply derivative.ext
  · rw [Derivation.leibniz, comp_dW, comp_dE, derivative_one, smul_eq_mul, smul_eq_mul, map_neg]
    ring
  · rw [map_mul, comp_constCoeff_E]
    simp [comp_dA_const, map_ofNat constantCoeff 4]
    norm_num

open PowerSeries in
theorem comp_E_eq_W :
    ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf : ℚ⟦X⟧) =
      C (1 / 2 : ℚ) * X + C (1 / 2 : ℚ) ^ 2 * (4 + X ^ 2) * d⁄dX ℚ twoArsinhHalf := by
  have h1 := comp_WV
  have h2 := comp_EV (1 / 2 : ℚ)
  generalize ((expScaled (-(1 / 2 : ℚ))).subst twoArsinhHalf : ℚ⟦X⟧) = V at *
  generalize ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf : ℚ⟦X⟧) = E at *
  generalize C (1 / 2 : ℚ) * X + C (1 / 2 : ℚ) ^ 2 * (4 + X ^ 2) * d⁄dX ℚ twoArsinhHalf = W at *
  linear_combination (-E) * h1 + W * h2

theorem comp_E_quad : ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf) ^ 2 - PowerSeries.X * ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf) - 1 = 0 := by
  rw [comp_E_eq_W]
  exact comp_W_quad

open PowerSeries in
theorem comp_S_A : (twoSinh (1 / 2 : ℚ)).subst twoArsinhHalf = PowerSeries.X := by
  have hq := comp_E_quad
  have h2 := comp_EV (1 / 2 : ℚ)
  rw [twoSinh, subst_sub comp_hasSubst_A]
  generalize ((expScaled (-(1 / 2 : ℚ))).subst twoArsinhHalf : ℚ⟦X⟧) = V at *
  generalize ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf : ℚ⟦X⟧) = E at *
  linear_combination V * hq - (E - X) * h2

open PowerSeries in
theorem comp_A_S : twoArsinhHalf.subst (twoSinh (1 / 2 : ℚ)) = PowerSeries.X := by
  have hS0 : constantCoeff (twoSinh (1 / 2 : ℚ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [twoSinh, expScaled]
  have hS1 : IsUnit (coeff 1 (twoSinh (1 / 2 : ℚ))) := by
    simp [twoSinh, expScaled]
  have hSsub : HasSubst (twoSinh (1 / 2 : ℚ)) := HasSubst.of_constantCoeff_zero' hS0
  have hBS : ((twoSinh (1 / 2 : ℚ)).substInvOfIsUnit hS1).subst (twoSinh (1 / 2 : ℚ)) = X :=
    subst_substInvOfIsUnit_left _ hS0 hS1
  have hAB : twoArsinhHalf = (twoSinh (1 / 2 : ℚ)).substInvOfIsUnit hS1 := by
    calc twoArsinhHalf = PowerSeries.subst twoArsinhHalf (X : ℚ⟦X⟧) :=
          (subst_X comp_hasSubst_A).symm
      _ = PowerSeries.subst twoArsinhHalf (PowerSeries.subst (twoSinh (1 / 2 : ℚ))
            ((twoSinh (1 / 2 : ℚ)).substInvOfIsUnit hS1)) := by rw [hBS]
      _ = PowerSeries.subst (PowerSeries.subst twoArsinhHalf (twoSinh (1 / 2 : ℚ)))
            ((twoSinh (1 / 2 : ℚ)).substInvOfIsUnit hS1) :=
          subst_comp_subst_apply hSsub comp_hasSubst_A _
      _ = PowerSeries.subst (X : ℚ⟦X⟧) ((twoSinh (1 / 2 : ℚ)).substInvOfIsUnit hS1) := by
          rw [comp_S_A]
      _ = (twoSinh (1 / 2 : ℚ)).substInvOfIsUnit hS1 := X_subst _
  rw [hAB, hBS]

end

end OMA.S_mo_427326

theorem OMA.solution : type_of% @OMA.S_mo_427326.main := by
  exact ⟨OMA.S_mo_427326.p12_part1 OMA.PiSqAux.irrational_pi_sq_aux,
    OMA.S_mo_427326.p12_part2,
    ⟨fun D => OMA.S_mo_427326.my_V1_V3 D,
      ⟨OMA.S_mo_427326.comp_S_A, OMA.S_mo_427326.comp_A_S, OMA.S_mo_427326.comp_E_quad⟩,
      fun D => OMA.S_mo_427326.my_const_reshuffled D⟩,
    OMA.S_mo_427326.my_part4 OMA.S_mo_427326.comp_S_A OMA.S_mo_427326.comp_A_S,
    OMA.S_mo_427326.p5_main⟩
