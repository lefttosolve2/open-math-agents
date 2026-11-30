import OMAStatements.S_mo_464624
import Mathlib

-- Problem: MathOverflow 464624, mixed integral moments of the entropy kernel.
-- Statement by @Air-crypto (statements/mo-464624.lean).
-- Credit: @timlantin (AI-assisted: proof found and formalized with Claude Code)
--
-- Proof idea.  Write J(x) = ∫_0^1 y^q k(xy) dy, so the mixed moment is ∫_0^1 x^p J(x) dx, and
-- x^(q+1) J(x) = F(x) = ∫_0^x t^q k(t) dt for x ≠ 0.
-- (1) p ≠ q: W(x) = x^(p+1) J(x) is continuous on [0,1] and on (0,1) has derivative
--     (p-q) x^p J(x) + x^p k(x); the fundamental theorem gives (p-q) mixed + M_p = M_q.
-- (2) p = q: V(x) = x^p (x log x) J(x) has derivative x^p J(x) + x^p k(x) log x, so
--     mixed p p = ∫ t^p k(t) (-log t) dt.  Since (1 - t^(i+1))/(i+1) = ∫_t^1 s^i ds, the j-th
--     iterated difference of the divided moments at 0 is ∫ t^p k(t) (1-t)^(j+1)/(j+1) dt, and
--     the terms are nonnegative and sum pointwise to t^p k(t) (-log t) (dominated convergence).

namespace OMA.P464624
open OMA.S_mo_464624 MeasureTheory intervalIntegral Set
open scoped Interval

lemma kernel_cont : Continuous kernel := by
  unfold kernel
  have h1 : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have h2 : Continuous fun x : ℝ => (1 - x) * Real.log (1 - x) :=
    h1.comp (continuous_const.sub continuous_id)
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (h1.add h2))

lemma kernel_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ kernel t := by
  unfold kernel
  apply mul_nonneg _ (Real.exp_pos _).le
  apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
  nlinarith [Real.pi_pos]

/-- `J q x = ∫_0^1 y^q k(xy) dy`. -/
noncomputable def J (q : ℕ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..1, y ^ q * kernel (x * y)

/-- `F q x = ∫_0^x t^q k(t) dt`. -/
noncomputable def F (q : ℕ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, t ^ q * kernel t

lemma J_cont (q : ℕ) : Continuous (J q) := by
  have hk := kernel_cont
  have : Continuous (Function.uncurry fun (x y : ℝ) => y ^ q * kernel (x * y)) := by
    show Continuous fun z : ℝ × ℝ => z.2 ^ q * kernel (z.1 * z.2)
    fun_prop
  exact continuous_parametric_intervalIntegral_of_continuous' this 0 1

lemma fcont (q : ℕ) : Continuous fun t : ℝ => t ^ q * kernel t :=
  (continuous_pow q).mul kernel_cont

lemma J_eq (q : ℕ) {x : ℝ} (hx : x ≠ 0) : J q x = F q x / x ^ (q + 1) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ => t ^ q * kernel t) hx
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have h2 : (∫ y in (0:ℝ)..1, (x * y) ^ q * kernel (x * y)) = x ^ q * J q x := by
    unfold J
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext y
    ring
  rw [h2] at h
  unfold F
  rw [eq_div_iff (pow_ne_zero _ hx)]
  have h3 : (∫ t in (0:ℝ)..x, t ^ q * kernel t) = x * (x ^ q * J q x) := by
    rw [h]; field_simp
  rw [h3]; ring

lemma F_deriv (q : ℕ) (x : ℝ) : HasDerivAt (F q) (x ^ q * kernel x) x :=
  ((fcont q).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma J_one (q : ℕ) : J q 1 = moment q := by
  unfold J moment
  simp

lemma mixed_eq (p q : ℕ) : mixed p q = ∫ x in (0:ℝ)..1, x ^ p * J q x := by
  unfold mixed J
  congr 1
  funext x
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext y
  ring

lemma part1 (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) : mixed p q = divided p q := by
  have hJ := J_cont q
  have hk := kernel_cont
  have key : ∫ x in (0:ℝ)..1, (((p:ℝ) - q) * (x ^ p * J q x) + x ^ p * kernel x)
      = 1 ^ (p + 1) * J q 1 - 0 ^ (p + 1) * J q 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun x : ℝ => x ^ (p + 1) * J q x)
    · exact (by fun_prop : Continuous fun x : ℝ => x ^ (p + 1) * J q x).continuousOn
    · intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hd := ((hasDerivAt_pow p x).mul (F_deriv q x)).div (hasDerivAt_pow q x)
        (pow_ne_zero q hx0)
      have hev : (fun u : ℝ => u ^ (p + 1) * J q u) =ᶠ[nhds x]
          ((fun u : ℝ => u ^ p) * F q) / fun u : ℝ => u ^ q := by
        filter_upwards [isOpen_ne.mem_nhds hx0] with u hu
        have hu' : u ≠ 0 := hu
        simp only [Pi.div_apply, Pi.mul_apply]
        rw [J_eq q hu']
        field_simp
        ring
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [J_eq q hx0]
      obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Pi.mul_apply]
      push_cast
      field_simp
      ring
    · exact (by fun_prop : Continuous fun x : ℝ =>
        ((p:ℝ) - q) * (x ^ p * J q x) + x ^ p * kernel x).intervalIntegrable _ _
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, ← mixed_eq] at key
  · simp only [one_pow, one_mul, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_mul, sub_zero, J_one] at key
    have hne : (p:ℝ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
    unfold divided
    rw [eq_div_iff hne]
    have : moment p = ∫ x in (0:ℝ)..1, x ^ p * kernel x := rfl
    linarith
  · exact (by fun_prop : Continuous fun x : ℝ =>
      ((p:ℝ) - q) * (x ^ p * J q x)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ => x ^ p * kernel x).intervalIntegrable _ _

/-- The limit integrand `t^p k(t) (-log t)`. -/
noncomputable def L (p : ℕ) (t : ℝ) : ℝ := t ^ p * kernel t * (-Real.log t)

lemma L_cont (p : ℕ) (hp : 0 < p) : Continuous (L p) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hk := kernel_cont
  have h1 : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have : L (p' + 1) = fun t => -(t ^ p' * kernel t * (t * Real.log t)) := by
    funext t
    unfold L
    ring
  rw [this]
  fun_prop

lemma part2a (p : ℕ) (hp : 0 < p) : mixed p p = ∫ t in (0:ℝ)..1, L p t := by
  have hJ := J_cont p
  have hk := kernel_cont
  have hL := L_cont p hp
  have h1 : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have key : ∫ x in (0:ℝ)..1, (x ^ p * J p x - L p x)
      = 1 ^ p * (1 * Real.log 1) * J p 1 - 0 ^ p * (0 * Real.log 0) * J p 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun x : ℝ => x ^ p * (x * Real.log x) * J p x)
    · exact (by fun_prop : Continuous fun x : ℝ => x ^ p * (x * Real.log x) * J p x).continuousOn
    · intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hd := (Real.hasDerivAt_log hx0).mul (F_deriv p x)
      have hev : (fun u : ℝ => u ^ p * (u * Real.log u) * J p u) =ᶠ[nhds x]
          (Real.log * F p) := by
        filter_upwards [isOpen_ne.mem_nhds hx0] with u hu
        have hu' : u ≠ 0 := hu
        simp only [Pi.mul_apply]
        rw [J_eq p hu']
        field_simp
        ring
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [J_eq p hx0]
      unfold L
      field_simp
      ring
    · exact (by fun_prop : Continuous fun x : ℝ => x ^ p * J p x - L p x).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub, ← mixed_eq] at key
  · simp only [Real.log_one, Real.log_zero, mul_zero, zero_mul, sub_zero] at key
    linarith
  · exact (by fun_prop : Continuous fun x : ℝ => x ^ p * J p x).intervalIntegrable _ _
  · exact hL.intervalIntegrable _ _

lemma diff_const_mul (c : ℝ) (a : ℕ → ℝ) (j : ℕ) :
    ∀ i, difference (fun i => c * a i) j i = c * difference a j i := by
  induction j with
  | zero => intro i; rfl
  | succ j ih => intro i; simp only [difference, ih]; ring

lemma diff_pow (s : ℝ) (j : ℕ) :
    ∀ i, difference (fun i => s ^ i) j i = s ^ i * (1 - s) ^ j := by
  induction j with
  | zero => intro i; simp [difference]
  | succ j ih => intro i; simp only [difference, ih]; ring

lemma diff_integral (h : ℕ → ℝ → ℝ) (a b : ℝ)
    (hint : ∀ i, IntervalIntegrable (h i) volume a b) (j : ℕ) :
    ∀ i, IntervalIntegrable (fun t => difference (fun i => h i t) j i) volume a b ∧
      difference (fun i => ∫ t in a..b, h i t) j i
        = ∫ t in a..b, difference (fun i => h i t) j i := by
  induction j with
  | zero => intro i; exact ⟨hint i, rfl⟩
  | succ j ih =>
    intro i
    refine ⟨(ih i).1.sub (ih (i + 1)).1, ?_⟩
    simp only [difference]
    rw [(ih i).2, (ih (i + 1)).2, intervalIntegral.integral_sub (ih i).1 (ih (i + 1)).1]

lemma diff_g (t : ℝ) (j : ℕ) :
    difference (fun i : ℕ => (1 - t ^ (i + 1)) / ((i:ℝ) + 1)) j 0
      = (1 - t) ^ (j + 1) / ((j:ℝ) + 1) := by
  have e : (fun i : ℕ => (1 - t ^ (i + 1)) / ((i:ℝ) + 1)) = fun i => ∫ s in t..1, s ^ i := by
    funext i
    simp [integral_pow]
  rw [e, (diff_integral (fun i s => s ^ i) t 1
    (fun i => (continuous_pow i).intervalIntegrable _ _) j 0).2]
  simp_rw [diff_pow]
  simp only [pow_zero, one_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ j) 1]
  simp [integral_pow]

lemma divided_eq (p i : ℕ) : divided (p + 1 + i) p
    = ∫ t in (0:ℝ)..1, t ^ p * kernel t * ((1 - t ^ (i + 1)) / ((i:ℝ) + 1)) := by
  have hk := kernel_cont
  unfold divided moment
  have hd : ((p + 1 + i : ℕ) : ℝ) - p = (i:ℝ) + 1 := by push_cast; ring
  rw [hd, ← intervalIntegral.integral_sub, ← intervalIntegral.integral_div]
  · congr 1
    funext t
    ring
  · exact (fcont p).intervalIntegrable _ _
  · exact (fcont (p + 1 + i)).intervalIntegrable _ _

lemma term_eq (p j : ℕ) : difference (fun i => divided (p + 1 + i) p) j 0
    = ∫ t in (0:ℝ)..1, t ^ p * kernel t * ((1 - t) ^ (j + 1) / ((j:ℝ) + 1)) := by
  have hk := kernel_cont
  simp_rw [divided_eq]
  rw [(diff_integral (fun i t => t ^ p * kernel t * ((1 - t ^ (i + 1)) / ((i:ℝ) + 1))) 0 1
    (fun i => (by fun_prop : Continuous fun t : ℝ =>
      t ^ p * kernel t * ((1 - t ^ (i + 1)) / ((i:ℝ) + 1))).intervalIntegrable _ _) j 0).2]
  congr 1
  funext t
  rw [diff_const_mul, diff_g]

lemma part2 (p : ℕ) (hp : 0 < p) :
    HasSum (fun j => difference (fun i => divided (p + 1 + i) p) j 0) (mixed p p) := by
  have hk := kernel_cont
  rw [part2a p hp]
  simp_rw [term_eq]
  have hlim : ∀ t ∈ Ι (0:ℝ) 1, HasSum
      (fun j : ℕ => t ^ p * kernel t * ((1 - t) ^ (j + 1) / ((j:ℝ) + 1))) (L p t) := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have habs : |1 - t| < 1 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (t ^ p * kernel t)
    rw [sub_sub_cancel] at h
    exact h
  have hnn : ∀ t ∈ Ι (0:ℝ) 1, ∀ j : ℕ,
      0 ≤ t ^ p * kernel t * ((1 - t) ^ (j + 1) / ((j:ℝ) + 1)) := by
    intro t ht j
    rw [uIoc_of_le zero_le_one] at ht
    have := kernel_nonneg ht.1.le ht.2
    have h1 : (0:ℝ) ≤ 1 - t := by linarith [ht.2]
    have h0 : (0:ℝ) ≤ t := ht.1.le
    positivity
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun (j : ℕ) (t : ℝ) => t ^ p * kernel t * ((1 - t) ^ (j + 1) / ((j:ℝ) + 1)))
  · intro j
    exact (by fun_prop : Continuous fun t : ℝ =>
      t ^ p * kernel t * ((1 - t) ^ (j + 1) / ((j:ℝ) + 1))).aestronglyMeasurable
  · intro j
    exact Filter.Eventually.of_forall fun t ht => by
      rw [Real.norm_of_nonneg (hnn t ht j)]
  · exact Filter.Eventually.of_forall fun t ht => (hlim t ht).summable
  · exact (intervalIntegrable_congr (fun t ht => (hlim t ht).tsum_eq.symm)).mp
      ((L_cont p hp).intervalIntegrable 0 1)
  · exact Filter.Eventually.of_forall fun t ht => hlim t ht

end OMA.P464624

theorem OMA.solution : type_of% @OMA.S_mo_464624.main :=
  ⟨OMA.P464624.part1, OMA.P464624.part2⟩
