import OMAStatements.S_mo_142561
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
The aligned rows come from a product of two-sign laws. Averaging the second
row over cyclic shifts makes the cross-row covariances uniform and preserves
its sum. A mixture of the aligned laws at correlations 1 and -1 supplies the
counterexample. All limits below are proved directly for the characteristic
functions used in the statement.
-/

/-!
Submission history. @bacabyz opened the formal statement PR (#139826).
Our local Lean checker accepted this proof on 2026-11-30 at approximately
14:04 (UTC+08:00). The earliest other public proof PR we found (#142379)
was opened at 15:07 that day. The statement merged on 2026-12-03.
GitHub created our proof PR (#189812) on 2026-12-04 after earlier PR
creation attempts returned server errors.
-/

open Filter
open scoped BigOperators Topology

namespace OMA

open S_mo_142561

noncomputable section

private def pair (c : ℝ) (u v : Bool) : ℝ :=
  (1 + c * signValue u * signValue v) / 4

private def paired (c : ℝ) (n : ℕ) : RowLaw n :=
  fun x z => ∏ k, pair c (x k) (z k)

private theorem pair_nonneg (c : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1) (u v : Bool) :
    0 ≤ pair c u v := by
  cases u <;> cases v <;> simp [pair, signValue] <;> linarith

private theorem pair_left (c : ℝ) (u : Bool) : ∑ v, pair c u v = 1 / 2 := by
  cases u <;> simp [pair, signValue] <;> ring

private theorem pair_right (c : ℝ) (v : Bool) : ∑ u, pair c u v = 1 / 2 := by
  cases v <;> simp [pair, signValue] <;> ring

private theorem paired_nonneg (c : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1) (n : ℕ)
    (x z : Signs n) : 0 ≤ paired c n x z :=
  Finset.prod_nonneg fun k _ => pair_nonneg c hc hc' (x k) (z k)

private theorem paired_left (c : ℝ) (n : ℕ) (x : Signs n) :
    ∑ z, paired c n x z = (1 / 2 : ℝ) ^ n := by
  unfold paired
  rw [← Fintype.prod_sum (fun k b => pair c (x k) b)]
  simp_rw [pair_left]
  simp

private theorem paired_right (c : ℝ) (n : ℕ) (z : Signs n) :
    ∑ x, paired c n x z = (1 / 2 : ℝ) ^ n := by
  unfold paired
  rw [← Fintype.prod_sum (fun k b => pair c b (z k))]
  simp_rw [pair_right]
  simp

private theorem sum_joint {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → Bool → Bool → R) :
    (∑ x : Signs n, ∑ z : Signs n, ∏ k, f k (x k) (z k)) =
      ∏ k, ∑ u, ∑ v, f k u v := by
  calc
    _ = ∑ x : Signs n, ∏ k, ∑ v, f k (x k) v := by
      apply Finset.sum_congr rfl
      intro x _
      exact (Fintype.prod_sum (fun k v => f k (x k) v)).symm
    _ = _ := (Fintype.prod_sum (fun k u => ∑ v, f k u v)).symm

private theorem paired_cross {n : ℕ} (c : ℝ) (i j : Fin n) :
    ∑ x, ∑ z, paired c n x z * signValue (x i) * signValue (z j) =
      if i = j then c else 0 := by
  classical
  let f (k : Fin n) (u v : Bool) :=
    pair c u v * (if k = i then signValue u else 1) *
      (if k = j then signValue v else 1)
  have factor (x z : Signs n) :
      paired c n x z * signValue (x i) * signValue (z j) = ∏ k, f k (x k) (z k) := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rfl
  have moments (k : Fin n) :
      (∑ u, ∑ v, f k u v) =
        if k = i then (if k = j then c else 0) else (if k = j then 0 else 1) := by
    simp only [f, Fintype.sum_bool]
    split_ifs <;> norm_num [pair, signValue] <;> ring
  simp_rw [factor]
  rw [sum_joint]
  simp_rw [moments]
  by_cases hij : i = j
  · subst j
    have h (k : Fin n) :
        (if k = i then (if k = i then c else 0) else (if k = i then 0 else 1)) =
          if k = i then c else 1 := by split <;> simp_all
    simp_rw [h]
    exact Fintype.prod_ite_eq' i (fun _ => c)
  · rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij])

private def shift {n : ℕ} [NeZero n] (k : Fin n) : Signs n ≃ Signs n :=
  Equiv.arrowCongr (Equiv.addRight k).symm (Equiv.refl Bool)

private theorem shift_apply {n : ℕ} [NeZero n] (k : Fin n) (y : Signs n) (j : Fin n) :
    shift k y j = y (j + k) := rfl

private theorem shift_symm_apply {n : ℕ} [NeZero n] (k : Fin n) (z : Signs n) (j : Fin n) :
    (shift k).symm z j = z (j - k) := by
  simp [shift, sub_eq_add_neg]

private theorem shift_sum {n : ℕ} [NeZero n] (k : Fin n) (y : Signs n) :
    rowSum (shift k y) = rowSum y := by
  simpa only [rowSum, shift_apply, Equiv.coe_addRight, Function.comp_def]
    using Equiv.sum_comp (Equiv.addRight k) (fun j => signValue (y j))

private def average {R : Type*} [DivisionSemiring R] {n : ℕ} [NeZero n]
    (r : Signs n → Signs n → R) (x y : Signs n) : R :=
  (n : R)⁻¹ * ∑ k : Fin n, r x (shift k y)

private theorem average_nonneg {n : ℕ} [NeZero n] {r : RowLaw n}
    (hr : ∀ x z, 0 ≤ r x z) (x y : Signs n) :
    0 ≤ average r x y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hr _ _)

/-- Average over all cyclic shifts, moving the shift from the law to the observable. -/
private theorem average_transfer {R : Type*} [DivisionRing R] {n : ℕ} [NeZero n]
    (r f : Signs n → Signs n → R) (x : Signs n) :
    (∑ y, average r x y * f x y) =
      (n : R)⁻¹ * ∑ k : Fin n, ∑ z, r x z * f x ((shift k).symm z) := by
  unfold average
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simpa using (shift k).sum_comp (fun z => r x z * f x ((shift k).symm z))

private theorem average_left {n : ℕ} [NeZero n] {r : RowLaw n}
    (hr : ∀ x, ∑ z, r x z = (1 / 2 : ℝ) ^ n) (x : Signs n) :
    ∑ y, average r x y = (1 / 2 : ℝ) ^ n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simpa [hr, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn]
    using average_transfer r (fun _ _ => 1) x

private theorem average_right {n : ℕ} [NeZero n] {r : RowLaw n}
    (hr : ∀ z, ∑ x, r x z = (1 / 2 : ℝ) ^ n) (y : Signs n) :
    ∑ x, average r x y = (1 / 2 : ℝ) ^ n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  unfold average
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [hr, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn]

private theorem average_cross {n : ℕ} [NeZero n] {c : ℝ} {r : RowLaw n}
    (hr : ∀ i j : Fin n, ∑ x, ∑ z, r x z * signValue (x i) * signValue (z j) =
      if i = j then c else 0) (i j : Fin n) :
    ∑ x, ∑ y, average r x y * signValue (x i) * signValue (y j) = c / (n : ℝ) := by
  simp_rw [mul_assoc (average _ _ _), average_transfer r
    (fun x y => signValue (x i) * signValue (y j)), shift_symm_apply, ← mul_assoc (r _ _)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hr]
  have hs : (∑ k : Fin n, if i = j - k then c else 0) = c := by
    have h := Equiv.sum_comp (Equiv.subLeft j) (fun k : Fin n => if i = k then c else 0)
    simpa using h
  rw [hs, div_eq_mul_inv, mul_comm]

private theorem average_pairing {n : ℕ} [NeZero n] (c : ℝ)
    (hc : -1 ≤ c) (hc' : c ≤ 1) :
    AdmitsIndependentPairing c (average (paired c n)) := by
  classical
  let w (x y z : Signs n) := (n : ℝ)⁻¹ *
    ∑ k : Fin n, if z = shift k y then paired c n x z else 0
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro x y z
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
    split_ifs
    · exact paired_nonneg c hc hc' n x z
    · exact le_rfl
  · intro x y
    dsimp [w, average]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp
  · intro x z
    dsimp [w]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hs (k : Fin n) :
        (∑ y : Signs n, if z = shift k y then paired c n x z else 0) = paired c n x z := by
      have h (y : Signs n) : (z = shift k y) ↔ ((shift k).symm z = y) := by
        rw [Equiv.symm_apply_eq]
      simp_rw [h]
      simp
    simp_rw [hs]
    change (n : ℝ)⁻¹ * ∑ _ : Fin n, paired c n x z = paired c n x z
    simp [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn]
  · intro x y z hp
    by_contra h
    have hk (k : Fin n) : z ≠ shift k y := by
      intro hz
      exact h ⟨Equiv.addRight k, fun i => congrFun hz i⟩
    simp [w, hk] at hp

private def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

private def kernel {n : ℕ} (s t : ℝ) (x z : Signs n) : ℂ :=
  phase ((s * rowSum x + t * rowSum z) / Real.sqrt (n : ℝ))

private theorem sumsChar_eq {n : ℕ} (r : RowLaw n) (s t : ℝ) :
    sumsChar r s t = ∑ x, ∑ z, (r x z : ℂ) * kernel s t x z := by
  unfold sumsChar kernel phase
  simp only [mul_comm Complex.I]

private theorem kernel_prod {n : ℕ} (s t : ℝ) (x z : Signs n) :
    kernel s t x z =
      ∏ k, phase ((s * signValue (x k) + t * signValue (z k)) / Real.sqrt (n : ℝ)) := by
  simp only [kernel, phase, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum,
    ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, rowSum]

private def cosPair (c u v : ℝ) : ℝ :=
  (1 + c) / 2 * Real.cos (u + v) + (1 - c) / 2 * Real.cos (u - v)

private theorem pair_char (c s t d : ℝ) :
    (∑ u, ∑ v, (pair c u v : ℂ) * phase ((s * signValue u + t * signValue v) / d)) =
      (cosPair c (s / d) (t / d) : ℂ) := by
  have hp (u v : Bool) :
      (s * signValue u + t * signValue v) / d = s / d * signValue u + t / d * signValue v := by
    simp only [add_div]
    ring
  simp_rw [hp]
  generalize s / d = a
  generalize t / d = b
  simp only [Fintype.sum_bool, pair, signValue, if_true, Bool.false_eq_true, if_false,
    mul_one, mul_neg]
  rw [show a + -b = a - b by ring, show -a + b = -(a - b) by ring,
    show -a + -b = -(a + b) by ring]
  simp only [phase, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, cosPair, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_cos]
  ring

private theorem paired_char {n : ℕ} (c s t : ℝ) :
    sumsChar (paired c n) s t =
      ((cosPair c (s / Real.sqrt (n : ℝ)) (t / Real.sqrt (n : ℝ))) ^ n : ℝ) := by
  rw [sumsChar_eq]
  simp only [paired, Complex.ofReal_prod, kernel_prod, ← Finset.prod_mul_distrib]
  rw [sum_joint (fun _ u v =>
    (pair c u v : ℂ) * phase ((s * signValue u + t * signValue v) / Real.sqrt (n : ℝ)))]
  simp_rw [pair_char]
  simp

private theorem pairing_char {n : ℕ} {c : ℝ} {p : RowLaw n}
    (hp : AdmitsIndependentPairing c p) (s t : ℝ) :
    sumsChar p s t = sumsChar (paired c n) s t := by
  obtain ⟨w, hw, hxy, hxz, hperm⟩ := hp
  simp only [sumsChar_eq]
  apply Finset.sum_congr rfl
  intro x _
  simp only [← hxy, show ∀ z, paired c n x z = ∑ y, w x y z from fun z => (hxz x z).symm,
    Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hz : w x y z = 0
  · simp [hz]
  have hpos : 0 < w x y z := lt_of_le_of_ne (hw x y z) (Ne.symm hz)
  obtain ⟨σ, hσ⟩ := hperm x y z hpos
  have hs : rowSum z = rowSum y := by
    simp only [rowSum, hσ]
    exact Equiv.sum_comp σ (fun j => signValue (y j))
  simp [kernel, hs]

private theorem cosine_limit (a : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.cos (a / Real.sqrt (n : ℝ)) - 1))
      atTop (𝓝 (-(a ^ 2) / 2)) := by
  by_cases ha : a = 0
  · subst a
    simp
  let u (n : ℕ) := a / (2 * Real.sqrt (n : ℝ))
  have ht : Tendsto u atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [u, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      using h.const_mul (a * (2 : ℝ)⁻¹)
  have hp : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hne : ∀ᶠ n in atTop, u n ∈ ({0}ᶜ : Set ℝ) := hp.mono fun n hn => by
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    simp [u, ha, ne_of_gt hs]
  have hslope : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have he : slope Real.sin 0 = (fun x => Real.sin x / x) := by
      funext x
      simp [slope_def_field]
    simpa [he] using (Real.hasDerivAt_sin 0).tendsto_slope
  have hlim := ((hslope.comp (tendsto_nhdsWithin_iff.2 ⟨ht, hne⟩)).pow 2).const_mul
    (-(a ^ 2) / 2)
  refine (show Tendsto (fun n => -(a ^ 2) / 2 * (Real.sin (u n) / u n) ^ 2)
      atTop (𝓝 (-(a ^ 2) / 2)) from by simpa using hlim).congr' ?_
  filter_upwards [hp] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have hsq := Real.sq_sqrt hn'.le
  have harg : a / Real.sqrt (n : ℝ) = 2 * u n := by
    dsimp [u]
    field_simp
  rw [harg, Real.cos_two_mul_eq_one_sub]
  dsimp [u]
  field_simp [ha, ne_of_gt hs]
  nlinarith only [hsq]

private theorem cosPair_limit (c s t : ℝ) :
    Tendsto (fun n : ℕ =>
      cosPair c (s / Real.sqrt (n : ℝ)) (t / Real.sqrt (n : ℝ)) ^ n)
      atTop (𝓝 (Real.exp (-(s ^ 2 + 2 * c * s * t + t ^ 2) / 2))) := by
  let g (n : ℕ) := cosPair c (s / Real.sqrt (n : ℝ)) (t / Real.sqrt (n : ℝ)) - 1
  have h := ((cosine_limit (s + t)).const_mul ((1 + c) / 2)).add
    ((cosine_limit (s - t)).const_mul ((1 - c) / 2))
  have htarget : (1 + c) / 2 * (-((s + t) ^ 2) / 2) +
      (1 - c) / 2 * (-((s - t) ^ 2) / 2) = -(s ^ 2 + 2 * c * s * t + t ^ 2) / 2 := by ring
  rw [htarget] at h
  have hg : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop
      (𝓝 (-(s ^ 2 + 2 * c * s * t + t ^ 2) / 2)) := by
    refine h.congr (fun n => ?_)
    dsimp [g, cosPair]
    rw [add_div, sub_div]
    ring_nf
  exact (Real.tendsto_one_add_pow_exp_of_tendsto hg).congr (fun n => by simp [g])

private theorem paired_limit (c s t : ℝ) :
    Tendsto (fun n : ℕ => sumsChar (paired c n) s t) atTop
      (𝓝 ((Real.exp (-(s ^ 2 + 2 * c * s * t + t ^ 2) / 2) : ℝ) : ℂ)) := by
  simp_rw [paired_char]
  exact (Complex.continuous_ofReal.tendsto _).comp (cosPair_limit c s t)

private theorem average_char {n : ℕ} [NeZero n] (r : RowLaw n) (s t : ℝ) :
    sumsChar (average r) s t = sumsChar r s t := by
  let rc (x y : Signs n) : ℂ := r x y
  have hcast (x y : Signs n) : ((average r x y : ℝ) : ℂ) = average rc x y := by
    simp [average, rc]
  have hshift (k : Fin n) (z : Signs n) : rowSum ((shift k).symm z) = rowSum z := by
    simpa using (shift_sum k ((shift k).symm z)).symm
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp_rw [sumsChar_eq, hcast, average_transfer rc (kernel s t)]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [kernel, hshift]
  simp [rc, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn]

private def symmetrized (r : Laws) (n : ℕ) : RowLaw n :=
  if h : 0 < n then
    haveI : NeZero n := ⟨ne_of_gt h⟩
    average (r n)
  else 0

private theorem symmetrized_source (c : ℝ) (r : Laws)
    (hpos : ∀ n x z, 0 ≤ r n x z)
    (hl : ∀ n x, ∑ z, r n x z = (1 / 2 : ℝ) ^ n)
    (hr : ∀ n z, ∑ x, r n x z = (1 / 2 : ℝ) ^ n)
    (hc : ∀ n (i j : Fin n), ∑ x, ∑ z, r n x z * signValue (x i) * signValue (z j) =
      if i = j then c else 0) :
    SourceHypotheses c (symmetrized r) := by
  intro n hn
  let : NeZero n := ⟨ne_of_gt hn⟩
  rw [symmetrized, dif_pos hn]
  exact ⟨average_nonneg (hpos n), average_left (hl n), average_right (hr n),
    average_cross (hc n)⟩

private def mixture (c : ℝ) (n : ℕ) : RowLaw n :=
  fun x z => (1 + c) / 2 * paired 1 n x z + (1 - c) / 2 * paired (-1) n x z

private theorem mixture_source (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    SourceHypotheses c (symmetrized (mixture c)) := by
  apply symmetrized_source
  · intro n x z
    exact add_nonneg
      (mul_nonneg (by positivity) (paired_nonneg 1 (by norm_num) le_rfl n x z))
      (mul_nonneg (by linarith) (paired_nonneg (-1) le_rfl (by norm_num) n x z))
  · intro n x
    simp only [mixture, Finset.sum_add_distrib, ← Finset.mul_sum, paired_left]
    ring
  · intro n z
    simp only [mixture, Finset.sum_add_distrib, ← Finset.mul_sum, paired_right]
    ring
  · intro n i j
    simp only [mixture, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [← mul_assoc (paired _ _ _ _), paired_cross]
    split <;> ring

private theorem mixture_char (c : ℝ) (n : ℕ) (s t : ℝ) :
    sumsChar (mixture c n) s t =
      (↑((1 + c) / 2 : ℝ) : ℂ) * sumsChar (paired 1 n) s t +
        ↑((1 - c) / 2 : ℝ) * sumsChar (paired (-1) n) s t := by
  simp only [sumsChar_eq, mixture, Complex.ofReal_add, Complex.ofReal_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem mixture_limits_apart (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    Real.exp (-(1 ^ 2 + 2 * c * 1 * 1 + 1 ^ 2) / 2) <
      (1 + c) / 2 * Real.exp (-2) + (1 - c) / 2 := by
  have hp : 0 < (1 + c) / 2 := by positivity
  have hq : 0 < (1 - c) / 2 := by linarith
  have h := strictConvexOn_exp.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (0 : ℝ))
    (by norm_num : (-2 : ℝ) ≠ 0) hp hq (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  rw [Real.exp_zero, mul_one] at h
  have he : -(1 ^ 2 + 2 * c * 1 * 1 + 1 ^ 2) / 2 =
      (1 + c) / 2 * (-2) + (1 - c) / 2 * 0 := by ring
  rwa [he]

private theorem mixture_not_gaussian (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ¬ GaussianLimit c (symmetrized (mixture c)) := by
  intro h
  have htrue : Tendsto (fun n : ℕ => sumsChar (symmetrized (mixture c) n) 1 1)
      atTop (𝓝 ((↑((1 + c) / 2 * Real.exp (-2) + (1 - c) / 2 : ℝ)) : ℂ)) := by
    have h₁ := (paired_limit 1 1 1).const_mul (↑((1 + c) / 2 : ℝ) : ℂ)
    have h₂ := (paired_limit (-1) 1 1).const_mul (↑((1 - c) / 2 : ℝ) : ℂ)
    refine (show Tendsto _ atTop (𝓝 ((↑((1 + c) / 2 * Real.exp (-2) + (1 - c) / 2 : ℝ)) : ℂ))
        from by convert h₁.add h₂ using 2; norm_num).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have : NeZero n := ⟨ne_of_gt hn⟩
    rw [symmetrized, dif_pos hn, average_char, mixture_char]
  exact (ne_of_lt (mixture_limits_apart c hc hc'))
    (Complex.ofReal_injective (tendsto_nhds_unique (h 1 1) htrue))

end

end OMA

open OMA.S_mo_142561

theorem OMA.solution : type_of% @OMA.S_mo_142561.main := by
  intro c hc hc'
  have hc0 : -1 ≤ c := by linarith
  refine ⟨⟨OMA.symmetrized (OMA.paired c), ?_, ?_⟩, ?_, ?_⟩
  · exact OMA.symmetrized_source c (OMA.paired c) (OMA.paired_nonneg c hc0 hc')
      (OMA.paired_left c) (OMA.paired_right c) (fun _ => OMA.paired_cross c)
  · intro n hn
    have : NeZero n := ⟨ne_of_gt hn⟩
    rw [OMA.symmetrized, dif_pos hn]
    exact OMA.average_pairing c hc0 hc'
  · intro p _ hpair s t
    refine (OMA.paired_limit c s t).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (OMA.pairing_char (hpair n hn) s t).symm
  · intro h
    exact ⟨OMA.symmetrized (OMA.mixture c), OMA.mixture_source c hc h,
      OMA.mixture_not_gaussian c hc h⟩
