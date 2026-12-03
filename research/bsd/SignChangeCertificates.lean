-- SPDX-License-Identifier: Apache-2.0
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2
import NormalizedBSDMellin

/-!
# Sign-change certificates for the weak BSD upper order bound

This file uses corrected reduction R2 from PR #121256 and its
`NormalizedBSDMellin` companion. The general result turns a sign pattern
with k cut points into the corrected Mellin H4 certificate by using
degree k in (log t)^2 and multiplying by the parity power of log t.

Johnzz4-bot gave a sign-certificate argument and a Horner slope check for
389.a1 in desk notes #515090, #515121 and #515358. Here exact rational
homogenization verifies the finite derivative bounds for both 389.a1 and
433.a1, and the geometric tail estimate verifies strict decrease of the
full normalized series. The 433.a1 certificate then gives the exact weak
BSD proposition from the supplied modular inputs.

The coefficient inputs were reproduced by counting points at the good
primes and using the Fourier coefficient recurrences. The bound |a_n| ≤ 2n
follows classically from the local Hasse bounds and multiplicativity, since
the divisor count is at most 2√n. Jerry1-cell supplies the formal
coefficient bound in desk notes #522138, #522141 and #522145, using
the earlier prime-power identification and convergence proof.

The separate arithmetic check used PARI/GP 2.19.1 and gave rank bounds
[2, 2], sign +1, exact winding value 0, Fricke eigenvalue -1, and the
coefficient table displayed below. For 433.a1 the commands are

```gp
E = ellinit([1,0,0,0,1]);
ellglobalred(E)[1]
ellrank(E)
ellrootno(E)
[M,S] = msfromell(E,1);
mseval(M,S,[oo,0])
msatkinlehner(M,433)*S == -S
ellan(E,37)
```

The winding value is the central L-value divided by the nonzero real
period in the normalization documented by PARI. The theorem below states
the modular and arithmetic inputs explicitly.

[433.a1](https://www.lmfdb.org/EllipticCurve/Q/433/a/1)
[389.a1](https://www.lmfdb.org/EllipticCurve/Q/389a1/)
[PARI modular symbols](https://pari.math.u-bordeaux.fr/dochtml/html/Modular_symbols.html)
-/

open Asymptotics Complex Filter Finset MeasureTheory Polynomial Set
open UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups ModularForm Topology

namespace LeftToSolve.BSD

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

private theorem tail_log_moment_integrable {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (n : ℕ) : IntegrableOn (fun t ↦ Real.log t ^ n * (P.f t).re) (Ioi 1) := by
  let G (t : ℝ) : ℂ := Real.log t ^ n • P.f t
  let H := indicator (Ioi (1 : ℝ)) G
  have hLog : (fun t : ℝ ↦ Real.log t ^ n) =O[atTop] fun t ↦ t ^ (1 : ℝ) := by
    simp only [Real.rpow_one]
    change (fun t : ℝ ↦ Real.log t ^ n) =O[atTop] (id : ℝ → ℝ)
    exact (Real.isLittleO_pow_log_id_atTop (n := n)).isBigO
  have hTopG : G =O[atTop] fun t ↦ t ^ (-2 : ℝ) := by
    refine (hLog.smul (hP.hf_top (-3))).congr' (EventuallyEq.rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [smul_eq_mul, ← Real.rpow_add ht, show (1 : ℝ) + (-3) = -2 by norm_num]
  have hTop : H =O[atTop] fun t ↦ t ^ (-2 : ℝ) := by
    refine hTopG.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact (indicator_of_mem ht G).symm
  have hZero : H =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (0 : ℝ) := by
    refine (isBigO_zero (fun t : ℝ ↦ t ^ (0 : ℝ)) (𝓝[>] (0 : ℝ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    have ht' : t < (1 : ℝ) := ht
    exact (indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt_of_gt ht') G).symm
  have hLocG : LocallyIntegrableOn G (Ioi 0) :=
    P.hf_int.continuousOn_smul isOpen_Ioi.isLocallyClosed
      ((Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)).pow n)
  have hLoc : LocallyIntegrableOn H (Ioi 0) := by
    intro t ht
    obtain ⟨s, hs, hsG⟩ := hLocG t ht
    exact ⟨s, hs, hsG.indicator measurableSet_Ioi⟩
  have h := mellinConvergent_of_isBigO_rpow (s := (1 : ℂ)) (a := (2 : ℝ)) (b := 0)
    hLoc hTop (by norm_num) (by simpa using hZero) (by norm_num)
  have hInt : IntegrableOn H (Ioi 0) := by simpa [MellinConvergent] using h
  have hTail : IntegrableOn G (Ioi 1) := by
    have hRestricted := hInt.mono_set (Ioi_subset_Ioi zero_le_one)
    exact hRestricted.congr_fun (fun _ ht ↦ indicator_of_mem ht G) measurableSet_Ioi
  have hre := hTail.re
  change IntegrableOn (fun t ↦ (Real.log t ^ n • P.f t).re) (Ioi 1) at hre
  simpa only [Complex.smul_re, smul_eq_mul] using hre

private theorem positive_tail_integral {g : ℝ → ℝ} (hCont : ContinuousOn g (Ioi 1))
    (hInt : IntegrableOn g (Ioi 1)) (hNonneg : ∀ t > 1, 0 ≤ g t)
    (hPos : ∃ t > 1, 0 < g t) : 0 < ∫ t in Ioi (1 : ℝ), g t := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall hNonneg) hInt).2 ?_
  obtain ⟨t, ht, hgt⟩ := hPos
  have hIn : Ioi (1 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
  have hc := hCont t ht
  have hOpen : g ⁻¹' Ioi (0 : ℝ) ∈ 𝓝 t := by
    exact (hc.continuousAt hIn).preimage_mem_nhds (Ioi_mem_nhds hgt)
  refine lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds volume (inter_mem hOpen hIn)) (measure_mono ?_)
  exact fun z hz ↦ ⟨ne_of_gt hz.1, hz.2⟩

/-- A sign pattern with k cut points gives a certificate using moments of the
rank's parity and degrees at most 2k plus that parity. -/
theorem moment_certificate_of_sign_pattern {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hCont : ContinuousOn P.f (Ioi 1))
    (r k : ℕ) (hDegree : 2 * k + r % 2 ≤ r) (a : ℝ) (cuts : Fin k → ℝ)
    (hNonneg : ∀ t > 1, 0 ≤ (a * ∏ i, (Real.log t ^ 2 - Real.log (cuts i) ^ 2)) * (P.f t).re)
    (hPos : ∃ t > 1, 0 < (a * ∏ i, (Real.log t ^ 2 - Real.log (cuts i) ^ 2)) * (P.f t).re) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
      (∀ i, n i ≤ r) ∧ (∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ r) ∧
      (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (P.f t).re)) ≠ 0 := by
  let Q : ℝ[X] := C a * ∏ i, (X - C (Real.log (cuts i) ^ 2))
  have hQ : Q.natDegree ≤ k := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_prod_of_monic]
    · simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact le_rfl
    · exact fun i _ ↦ Polynomial.monic_X_sub_C _
  let n (i : Fin (k + 1)) := 2 * (i : ℕ) + r % 2
  let c (i : Fin (k + 1)) := Q.coeff i
  let F (t : ℝ) := ∑ i : Fin (k + 1), c i * (Real.log t ^ n i * (P.f t).re)
  refine ⟨k + 1, n, c, ?_, ?_, ?_⟩
  · intro i
    have hi : (i : ℕ) ≤ k := by omega
    dsimp [n]
    omega
  · intro i
    have hr : r = 2 * (r / 2) + r % 2 := by omega
    change (-1 : ℂ) ^ (2 * (i : ℕ) + r % 2) = (-1 : ℂ) ^ r
    conv_rhs => rw [hr]
    rw [pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  · have hExpansion (t : ℝ) :
        F t = Real.log t ^ (r % 2) *
          ((a * ∏ i, (Real.log t ^ 2 - Real.log (cuts i) ^ 2)) * (P.f t).re) := by
      have hEval (x : ℝ) : Q.eval x = ∑ i : Fin (k + 1), c i * x ^ (i : ℕ) := by
        change Q.eval x = ∑ i : Fin (k + 1), Q.coeff (i : ℕ) * x ^ (i : ℕ)
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ Q.coeff i * x ^ i)]
        exact Polynomial.eval_eq_sum_range' (by omega : Q.natDegree < k + 1) x
      have hProduct : Q.eval (Real.log t ^ 2) =
          a * ∏ i, (Real.log t ^ 2 - Real.log (cuts i) ^ 2) := by simp [Q, eval_prod]
      rw [← hProduct, hEval, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [n]
      rw [pow_add, pow_mul]
      ring
    have hLog := Real.continuousOn_log.mono (show Ioi (1 : ℝ) ⊆ ({0} : Set ℝ)ᶜ by
      intro x hx
      exact ne_of_gt (zero_lt_one.trans hx))
    have hContF : ContinuousOn F (Ioi 1) :=
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul
        ((hLog.pow _).mul (Complex.continuous_re.comp_continuousOn hCont))
    have hIntF : IntegrableOn F (Ioi 1) :=
      integrable_finsetSum Finset.univ fun i _ ↦ (tail_log_moment_integrable hP (n i)).const_mul (c i)
    have hNonnegF (t : ℝ) (ht : 1 < t) : 0 ≤ F t := by
      rw [hExpansion]
      exact mul_nonneg (pow_nonneg (Real.log_pos ht).le _) (hNonneg t ht)
    obtain ⟨t, ht, htPos⟩ := hPos
    have hPosF : 0 < F t := by
      rw [hExpansion]
      exact mul_pos (pow_pos (Real.log_pos ht) _) htPos
    exact (positive_tail_integral hContF hIntF hNonnegF ⟨t, ht, hPosF⟩).ne'

/-- A positive sign-corrected tail forces a central derivative of index at
most r to be nonzero, provided the functional equation has the rank's parity. -/
theorem completed_order_le_of_sign_pattern {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (hCont : ContinuousOn P.f (Ioi 1)) (r k : ℕ) (hDegree : 2 * k + r % 2 ≤ r)
    (hParity : P.ε = (-1 : ℂ) ^ r) (a : ℝ) (cuts : Fin k → ℝ)
    (hNonneg : ∀ t > 1, 0 ≤ (a * ∏ i, (Real.log t ^ 2 - Real.log (cuts i) ^ 2)) * (P.f t).re)
    (hPos : ∃ t > 1, 0 < (a * ∏ i, (Real.log t ^ 2 - Real.log (cuts i) ^ 2)) * (P.f t).re) :
    analyticOrderAt P.Λ 1 ≤ r := by
  obtain ⟨m, n, c, hn, hp, hc⟩ := moment_certificate_of_sign_pattern hP hCont r k hDegree a cuts hNonneg hPos
  have hCompatible (i : Fin m) : P.ε * (-1 : ℂ) ^ n i = 1 := by
    rw [hParity, hp i, ← mul_pow]
    norm_num
  obtain ⟨j, hj, hNZ⟩ :=
    exists_nonzero_central_derivative_of_tail_moment hP hk hSelf n hn hCompatible c hc
  by_contra! hOrder
  have hAbove : ((r + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt P.Λ 1 := by
    rw [Nat.cast_add_one, ENat.natCast_add_one_le_iff]
    exact hOrder
  exact hNZ ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (hP.differentiable_Λ.analyticAt 1)).mp hAbove j (Nat.lt_succ_iff.mpr hj))

/-- A sufficient pointwise condition for the corrected H4. Each cut accounts
for two possible degrees, with one more degree when the sign is odd. -/
def HasTailSignPattern (P : WeakFEPair ℂ) (r : ℕ) : Prop :=
  ContinuousOn P.f (Ioi 1) ∧ ∃ (k : ℕ) (a : ℝ) (cuts : Fin k → ℝ),
    2 * k + r % 2 ≤ r ∧
    (∀ t > 1, 0 ≤ (a * ∏ i, (Real.log t ^ 2 - Real.log (cuts i) ^ 2)) * (P.f t).re) ∧
    ∃ t > 1, 0 < (a * ∏ i, (Real.log t ^ 2 - Real.log (cuts i) ^ 2)) * (P.f t).re

/-- The pointwise sign-pattern hypothesis supplies exactly the corrected
Mellin H4 of the rational weak BSD reduction. -/
theorem correctedH4_of_tail_sign_patterns
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ)
      (P : WeakFEPair ℂ), 0 < N → IsStrongFEPair P → P.k = 2 → P.g = P.f →
      (∀ s : ℂ, 3 / 2 < s.re →
        P.Λ s = (Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
          (Complex.Gammaℂ s / 2)) * E.LSeries s) →
      (∀ t : ℝ, 0 < t → (P.f t).im = 0) →
      P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
      HasTailSignPattern P (Module.finrank ℤ E.Point)) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H4 := by
  intro E hE N P hN hP hk hSelf hMatch hReal hSign
  obtain ⟨hCont, k, a, cuts, hDegree, hNonneg, hPos⟩ := h E N P hN hP hk hSelf hMatch hReal hSign
  obtain ⟨m, n, c, hn, hp, hc⟩ :=
    moment_certificate_of_sign_pattern hP hCont _ k hDegree a cuts hNonneg hPos
  exact ⟨m, n, c, fun i ↦ (hn i).trans (Nat.le_succ _), hp, hc⟩

noncomputable def normalizedFourier (a : ℕ → ℤ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, (a (n + 1) : ℝ) * q ^ n

noncomputable def fourierSlopeTerm (a : ℕ → ℤ) (q : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * (a (j + 2) : ℝ) * q ^ j

private noncomputable def slopeMajorant (b : ℝ) (j : ℕ) : ℝ :=
  2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * b ^ j

private theorem slopeMajorant_summable {b : ℝ} (hb : ‖b‖ < 1) :
    Summable (slopeMajorant b) := by
  have h :=
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hb).mul_left (2 : ℝ)).add
      (((summable_pow_mul_geometric_of_norm_lt_one 1 hb).mul_left (6 : ℝ)).add
        ((summable_geometric_of_norm_lt_one hb).mul_left (4 : ℝ)))
  refine h.congr ?_
  intro j
  dsimp [slopeMajorant]
  ring

private theorem norm_slopeTerm_le_majorant {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) {b q : ℝ} (hq : |q| ≤ b) (j : ℕ) :
    ‖fourierSlopeTerm a q j‖ ≤ slopeMajorant b j := by
  simp only [fourierSlopeTerm, norm_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)]
  have hj : |(a (j + 2) : ℝ)| ≤ 2 * ((j : ℝ) + 2) := by exact_mod_cast ha (j + 2)
  calc
    _ ≤ (((j : ℝ) + 1) * (2 * ((j : ℝ) + 2))) * b ^ j := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hj (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) hq _) (by positivity) (by positivity)
    _ = slopeMajorant b j := by dsimp [slopeMajorant]; ring

/-- The derivative of the normalized Fourier series on the smaller disk. -/
theorem normalizedFourier_hasDerivAt {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) {q : ℝ} (hq : q ∈ Ioo (-(4 / 5 : ℝ)) (4 / 5)) :
    HasDerivAt (normalizedFourier a) (∑' j : ℕ, fourierSlopeTerm a q j) q := by
  let g (n : ℕ) (x : ℝ) := (a (n + 1) : ℝ) * x ^ n
  let g' (n : ℕ) (x : ℝ) := (a (n + 1) : ℝ) * n * x ^ (n - 1)
  let u (n : ℕ) := if n = 0 then 0 else slopeMajorant (4 / 5) (n - 1)
  have hMaj := slopeMajorant_summable (b := 4 / 5) (by norm_num)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using hMaj
  have hg (n : ℕ) (x : ℝ) (_ : x ∈ Ioo (-(4 / 5 : ℝ)) (4 / 5)) :
      HasDerivAt (g n) (g' n x) x := by
    simpa only [g, g', mul_assoc] using (hasDerivAt_pow n x).const_mul (a (n + 1) : ℝ)
  have hBound (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (-(4 / 5 : ℝ)) (4 / 5)) : ‖g' n x‖ ≤ u n := by
    have hx' : |x| ≤ 4 / 5 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    cases n with
    | zero => simp [g', u]
    | succ n =>
      have he : g' (n + 1) x = fourierSlopeTerm a x n := by
        simp only [g', fourierSlopeTerm, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      simpa only [u, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, he] using
        norm_slopeTerm_le_majorant ha hx' n
  have hg0 : Summable (fun n ↦ g n 0) := by
    rw [← summable_nat_add_iff 1]
    simp [g, pow_succ]
  have hDeriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo _ _).isPreconnected hg hBound
    (show (0 : ℝ) ∈ Ioo (-(4 / 5 : ℝ)) (4 / 5) by norm_num) hg0 hq
  have hs : Summable (fun n ↦ g' n q) := hu.of_norm_bounded (fun n ↦ hBound n q hq)
  have he : (∑' n, g' n q) = ∑' j : ℕ, fourierSlopeTerm a q j := by
    rw [hs.tsum_eq_zero_add]
    simp only [g', Nat.cast_zero, mul_zero, zero_mul, zero_add,
      Nat.cast_succ, Nat.succ_sub_one, fourierSlopeTerm]
    congr 1
    funext j
    ring
  rw [← he]
  exact hDeriv

private theorem slopeMajorant_step (j : ℕ) (hj : 36 ≤ j) :
    slopeMajorant (3 / 4) (j + 1) ≤ (4 / 5) * slopeMajorant (3 / 4) j := by
  have h : (36 : ℝ) ≤ j := by exact_mod_cast hj
  have hratio : (3 / 4 : ℝ) * ((j : ℝ) + 3) ≤ (4 / 5) * ((j : ℝ) + 1) := by linarith
  calc
    _ = (2 * ((j : ℝ) + 2) * (3 / 4 : ℝ) ^ j) * ((3 / 4) * ((j : ℝ) + 3)) := by
      simp only [slopeMajorant, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    _ ≤ (2 * ((j : ℝ) + 2) * (3 / 4 : ℝ) ^ j) * ((4 / 5) * ((j : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by dsimp [slopeMajorant]; ring

private theorem slopeMajorant_tail (n : ℕ) :
    slopeMajorant (3 / 4) (n + 36) ≤ slopeMajorant (3 / 4) 36 * (4 / 5) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = slopeMajorant (3 / 4) ((n + 36) + 1) := rfl
      _ ≤ (4 / 5) * slopeMajorant (3 / 4) (n + 36) := slopeMajorant_step _ (by omega)
      _ ≤ (4 / 5) * (slopeMajorant (3 / 4) 36 * (4 / 5) ^ n) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

/-- The discarded derivative terms after the 36 displayed terms contribute
less than one. -/
theorem fourierSlope_tsum_lt_of_prefix {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) {q : ℝ} (hq : |q| ≤ 3 / 4)
    (hPrefix : (∑ j ∈ range 36, fourierSlopeTerm a q j) ≤ -1) :
    (∑' j : ℕ, fourierSlopeTerm a q j) < 0 := by
  have hMajor := slopeMajorant_summable (b := 3 / 4) (by norm_num)
  have hSeries := hMajor.of_norm_bounded (norm_slopeTerm_le_majorant ha hq)
  have hTail : Summable (fun n ↦ fourierSlopeTerm a q (n + 36)) := (summable_nat_add_iff 36).mpr hSeries
  have hGeometric := (summable_geometric_of_norm_lt_one (by norm_num : ‖(4 / 5 : ℝ)‖ < 1)).mul_left
    (slopeMajorant (3 / 4) 36)
  have hPoint (n : ℕ) : fourierSlopeTerm a q (n + 36) ≤
      slopeMajorant (3 / 4) 36 * (4 / 5) ^ n := by
    refine (le_abs_self _).trans ?_
    exact (norm_slopeTerm_le_majorant ha hq (n + 36)).trans (slopeMajorant_tail n)
  have hSum := hTail.tsum_le_tsum hPoint hGeometric
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(4 / 5 : ℝ)‖ < 1)] at hSum
  have hSmall : slopeMajorant (3 / 4) 36 * (1 - (4 / 5 : ℝ))⁻¹ < 1 := by
    norm_num [slopeMajorant]
  rw [← hSeries.sum_add_tsum_nat_add 36]
  linarith

/-- The value at zero is the first Fourier coefficient. -/
theorem normalizedFourier_zero (a : ℕ → ℤ) : normalizedFourier a 0 = a 1 := by
  have h : Summable (fun n : ℕ ↦ (a (n + 1) : ℝ) * (0 : ℝ) ^ n) := by
    rw [← summable_nat_add_iff 1]
    simp [pow_succ]
  rw [normalizedFourier, h.tsum_eq_zero_add]
  simp [pow_succ]

/-- Fourier coefficient table for y² + y = x³ + x² - 2x, through index 37. -/
def a389Prefix (n : ℕ) : ℤ :=
  [0, 1, -2, -2, 2, -3, 4, -5, 0, 1, 6, -4,
    -4, -3, 10, 6, -4, -6, -2, 5, -6, 10, 8, -4,
    0, 4, 6, 4, -10, -6, -12, 4, 8, 8, 12, 15,
    2, -8][n]?.getD 0

/-- Fourier coefficient table for y² + xy = x³ + 1, through index 37. -/
def a433Prefix (n : ℕ) : ℤ :=
  [0, 1, -1, -2, -1, -4, 2, -3, 3, 1, 4, -4,
    2, -5, 3, 8, -1, -3, -1, -4, 4, 6, 4, 8,
    -6, 11, 5, 4, 3, 2, -8, -9, -5, 8, 3, 12,
    -1, -3][n]?.getD 0

private def slopeCoefficient (a : ℕ → ℤ) (j : ℕ) : ℚ :=
  ((j : ℚ) + 1) * (a (j + 2) : ℚ) * (3 / 4) ^ j + if j = 0 then 1 else 0

private noncomputable def slopeNumerator (a : ℕ → ℤ) : ℚ[X] :=
  ∑ j ∈ range 36, C (slopeCoefficient a j) * ((1 + X) ^ (35 - j) * X ^ j)

private theorem slopeNumerator_degree (a : ℕ → ℤ) : (slopeNumerator a).natDegree ≤ 35 := by
  refine natDegree_sum_le_of_forall_le (range 36) _ (fun j hj ↦ ?_)
  have hj' : j ≤ 35 := by simpa using (Nat.lt_succ_iff.mp (mem_range.mp hj))
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  have hd : ((1 : ℚ[X]) + X).natDegree = 1 := by simpa [add_comm] using natDegree_X_add_C (1 : ℚ)
  rw [natDegree_pow, hd, mul_one]
  omega

private theorem slopeNumerator_coeff (a : ℕ → ℤ) (i : ℕ) :
    (slopeNumerator a).coeff i = ∑ j ∈ range 36,
      slopeCoefficient a j * (if j ≤ i then ((35 - j).choose (i - j) : ℚ) else 0) := by
  simp only [slopeNumerator, finsetSum_coeff, coeff_C_mul, coeff_mul_X_pow', coeff_one_add_X_pow]

private def FiniteSlopeCertificate (a : ℕ → ℤ) : Prop :=
  ∀ i : Fin 36, ∑ j ∈ range 36,
    slopeCoefficient a j * (if j ≤ i.val then ((35 - j).choose (i.val - j) : ℚ) else 0) ≤ 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem certificate389 : FiniteSlopeCertificate a389Prefix := by
  unfold FiniteSlopeCertificate
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem certificate433 : FiniteSlopeCertificate a433Prefix := by
  unfold FiniteSlopeCertificate
  decide +kernel

private theorem slopeNumerator_eval_nonpos {a : ℕ → ℤ} (h : FiniteSlopeCertificate a) (x : ℝ) (hx : 0 ≤ x) :
    (slopeNumerator a).eval₂ (Rat.castHom ℝ) x ≤ 0 := by
  rw [eval₂_eq_sum_range' _ (by have h := slopeNumerator_degree a; omega : (slopeNumerator a).natDegree < 36)]
  apply sum_nonpos
  intro i hi
  rw [slopeNumerator_coeff]
  have hc := h ⟨i, mem_range.mp hi⟩
  have hc' : (∑ j ∈ range 36, slopeCoefficient a j *
      (if j ≤ i then ((35 - j).choose (i - j) : ℚ) else 0)) ≤ 0 := hc
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg hx _)
  rw [Rat.coe_castHom, Rat.cast_nonpos]
  exact hc'

private theorem finite_slope_bound {a : ℕ → ℤ} (hC : FiniteSlopeCertificate a) (q : ℝ) (hq : q ∈ Ico (0 : ℝ) (3 / 4)) :
    (∑ j ∈ range 36, ((j : ℝ) + 1) * (a (j + 2) : ℝ) * q ^ j) ≤ -1 := by
  let x := q / (3 / 4 - q)
  have hd : (0 : ℝ) < 3 / 4 - q := sub_pos.mpr hq.2
  have hx : 0 ≤ x := div_nonneg hq.1 hd.le
  have hOne : 0 < 1 + x := by positivity
  have hMul : x * (3 / 4 - q) = q := div_mul_cancel₀ q hd.ne'
  have hq' : (3 / 4 : ℝ) * x = q * (1 + x) := by linear_combination hMul
  have h := slopeNumerator_eval_nonpos hC x hx
  have hRearrange :
      (slopeNumerator a).eval₂ (Rat.castHom ℝ) x =
        (1 + x) ^ 35 * ((∑ j ∈ range 36, ((j : ℝ) + 1) *
            (a (j + 2) : ℝ) * q ^ j) + 1) := by
    have hTerm (j : ℕ) (hj : j ∈ range 36) :
        ((slopeCoefficient a j : ℚ) : ℝ) * ((1 + x) ^ (35 - j) * x ^ j) =
          (1 + x) ^ 35 * (((j : ℝ) + 1) * (a (j + 2) : ℝ) * q ^ j +
            (if j = 0 then 1 else 0)) := by
      have hj' : 35 - j + j = 35 := Nat.sub_add_cancel (by simpa using (Nat.lt_succ_iff.mp (mem_range.mp hj)))
      have hw : (1 + x) ^ (35 - j) * (1 + x) ^ j = (1 + x) ^ 35 := by rw [← pow_add, hj']
      have hp : (3 / 4 : ℝ) ^ j * x ^ j = q ^ j * (1 + x) ^ j := by rw [← mul_pow, hq', mul_pow]
      by_cases hj0 : j = 0
      · subst j
        norm_num [slopeCoefficient]
        ring
      · simp only [slopeCoefficient, if_neg hj0, add_zero]
        push_cast
        calc
          _ = (((j : ℝ) + 1) * (a (j + 2) : ℝ)) *
              ((1 + x) ^ (35 - j) * ((3 / 4 : ℝ) ^ j * x ^ j)) := by ring
          _ = _ := by
            rw [hp]
            calc
              _ = (((j : ℝ) + 1) * (a (j + 2) : ℝ) * q ^ j) *
                  ((1 + x) ^ (35 - j) * (1 + x) ^ j) := by ring
              _ = _ := by rw [hw, mul_comm]
    simp only [slopeNumerator, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_add, eval₂_one,
      eval₂_pow, eval₂_X, Rat.coe_castHom]
    calc
      _ = ∑ j ∈ range 36, (1 + x) ^ 35 * (((j : ℝ) + 1) * (a (j + 2) : ℝ) *
          q ^ j + (if j = 0 then 1 else 0)) := sum_congr rfl hTerm
      _ = _ := by rw [← mul_sum, sum_add_distrib]; simp
  rw [hRearrange] at h
  have hBound := nonpos_of_mul_nonpos_right h (pow_pos hOne _)
  linarith

private theorem normalizedFourier_strictAntiOn_of_certificate {a table : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hPrefix : ∀ n < 38, a n = table n)
    (hC : FiniteSlopeCertificate table) :
    StrictAntiOn (normalizedFourier a) (Ico (0 : ℝ) (3 / 4)) := by
  have hDeriv (q : ℝ) (hq : q ∈ Ico (0 : ℝ) (3 / 4)) :
      HasDerivAt (normalizedFourier a) (∑' j, fourierSlopeTerm a q j) q := by
    refine normalizedFourier_hasDerivAt ha ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (by norm_num) hq.1
    · exact hq.2.trans (by norm_num)
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun q hq ↦ (hDeriv q hq).continuousAt.continuousWithinAt) ?_
  intro q hq
  have hq' := interior_subset hq
  rw [(hDeriv q hq').deriv]
  apply fourierSlope_tsum_lt_of_prefix ha (by simpa only [abs_of_nonneg hq'.1] using hq'.2.le)
  refine le_trans ?_ (finite_slope_bound hC q hq')
  apply le_of_eq
  apply sum_congr rfl
  intro j hj
  have hj' : j + 2 < 38 := by have := mem_range.mp hj; omega
  simp only [fourierSlopeTerm, hPrefix _ hj']

/-- Certified decrease for the normalized Fourier series of 389.a1. -/
theorem normalizedFourier389_strictAntiOn {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hPrefix : ∀ n < 38, a n = a389Prefix n) :
    StrictAntiOn (normalizedFourier a) (Ico (0 : ℝ) (3 / 4)) :=
  normalizedFourier_strictAntiOn_of_certificate ha hPrefix certificate389

/-- Certified decrease for the normalized Fourier series of 433.a1. -/
theorem normalizedFourier433_strictAntiOn {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hPrefix : ∀ n < 38, a n = a433Prefix n) :
    StrictAntiOn (normalizedFourier a) (Ico (0 : ℝ) (3 / 4)) :=
  normalizedFourier_strictAntiOn_of_certificate ha hPrefix certificate433

private theorem order_le_two_of_monotone_tail_sign {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = 1)
    (hCont : ContinuousOn P.f (Ioi 1)) {b g : ℝ → ℝ}
    (hB : ∀ t > 1, 0 < b t) (hFactor : ∀ t > 1, (P.f t).re = b t * g t)
    (hMono : StrictMonoOn g (Ioi 1)) (hPos : ∃ t > 1, 0 < g t) :
    analyticOrderAt P.Λ 1 ≤ 2 := by
  have hParity : P.ε = (-1 : ℂ) ^ (2 : ℕ) := by simpa using hSign
  have hContRe : ContinuousOn (fun t ↦ (P.f t).re) (Ioi 1) :=
    Complex.continuous_re.comp_continuousOn hCont
  obtain ⟨p, hp, hgp⟩ := hPos
  have hfp : 0 < (P.f p).re := by rw [hFactor p hp]; exact mul_pos (hB p hp) hgp
  by_cases hNeg : ∃ t > 1, (P.f t).re < 0
  · obtain ⟨n, hn, hfn⟩ := hNeg
    have hgn : g n < 0 := by
      rw [hFactor n hn] at hfn
      exact neg_of_mul_neg_right hfn (hB n hn).le
    have hnp : n < p := by
      by_contra! h
      have hh := hMono.monotoneOn hp hn h
      linarith
    have hIcc : Icc n p ⊆ Ioi (1 : ℝ) := fun t ht ↦ hn.trans_le ht.1
    have hRange : (0 : ℝ) ∈ Icc (P.f n).re (P.f p).re := ⟨hfn.le, hfp.le⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hnp.le (hContRe.mono hIcc) hRange
    change (P.f c).re = 0 at hfc
    have hc' : 1 < c := hIcc hc
    have hgc : g c = 0 := by
      rw [hFactor c hc'] at hfc
      exact (mul_eq_zero.mp hfc).resolve_left (hB c hc').ne'
    have hCut (t : ℝ) (ht : 1 < t) :
        0 ≤ ((1 : ℝ) * ∏ _ : Fin 1, (Real.log t ^ 2 - Real.log c ^ 2)) * (P.f t).re := by
      simp only [Fin.prod_univ_one, one_mul]
      rcases lt_trichotomy t c with htc | htc | htc
      · have hg := (hMono ht hc' htc).le
        rw [hgc] at hg
        have hf : (P.f t).re ≤ 0 := by
          rw [hFactor t ht]
          exact mul_nonpos_of_nonneg_of_nonpos (hB t ht).le hg
        have hl := Real.log_le_log (zero_lt_one.trans ht) htc.le
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ (Real.log_pos ht).le hl _)) hf
      · simp [htc]
      · have hg := (hMono hc' ht htc).le
        rw [hgc] at hg
        have hf : 0 ≤ (P.f t).re := by
          rw [hFactor t ht]
          exact mul_nonneg (hB t ht).le hg
        have hl := Real.log_le_log (zero_lt_one.trans hc') htc.le
        exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (Real.log_pos hc').le hl _)) hf
    have hcp : c < p := hc.2.lt_of_ne (by
      intro he
      rw [he] at hfc
      exact hfp.ne' hfc)
    have hstrict :
        0 < ((1 : ℝ) * ∏ _ : Fin 1, (Real.log p ^ 2 - Real.log c ^ 2)) * (P.f p).re := by
      simp only [Fin.prod_univ_one, one_mul]
      have hl := Real.log_lt_log (zero_lt_one.trans hc') hcp
      exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hl (Real.log_pos hc').le (by norm_num))) hfp
    exact completed_order_le_of_sign_pattern hP hk hSelf hCont 2 1 (by decide) hParity 1
      (fun _ ↦ c) hCut ⟨p, hp, hstrict⟩
  · have hNonneg (t : ℝ) (ht : 1 < t) : 0 ≤ (P.f t).re :=
      not_lt.mp (fun hn ↦ hNeg ⟨t, ht, hn⟩)
    refine completed_order_le_of_sign_pattern hP hk hSelf hCont 2 0 (by decide) hParity 1
      Fin.elim0 (fun t ht ↦ ?_) ⟨p, hp, ?_⟩
    · simpa using hNonneg t ht
    · simpa using hfp

noncomputable def qConductor (N : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi / Real.sqrt (N : ℝ)) * t)


private theorem qConductor_mem {N : ℕ} (hN : 0 < N) (hNMax : N ≤ 441) (t : ℝ) (ht : 1 < t) :
    qConductor N t ∈ Ico (0 : ℝ) (3 / 4) := by
  let α := 2 * Real.pi / Real.sqrt (N : ℝ)
  have hSqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hSqrtLe : Real.sqrt (N : ℝ) ≤ 21 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    norm_num
    exact_mod_cast hNMax
  have hα : (37 / 125 : ℝ) < α := by
    apply (lt_div_iff₀ hSqrt).mpr
    linarith [Real.pi_gt_d2]
  have ha : (37 / 125 : ℝ) < α * t := by
    exact hα.trans (lt_mul_of_one_lt_right (by linarith) ht)
  have hSq : (37 / 125 : ℝ) ^ 2 < (α * t) ^ 2 :=
    pow_lt_pow_left₀ ha (by norm_num) (by decide)
  have hb : (4 / 3 : ℝ) < Real.exp (α * t) := by
    refine lt_of_lt_of_le ?_ (Real.quadratic_le_exp_of_nonneg (by linarith))
    linarith
  refine ⟨(Real.exp_pos _).le, ?_⟩
  dsimp [qConductor]
  rw [neg_mul, Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  change 1 < (3 / 4 : ℝ) * Real.exp (α * t)
  linarith

/-- A Fourier kernel with positive functional-equation sign has
central order at most two. All error bounds are exact. -/
theorem completed_order_le_two_of_fourier_certificate {P : WeakFEPair ℂ}
    (N : ℕ) (hN : 0 < N) (hNMax : N ≤ 441)
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = 1)
    (hCont : ContinuousOn P.f (Ioi 1)) (a : ℕ → ℤ)
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hFirst : a 1 = 1)
    (hAnti : StrictAntiOn (normalizedFourier a) (Ico (0 : ℝ) (3 / 4)))
    (hFourier : ∀ t > 1, (P.f t).re = qConductor N t * normalizedFourier a (qConductor N t)) :
    analyticOrderAt P.Λ 1 ≤ 2 := by
  have hSqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hNeg : -(2 * Real.pi / Real.sqrt (N : ℝ)) < 0 := neg_neg_of_pos (div_pos (by positivity) hSqrt)
  have hqAnti : StrictAnti (qConductor N) := by
    intro x y hxy
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy hNeg)
  have hqLim : Tendsto (qConductor N) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hNeg).mpr tendsto_id)
  have hHcont := (normalizedFourier_hasDerivAt ha
    (show (0 : ℝ) ∈ Ioo (-(4 / 5 : ℝ)) (4 / 5) by norm_num)).continuousAt
  have hHLim := hHcont.tendsto.comp hqLim
  rw [normalizedFourier_zero, hFirst, Int.cast_one] at hHLim
  refine order_le_two_of_monotone_tail_sign hP hk hSelf hSign hCont
    (fun t _ ↦ Real.exp_pos _) hFourier ?_ ?_
  · intro x hx y hy hxy
    exact hAnti (qConductor_mem hN hNMax y hy) (qConductor_mem hN hNMax x hx) (hqAnti hxy)
  · exact ((eventually_gt_atTop (1 : ℝ)).and
      (hHLim.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists

/-- With exact central vanishing, the same certificate forces order two.
The positive sign accounts for the first derivative. -/
theorem completed_order_eq_two_of_fourier_certificate {P : WeakFEPair ℂ}
    (N : ℕ) (hN : 0 < N) (hNMax : N ≤ 441)
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = 1)
    (hCont : ContinuousOn P.f (Ioi 1)) (a : ℕ → ℤ)
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hFirst : a 1 = 1)
    (hAnti : StrictAntiOn (normalizedFourier a) (Ico (0 : ℝ) (3 / 4)))
    (hFourier : ∀ t > 1, (P.f t).re = qConductor N t * normalizedFourier a (qConductor N t))
    (hCentral : P.Λ 1 = 0) :
    analyticOrderAt P.Λ 1 = 2 := by
  refine le_antisymm (completed_order_le_two_of_fourier_certificate N hN hNMax hP hk hSelf hSign hCont a ha hFirst hAnti hFourier) ?_
  have hRef (s : ℂ) : P.Λ (2 - s) = P.ε * P.Λ s := by
    have h := P.functional_equation s
    rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq] at h
    simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h
  change ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt P.Λ 1
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hP.differentiable_Λ.analyticAt 1)]
  intro j hj
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · simpa only [iteratedDeriv_zero] using hCentral
  · apply OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.central_derivative_zero_of_root_number_mismatch hRef
    norm_num [hSign]

private abbrev levelGroup (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- The real Fourier tail required by the order certificate follows from
matching the weight-two cusp form's q-expansion. -/
theorem normalizedFourier_of_cuspForm_coefficients (N : ℕ) [NeZero N]
    (f : CuspForm (levelGroup N) 2) (a : ℕ → ℤ)
    (hCoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (a n : ℂ))
    (t : ℝ) (ht : 0 < t) :
    (f (ofComplex (I * ↑((Real.sqrt (N : ℝ))⁻¹ * t)))).re =
      qConductor N t * normalizedFourier a (qConductor N t) := by
  let u : ℝ := (Real.sqrt (N : ℝ))⁻¹ * t
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hSqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hu : 0 < u := mul_pos (inv_pos.mpr hSqrt) ht
  have hPeriod : (1 : ℝ) ∈ (levelGroup N).strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 N]
    exact (levelGroup N).strictWidthInfty_mem_strictPeriods
  have hOfComplex : (↑(ofComplex (I * (u : ℂ))) : ℂ) = I * (u : ℂ) := by
    rw [ofComplex_apply_of_im_pos (show 0 < (I * (u : ℂ)).im by simpa using hu)]
  have hq : Function.Periodic.qParam 1 (I * (u : ℂ)) = (qConductor N t : ℂ) := by
    rw [qConductor, Function.Periodic.qParam, Complex.ofReal_exp]
    congr 1
    dsimp [u]
    push_cast
    simp only [div_eq_mul_inv]
    linear_combination (2 * (Real.pi : ℂ) * (Real.sqrt (N : ℝ) : ℂ)⁻¹ * t) * Complex.I_sq
  have hSum := ModularForm.hasSum_qExpansion f one_pos hPeriod (ofComplex (I * (u : ℂ)))
  have hRe := Complex.reCLM.hasSum hSum
  simp only [Complex.reCLM_apply, hOfComplex, hq] at hRe
  have he : (fun n : ℕ ↦ ((qExpansion 1 f).coeff n * (qConductor N t : ℂ) ^ n).re) =
      fun n ↦ if n = 0 then 0 else (a n : ℝ) * qConductor N t ^ n := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [CuspFormClass.qExpansion_coeff_zero f one_pos hPeriod]
    · rw [hCoeff n hn, ← Complex.ofReal_pow, Complex.mul_re]
      simp only [Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, if_neg hn.ne']
  rw [he] at hRe
  change (f (ofComplex (I * (u : ℂ)))).re = _
  rw [← hRe.tsum_eq, hRe.summable.tsum_eq_zero_add]
  simp [normalizedFourier, pow_succ', ← tsum_mul_left, mul_left_comm]

/-- The 433.a1 coefficient table gives an exact bound on the order for the
associated real Mellin kernel with positive functional-equation sign. -/
theorem completed_order_le_two_of_433_fourier_data {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = 1)
    (hCont : ContinuousOn P.f (Ioi 1)) (a : ℕ → ℤ)
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hPrefix : ∀ n < 38, a n = a433Prefix n)
    (hFourier : ∀ t > 1, (P.f t).re = qConductor 433 t * normalizedFourier a (qConductor 433 t)) :
    analyticOrderAt P.Λ 1 ≤ 2 := by
  have hOne : a 1 = 1 := (hPrefix 1 (by decide)).trans (by decide)
  exact completed_order_le_two_of_fourier_certificate 433 (by decide) (by decide)
    hP hk hSelf hSign hCont a ha hOne (normalizedFourier433_strictAntiOn ha hPrefix) hFourier

/-- Exact central vanishing then forces order two for the 433.a1 kernel. -/
theorem completed_order_eq_two_of_433_fourier_data {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = 1)
    (hCont : ContinuousOn P.f (Ioi 1)) (a : ℕ → ℤ)
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hPrefix : ∀ n < 38, a n = a433Prefix n)
    (hFourier : ∀ t > 1, (P.f t).re = qConductor 433 t * normalizedFourier a (qConductor 433 t))
    (hCentral : P.Λ 1 = 0) : analyticOrderAt P.Λ 1 = 2 := by
  have hOne : a 1 = 1 := (hPrefix 1 (by decide)).trans (by decide)
  exact completed_order_eq_two_of_fourier_certificate 433 (by decide) (by decide)
    hP hk hSelf hSign hCont a ha hOne (normalizedFourier433_strictAntiOn ha hPrefix) hFourier hCentral

/-- The integral model with Cremona label 433a1. -/
def curve433 : WeierstrassCurve.Affine ℚ := ⟨1, 0, 0, 0, 1⟩

instance : curve433.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    norm_num [curve433, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈])⟩

/-- For the rational elliptic curve with the specified 433.a1 modular data,
exact central vanishing and Mordell–Weil rank two imply weak BSD. -/
theorem weakBSD_of_433_modular_certificate
    (f : CuspForm ((CongruenceSubgroup.Gamma0 433).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hRank : Module.finrank ℤ curve433.Point = 2)
    (hSum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n ↦ (curve433.LFunction n : ℂ)) s)
    (hCoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (curve433.LFunction n : ℂ))
    (hEigen : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeMatrix 433 (by decide) = (-1 : ℂ) • (f : ℍ → ℂ))
    (hCentral : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0)
    (hBound : ∀ n : ℕ, |(curve433.LFunction n : ℝ)| ≤ 2 * n)
    (hPrefix : ∀ n < 38, curve433.LFunction n = a433Prefix n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD curve433 := by
  have hFricke (t : ℝ) (ht : 0 < t) :
      f (ofComplex (I * ↑((Real.sqrt (433 : ℝ))⁻¹ * (1 / t)))) =
        ((1 : ℂ) * (t : ℂ) ^ 2) * f (ofComplex (I * ↑((Real.sqrt (433 : ℝ))⁻¹ * t))) := by
    simpa using fricke_imaginary_axis 433 (by decide) f (-1) hEigen ht
  obtain ⟨P, hP, hk, hSelf, hAgree, _, hSign, hKernel⟩ :=
    real_selfDual_mellin_of_cuspForm curve433 433 (by decide) f 1 one_ne_zero hSum hCoeff hFricke
  have hFourier (t : ℝ) (ht : 1 < t) :
      (P.f t).re = qConductor 433 t * normalizedFourier (fun n ↦ curve433.LFunction n) (qConductor 433 t) := by
    rw [hKernel]
    exact normalizedFourier_of_cuspForm_coefficients 433 f (fun n ↦ curve433.LFunction n)
      hCoeff t (zero_lt_one.trans ht)
  have hCont : ContinuousOn P.f (Ioi 1) := by
    rw [hKernel]
    let c : ℝ := (Real.sqrt (433 : ℝ))⁻¹
    have hc : 0 < c := by positivity
    have hg : ContinuousOn (fun t : ℝ ↦ f (ofComplex (I * (t : ℂ)))) (Ioi 0) := by fun_prop
    exact hg.comp (by fun_prop) (fun t ht ↦ mul_pos hc (zero_lt_one.trans ht))
  have hModularCentral : ModularForm.Λ (two_pos : (0 : ℤ) < 2) f 1 = 0 := by
    have hG : Gammaℂ (1 : ℂ) ≠ 0 := by
      rw [Gammaℂ_one]
      exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact (mul_eq_zero.mp hCentral).resolve_right (div_ne_zero (by norm_num) hG)
  have hPCentral : P.Λ 1 = 0 := by
    let c : ℝ := (Real.sqrt (433 : ℝ))⁻¹
    have hc : 0 < c := by positivity
    let G (y : ℝ) := f (ofComplex (I * (y : ℂ)))
    have hG : mellin G = ModularForm.Λ (two_pos : (0 : ℤ) < 2) f :=
      (CuspForm.Λ_eq_mellin (two_pos : (0 : ℤ) < 2) f).symm
    rw [hP.Λ_eq, hKernel]
    change mellin (fun t : ℝ ↦ G (c * t)) 1 = 0
    rw [mellin_comp_mul_left G 1 hc, hG, hModularCentral, smul_zero]
  have hOrder := completed_order_eq_two_of_433_fourier_data hP hk hSelf hSign hCont
    (fun n ↦ curve433.LFunction n) hBound hPrefix hFourier hPCentral
  let U (s : ℂ) := (Complex.exp (Complex.log (433 : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2))⁻¹
  have hU : AnalyticAt ℂ U 1 := (reciprocalCompletionFactor_differentiable 433).analyticAt 1
  have hU1 : U 1 ≠ 0 := inv_ne_zero (completionFactor_ne_zero_of_re_pos 433 (by norm_num))
  have hL : HasseWeil.HasAnalyticContinuation curve433 (U * P.Λ) :=
    analyticContinuation_of_completed_agreement curve433 433 hP hAgree
  refine ⟨U * P.Λ, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, analyticOrderAt_mul hU (hP.differentiable_Λ.analyticAt 1),
    hU.analyticOrderAt_eq_zero.mpr hU1, zero_add, hOrder, hRank]
  norm_num

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.moment_certificate_of_sign_pattern
#print axioms LeftToSolve.BSD.completed_order_le_of_sign_pattern
#print axioms LeftToSolve.BSD.correctedH4_of_tail_sign_patterns
#print axioms LeftToSolve.BSD.normalizedFourier_hasDerivAt
#print axioms LeftToSolve.BSD.fourierSlope_tsum_lt_of_prefix
#print axioms LeftToSolve.BSD.normalizedFourier389_strictAntiOn
#print axioms LeftToSolve.BSD.normalizedFourier433_strictAntiOn
#print axioms LeftToSolve.BSD.normalizedFourier_of_cuspForm_coefficients
#print axioms LeftToSolve.BSD.completed_order_le_two_of_433_fourier_data
#print axioms LeftToSolve.BSD.completed_order_eq_two_of_433_fourier_data
#print axioms LeftToSolve.BSD.weakBSD_of_433_modular_certificate
