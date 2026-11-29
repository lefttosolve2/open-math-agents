import OMAStatements.S_mo_181994

/-!
Translation by an endpoint turns the differential operator into a tridiagonal matrix.
The interior has a positive diagonal weight that makes it Hermitian.
-/

open Matrix

namespace MO181994

private def tri (m : ℕ) (w s : ℝ) (j k : ℕ) : ℝ :=
  if j = k + 1 then 2 * w * ((k : ℝ) - m)
  else if j = k then (k : ℝ) * ((k : ℝ) - 1) - 4 * w * s * k + 2 * w * m * s - w ^ 2
  else if j + 1 = k then -2 * s * (k : ℝ) * ((k : ℝ) - 1)
  else 0

private def interior (m : ℕ) (w s : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k => tri m w s (j.val + 1) (k.val + 1)

private def weight (m : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * ((k - 1).factorial : ℝ) * ((m - k).factorial : ℝ) * u ^ (m - k)

private theorem weight_pos (m k : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < weight m u k := by
  unfold weight
  positivity

private theorem weight_adjacent {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (u : ℝ) :
    weight m u k * ((k : ℝ) * ((k : ℝ) + 1)) =
      weight m u (k + 1) * (u * ((m : ℝ) - k)) := by
  have h₁ : k = k - 1 + 1 := by omega
  have h₂ : m - k = m - (k + 1) + 1 := by omega
  have hkfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    conv_lhs => rw [h₁, Nat.factorial_succ, Nat.cast_mul]
    rw [← h₁]
  have hmfac : ((m - k).factorial : ℝ) =
      ((m : ℝ) - k) * ((m - (k + 1)).factorial : ℝ) := by
    rw [← Nat.cast_sub hkm.le]
    conv_lhs => rw [h₂, Nat.factorial_succ, Nat.cast_mul]
    rw [← h₂]
  have hu : u ^ (m - k) = u ^ (m - (k + 1)) * u := by rw [h₂, pow_succ]
  unfold weight
  rw [Nat.add_sub_cancel, hmfac, hu, Nat.factorial_succ, Nat.cast_mul, hkfac]
  push_cast
  ring

private theorem weight_symm (m : ℕ) (u s : ℝ) (i j : Fin m) :
    weight m u (i.val + 1) * interior m (s * u) s i j =
      weight m u (j.val + 1) * interior m (s * u) s j i := by
  wlog hle : i.val ≤ j.val generalizing i j
  · symm
    exact this j i (by omega)
  by_cases he : i = j
  · subst j
    rfl
  have hlt : i.val < j.val := by
    have hn : i.val ≠ j.val := fun e => he (Fin.ext e)
    omega
  by_cases hs : i.val + 1 = j.val
  · let k := i.val + 1
    have hj : j.val + 1 = k + 1 := by dsimp [k]; omega
    have hkm : k < m := by dsimp [k]; omega
    have hk : 1 ≤ k := by dsimp [k]; omega
    have h₁ : tri m (s * u) s k (k + 1) = -2 * s * ((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [tri, if_neg (by omega : k ≠ (k + 1) + 1),
        if_neg (by omega : k ≠ k + 1), if_pos rfl]
      push_cast
      ring
    have h₂ : tri m (s * u) s (k + 1) k = -2 * s * (u * ((m : ℝ) - k)) := by
      rw [tri, if_pos rfl]
      ring
    change weight m u k * tri m (s * u) s k (j.val + 1) =
      weight m u (j.val + 1) * tri m (s * u) s (j.val + 1) k
    rw [hj, h₁, h₂]
    calc
      _ = (-2 * s) * (weight m u k * ((k : ℝ) * ((k : ℝ) + 1))) := by ring
      _ = (-2 * s) * (weight m u (k + 1) * (u * ((m : ℝ) - k))) := by rw [weight_adjacent hk hkm]
      _ = _ := by ring
  · have h₁ : i.val + 1 ≠ (j.val + 1) + 1 := by omega
    have h₂ : i.val + 1 ≠ j.val + 1 := by omega
    have h₃ : (i.val + 1) + 1 ≠ j.val + 1 := by omega
    have hLeft : tri m (s * u) s (i.val + 1) (j.val + 1) = 0 := by
      rw [tri, if_neg h₁, if_neg h₂, if_neg h₃]
    have hRight : tri m (s * u) s (j.val + 1) (i.val + 1) = 0 := by
      rw [tri, if_neg (Ne.symm h₃), if_neg (Ne.symm h₂), if_neg (Ne.symm h₁)]
    change weight m u (i.val + 1) * tri m (s * u) s (i.val + 1) (j.val + 1) =
      weight m u (j.val + 1) * tri m (s * u) s (j.val + 1) (i.val + 1)
    rw [hLeft, hRight, mul_zero, mul_zero]

private theorem interior_eigen_real {m : ℕ} {u s : ℝ} (hu : 0 < u) {z : ℂ}
    {v : Fin m → ℂ} (hv : v ≠ 0)
    (hEig : (interior m (s * u) s).map Complex.ofReal *ᵥ v = z • v) : z.im = 0 := by
  let d (i : Fin m) := weight m u (i.val + 1)
  have hd (i : Fin m) : 0 < d i := weight_pos _ _ hu
  let H : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j => ((d i * interior m (s * u) s i j : ℝ) : ℂ)
  have hH : H.IsHermitian := by
    ext i j
    change star (((d j * interior m (s * u) s j i : ℝ) : ℂ)) =
      ((d i * interior m (s * u) s i j : ℝ) : ℂ)
    simpa using congrArg Complex.ofReal (weight_symm m u s j i)
  have hApply (i : Fin m) : (H *ᵥ v) i = (d i : ℂ) * (z * v i) := by
    have h := congrFun hEig i
    change (∑ j, (interior m (s * u) s i j : ℂ) * v j) = z * v i at h
    change (∑ j, ((d i * interior m (s * u) s i j : ℝ) : ℂ) * v j) = _
    simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, h]
  let W : ℝ := ∑ i, d i * Complex.normSq (v i)
  have hW : 0 < W := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    calc
      0 < d i * Complex.normSq (v i) := mul_pos (hd i) (Complex.normSq_pos.mpr hi)
      _ ≤ W := Finset.single_le_sum
        (fun j _ => mul_nonneg (hd j).le (Complex.normSq_nonneg _)) (Finset.mem_univ i)
  have hForm : star v ⬝ᵥ (H *ᵥ v) = z * (W : ℂ) := by
    simp only [dotProduct, hApply, Pi.star_apply, W, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = z * ((d i : ℂ) * (star (v i) * v i)) := by ring
      _ = _ := by
        change z * ((d i : ℂ) * ((starRingEnd ℂ) (v i) * v i)) = _
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_mul]
  have hIm : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  rw [hForm] at hIm
  have hz : z.im * W = 0 := by simpa only [Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add] using hIm
  exact (mul_eq_zero.mp hz).resolve_right hW.ne'

end MO181994

open Matrix Polynomial

namespace MO181994

private def band (m : ℕ) (w s : ℝ) (j k : ℕ) : ℝ :=
  if j = k + 1 then 2 * w * ((k : ℝ) - m)
  else if j = k then (k : ℝ) * ((k : ℝ) - 1) - 4 * w * s * k + 2 * w * m * s - w ^ 2
  else if j + 1 = k then -2 * s * (k : ℝ) * ((k : ℝ) - 1) + 2 * w * (s ^ 2 - 1) * k
  else if j + 2 = k then (s ^ 2 - 1) * (k : ℝ) * ((k : ℝ) - 1)
  else 0

private def bandMatrix (m : ℕ) (w s : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun j k => band m w s j.val k.val

private theorem band_zero (m : ℕ) (w : ℝ) :
    bandMatrix m w 0 = OMA.S_mo_181994.Tmat m w := by
  ext j k
  change band m w 0 j.val k.val = _
  simp only [band, OMA.S_mo_181994.Tmat, Matrix.of_apply]
  split_ifs <;> ring

private theorem no_high_coeff {m j k : ℕ} (w s : ℝ) (hk : k ≤ m) (hj : m < j) :
    band m w s j k = 0 := by
  by_cases h : j = k + 1
  · have hm : k = m := by omega
    subst k
    simp [band, h]
  · simp only [band, if_neg h, if_neg (by omega : j ≠ k),
      if_neg (by omega : j + 1 ≠ k), if_neg (by omega : j + 2 ≠ k)]

private noncomputable def ofVector {m : ℕ} (v : Fin (m + 1) → ℂ) : ℂ[X] :=
  ∑ k : Fin (m + 1), monomial k.val (v k)

private theorem coeff_ofVector {m : ℕ} (v : Fin (m + 1) → ℂ) (j : ℕ) :
    (ofVector v).coeff j = if h : j < m + 1 then v ⟨j, h⟩ else 0 := by
  classical
  simp only [ofVector, finsetSum_coeff, coeff_monomial]
  by_cases h : j < m + 1
  · rw [dif_pos h, Finset.sum_eq_single (⟨j, h⟩ : Fin (m + 1))]
    · rw [if_pos rfl]
    · intro k _ hk
      exact if_neg fun he => hk (Fin.ext he)
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro k _
    have hk : k.val ≠ j := fun he => h (he ▸ k.isLt)
    rw [if_neg hk]

private theorem degree_ofVector {m : ℕ} (v : Fin (m + 1) → ℂ) :
    (ofVector v).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_ofVector, dif_neg (by omega)]

private theorem ofVector_coeff {m : ℕ} {p : ℂ[X]} (h : p.natDegree ≤ m) :
    ofVector (fun j : Fin (m + 1) => p.coeff j.val) = p := by
  ext j
  rw [coeff_ofVector]
  split
  · rfl
  · apply Eq.symm
    exact natDegree_le_iff_coeff_eq_zero.mp h j (by omega)

private noncomputable def differential (m : ℕ) (w s : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  (LinearMap.mulLeft ℂ ((X - C s) ^ 2 - 1)).comp
      (derivative.comp derivative + (2 * w) • derivative)
    - LinearMap.mulLeft ℂ (C (2 * w * m) * (X - C s) + C (w ^ 2))

private theorem differential_apply (m : ℕ) (w s : ℂ) (p : ℂ[X]) :
    differential m w s p =
      ((X - C s) ^ 2 - 1) * (derivative (derivative p) + C (2 * w) * derivative p)
        - (C (2 * w * m) * (X - C s) + C (w ^ 2)) * p := by
  simp only [differential, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.mulLeft_apply, Polynomial.smul_eq_C_mul]

private theorem differential_monomial (m k : ℕ) (w s x : ℂ) :
    differential m w s (monomial k x) =
      monomial (k + 1) (2 * w * ((k : ℂ) - m) * x) +
        monomial k (((k : ℂ) * ((k : ℂ) - 1) - 4 * w * s * k + 2 * w * m * s - w ^ 2) * x) +
        monomial (k - 1) ((-2 * s * (k : ℂ) * ((k : ℂ) - 1)
          + 2 * w * (s ^ 2 - 1) * k) * x) +
        monomial (k - 2) ((s ^ 2 - 1) * (k : ℂ) * ((k : ℂ) - 1) * x) := by
  simp only [differential_apply, derivative_monomial]
  rcases k with _ | (_ | k)
  all_goals
    simp [← C_mul_X_pow_eq_monomial, pow_succ, map_add, map_sub, map_neg, map_mul, map_ofNat]
    ring

private theorem differential_coeff_monomial (m j k : ℕ) (w s : ℝ) (x : ℂ) :
    (differential m w s (monomial k x)).coeff j = (band m w s j k : ℂ) * x := by
  rw [differential_monomial, band]
  simp only [coeff_add, coeff_monomial]
  split_ifs <;> first
    | omega
    | (first
        | have hk : k = 0 := by omega
          rw [hk]
        | have hk : k = 1 := by omega
          rw [hk]
        | skip)
      push_cast
      ring

private theorem differential_coeff (m : ℕ) (w s : ℝ) (v : Fin (m + 1) → ℂ) (j : ℕ) :
    (differential m w s (ofVector v)).coeff j =
      ∑ k : Fin (m + 1), (band m w s j k.val : ℂ) * v k := by
  simp only [ofVector, map_sum, finsetSum_coeff, differential_coeff_monomial]

private theorem differential_of_eigen (m : ℕ) (w s : ℝ) {z : ℂ} (v : Fin (m + 1) → ℂ)
    (h : (bandMatrix m w s).map Complex.ofReal *ᵥ v = z • v) :
    differential m w s (ofVector v) = C z * ofVector v := by
  ext j
  rw [differential_coeff, coeff_C_mul, coeff_ofVector]
  by_cases hj : j < m + 1
  · rw [dif_pos hj]
    exact congrFun h (⟨j, hj⟩ : Fin (m + 1))
  · rw [dif_neg hj, mul_zero]
    apply Finset.sum_eq_zero
    intro k _
    rw [no_high_coeff w s (by omega : k.val ≤ m) (by omega : m < j),
      Complex.ofReal_zero, zero_mul]

private theorem eigen_of_differential (m : ℕ) (w s : ℝ) {z : ℂ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ m) (h : differential m w s p = C z * p) :
    (bandMatrix m w s).map Complex.ofReal *ᵥ (fun j => p.coeff j.val) =
      z • (fun j : Fin (m + 1) => p.coeff j.val) := by
  funext j
  have hCoeff := congrArg (fun q : ℂ[X] => q.coeff j.val) h
  change (differential m w s p).coeff j.val = (C z * p).coeff j.val at hCoeff
  rw [← ofVector_coeff hdeg, differential_coeff, coeff_C_mul, ofVector_coeff hdeg] at hCoeff
  exact hCoeff

private theorem translate (m : ℕ) (w s : ℂ) (p : ℂ[X]) :
    (differential m w 0 p).comp (X - C s) =
      differential m w s (p.comp (X - C s)) := by
  have hD (q : ℂ[X]) :
      derivative (q.comp (X - C s)) = (derivative q).comp (X - C s) := by
    simp [derivative_comp]
  simp only [differential_apply, hD, map_zero, sub_zero, sub_comp, pow_comp, one_comp, X_comp,
    add_comp, mul_comp, C_comp]

private theorem shifted_eigen (m : ℕ) (w s : ℝ) {z : ℂ} (v : Fin (m + 1) → ℂ)
    (hv : v ≠ 0) (he : (OMA.S_mo_181994.Tmat m w).map Complex.ofReal *ᵥ v = z • v) :
    ∃ u : Fin (m + 1) → ℂ, u ≠ 0 ∧
      (bandMatrix m w s).map Complex.ofReal *ᵥ u = z • u := by
  let p := ofVector v
  let q := p.comp (X - C (s : ℂ))
  have hp : p ≠ 0 := by
    intro h
    apply hv
    funext j
    have hc : p.coeff j.val = 0 := by simp [h]
    change v j = 0
    simpa only [p, coeff_ofVector, dif_pos j.isLt] using hc
  have hq : q ≠ 0 := by
    intro h
    have hrev : q.comp (X + C (s : ℂ)) = p := by
      simp [q, comp_assoc, sub_comp, C_comp]
    rw [h, zero_comp] at hrev
    exact hp hrev.symm
  have hdeg : q.natDegree ≤ m := by
    apply natDegree_comp_le.trans
    rw [natDegree_X_sub_C, mul_one]
    exact degree_ofVector v
  have he₀ : differential m w 0 p = C z * p :=
    differential_of_eigen m w 0 v (by rwa [band_zero])
  have he₁ : differential m w s q = C z * q := by
    have hpEq := congrArg (fun r : ℂ[X] => r.comp (X - C (s : ℂ))) he₀
    change (differential m w 0 p).comp (X - C (s : ℂ)) =
      (C z * p).comp (X - C (s : ℂ)) at hpEq
    rw [translate, mul_comp, C_comp] at hpEq
    exact hpEq
  refine ⟨fun j => q.coeff j.val, ?_, eigen_of_differential m w s hdeg he₁⟩
  intro h
  apply hq
  rw [← ofVector_coeff hdeg, h]
  simp [ofVector]

end MO181994

open Matrix Polynomial

namespace MO181994

private theorem band_at_endpoint (m : ℕ) (w s : ℝ) (hs : s ^ 2 = 1) (j k : ℕ) :
    band m w s j k = tri m w s j k := by
  unfold band tri
  rw [hs, sub_self]
  split_ifs <;> ring

private theorem zero_parameter (m : ℕ) (z : ℂ)
    (hz : z ∈ ((OMA.S_mo_181994.Tmat m 0).map Complex.ofReal).charpoly.roots) : z.im = 0 := by
  let A := (OMA.S_mo_181994.Tmat m 0).map Complex.ofReal
  have htri : A.IsUpperTriangular := by
    intro i j hij
    have hlt : j.val < i.val := hij
    change ((OMA.S_mo_181994.Tmat m 0 i j : ℝ) : ℂ) = 0
    simp (disch := omega) [OMA.S_mo_181994.Tmat]
  have hr : A.charpoly.IsRoot z := isRoot_of_mem_roots hz
  rw [Matrix.charpoly_of_isUpperTriangular A htri] at hr
  simp only [IsRoot, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff] at hr
  obtain ⟨i, _, hi⟩ := hr
  have he : z = A i i := sub_eq_zero.mp hi
  rw [he]
  rfl

private theorem real_eigenvalues (m : ℕ) (w : ℝ) (z : ℂ)
    (hz : z ∈ ((OMA.S_mo_181994.Tmat m w).map Complex.ofReal).charpoly.roots) : z.im = 0 := by
  by_cases hw : w = 0
  · subst w
    exact zero_parameter m z hz
  let A := (OMA.S_mo_181994.Tmat m w).map Complex.ofReal
  have hr : A.charpoly.IsRoot z := isRoot_of_mem_roots hz
  have hzEig : Module.End.HasEigenvalue A.toLin' z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr (by simpa only [Matrix.charpoly_toLin'] using hr)
  obtain ⟨a, hEig⟩ := hzEig.exists_hasEigenvector
  let s : ℝ := if 0 < w then 1 else -1
  let u : ℝ := |w|
  have hu : 0 < u := abs_pos.mpr hw
  have hs : s ^ 2 = 1 := by
    by_cases hp : 0 < w <;> simp [s, hp]
  have hw' : w = s * u := by
    by_cases hp : 0 < w
    · simp [s, u, hp, abs_of_pos hp]
    · simp [s, u, hp, abs_of_nonpos (le_of_not_gt hp)]
  obtain ⟨v, hv, he⟩ := shifted_eigen m w s a hEig.2 (by simpa only [Matrix.toLin'_apply] using hEig.apply_eq_smul)
  by_contra hIm
  have h0 : v 0 = 0 := by
    by_contra hv0
    have hRow := congrFun he (0 : Fin (m + 1))
    change (∑ k : Fin (m + 1), (band m w s 0 k.val : ℂ) * v k) = z * v 0 at hRow
    have hRow' : (band m w s 0 0 : ℂ) * v 0 = z * v 0 := by
      rw [← hRow]
      symm
      apply Finset.sum_eq_single (0 : Fin (m + 1))
      · intro k _ hk
        have hkn : k.val ≠ 0 := fun e => hk (Fin.ext e)
        rw [band_at_endpoint _ _ _ hs]
        by_cases h1 : k.val = 1
        · simp [tri, h1]
        · rw [tri, if_neg (by omega : 0 ≠ k.val + 1), if_neg (Ne.symm hkn),
            if_neg (by omega : 0 + 1 ≠ k.val), Complex.ofReal_zero, zero_mul]
      · simp
    have hz0 : (band m w s 0 0 : ℂ) = z := mul_right_cancel₀ hv0 hRow'
    exact hIm (by rw [← hz0]; rfl)
  let rest (i : Fin m) : ℂ := v i.succ
  have hrest : rest ≠ 0 := by
    intro h
    apply hv
    funext j
    induction j using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun h j
  have hEq : (interior m w s).map Complex.ofReal *ᵥ rest = z • rest := by
    funext i
    have hi := congrFun he i.succ
    change (∑ k : Fin (m + 1), (band m w s (i.val + 1) k.val : ℂ) * v k) = z * v i.succ at hi
    change (∑ j : Fin m, (tri m w s (i.val + 1) (j.val + 1) : ℂ) * v j.succ) = z * v i.succ
    rw [Fin.sum_univ_succ] at hi
    simpa only [h0, mul_zero, zero_add, Fin.val_succ, band_at_endpoint _ _ _ hs] using hi
  rw [hw'] at hEq
  exact hIm (interior_eigen_real hu hrest hEq)

end MO181994

theorem OMA.solution : type_of% @OMA.S_mo_181994.main :=
  MO181994.real_eigenvalues
