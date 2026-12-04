import OMAStatements.S_mo_266717
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-266717`: Counterexample to the Clarke generalized Jacobian inverse formula

We take `n = 2`, `x = 0`, and the explicit piecewise-linear globally bi-Lipschitz bijection:
- `f(x, y) = (x + max(x, 0), y + min(max(x, 0) + y, 0))`
- `g(u, w) = (u - max(u, 0)/2, w - min(max(u, 0)/2 + w, 0)/2)`

1. Direct case analysis verifies `LeftInverse g f`, `RightInverse g f`, `LipschitzWith 3 f`, and
   `LipschitzWith 2 g`.
2. Along the boundary rays (`x = 0` or `max(x, 0) + y = 0`), left and right directional derivatives
   differ, so `f` is non-differentiable there; on the four open sectors, `f` agrees locally with the
   lower-triangular linear maps `M₀ = [[1,0],[0,1]]`, `M₁ = [[2,0],[0,1]]`, `M₂ = [[2,0],[1,2]]`,
   `M₃ = [[1,0],[0,2]]`. Hence every `M ∈ ∂f(0)` is lower-triangular with diagonal entries `≥ 1`,
   so `IsUnit M`.
3. Similarly, every differentiability point of `g` has derivative in `{N₀, N₁, N₂, N₃}`, all of
   which satisfy `N₁₁ - 2 N₁₀ ≤ 1`; by convexity, every `N ∈ ∂g(0)` satisfies `N₁₁ - 2 N₁₀ ≤ 1`.
4. However `M₀, M₂ ∈ ∂f(0)`, so `M = (M₀ + M₂)/2 = [[3/2,0],[1/2,3/2]] ∈ ∂f(0)` has inverse
   `M⁻¹ = [[2/3,0],[-2/9,2/3]]`, which satisfies `(M⁻¹)₁₁ - 2 (M⁻¹)₁₀ = 10/9 > 1`, refuting
   `∂g(f(0)) = conv {M⁻¹ | M ∈ ∂f(0)}`.
-/

namespace OMA.S_mo_266717.ProofAux

open OMA.S_mo_266717

private def f (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 0 + max (v 0) 0, v 1 + min (max (v 0) 0 + v 1) 0]

private noncomputable def g (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![w 0 - max (w 0) 0 / 2, w 1 - min (max (w 0) 0 / 2 + w 1) 0 / 2]

private def ltMap (a c d : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) where
  toFun v := ![a * v 0, c * v 0 + d * v 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r v := by
    ext i
    fin_cases i <;> simp <;> ring
  cont := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul (continuous_apply 0)
    · exact (continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1))

private def M₀ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ltMap 1 0 1
private def M₁ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ltMap 2 0 1
private def M₂ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ltMap 2 1 2
private def M₃ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ltMap 1 0 2

private def N₀ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ltMap 1 0 1
private noncomputable def N₁ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ltMap (1 / 2) 0 1
private noncomputable def N₂ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ltMap (1 / 2) (-1 / 4) (1 / 2)
private noncomputable def N₃ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ltMap 1 0 (1 / 2)

private lemma ltMap_apply_zero (a c d : ℝ) (v : Fin 2 → ℝ) :
    ltMap a c d v 0 = a * v 0 := rfl

private lemma ltMap_apply_one (a c d : ℝ) (v : Fin 2 → ℝ) :
    ltMap a c d v 1 = c * v 0 + d * v 1 := rfl

private lemma f_zero : f 0 = 0 := by
  ext i
  fin_cases i <;> simp [f]

private lemma g_left_inv : Function.LeftInverse g f := by
  intro v
  have h1 : max (v 0 + max (v 0) 0) 0 / 2 = max (v 0) 0 := by
    rcases le_total (v 0) 0 with h | h
    · rw [max_eq_right h, add_zero, max_eq_right h, zero_div]
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  have h2 : min (max (v 0) 0 + (v 1 + min (max (v 0) 0 + v 1) 0)) 0 / 2 =
      min (max (v 0) 0 + v 1) 0 := by
    set s : ℝ := max (v 0) 0 + v 1
    have hs : max (v 0) 0 + (v 1 + min s 0) = s + min s 0 := by ring
    rw [hs]
    rcases le_total s 0 with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, add_zero, min_eq_right h, zero_div]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, g, f, Matrix.cons_val_zero, h1]
    ring
  · simp only [Fin.mk_one, Fin.isValue, g, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, h2]
    ring

private lemma g_right_inv : Function.RightInverse g f := by
  intro w
  have h1 : max (w 0 - max (w 0) 0 / 2) 0 = max (w 0) 0 / 2 := by
    rcases le_total (w 0) 0 with h | h
    · rw [max_eq_right h, zero_div, sub_zero, max_eq_right h]
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  have h2 : min (max (w 0) 0 / 2 + (w 1 - min (max (w 0) 0 / 2 + w 1) 0 / 2)) 0 =
      min (max (w 0) 0 / 2 + w 1) 0 / 2 := by
    set t : ℝ := max (w 0) 0 / 2 + w 1
    have ht : max (w 0) 0 / 2 + (w 1 - min t 0 / 2) = t - min t 0 / 2 := by ring
    rw [ht]
    rcases le_total t 0 with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, zero_div, sub_zero, min_eq_right h]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, f, g, Matrix.cons_val_zero, h1]
    ring
  · simp only [Fin.mk_one, Fin.isValue, f, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, h2]
    ring

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [max_eq_right, max_eq_left, ha, hb, sub_zero, zero_sub, sub_self, abs_zero, abs_neg]
  · exact abs_nonneg _
  · rw [abs_of_nonneg hb, abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · exact le_rfl

private lemma abs_min_zero_sub_le (a b : ℝ) : |min a 0 - min b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [min_eq_right, min_eq_left, ha, hb, sub_zero, zero_sub, sub_self, abs_zero, abs_neg]
  · exact le_rfl
  · rw [abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonpos hb, abs_of_nonneg (by linarith)]
    linarith
  · exact abs_nonneg _

private lemma f_lipschitz : LipschitzWith 3 f := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_pi_le_iff (by positivity)]
  have hd0 : |u 0 - v 0| ≤ dist u v := by
    simpa [Real.dist_eq] using dist_le_pi_dist u v 0
  have hd1 : |u 1 - v 1| ≤ dist u v := by
    simpa [Real.dist_eq] using dist_le_pi_dist u v 1
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Real.dist_eq, f, Matrix.cons_val_zero, NNReal.coe_ofNat]
    have hsplit : u 0 + max (u 0) 0 - (v 0 + max (v 0) 0) =
        (u 0 - v 0) + (max (u 0) 0 - max (v 0) 0) := by ring
    rw [hsplit]
    have h1 := abs_add_le (u 0 - v 0) (max (u 0) 0 - max (v 0) 0)
    have h2 := abs_max_zero_sub_le (u 0) (v 0)
    linarith [dist_nonneg (x := u) (y := v)]
  · simp only [Fin.mk_one, Fin.isValue, Real.dist_eq, f, Matrix.cons_val_one, Matrix.cons_val_fin_one, NNReal.coe_ofNat]
    have hsplit : u 1 + min (max (u 0) 0 + u 1) 0 - (v 1 + min (max (v 0) 0 + v 1) 0) =
        (u 1 - v 1) + (min (max (u 0) 0 + u 1) 0 - min (max (v 0) 0 + v 1) 0) := by ring
    rw [hsplit]
    have h1 := abs_add_le (u 1 - v 1)
      (min (max (u 0) 0 + u 1) 0 - min (max (v 0) 0 + v 1) 0)
    have h2 := abs_min_zero_sub_le (max (u 0) 0 + u 1) (max (v 0) 0 + v 1)
    have h3 : |max (u 0) 0 + u 1 - (max (v 0) 0 + v 1)| ≤ |u 0 - v 0| + |u 1 - v 1| := by
      have hs : max (u 0) 0 + u 1 - (max (v 0) 0 + v 1) =
          (max (u 0) 0 - max (v 0) 0) + (u 1 - v 1) := by ring
      rw [hs]
      have ha := abs_add_le (max (u 0) 0 - max (v 0) 0) (u 1 - v 1)
      have hm := abs_max_zero_sub_le (u 0) (v 0)
      linarith
    linarith [dist_nonneg (x := u) (y := v)]

private lemma g_lipschitz : LipschitzWith 2 g := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_pi_le_iff (by positivity)]
  have hd0 : |u 0 - v 0| ≤ dist u v := by
    simpa [Real.dist_eq] using dist_le_pi_dist u v 0
  have hd1 : |u 1 - v 1| ≤ dist u v := by
    simpa [Real.dist_eq] using dist_le_pi_dist u v 1
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Real.dist_eq, g, Matrix.cons_val_zero, NNReal.coe_ofNat]
    have hsplit : u 0 - max (u 0) 0 / 2 - (v 0 - max (v 0) 0 / 2) =
        (u 0 - v 0) + -(max (u 0) 0 - max (v 0) 0) / 2 := by ring
    rw [hsplit]
    have h1 := abs_add_le (u 0 - v 0) (-(max (u 0) 0 - max (v 0) 0) / 2)
    have h2 : |-(max (u 0) 0 - max (v 0) 0) / 2| = |max (u 0) 0 - max (v 0) 0| / 2 := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 := abs_max_zero_sub_le (u 0) (v 0)
    linarith [dist_nonneg (x := u) (y := v)]
  · simp only [Fin.mk_one, Fin.isValue, Real.dist_eq, g, Matrix.cons_val_one, Matrix.cons_val_fin_one, NNReal.coe_ofNat]
    have hsplit : u 1 - min (max (u 0) 0 / 2 + u 1) 0 / 2 -
          (v 1 - min (max (v 0) 0 / 2 + v 1) 0 / 2) =
        (u 1 - v 1) + -(min (max (u 0) 0 / 2 + u 1) 0 - min (max (v 0) 0 / 2 + v 1) 0) / 2 := by
      ring
    rw [hsplit]
    have h1 := abs_add_le (u 1 - v 1)
      (-(min (max (u 0) 0 / 2 + u 1) 0 - min (max (v 0) 0 / 2 + v 1) 0) / 2)
    have h2 : |-(min (max (u 0) 0 / 2 + u 1) 0 - min (max (v 0) 0 / 2 + v 1) 0) / 2| =
        |min (max (u 0) 0 / 2 + u 1) 0 - min (max (v 0) 0 / 2 + v 1) 0| / 2 := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 := abs_min_zero_sub_le (max (u 0) 0 / 2 + u 1) (max (v 0) 0 / 2 + v 1)
    have h4 : |max (u 0) 0 / 2 + u 1 - (max (v 0) 0 / 2 + v 1)| ≤
        |u 0 - v 0| / 2 + |u 1 - v 1| := by
      have hs : max (u 0) 0 / 2 + u 1 - (max (v 0) 0 / 2 + v 1) =
          (max (u 0) 0 - max (v 0) 0) / 2 + (u 1 - v 1) := by ring
      rw [hs]
      have ha := abs_add_le ((max (u 0) 0 - max (v 0) 0) / 2) (u 1 - v 1)
      have hd : |(max (u 0) 0 - max (v 0) 0) / 2| = |max (u 0) 0 - max (v 0) 0| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm := abs_max_zero_sub_le (u 0) (v 0)
      linarith
    linarith [dist_nonneg (x := u) (y := v)]

private lemma not_differentiableAt_of_kink (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (v d : Fin 2 → ℝ) (j : Fin 2) (a b : ℝ) (hab : a ≠ b)
    (hpos : ∀ t : ℝ, 0 < t → φ (v + t • d) j = φ v j + a * t)
    (hneg : ∀ t : ℝ, t < 0 → φ (v + t • d) j = φ v j + b * t) :
    ¬ DifferentiableAt ℝ φ v := by
  intro hdiff
  let L := fderiv ℝ φ v
  have hline : HasDerivAt (fun t : ℝ => v + t • d) d 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • d) ((1 : ℝ) • d) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const d
    rw [one_smul] at h1
    exact h1.const_add v
  have hφ : HasDerivAt (fun t : ℝ => φ (v + t • d)) (L d) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hcoord : HasDerivAt (fun t : ℝ => φ (v + t • d) j) (L d j) 0 := by
    let p : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact p.hasFDerivAt.comp_hasDerivAt 0 hφ
  have hright : HasDerivWithinAt (fun t : ℝ => φ (v + t • d) j) a (Set.Ioi 0) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => φ v j + a * t) (a * 1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add (φ v j)
    rw [mul_one] at hlin
    exact hlin.hasDerivWithinAt.congr (fun t ht => hpos t ht) (by simp)
  have hleft : HasDerivWithinAt (fun t : ℝ => φ (v + t • d) j) b (Set.Iio 0) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => φ v j + b * t) (b * 1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul b).const_add (φ v j)
    rw [mul_one] at hlin
    exact hlin.hasDerivWithinAt.congr (fun t ht => hneg t ht) (by simp)
  have heq1 : L d j = a :=
    (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hcoord.hasDerivWithinAt hright
  have heq2 : L d j = b :=
    (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ hcoord.hasDerivWithinAt hleft
  exact hab (heq1.symm.trans heq2)

private lemma hasFDerivAt_f_sector0 {v : Fin 2 → ℝ} (h0 : v 0 < 0) (h1 : 0 < v 1) :
    HasFDerivAt f M₀ v := by
  have hopen : IsOpen {w : Fin 2 → ℝ | w 0 < 0 ∧ 0 < w 1} :=
    (isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have heq : f =ᶠ[nhds v] (M₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
    Filter.mem_of_superset (hopen.mem_nhds ⟨h0, h1⟩) fun w hw => by
      ext i
      fin_cases i
      · simp [f, M₀, ltMap_apply_zero, max_eq_right hw.1.le]
      · simp [f, M₀, ltMap_apply_one, max_eq_right hw.1.le, min_eq_right hw.2.le]
  exact M₀.hasFDerivAt.congr_of_eventuallyEq heq

private lemma hasFDerivAt_f_sector1 {v : Fin 2 → ℝ} (h0 : 0 < v 0) (h1 : 0 < v 0 + v 1) :
    HasFDerivAt f M₁ v := by
  have hopen : IsOpen {w : Fin 2 → ℝ | 0 < w 0 ∧ 0 < w 0 + w 1} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const ((continuous_apply 0).add (continuous_apply 1)))
  have heq : f =ᶠ[nhds v] (M₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
    Filter.mem_of_superset (hopen.mem_nhds ⟨h0, h1⟩) fun w hw => by
      ext i
      fin_cases i
      · simp [f, M₁, ltMap_apply_zero, max_eq_left hw.1.le]
        ring
      · simp [f, M₁, ltMap_apply_one, max_eq_left hw.1.le, min_eq_right hw.2.le]
  exact M₁.hasFDerivAt.congr_of_eventuallyEq heq

private lemma hasFDerivAt_f_sector2 {v : Fin 2 → ℝ} (h0 : 0 < v 0) (h1 : v 0 + v 1 < 0) :
    HasFDerivAt f M₂ v := by
  have hopen : IsOpen {w : Fin 2 → ℝ | 0 < w 0 ∧ w 0 + w 1 < 0} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const)
  have heq : f =ᶠ[nhds v] (M₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
    Filter.mem_of_superset (hopen.mem_nhds ⟨h0, h1⟩) fun w hw => by
      ext i
      fin_cases i
      · simp [f, M₂, ltMap_apply_zero, max_eq_left hw.1.le]
        ring
      · simp [f, M₂, ltMap_apply_one, max_eq_left hw.1.le, min_eq_left hw.2.le]
        ring
  exact M₂.hasFDerivAt.congr_of_eventuallyEq heq

private lemma hasFDerivAt_f_sector3 {v : Fin 2 → ℝ} (h0 : v 0 < 0) (h1 : v 1 < 0) :
    HasFDerivAt f M₃ v := by
  have hopen : IsOpen {w : Fin 2 → ℝ | w 0 < 0 ∧ w 1 < 0} :=
    (isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt (continuous_apply 1) continuous_const)
  have heq : f =ᶠ[nhds v] (M₃ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
    Filter.mem_of_superset (hopen.mem_nhds ⟨h0, h1⟩) fun w hw => by
      ext i
      fin_cases i
      · simp [f, M₃, ltMap_apply_zero, max_eq_right hw.1.le]
      · simp [f, M₃, ltMap_apply_one, max_eq_right hw.1.le, min_eq_left hw.2.le]
        ring
  exact M₃.hasFDerivAt.congr_of_eventuallyEq heq

private lemma fderiv_f_mem {v : Fin 2 → ℝ} (hv : DifferentiableAt ℝ f v) :
    fderiv ℝ f v ∈ ({M₀, M₁, M₂, M₃} : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) := by
  by_cases h0 : v 0 = 0
  · exfalso
    refine not_differentiableAt_of_kink f v ![1, 0] 0 2 1 (by norm_num) ?_ ?_ hv
    · intro t ht
      simp [f, h0, max_eq_left ht.le]
      ring
    · intro t ht
      simp [f, h0, max_eq_right ht.le]
  · by_cases h1 : max (v 0) 0 + v 1 = 0
    · exfalso
      refine not_differentiableAt_of_kink f v ![0, 1] 1 1 2 (by norm_num) ?_ ?_ hv
      · intro t ht
        have hs : max (v 0) 0 + (v 1 + t) = t := by linarith
        simp [f, h1, hs, min_eq_right ht.le]
      · intro t ht
        have hs : max (v 0) 0 + (v 1 + t) = t := by linarith
        simp [f, h1, hs, min_eq_left ht.le]
        ring
    · rcases lt_or_gt_of_ne h0 with hv0 | hv0
      · rw [max_eq_right hv0.le, zero_add] at h1
        rcases lt_or_gt_of_ne h1 with hv1 | hv1
        · simp [(hasFDerivAt_f_sector3 hv0 hv1).fderiv]
        · simp [(hasFDerivAt_f_sector0 hv0 hv1).fderiv]
      · rw [max_eq_left hv0.le] at h1
        rcases lt_or_gt_of_ne h1 with hv1 | hv1
        · simp [(hasFDerivAt_f_sector2 hv0 hv1).fderiv]
        · simp [(hasFDerivAt_f_sector1 hv0 hv1).fderiv]

private lemma fderiv_g_mem {w : Fin 2 → ℝ} (hw : DifferentiableAt ℝ g w) :
    fderiv ℝ g w ∈ ({N₀, N₁, N₂, N₃} : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) := by
  by_cases h0 : w 0 = 0
  · exfalso
    refine not_differentiableAt_of_kink g w ![1, 0] 0 (1 / 2) 1 (by norm_num) ?_ ?_ hw
    · intro t ht
      simp [g, h0, max_eq_left ht.le]
      ring
    · intro t ht
      simp [g, h0, max_eq_right ht.le]
  · by_cases h1 : max (w 0) 0 / 2 + w 1 = 0
    · exfalso
      refine not_differentiableAt_of_kink g w ![0, 1] 1 1 (1 / 2) (by norm_num) ?_ ?_ hw
      · intro t ht
        have hs : max (w 0) 0 / 2 + (w 1 + t) = t := by linarith
        simp [g, h1, hs, min_eq_right ht.le]
      · intro t ht
        have hs : max (w 0) 0 / 2 + (w 1 + t) = t := by linarith
        simp [g, h1, hs, min_eq_left ht.le]
        ring
    · rcases lt_or_gt_of_ne h0 with hw0 | hw0
      · rw [max_eq_right hw0.le, zero_div, zero_add] at h1
        rcases lt_or_gt_of_ne h1 with hw1 | hw1
        · have hopen : IsOpen {z : Fin 2 → ℝ | z 0 < 0 ∧ z 1 < 0} :=
            (isOpen_lt (continuous_apply 0) continuous_const).inter
              (isOpen_lt (continuous_apply 1) continuous_const)
          have heq : g =ᶠ[nhds w] (N₃ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
            Filter.mem_of_superset (hopen.mem_nhds ⟨hw0, hw1⟩) fun z hz => by
              ext i
              fin_cases i
              · simp [g, N₃, ltMap_apply_zero, max_eq_right hz.1.le]
              · simp [g, N₃, ltMap_apply_one, max_eq_right hz.1.le, min_eq_left hz.2.le]
                ring
          simp [(N₃.hasFDerivAt.congr_of_eventuallyEq heq).fderiv]
        · have hopen : IsOpen {z : Fin 2 → ℝ | z 0 < 0 ∧ 0 < z 1} :=
            (isOpen_lt (continuous_apply 0) continuous_const).inter
              (isOpen_lt continuous_const (continuous_apply 1))
          have heq : g =ᶠ[nhds w] (N₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
            Filter.mem_of_superset (hopen.mem_nhds ⟨hw0, hw1⟩) fun z hz => by
              ext i
              fin_cases i
              · simp [g, N₀, ltMap_apply_zero, max_eq_right hz.1.le]
              · simp [g, N₀, ltMap_apply_one, max_eq_right hz.1.le, min_eq_right hz.2.le]
          simp [(N₀.hasFDerivAt.congr_of_eventuallyEq heq).fderiv]
      · rw [max_eq_left hw0.le] at h1
        rcases lt_or_gt_of_ne h1 with hw1 | hw1
        · have hopen : IsOpen {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 / 2 + z 1 < 0} :=
            (isOpen_lt continuous_const (continuous_apply 0)).inter
              (isOpen_lt (((continuous_apply 0).div_const 2).add (continuous_apply 1))
                continuous_const)
          have heq : g =ᶠ[nhds w] (N₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
            Filter.mem_of_superset (hopen.mem_nhds ⟨hw0, hw1⟩) fun z hz => by
              ext i
              fin_cases i
              · simp [g, N₂, ltMap_apply_zero, max_eq_left hz.1.le]
                ring
              · simp [g, N₂, ltMap_apply_one, max_eq_left hz.1.le, min_eq_left hz.2.le]
                ring
          simp [(N₂.hasFDerivAt.congr_of_eventuallyEq heq).fderiv]
        · have hopen : IsOpen {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 0 / 2 + z 1} :=
            (isOpen_lt continuous_const (continuous_apply 0)).inter
              (isOpen_lt continuous_const
                (((continuous_apply 0).div_const 2).add (continuous_apply 1)))
          have heq : g =ᶠ[nhds w] (N₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
            Filter.mem_of_superset (hopen.mem_nhds ⟨hw0, hw1⟩) fun z hz => by
              ext i
              fin_cases i
              · simp [g, N₁, ltMap_apply_zero, max_eq_left hz.1.le]
                ring
              · simp [g, N₁, ltMap_apply_one, max_eq_left hz.1.le, min_eq_right hz.2.le]
          simp [(N₁.hasFDerivAt.congr_of_eventuallyEq heq).fderiv]

private lemma clarke_f_isUnit : ∀ M ∈ clarkeJacobian f 0, IsUnit M := by
  let S : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
    {M | M ![0, 1] 0 = 0 ∧ 1 ≤ M ![1, 0] 0 ∧ 1 ≤ M ![0, 1] 1}
  have hS_conv : Convex ℝ S := by
    intro A hA B hB a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [_root_.add_apply, _root_.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hA.1, hB.1, mul_zero, add_zero]
    · simp only [_root_.add_apply, _root_.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      nlinarith [hA.2.1, hB.2.1]
    · simp only [_root_.add_apply, _root_.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      nlinarith [hA.2.2, hB.2.2]
  have hsub : clarkeJacobian f 0 ⊆ S := by
    refine convexHull_min ?_ hS_conv
    rintro L ⟨u, _, hdiff, htend⟩
    have hclosed : IsClosed ({M₀, M₁, M₂, M₃} : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) :=
      (((Set.finite_singleton M₃).insert M₂).insert M₁).insert M₀ |>.isClosed
    have hmem : L ∈ ({M₀, M₁, M₂, M₃} : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) :=
      hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun i => fderiv_f_mem (hdiff i))
    rcases hmem with rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [M₀, M₁, M₂, M₃, ltMap_apply_zero, ltMap_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num)
  intro M hM
  obtain ⟨h01, h00, h11⟩ := hsub hM
  set a : ℝ := M ![1, 0] 0
  set c : ℝ := M ![1, 0] 1
  set d : ℝ := M ![0, 1] 1
  have ha : a ≠ 0 := by linarith
  have hd : d ≠ 0 := by linarith
  have hM_eq : M = ltMap a c d := by
    ext v i
    have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
      ext j
      fin_cases j <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h01, mul_zero, add_zero,
        ltMap_apply_zero, a]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ltMap_apply_one, c, d]
      ring
  let N : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ltMap a⁻¹ (-c / (a * d)) d⁻¹
  refine ⟨⟨M, N, ?_, ?_⟩, rfl⟩
  · ext v i
    rw [hM_eq]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, N, ltMap_apply_zero]
      field_simp [ha]
    · simp only [Fin.mk_one, Fin.isValue, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, N, ltMap_apply_one,
        ltMap_apply_zero]
      field_simp [ha, hd]
      ring
  · ext v i
    rw [hM_eq]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, N, ltMap_apply_zero]
      field_simp [ha]
    · simp only [Fin.mk_one, Fin.isValue, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, N, ltMap_apply_one,
        ltMap_apply_zero]
      field_simp [ha, hd]
      ring

private lemma clarke_g_bound :
    ∀ N ∈ clarkeJacobian g 0, N ![0, 1] 1 - 2 * N ![1, 0] 1 ≤ 1 := by
  let H : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
    {N | N ![0, 1] 1 - 2 * N ![1, 0] 1 ≤ 1}
  have hH_conv : Convex ℝ H := by
    intro A hA B hB a b ha hb hab
    change A ![0, 1] 1 - 2 * A ![1, 0] 1 ≤ 1 at hA
    change B ![0, 1] 1 - 2 * B ![1, 0] 1 ≤ 1 at hB
    show (a • A + b • B) ![0, 1] 1 - 2 * (a • A + b • B) ![1, 0] 1 ≤ 1
    simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hA, hB]
  refine convexHull_min ?_ hH_conv
  rintro L ⟨u, _, hdiff, htend⟩
  have hclosed : IsClosed ({N₀, N₁, N₂, N₃} : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) :=
    (((Set.finite_singleton N₃).insert N₂).insert N₁).insert N₀ |>.isClosed
  have hmem : L ∈ ({N₀, N₁, N₂, N₃} : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) :=
    hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun i => fderiv_g_mem (hdiff i))
  rcases hmem with rfl | rfl | rfl | rfl
  · change N₀ ![0, 1] 1 - 2 * N₀ ![1, 0] 1 ≤ 1
    simp only [N₀, ltMap_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · change N₁ ![0, 1] 1 - 2 * N₁ ![1, 0] 1 ≤ 1
    simp only [N₁, ltMap_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · change N₂ ![0, 1] 1 - 2 * N₂ ![1, 0] 1 ≤ 1
    simp only [N₂, ltMap_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · change N₃ ![0, 1] 1 - 2 * N₃ ![1, 0] 1 ≤ 1
    simp only [N₃, ltMap_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

private lemma M₀_mem_clarke_f : M₀ ∈ clarkeJacobian f 0 := by
  refine subset_convexHull ℝ _ ?_
  refine ⟨fun i => ![-1 / ((i : ℝ) + 1), 1 / ((i : ℝ) + 1)], ?_, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro j
    fin_cases j
    · simpa [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, neg_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    · simpa [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  · intro i
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h0 : ![-1 / ((i : ℝ) + 1), 1 / ((i : ℝ) + 1)] 0 < 0 := by
      simp only [Matrix.cons_val_zero]
      exact div_neg_of_neg_of_pos (by norm_num) hi
    have h1 : 0 < ![-1 / ((i : ℝ) + 1), 1 / ((i : ℝ) + 1)] 1 := by
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact div_pos one_pos hi
    exact (hasFDerivAt_f_sector0 h0 h1).differentiableAt
  · have hconst : (fun i : ℕ => fderiv ℝ f ![-1 / ((i : ℝ) + 1), 1 / ((i : ℝ) + 1)]) =
        fun _ => M₀ := by
      funext i
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have h0 : ![-1 / ((i : ℝ) + 1), 1 / ((i : ℝ) + 1)] 0 < 0 := by
        simp only [Matrix.cons_val_zero]
        exact div_neg_of_neg_of_pos (by norm_num) hi
      have h1 : 0 < ![-1 / ((i : ℝ) + 1), 1 / ((i : ℝ) + 1)] 1 := by
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact div_pos one_pos hi
      exact (hasFDerivAt_f_sector0 h0 h1).fderiv
    rw [hconst]
    exact tendsto_const_nhds

private lemma M₂_mem_clarke_f : M₂ ∈ clarkeJacobian f 0 := by
  refine subset_convexHull ℝ _ ?_
  refine ⟨fun i => ![1 / ((i : ℝ) + 1), -2 / ((i : ℝ) + 1)], ?_, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro j
    fin_cases j
    · simpa [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-2 : ℝ)
      have hfun : (fun i : ℕ => (-2 : ℝ) * (1 / ((i : ℝ) + 1))) =
          fun i : ℕ => (-2 : ℝ) / ((i : ℝ) + 1) :=
        funext fun i => by ring
      rw [hfun, mul_zero] at h
      simpa [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h
  · intro i
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h0 : 0 < ![1 / ((i : ℝ) + 1), -2 / ((i : ℝ) + 1)] 0 := by
      simp only [Matrix.cons_val_zero]
      exact div_pos one_pos hi
    have hsum : ![1 / ((i : ℝ) + 1), -2 / ((i : ℝ) + 1)] 0 +
        ![1 / ((i : ℝ) + 1), -2 / ((i : ℝ) + 1)] 1 < 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← add_div]
      exact div_neg_of_neg_of_pos (by norm_num) hi
    exact (hasFDerivAt_f_sector2 h0 hsum).differentiableAt
  · have hconst : (fun i : ℕ => fderiv ℝ f ![1 / ((i : ℝ) + 1), -2 / ((i : ℝ) + 1)]) =
        fun _ => M₂ := by
      funext i
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have h0 : 0 < ![1 / ((i : ℝ) + 1), -2 / ((i : ℝ) + 1)] 0 := by
        simp only [Matrix.cons_val_zero]
        exact div_pos one_pos hi
      have hsum : ![1 / ((i : ℝ) + 1), -2 / ((i : ℝ) + 1)] 0 +
          ![1 / ((i : ℝ) + 1), -2 / ((i : ℝ) + 1)] 1 < 0 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← add_div]
        exact div_neg_of_neg_of_pos (by norm_num) hi
      exact (hasFDerivAt_f_sector2 h0 hsum).fderiv
    rw [hconst]
    exact tendsto_const_nhds

lemma main_proof :
    ¬ ∀ (n : ℕ) (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ),
      (∃ K, LipschitzWith K f) →
      (∃ K, LipschitzWith K g) →
      Function.LeftInverse g f →
      Function.RightInverse g f →
      (∀ M ∈ clarkeJacobian f x, IsUnit M) →
      clarkeJacobian g (f x) =
        convexHull ℝ {N | ∃ M ∈ clarkeJacobian f x, M * N = 1 ∧ N * M = 1} := by
  intro hall
  have heq := hall 2 f g 0 ⟨3, f_lipschitz⟩ ⟨2, g_lipschitz⟩ g_left_inv g_right_inv clarke_f_isUnit
  rw [f_zero] at heq
  let M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (1 / 2 : ℝ) • M₀ + (1 / 2 : ℝ) • M₂
  have hM_mem : M ∈ clarkeJacobian f 0 :=
    convex_convexHull ℝ _ M₀_mem_clarke_f M₂_mem_clarke_f (by norm_num) (by norm_num) (by norm_num)
  let Nbad : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ltMap (2 / 3) (-2 / 9) (2 / 3)
  have hMN : M * Nbad = 1 := by
    ext v i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, _root_.add_apply,
        _root_.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, M₀, M₂, Nbad,
        ltMap_apply_zero]
      ring
    · simp only [Fin.mk_one, Fin.isValue, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, _root_.add_apply,
        _root_.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, M₀, M₂, Nbad,
        ltMap_apply_one, ltMap_apply_zero]
      ring
  have hNM : Nbad * M = 1 := by
    ext v i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, _root_.add_apply,
        _root_.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, M₀, M₂, Nbad,
        ltMap_apply_zero]
      ring
    · simp only [Fin.mk_one, Fin.isValue, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, _root_.add_apply,
        _root_.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, M₀, M₂, Nbad,
        ltMap_apply_one, ltMap_apply_zero]
      ring
  have hNbad_rhs : Nbad ∈ convexHull ℝ {N | ∃ M ∈ clarkeJacobian f 0, M * N = 1 ∧ N * M = 1} :=
    subset_convexHull ℝ _ ⟨M, hM_mem, hMN, hNM⟩
  have hNbad_lhs : Nbad ∈ clarkeJacobian g 0 := heq ▸ hNbad_rhs
  have hle := clarke_g_bound Nbad hNbad_lhs
  simp only [Nbad, ltMap_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
  norm_num at hle

end OMA.S_mo_266717.ProofAux

theorem OMA.solution : type_of% @OMA.S_mo_266717.main :=
  OMA.S_mo_266717.ProofAux.main_proof
