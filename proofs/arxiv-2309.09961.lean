import OMAStatements.S_arxiv_2309_09961

-- Problem: Accelerated Gradient Descent via Long Steps (arXiv:2309.09961, Section 3.3)
-- Credit: @pankajarm (maha2)

open OMA.S_arxiv_2309_09961

namespace OMA.P_arxiv_2309_09961

noncomputable def vec1 (t : ℝ) : E 1 :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => t)

private lemma vec1_apply (t : ℝ) : vec1 t 0 = t := rfl

private lemma eq_vec1 (x : E 1) : x = vec1 (x 0) := by
  ext i
  fin_cases i
  rfl

private lemma vec1_zero : vec1 0 = 0 := by
  ext i
  fin_cases i
  rfl

private lemma vec1_add (a b : ℝ) : vec1 a + vec1 b = vec1 (a + b) := by
  ext i
  fin_cases i
  rfl

private lemma vec1_sub (a b : ℝ) : vec1 a - vec1 b = vec1 (a - b) := by
  ext i
  fin_cases i
  rfl

private lemma vec1_smul (c a : ℝ) : c • vec1 a = vec1 (c * a) := by
  ext i
  fin_cases i
  rfl

private lemma norm_vec1 (t : ℝ) : ‖vec1 t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [vec1_apply]
  exact Real.sqrt_sq_eq_abs t

private lemma inner_vec1 (a b : ℝ) : inner ℝ (vec1 a) (vec1 b) = a * b := by
  rw [PiLp.inner_apply]
  simp [vec1_apply, mul_comm]

private lemma hasGradientAt_comp_coord0 {φ : ℝ → ℝ} {g : ℝ} {x : E 1}
    (hφ : HasDerivAt φ g (x 0)) :
    HasGradientAt (fun y : E 1 => φ (y 0)) (vec1 g) x := by
  have heval : (fun y : E 1 => y 0) = (innerSL ℝ (vec1 1) : E 1 → ℝ) := by
    ext y
    rw [innerSL_apply_apply]
    conv_lhs => rw [← one_mul (y 0)]
    rw [← inner_vec1 1 (y 0), ← eq_vec1 y]
  have hf : HasFDerivAt (fun y : E 1 => y 0) (innerSL ℝ (vec1 1)) x := by
    rw [heval]
    exact (innerSL ℝ (vec1 1)).hasFDerivAt
  have hcomp := hφ.comp_hasFDerivAt x hf
  have hL : InnerProductSpace.toDual ℝ (E 1) (vec1 g) = g • innerSL ℝ (vec1 1) := by
    ext y
    simp only [InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, smul_eq_mul, ContinuousLinearMap.coe_smul', Pi.smul_apply]
    rw [eq_vec1 y, inner_vec1, inner_vec1]
    ring
  rw [HasGradientAt, HasGradientAtFilter, hL]
  exact hcomp

private lemma gradient_comp_coord0 {φ : ℝ → ℝ} {g : ℝ} {x : E 1}
    (hφ : HasDerivAt φ g (x 0)) :
    gradient (fun y : E 1 => φ (y 0)) x = vec1 g :=
  (hasGradientAt_comp_coord0 hφ).gradient

private lemma isSmoothConvex_of_1d {φ φ' : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ)
    (hderiv : ∀ t, HasDerivAt φ (φ' t) t)
    (hlip : ∀ s t, |φ' s - φ' t| ≤ |s - t|) :
    IsSmoothConvex 1 (fun y : E 1 => φ (y 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    dsimp only
    have hxy : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
    rw [hxy]
    exact hconv.2 trivial trivial ha hb hab
  · intro x
    exact (hasGradientAt_comp_coord0 (hderiv (x 0))).differentiableAt
  · intro x y
    rw [gradient_comp_coord0 (hderiv (x 0)), gradient_comp_coord0 (hderiv (y 0)),
      vec1_sub, norm_vec1, one_mul]
    have hxy : x - y = vec1 (x 0 - y 0) := by
      ext i
      fin_cases i
      rfl
    rw [hxy, norm_vec1]
    exact hlip (x 0) (y 0)

-- 1D quadratic f(t) = t^2 / 2
private noncomputable def quad1d (t : ℝ) : ℝ := t ^ 2 / 2

private lemma hasDerivAt_quad1d (t : ℝ) : HasDerivAt quad1d t t := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
    (hasDerivAt_pow 2 t).div_const 2
  have heq : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by
    norm_num
  rw [heq] at h
  exact h

private lemma convexOn_quad1d : ConvexOn ℝ Set.univ quad1d := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold quad1d
  simp only [smul_eq_mul]
  have hsub : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
      a * b * (x - y) ^ 2 / 2 := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    ring
  have hnn : 0 ≤ a * b * (x - y) ^ 2 / 2 := by
    positivity
  linarith

private lemma isSmoothConvex_quad : IsSmoothConvex 1 (fun y : E 1 => quad1d (y 0)) :=
  isSmoothConvex_of_1d convexOn_quad1d hasDerivAt_quad1d (fun _ _ => le_rfl)

private lemma gdIter_quad {t : ℕ} (h : Fin t → ℝ) (x₀ : ℝ) (k : ℕ) (hk : k ≤ t) :
    gdIter (fun y : E 1 => quad1d (y 0)) 1 h (vec1 x₀) k =
      vec1 ((∏ i ∈ Finset.univ.filter (fun i : Fin t => i.val < k), (1 - h i)) * x₀) := by
  induction k with
  | zero =>
    simp [gdIter]
  | succ k ih =>
    have hlt : k < t := hk
    rw [gdIter, dif_pos hlt, ih (Nat.le_of_lt hlt)]
    rw [gradient_comp_coord0 (hasDerivAt_quad1d _), vec1_apply, div_one, vec1_smul, vec1_sub]
    congr 1
    have hfilt : Finset.univ.filter (fun i : Fin t => i.val < k + 1) =
        insert ⟨k, hlt⟩ (Finset.univ.filter (fun i : Fin t => i.val < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hlt⟩ : Fin t) ∉ Finset.univ.filter (fun i : Fin t => i.val < k) := by
      simp
    rw [hfilt, Finset.prod_insert hnotmem]
    ring

private lemma quad_bound {t : ℕ} (h : Fin t → ℝ) (hs : Straightforward h) (hpos : 0 < ∑ i, h i) :
    |∏ i : Fin t, (1 - h i)| < 1 := by
  obtain ⟨Δ, hΔ, hSW⟩ := hs
  let s : ℝ := min 1 (Real.sqrt Δ)
  have hs_pos : 0 < s := lt_min zero_lt_one (Real.sqrt_pos.mpr hΔ)
  have hs_le_one : s ≤ 1 := min_le_left _ _
  have hs_le_sqrt : s ≤ Real.sqrt Δ := min_le_right _ _
  have hδ_le : s ^ 2 / 2 ≤ 1 * 1 ^ 2 * Δ := by
    have hsq : s ^ 2 ≤ Δ := by
      calc s ^ 2 ≤ (Real.sqrt Δ) ^ 2 := sq_le_sq' (by linarith) hs_le_sqrt
        _ = Δ := Real.sq_sqrt (le_of_lt hΔ)
    linarith
  have hδ_mem : s ^ 2 / 2 ∈ Set.Icc (0 : ℝ) (1 * 1 ^ 2 * Δ) := ⟨by positivity, hδ_le⟩
  have hnorm : ‖vec1 s - vec1 0‖ ≤ 1 := by
    rw [vec1_sub, sub_zero, norm_vec1, abs_of_pos hs_pos]
    exact hs_le_one
  have hgrad0 : gradient (fun y : E 1 => quad1d (y 0)) (vec1 0) = 0 := by
    rw [gradient_comp_coord0 (hasDerivAt_quad1d _), vec1_apply, vec1_zero]
  have hval0 : quad1d ((vec1 0) 0) = 0 := by simp [quad1d, vec1_apply]
  have hvalx : quad1d ((vec1 s) 0) - quad1d ((vec1 0) 0) ≤ s ^ 2 / 2 := by
    rw [hval0, sub_zero, vec1_apply, quad1d]
  have hineq := hSW 1 1 zero_lt_one zero_lt_one (s ^ 2 / 2) hδ_mem 1
    (fun y : E 1 => quad1d (y 0)) (vec1 s) (vec1 0) isSmoothConvex_quad hnorm hvalx hgrad0
  rw [gdIter_quad h s t le_rfl, vec1_apply, hval0, sub_zero] at hineq
  have hfilt_all : Finset.univ.filter (fun i : Fin t => i.val < t) = Finset.univ := by
    ext i
    simp
  rw [hfilt_all] at hineq
  set P : ℝ := ∏ i : Fin t, (1 - h i)
  have hLHS : quad1d (P * s) = P ^ 2 * (s ^ 2 / 2) := by
    unfold quad1d
    ring
  rw [hLHS] at hineq
  have hs2_pos : 0 < s ^ 2 / 2 := by positivity
  have hstrict : P ^ 2 * (s ^ 2 / 2) < s ^ 2 / 2 := by
    have hterm : 0 < (∑ i, h i) / (1 * 1 ^ 2) * (s ^ 2 / 2) ^ 2 := by
      have h1 : (∑ i, h i) / (1 * 1 ^ 2) = ∑ i, h i := by ring
      rw [h1]
      exact mul_pos hpos (sq_pos_of_pos hs2_pos)
    linarith
  have hP2_lt : P ^ 2 < 1 := by
    nlinarith
  rw [← sq_abs] at hP2_lt
  nlinarith [abs_nonneg P]

-- 1D Huber function huber r
private noncomputable def clamp (r t : ℝ) : ℝ := max (-r) (min r t)

private noncomputable def huber (r t : ℝ) : ℝ :=
  if |t| ≤ r then t ^ 2 / 2 else r * |t| - r ^ 2 / 2

private lemma clamp_eq_of_le {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ -r) : clamp r t = -r := by
  unfold clamp
  rw [min_eq_right (by linarith), max_eq_left ht]

private lemma clamp_eq_of_ge {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) : clamp r t = r := by
  unfold clamp
  rw [min_eq_left ht, max_eq_right (by linarith)]

private lemma clamp_eq_self {r t : ℝ} (h1 : -r ≤ t) (h2 : t ≤ r) : clamp r t = t := by
  unfold clamp
  rw [min_eq_right h2, max_eq_right h1]

private lemma clamp_sub_le (r s t : ℝ) : clamp r s - clamp r t ≤ |s - t| := by
  unfold clamp
  have hle : max (-r) (min r s) ≤ max (-r) (min r t) + |s - t| := by
    apply max_le
    · linarith [le_max_left (-r) (min r t), abs_nonneg (s - t)]
    · by_cases h : r ≤ t
      · have hm : min r t = r := min_eq_left h
        have h1 : min r s ≤ r := min_le_left r s
        have h2 : r ≤ max (-r) (min r t) := by rw [hm]; exact le_max_right _ _
        linarith [abs_nonneg (s - t)]
      · push Not at h
        have hm : min r t = t := min_eq_right (le_of_lt h)
        have h1 : min r s ≤ s := min_le_right r s
        have h2 : t ≤ max (-r) (min r t) := by rw [hm]; exact le_max_right _ _
        linarith [le_abs_self (s - t)]
  linarith

private lemma clamp_lip {r : ℝ} (_hr : 0 ≤ r) (s t : ℝ) : |clamp r s - clamp r t| ≤ |s - t| := by
  rw [abs_le]
  constructor
  · have h := clamp_sub_le r t s
    rw [abs_sub_comm] at h
    linarith
  · exact clamp_sub_le r s t

private lemma huber_bregman {r : ℝ} (hr : 0 < r) (t y : ℝ) :
    0 ≤ huber r y - huber r t - clamp r t * (y - t) ∧
    huber r y - huber r t - clamp r t * (y - t) ≤ (y - t) ^ 2 / 2 := by
  unfold huber
  rcases lt_trichotomy t (-r) with ht1 | rfl | ht2
  · -- t < -r
    have hct : clamp r t = -r := clamp_eq_of_le (le_of_lt hr) (le_of_lt ht1)
    have htabs : |t| = -t := abs_of_neg (by linarith)
    have htnot : ¬ |t| ≤ r := by linarith
    rw [if_neg htnot, htabs, hct]
    rcases le_or_gt y (-r) with hy1 | hy1
    · have hyabs : |y| = -y := abs_of_nonpos (by linarith)
      by_cases hyr : |y| ≤ r
      · rw [if_pos hyr]; constructor <;> nlinarith
      · rw [if_neg hyr, hyabs]; constructor <;> nlinarith
    · rcases le_or_gt y r with hy2 | hy2
      · have hyr : |y| ≤ r := abs_le.mpr ⟨by linarith, hy2⟩
        rw [if_pos hyr]; constructor <;> nlinarith
      · have hyabs : |y| = y := abs_of_pos (by linarith)
        have hynot : ¬ |y| ≤ r := by linarith
        rw [if_neg hynot, hyabs]
        constructor
        · nlinarith
        · have : 0 ≤ (y - r) ^ 2 + (t + r) ^ 2 + 2 * (y - r) * (-t - r) := by
            have h1 : 0 ≤ (y - r) * (-t - r) := by nlinarith
            nlinarith [sq_nonneg (y - r), sq_nonneg (t + r)]
          nlinarith
  · -- t = -r
    have hct : clamp r (-r) = -r := clamp_eq_of_le (le_of_lt hr) le_rfl
    have htr : |-r| ≤ r := by rw [abs_neg, abs_of_pos hr]
    rw [if_pos htr, hct]
    rcases le_or_gt y (-r) with hy1 | hy1
    · have hyabs : |y| = -y := abs_of_nonpos (by linarith)
      by_cases hyr : |y| ≤ r
      · rw [if_pos hyr]; constructor <;> nlinarith
      · rw [if_neg hyr, hyabs]; constructor <;> nlinarith
    · rcases le_or_gt y r with hy2 | hy2
      · have hyr : |y| ≤ r := abs_le.mpr ⟨by linarith, hy2⟩
        rw [if_pos hyr]; constructor <;> nlinarith
      · have hyabs : |y| = y := abs_of_pos (by linarith)
        have hynot : ¬ |y| ≤ r := by linarith
        rw [if_neg hynot, hyabs]; constructor <;> nlinarith
  · rcases le_or_gt t r with ht3 | ht3
    · -- -r < t <= r
      have hct : clamp r t = t := clamp_eq_self (le_of_lt ht2) ht3
      have htr : |t| ≤ r := abs_le.mpr ⟨le_of_lt ht2, ht3⟩
      rw [if_pos htr, hct]
      rcases le_or_gt y (-r) with hy1 | hy1
      · have hyabs : |y| = -y := abs_of_nonpos (by linarith)
        by_cases hyr : |y| ≤ r
        · rw [if_pos hyr]; constructor <;> nlinarith
        · rw [if_neg hyr, hyabs]; constructor <;> nlinarith
      · rcases le_or_gt y r with hy2 | hy2
        · have hyr : |y| ≤ r := abs_le.mpr ⟨by linarith, hy2⟩
          rw [if_pos hyr]; constructor <;> nlinarith [sq_nonneg (y - t)]
        · have hyabs : |y| = y := abs_of_pos (by linarith)
          have hynot : ¬ |y| ≤ r := by linarith
          rw [if_neg hynot, hyabs]; constructor <;> nlinarith
    · -- t > r
      have hct : clamp r t = r := clamp_eq_of_ge (le_of_lt hr) (le_of_lt ht3)
      have htabs : |t| = t := abs_of_pos (by linarith)
      have htnot : ¬ |t| ≤ r := by linarith
      rw [if_neg htnot, htabs, hct]
      rcases le_or_gt y (-r) with hy1 | hy1
      · have hyabs : |y| = -y := abs_of_nonpos (by linarith)
        by_cases hyr : |y| ≤ r
        · rw [if_pos hyr]; constructor <;> nlinarith
        · rw [if_neg hyr, hyabs]
          constructor
          · nlinarith
          · have h1 : 0 ≤ (-y - r) * (t - r) := by nlinarith
            nlinarith [sq_nonneg (y + r), sq_nonneg (t - r)]
      · rcases le_or_gt y r with hy2 | hy2
        · have hyr : |y| ≤ r := abs_le.mpr ⟨by linarith, hy2⟩
          rw [if_pos hyr]; constructor <;> nlinarith [sq_nonneg (y - t)]
        · have hyabs : |y| = y := abs_of_pos (by linarith)
          have hynot : ¬ |y| ≤ r := by linarith
          rw [if_neg hynot, hyabs]; constructor <;> nlinarith

private lemma convexOn_huber {r : ℝ} (hr : 0 < r) : ConvexOn ℝ Set.univ (huber r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set m := a * x + b * y
  have hx := (huber_bregman hr m x).1
  have hy := (huber_bregman hr m y).1
  have h1 := mul_nonneg ha hx
  have h2 := mul_nonneg hb hy
  have hsum : a * (x - m) + b * (y - m) = 0 := by
    dsimp only [m]
    linear_combination -(a * x + b * y) * hab
  have hcomb : a * (huber r x - huber r m - clamp r m * (x - m)) +
      b * (huber r y - huber r m - clamp r m * (y - m)) =
      a * huber r x + b * huber r y - (a + b) * huber r m -
        clamp r m * (a * (x - m) + b * (y - m)) := by ring
  rw [hsum, mul_zero, sub_zero, hab, one_mul] at hcomb
  linarith

private lemma hasDerivAt_huber {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (huber r) (clamp r t) t := by
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨2 * c, by linarith, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy
  have hb := huber_bregman hr t y
  have habs : ‖huber r y - huber r t - (y - t) • clamp r t‖ ≤ (y - t) ^ 2 / 2 := by
    rw [Real.norm_eq_abs, smul_eq_mul, mul_comm (y - t)]
    rw [abs_of_nonneg hb.1]
    exact hb.2
  rw [Real.norm_eq_abs]
  have h1 : (y - t) ^ 2 / 2 ≤ c * |y - t| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (y - t)]
  exact le_trans habs h1

private lemma isSmoothConvex_huber {r : ℝ} (hr : 0 < r) :
    IsSmoothConvex 1 (fun y : E 1 => huber r (y 0)) :=
  isSmoothConvex_of_1d (convexOn_huber hr) (hasDerivAt_huber hr) (clamp_lip (le_of_lt hr))

private lemma clamp_scale {s ρ u : ℝ} (hs : 0 < s) :
    clamp (s * ρ) (s * u) = s * clamp ρ u := by
  unfold clamp
  rw [mul_max_of_nonneg _ _ (le_of_lt hs), mul_min_of_nonneg _ _ (le_of_lt hs), mul_neg]

private lemma huber_scale {s ρ u : ℝ} (hs : 0 < s) :
    huber (s * ρ) (s * u) = s ^ 2 * huber ρ u := by
  unfold huber
  rw [abs_mul, abs_of_pos hs]
  have hiff : s * |u| ≤ s * ρ ↔ |u| ≤ ρ := mul_le_mul_iff_right₀ hs
  by_cases h : |u| ≤ ρ
  · rw [if_pos (hiff.mpr h), if_pos h]; ring
  · rw [if_neg (mt hiff.mp h), if_neg h]; ring

private lemma huber_mono_abs {ρ u v : ℝ} (hρ : 0 < ρ) (huv : |u| ≤ |v|) :
    huber ρ u ≤ huber ρ v := by
  unfold huber
  by_cases hu : |u| ≤ ρ <;> by_cases hv : |v| ≤ ρ
  · rw [if_pos hu, if_pos hv]
    have : u ^ 2 ≤ v ^ 2 := by rw [← sq_abs u, ← sq_abs v]; nlinarith [abs_nonneg u]
    linarith
  · rw [if_pos hu, if_neg hv]
    push Not at hv
    have h1 : u ^ 2 / 2 ≤ ρ ^ 2 / 2 := by
      have : u ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
      linarith
    nlinarith
  · exact absurd (le_trans huv hv) hu
  · rw [if_neg hu, if_neg hv]
    nlinarith

private noncomputable def hStep (ρ h u : ℝ) : ℝ := u - h * clamp ρ u

private noncomputable def hIter {t : ℕ} (h : Fin t → ℝ) (ρ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if hk : k < t then hStep ρ (h ⟨k, hk⟩) (hIter h ρ k) else hIter h ρ k

private lemma gdIter_huber {t : ℕ} (h : Fin t → ℝ) {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (k : ℕ) :
    gdIter (fun y : E 1 => huber (s * ρ) (y 0)) 1 h (vec1 s) k =
      vec1 (s * hIter h ρ k) := by
  induction k with
  | zero =>
    simp [gdIter, hIter]
  | succ k ih =>
    rw [gdIter, hIter]
    by_cases hk : k < t
    · rw [dif_pos hk, dif_pos hk, ih]
      rw [gradient_comp_coord0 (hasDerivAt_huber (mul_pos hs hρ) _), vec1_apply,
        clamp_scale hs, div_one, vec1_smul, vec1_sub]
      congr 1
      unfold hStep
      ring
    · rw [dif_neg hk, dif_neg hk, ih]

private lemma huber_bound {t : ℕ} (h : Fin t → ℝ) (hsf : Straightforward h) (hpos : 0 < ∑ i, h i)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    |hIter h ρ t| < 1 := by
  obtain ⟨Δ, hΔ, hSW⟩ := hsf
  let s : ℝ := min 1 (Real.sqrt Δ)
  have hs_pos : 0 < s := lt_min zero_lt_one (Real.sqrt_pos.mpr hΔ)
  have hs_le_one : s ≤ 1 := min_le_left _ _
  have hs_le_sqrt : s ≤ Real.sqrt Δ := min_le_right _ _
  have h1_val : huber ρ 1 = ρ - ρ ^ 2 / 2 := by
    unfold huber
    by_cases h1 : |(1 : ℝ)| ≤ ρ
    · rw [abs_one] at h1
      have hρeq : ρ = 1 := le_antisymm hρ1 h1
      rw [if_pos (by rw [abs_one, hρeq]), hρeq]; ring
    · rw [if_neg h1, abs_one]; ring
  have h1_pos : 0 < huber ρ 1 := by
    rw [h1_val]
    nlinarith
  have h1_le_one : huber ρ 1 ≤ 1 := by
    rw [h1_val]
    nlinarith
  have hδ_pos : 0 < s ^ 2 * huber ρ 1 := mul_pos (sq_pos_of_pos hs_pos) h1_pos
  have hδ_le : s ^ 2 * huber ρ 1 ≤ 1 * 1 ^ 2 * Δ := by
    have hsq : s ^ 2 ≤ Δ := by
      calc s ^ 2 ≤ (Real.sqrt Δ) ^ 2 := sq_le_sq' (by linarith) hs_le_sqrt
        _ = Δ := Real.sq_sqrt (le_of_lt hΔ)
    nlinarith
  have hδ_mem : s ^ 2 * huber ρ 1 ∈ Set.Icc (0 : ℝ) (1 * 1 ^ 2 * Δ) := ⟨le_of_lt hδ_pos, hδ_le⟩
  have hnorm : ‖vec1 s - vec1 0‖ ≤ 1 := by
    rw [vec1_sub, sub_zero, norm_vec1, abs_of_pos hs_pos]
    exact hs_le_one
  have hsr_pos : 0 < s * ρ := mul_pos hs_pos hρ0
  have hgrad0 : gradient (fun y : E 1 => huber (s * ρ) (y 0)) (vec1 0) = 0 := by
    rw [gradient_comp_coord0 (hasDerivAt_huber hsr_pos _), vec1_apply,
      clamp_eq_self (by linarith) (le_of_lt hsr_pos), vec1_zero]
  have hval0 : huber (s * ρ) ((vec1 0) 0) = 0 := by
    rw [vec1_apply]
    unfold huber
    rw [if_pos (by rw [abs_zero]; exact le_of_lt hsr_pos)]
    ring
  have hvalx : huber (s * ρ) ((vec1 s) 0) - huber (s * ρ) ((vec1 0) 0) ≤ s ^ 2 * huber ρ 1 := by
    rw [hval0, sub_zero, vec1_apply]
    have hsc := huber_scale hs_pos (ρ := ρ) (u := 1)
    rw [mul_one] at hsc
    rw [hsc]
  have hineq := hSW 1 1 zero_lt_one zero_lt_one (s ^ 2 * huber ρ 1) hδ_mem 1
    (fun y : E 1 => huber (s * ρ) (y 0)) (vec1 s) (vec1 0)
    (isSmoothConvex_huber hsr_pos) hnorm hvalx hgrad0
  rw [gdIter_huber h hs_pos hρ0 t, vec1_apply, huber_scale hs_pos, hval0, sub_zero] at hineq
  have hstrict : s ^ 2 * huber ρ (hIter h ρ t) < s ^ 2 * huber ρ 1 := by
    have hterm : 0 < (∑ i, h i) / (1 * 1 ^ 2) * (s ^ 2 * huber ρ 1) ^ 2 := by
      have h1 : (∑ i, h i) / (1 * 1 ^ 2) = ∑ i, h i := by ring
      rw [h1]
      exact mul_pos hpos (sq_pos_of_pos hδ_pos)
    linarith
  have hlt : huber ρ (hIter h ρ t) < huber ρ 1 := by
    nlinarith [sq_pos_of_pos hs_pos]
  by_contra hge
  push Not at hge
  have hmono : huber ρ 1 ≤ huber ρ (hIter h ρ t) :=
    huber_mono_abs hρ0 (by rw [abs_one]; exact hge)
  linarith

private lemma part1 : ∀ h : Fin 1 → ℝ, Straightforward h → ∑ i, h i < 2 := by
  intro h hs
  by_contra hge
  push Not at hge
  have hsum : ∑ i : Fin 1, h i = h 0 := by simp
  rw [hsum] at hge
  have hq := quad_bound h hs (by rw [hsum]; linarith)
  have hprod : ∏ i : Fin 1, (1 - h i) = 1 - h 0 := by simp
  rw [hprod] at hq
  rw [abs_lt] at hq
  linarith

private lemma part2 : ∀ a b : ℝ, Straightforward ![a, b, a] → 2 * a + b < 8 := by
  intro a b hs
  by_contra hge
  push Not at hge
  have hsum : ∑ i : Fin 3, (![a, b, a] : Fin 3 → ℝ) i = 2 * a + b := by
    rw [Fin.sum_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpos : 0 < ∑ i : Fin 3, (![a, b, a] : Fin 3 → ℝ) i := by rw [hsum]; linarith
  have hq := quad_bound ![a, b, a] hs hpos
  have hprod : ∏ i : Fin 3, (1 - (![a, b, a] : Fin 3 → ℝ) i) = (1 - a) ^ 2 * (1 - b) := by
    rw [Fin.prod_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hprod] at hq
  have hq_abs : |(1 - a) ^ 2 * (1 - b)| < 1 := hq
  rw [abs_mul, abs_sq] at hq_abs
  -- Case 1: a <= 0
  have hv0 : (![a, b, a] : Fin 3 → ℝ) ⟨0, by decide⟩ = a := rfl
  have hv1 : (![a, b, a] : Fin 3 → ℝ) 1 = b := rfl
  have hv2 : (![a, b, a] : Fin 3 → ℝ) 2 = a := rfl
  by_cases ha0 : a ≤ 0
  · have h1 : 1 ≤ (1 - a) ^ 2 := by nlinarith
    have h2 : 7 ≤ |1 - b| := by rw [abs_of_neg (by linarith)]; linarith
    nlinarith
  push Not at ha0
  -- Case 2: 0 < a <= 3/2
  by_cases ha32 : a ≤ 3 / 2
  · set ρ : ℝ := 1 / (a + 1)
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ ≤ 1 := by
      dsimp only [ρ]
      rw [div_le_one (by linarith)]
      linarith
    have hh := huber_bound ![a, b, a] hs hpos hρ0 hρ1
    have hu1 : hIter ![a, b, a] ρ 1 = ρ := by
      simp only [hIter, dif_pos (by decide : 0 < 3), hStep]
      rw [hv0, clamp_eq_of_ge (le_of_lt hρ0) hρ1]
      dsimp only [ρ]
      field_simp
      ring
    have hu2 : hIter ![a, b, a] ρ 2 = (1 - b) * ρ := by
      change hStep ρ ((![a, b, a] : Fin 3 → ℝ) 1) (hIter ![a, b, a] ρ 1) = (1 - b) * ρ
      rw [hu1, hv1]
      unfold hStep
      rw [clamp_eq_self (by linarith) le_rfl]
      ring
    have hu3 : hIter ![a, b, a] ρ 3 = (1 + a - b) * ρ := by
      change hStep ρ ((![a, b, a] : Fin 3 → ℝ) 2) (hIter ![a, b, a] ρ 2) = (1 + a - b) * ρ
      rw [hu2, hv2]
      unfold hStep
      have hle : (1 - b) * ρ ≤ -ρ := by nlinarith
      rw [clamp_eq_of_le (le_of_lt hρ0) hle]
      ring
    rw [hu3] at hh
    have hle_neg1 : (1 + a - b) * ρ ≤ -1 := by
      dsimp only [ρ]
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      linarith
    rw [abs_lt] at hh
    linarith
  push Not at ha32
  -- Case 3a: 3/2 < a <= 2
  by_cases ha2 : a ≤ 2
  · have hb1 : 7 - 2 * a ≤ b - 1 := by linarith
    have habs_b : |1 - b| = b - 1 := by rw [abs_of_neg (by linarith)]; ring
    rw [habs_b] at hq_abs
    have hsq_eq : (1 - a) ^ 2 = (a - 1) ^ 2 := by ring
    rw [hsq_eq] at hq_abs
    have hpoly : (a - 1) ^ 2 * (7 - 2 * a) - 1 = (2 * a - 3) * (2 - (a - 2) ^ 2) := by ring
    have hpos1 : 0 < 2 * a - 3 := by linarith
    have hpos2 : 0 < 2 - (a - 2) ^ 2 := by nlinarith
    have hgt1 : 1 < (a - 1) ^ 2 * (7 - 2 * a) := by nlinarith
    nlinarith [sq_nonneg (a - 1)]
  push Not at ha2
  -- Now 2 < a
  have ha1_sq : 1 < (1 - a) ^ 2 := by nlinarith
  -- Case 3b: b >= 2
  by_cases hb2 : 2 ≤ b
  · have hb1_ge : 1 ≤ |1 - b| := by rw [abs_of_neg (by linarith)]; linarith
    nlinarith
  push Not at hb2
  -- Case 3c: b <= 0
  by_cases hb0 : b ≤ 0
  · have hb1_ge : 1 ≤ |1 - b| := by rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith
  push Not at hb0
  -- Now 2 < a and 0 < b < 2
  -- Case 3d: a - b >= 2
  by_cases hab : 2 ≤ a - b
  · have hh := huber_bound ![a, b, a] hs hpos zero_lt_one le_rfl
    have hu1 : hIter ![a, b, a] 1 1 = 1 - a := by
      simp only [hIter, dif_pos (by decide : 0 < 3), hStep]
      rw [hv0, clamp_eq_self (by linarith) le_rfl]
      ring
    have hu2 : hIter ![a, b, a] 1 2 = 1 - a + b := by
      change hStep 1 ((![a, b, a] : Fin 3 → ℝ) 1) (hIter ![a, b, a] 1 1) = 1 - a + b
      rw [hu1, hv1]
      unfold hStep
      rw [clamp_eq_of_le (by linarith) (by linarith)]
      ring
    have hu3 : hIter ![a, b, a] 1 3 = 1 + b := by
      change hStep 1 ((![a, b, a] : Fin 3 → ℝ) 2) (hIter ![a, b, a] 1 2) = 1 + b
      rw [hu2, hv2]
      unfold hStep
      rw [clamp_eq_of_le (by linarith) (by linarith)]
      ring
    rw [hu3] at hh
    rw [abs_lt] at hh
    linarith
  -- Case 3e: a - b < 2
  push Not at hab
  have ha3 : 3 < a := by linarith
  have hb43 : 4 / 3 < b := by linarith
  have habs_b : |1 - b| = b - 1 := by rw [abs_of_neg (by linarith)]; ring
  rw [habs_b] at hq_abs
  have ha_sq : 4 < (1 - a) ^ 2 := by nlinarith
  nlinarith

end OMA.P_arxiv_2309_09961

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09961.main :=
  ⟨OMA.P_arxiv_2309_09961.part1, OMA.P_arxiv_2309_09961.part2⟩
