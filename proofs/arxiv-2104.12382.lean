import OMAStatements.S_arxiv_2104_12382
import Mathlib

open Set

namespace OMA.S_arxiv_2104_12382

private noncomputable def sq2 : ℝ := Real.sqrt 2

private lemma sq2_pos : 0 < sq2 := Real.sqrt_pos.2 (by norm_num)
private lemma sq2_ne : sq2 ≠ 0 := sq2_pos.ne'
private lemma sq2_sq : sq2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma one_le_sq2 : 1 ≤ sq2 := by
  have h1 := sq2_sq
  nlinarith [sq2_pos]

private noncomputable def helix (t : ℝ) : Point := ![Real.cos t, Real.sin t, t]
private noncomputable def helix' (t : ℝ) : Point := ![-Real.sin t, Real.cos t, 1]

private noncomputable def phi (c t : ℝ) : ℝ := -t / sq2 + c

private noncomputable def ruling (c t : ℝ) : Point :=
  ![(1 / 2 : ℝ) * (-Real.cos (phi c t) * Real.cos t + Real.sin (phi c t) * Real.sin t / sq2),
    (1 / 2 : ℝ) * (-Real.cos (phi c t) * Real.sin t - Real.sin (phi c t) * Real.cos t / sq2),
    (1 / 2 : ℝ) * (Real.sin (phi c t) / sq2)]

private lemma hasDerivAt_helix (t : ℝ) : HasDerivAt helix (helix' t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [helix, helix'] using Real.hasDerivAt_cos t
  · simpa [helix, helix'] using Real.hasDerivAt_sin t
  · simpa [helix, helix'] using hasDerivAt_id' t

private lemma deriv_helix (t : ℝ) : deriv helix t = helix' t :=
  (hasDerivAt_helix t).deriv

private lemma contDiff_helix : ContDiff ℝ ⊤ helix := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_id

private lemma hasDerivAt_phi (c t : ℝ) : HasDerivAt (phi c) (-1 / sq2) t := by
  have h1 : HasDerivAt (fun x : ℝ => -x / sq2 + c) (-1 / sq2) t :=
    ((hasDerivAt_id' t).neg.div_const sq2).add_const c
  exact h1

private lemma hasDerivAt_ruling (c t : ℝ) :
    HasDerivAt (ruling c) ((-(1 / 4 : ℝ) * Real.cos (phi c t)) • helix' t) t := by
  have hphi := hasDerivAt_phi c t
  have hcphi : HasDerivAt (fun x => Real.cos (phi c x)) (-Real.sin (phi c t) * (-1 / sq2)) t :=
    (Real.hasDerivAt_cos (phi c t)).comp t hphi
  have hsphi : HasDerivAt (fun x => Real.sin (phi c x)) (Real.cos (phi c t) * (-1 / sq2)) t :=
    (Real.hasDerivAt_sin (phi c t)).comp t hphi
  have hct := Real.hasDerivAt_cos t
  have hst := Real.hasDerivAt_sin t
  have h2 := sq2_sq
  have hne := sq2_ne
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt
      (fun x => (1 / 2 : ℝ) * (-Real.cos (phi c x) * Real.cos x +
        Real.sin (phi c x) * Real.sin x / sq2))
      ((-(1 / 4 : ℝ) * Real.cos (phi c t)) * (-Real.sin t)) t
    have h := ((hcphi.neg.mul hct).add ((hsphi.mul hst).div_const sq2)).const_mul (1 / 2 : ℝ)
    convert h using 1
    field_simp
    nlinarith [h2]
  · change HasDerivAt
      (fun x => (1 / 2 : ℝ) * (-Real.cos (phi c x) * Real.sin x -
        Real.sin (phi c x) * Real.cos x / sq2))
      ((-(1 / 4 : ℝ) * Real.cos (phi c t)) * Real.cos t) t
    have h := ((hcphi.neg.mul hst).sub ((hsphi.mul hct).div_const sq2)).const_mul (1 / 2 : ℝ)
    convert h using 1
    field_simp
    nlinarith [h2]
  · change HasDerivAt
      (fun x => (1 / 2 : ℝ) * (Real.sin (phi c x) / sq2))
      ((-(1 / 4 : ℝ) * Real.cos (phi c t)) * 1) t
    have h := (hsphi.div_const sq2).const_mul (1 / 2 : ℝ)
    convert h using 1
    field_simp
    nlinarith [h2]

private lemma deriv_ruling (c t : ℝ) :
    deriv (ruling c) t = (-(1 / 4 : ℝ) * Real.cos (phi c t)) • helix' t :=
  (hasDerivAt_ruling c t).deriv

private lemma contDiff_ruling (c : ℝ) : ContDiff ℝ ⊤ (ruling c) := by
  have hphi : ContDiff ℝ ⊤ (phi c) :=
    ((contDiff_id.neg.div_const sq2).add contDiff_const)
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const.mul
      (((Real.contDiff_cos.comp hphi).neg.mul Real.contDiff_cos).add
        (((Real.contDiff_sin.comp hphi).mul Real.contDiff_sin).div_const sq2))
  · exact contDiff_const.mul
      (((Real.contDiff_cos.comp hphi).neg.mul Real.contDiff_sin).sub
        (((Real.contDiff_sin.comp hphi).mul Real.contDiff_cos).div_const sq2))
  · exact contDiff_const.mul ((Real.contDiff_sin.comp hphi).div_const sq2)

private lemma dot_add (u v w : Point) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_smul (u v : Point) (a : ℝ) : dot u (a • v) = a * dot u v := by
  simp [dot, Finset.mul_sum]
  congr 1; ext i; ring

private lemma dot_helix'_self (t : ℝ) : dot (helix' t) (helix' t) = 2 := by
  simp only [dot, Fin.sum_univ_three, helix', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h := Real.sin_sq_add_cos_sq t
  nlinarith

private lemma dot_helix'_ruling (c t : ℝ) : dot (helix' t) (ruling c t) = 0 := by
  simp only [dot, Fin.sum_univ_three, helix', ruling, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h := Real.sin_sq_add_cos_sq t
  have hne := sq2_ne
  field_simp
  linear_combination -Real.sin (phi c t) * h

private lemma dot_ruling_self (c t : ℝ) : dot (ruling c t) (ruling c t) = (1 / 2 : ℝ) ^ 2 := by
  simp only [dot, Fin.sum_univ_three, ruling, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h1 := Real.sin_sq_add_cos_sq t
  have h2 := Real.sin_sq_add_cos_sq (phi c t)
  have hsq := sq2_sq
  have hne := sq2_ne
  field_simp
  linear_combination
    (sq2 ^ 2 * Real.cos (phi c t) ^ 2 + Real.sin (phi c t) ^ 2) * h1 +
    2 * h2 +
    (Real.cos (phi c t) ^ 2 - 1) * hsq

private lemma dot_helix'_helix' (t1 t2 : ℝ) :
    dot (helix' t1) (helix' t2) = Real.cos (t2 - t1) + 1 := by
  simp only [dot, Fin.sum_univ_three, helix', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.cos_sub]
  ring

private lemma ruling_angle_eq (c t : ℝ) :
    rulingAngle (deriv helix t) (ruling c t) = Real.pi / 2 := by
  rw [rulingAngle, deriv_helix, dot_helix'_ruling, zero_div, Real.arccos_zero]

private lemma factor_pos (c t s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    0 < 1 + s * (-(1 / 4 : ℝ) * Real.cos (phi c t)) := by
  have habs : |s * Real.cos (phi c t)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 hs) (abs_nonneg _) (Real.abs_cos_le_one _)
  have hle := (abs_le.1 habs).2
  linarith

private lemma embedded_ruling (c : ℝ) :
    InjOn (parametrization helix (ruling c)) (strip (1 / 4)) := by
  have hlt : ∀ t1 t2 s1 s2 : ℝ,
      t1 ∈ Icc (0 : ℝ) (1 / 4) → t2 ∈ Icc (0 : ℝ) (1 / 4) →
      s1 ∈ Icc (-1 : ℝ) 1 → s2 ∈ Icc (-1 : ℝ) 1 →
      t1 < t2 →
      parametrization helix (ruling c) (t1, s1) ≠ parametrization helix (ruling c) (t2, s2) := by
    intro t1 t2 s1 s2 ht1 ht2 _ hs2 h12 heq
    let g : ℝ → ℝ := fun t => dot (helix' t1) (helix t + s2 • ruling c t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        ((1 + s2 * (-(1 / 4 : ℝ) * Real.cos (phi c t))) * dot (helix' t1) (helix' t)) t := by
      intro t
      have hv : HasDerivAt (fun x => helix x + s2 • ruling c x)
          (helix' t + s2 • ((-(1 / 4 : ℝ) * Real.cos (phi c t)) • helix' t)) t :=
        (hasDerivAt_helix t).add ((hasDerivAt_ruling c t).const_smul s2)
      have hdot : HasDerivAt g
          (∑ i : Fin 3, helix' t1 i *
            (helix' t + s2 • ((-(1 / 4 : ℝ) * Real.cos (phi c t)) • helix' t)) i) t := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        exact (hasDerivAt_pi.1 hv i).const_mul (helix' t1 i)
      convert hdot using 1
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      congr 1; ext i; ring
    have hgt1 : g t1 = dot (helix' t1) (parametrization helix (ruling c) (t1, s1)) := by
      simp only [g, parametrization, dot_add, dot_smul, dot_helix'_ruling, mul_zero, add_zero]
    have hgt2 : g t2 = g t1 := by
      rw [hgt1, heq]; rfl
    have hcont : ContinuousOn g (Icc t1 t2) := fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hzero⟩ := exists_hasDerivAt_eq_zero h12 hcont hgt2.symm (fun t _ => hg_deriv t)
    have hf1 : 0 < 1 + s2 * (-(1 / 4 : ℝ) * Real.cos (phi c ξ)) := factor_pos c ξ s2 hs2
    have hcos : 0 < Real.cos (ξ - t1) := by
      apply Real.cos_pos_of_mem_Ioo
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      constructor <;> linarith [hξ.1, hξ.2, ht1.1, ht2.2]
    have hf2 : 0 < dot (helix' t1) (helix' ξ) := by
      rw [dot_helix'_helix']; linarith
    exact (mul_pos hf1 hf2).ne' hzero
  intro x hx y hy hxy
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1
  · exact absurd hxy (hlt x.1 y.1 x.2 y.2 hx1 hy1 hx2 hy2 h1)
  · have hsub : (x.2 - y.2) • ruling c x.1 = 0 := by
      have : helix x.1 + x.2 • ruling c x.1 = helix x.1 + y.2 • ruling c x.1 := by
        simpa [parametrization, h1] using hxy
      have h2 : x.2 • ruling c x.1 = y.2 • ruling c x.1 := add_left_cancel this
      rw [sub_smul, h2, sub_self]
    have hd : dot (ruling c x.1) ((x.2 - y.2) • ruling c x.1) = 0 := by
      rw [hsub]; simp [dot]
    rw [dot_smul, dot_ruling_self] at hd
    have h2 : x.2 = y.2 := by nlinarith
    exact Prod.ext h1 h2
  · exact absurd hxy.symm (hlt y.1 x.1 y.2 x.2 hy1 hx1 hy2 hx2 h1)

private lemma nonplanar_ruling (c : ℝ) :
    ∀ J K : Set ℝ, IsOpen J → J.Nonempty → J ⊆ Ioo 0 (1 / 4) →
      IsOpen K → K.Nonempty → K ⊆ Ioo (-1) 1 →
      ∀ n : Point, ∀ c0 : ℝ,
        (∀ t ∈ J, ∀ s ∈ K, dot n (parametrization helix (ruling c) (t, s)) = c0) → n = 0 := by
  intro J K hJ hJne _ hK hKne _ n c0 hconst
  obtain ⟨s0, hs0⟩ := hKne
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.1 hK s0 hs0
  have hs1 : s0 + δ / 2 ∈ K := by
    apply hδball
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [add_sub_cancel_left, abs_of_pos (half_pos hδpos)]
    linarith
  have hJconst : ∀ t ∈ J, dot n (helix t) = c0 := by
    intro t ht
    have h0 := hconst t ht s0 hs0
    have h1 := hconst t ht (s0 + δ / 2) hs1
    simp only [parametrization, dot_add, dot_smul] at h0 h1
    have hr : dot n (ruling c t) = 0 := by nlinarith
    rw [hr, mul_zero, add_zero] at h0
    exact h0
  let f0 : ℝ → ℝ := fun t => dot n (helix t)
  let f1 : ℝ → ℝ := fun t => -n 0 * Real.sin t + n 1 * Real.cos t + n 2
  let f2 : ℝ → ℝ := fun t => -n 0 * Real.cos t - n 1 * Real.sin t
  let f3 : ℝ → ℝ := fun t => n 0 * Real.sin t - n 1 * Real.cos t
  have hf0 : ∀ t, HasDerivAt f0 (f1 t) t := by
    intro t
    have h : HasDerivAt (fun x => n 0 * Real.cos x + n 1 * Real.sin x + n 2 * x)
        (n 0 * (-Real.sin t) + n 1 * Real.cos t + n 2 * 1) t :=
      (((Real.hasDerivAt_cos t).const_mul (n 0)).add
        ((Real.hasDerivAt_sin t).const_mul (n 1))).add ((hasDerivAt_id' t).const_mul (n 2))
    convert h using 1
    · ext x
      simp only [f0, dot, Fin.sum_univ_three, helix, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · ring
  have hf1 : ∀ t, HasDerivAt f1 (f2 t) t := by
    intro t
    have h := (((Real.hasDerivAt_sin t).const_mul (-n 0)).add
      ((Real.hasDerivAt_cos t).const_mul (n 1))).add_const (n 2)
    convert h using 1
    ring
  have hf2 : ∀ t, HasDerivAt f2 (f3 t) t := by
    intro t
    have h := ((Real.hasDerivAt_cos t).const_mul (-n 0)).sub
      ((Real.hasDerivAt_sin t).const_mul (n 1))
    convert h using 1
    ring
  have hf1_zero : ∀ t ∈ J, f1 t = 0 := by
    intro t ht
    have hev : f0 =ᶠ[nhds t] fun _ => c0 :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨J, hJ.mem_nhds ht, hJconst⟩
    have h0 : HasDerivAt f0 0 t := (hasDerivAt_const t c0).congr_of_eventuallyEq hev
    exact (hf0 t).unique h0
  have hf2_zero : ∀ t ∈ J, f2 t = 0 := by
    intro t ht
    have hev : f1 =ᶠ[nhds t] fun _ => 0 :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨J, hJ.mem_nhds ht, hf1_zero⟩
    have h0 : HasDerivAt f1 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    exact (hf1 t).unique h0
  obtain ⟨t0, ht0⟩ := hJne
  have hf3_zero : f3 t0 = 0 := by
    have hev : f2 =ᶠ[nhds t0] fun _ => 0 :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨J, hJ.mem_nhds ht0, hf2_zero⟩
    have h0 : HasDerivAt f2 0 t0 := (hasDerivAt_const t0 (0 : ℝ)).congr_of_eventuallyEq hev
    exact (hf2 t0).unique h0
  have h1 := hf1_zero t0 ht0
  have h2 := hf2_zero t0 ht0
  have h3 := hf3_zero
  simp only [f1, f2, f3] at h1 h2 h3
  have hsc := Real.sin_sq_add_cos_sq t0
  have hn0 : n 0 = 0 := by
    have : n 0 * (Real.sin t0 ^ 2 + Real.cos t0 ^ 2) =
        Real.sin t0 * (n 0 * Real.sin t0 - n 1 * Real.cos t0) -
        Real.cos t0 * (-n 0 * Real.cos t0 - n 1 * Real.sin t0) := by ring
    rw [hsc, mul_one, h3, h2] at this
    linarith
  have hn1 : n 1 = 0 := by
    have : n 1 * (Real.sin t0 ^ 2 + Real.cos t0 ^ 2) =
        -Real.cos t0 * (n 0 * Real.sin t0 - n 1 * Real.cos t0) -
        Real.sin t0 * (-n 0 * Real.cos t0 - n 1 * Real.sin t0) := by ring
    rw [hsc, mul_one, h3, h2] at this
    linarith
  have hn2 : n 2 = 0 := by
    rw [hn0, hn1] at h1; linarith
  ext i
  fin_cases i
  · exact hn0
  · exact hn1
  · exact hn2

private lemma isRibbon_ruling (c : ℝ) : IsRibbon (1 / 4) (1 / 2) helix (ruling c) where
  smooth := contDiff_ruling c
  embedded := embedded_ruling c
  compact := by
    have hcont : Continuous (parametrization helix (ruling c)) :=
      (contDiff_helix.continuous.comp continuous_fst).add
        (continuous_snd.smul ((contDiff_ruling c).continuous.comp continuous_fst))
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  regular := by
    intro t _ s hs
    rintro ⟨a, ha⟩
    rw [deriv_helix, deriv_ruling] at ha
    have hd := congrArg (dot (helix' t)) ha
    simp only [dot_add, dot_smul, dot_helix'_self, dot_helix'_ruling, mul_zero] at hd
    have hpos := factor_pos c t s hs
    linarith
  transverse := by
    intro t _
    rw [spanSq, deriv_helix, dot_ruling_self, dot_helix'_ruling]
    norm_num
  constantWidth := by
    intro t _
    rw [spanSq, deriv_helix, dot_ruling_self, dot_helix'_ruling]
    norm_num
  flat := by
    intro t _
    rw [deriv_helix, deriv_ruling]
    simp only [triple, Pi.smul_apply, smul_eq_mul]
    ring
  nonplanar := nonplanar_ruling c

private lemma surfaces_ne :
    surface (1 / 4) helix (ruling 0) ≠ surface (1 / 4) helix (ruling (Real.pi / 2)) := by
  intro heq
  have hmem : parametrization helix (ruling 0) (0, 1) ∈
      surface (1 / 4) helix (ruling (Real.pi / 2)) := by
    rw [← heq]
    exact ⟨(0, 1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  rcases hmem with ⟨⟨t, s⟩, ⟨ht, hs⟩, hpt⟩
  have h0 := congrFun hpt 0
  simp only [parametrization, Pi.add_apply, Pi.smul_apply, smul_eq_mul, helix, ruling, phi,
    Matrix.cons_val_zero, neg_zero, zero_div, add_zero, Real.cos_zero, Real.sin_zero,
    mul_one, mul_zero, one_mul] at h0
  have hcos_phi : Real.cos (-t / sq2 + Real.pi / 2) = Real.sin (t / sq2) := by
    rw [Real.cos_add_pi_div_two, show -t / sq2 = -(t / sq2) by ring, Real.sin_neg, neg_neg]
  have hsin_phi : Real.sin (-t / sq2 + Real.pi / 2) = Real.cos (t / sq2) := by
    rw [Real.sin_add_pi_div_two, show -t / sq2 = -(t / sq2) by ring, Real.cos_neg]
  rw [hcos_phi, hsin_phi] at h0
  have hst : |Real.sin t| ≤ 1 / 4 := by
    calc |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
    _ = t := abs_of_nonneg ht.1
    _ ≤ 1 / 4 := ht.2
  have hst2 : |Real.sin (t / sq2)| ≤ 1 / 4 := by
    calc |Real.sin (t / sq2)| ≤ |t / sq2| := Real.abs_sin_le_abs
    _ = t / sq2 := abs_of_nonneg (div_nonneg ht.1 sq2_pos.le)
    _ ≤ t := div_le_self ht.1 one_le_sq2
    _ ≤ 1 / 4 := ht.2
  have hcos_lb : 31 / 32 ≤ Real.cos t := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    nlinarith [ht.1, ht.2]
  have hterm : |s * (1 / 2 * (-Real.sin (t / sq2) * Real.cos t +
      Real.cos (t / sq2) * Real.sin t / sq2))| ≤ 1 / 4 := by
    have hA : |-Real.sin (t / sq2) * Real.cos t| ≤ 1 / 4 := by
      rw [abs_mul, abs_neg]
      nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.sin (t / sq2)),
        abs_nonneg (Real.cos t)]
    have hB : |Real.cos (t / sq2) * Real.sin t / sq2| ≤ 1 / 4 := by
      rw [abs_div, abs_mul, abs_of_pos sq2_pos]
      calc |Real.cos (t / sq2)| * |Real.sin t| / sq2
          ≤ |Real.cos (t / sq2)| * |Real.sin t| :=
            div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) one_le_sq2
        _ ≤ 1 * (1 / 4) := by
            nlinarith [Real.abs_cos_le_one (t / sq2), abs_nonneg (Real.sin t)]
        _ = 1 / 4 := by norm_num
    have hsum : |-Real.sin (t / sq2) * Real.cos t +
        Real.cos (t / sq2) * Real.sin t / sq2| ≤ 1 / 2 := by
      linarith [abs_add_le (-Real.sin (t / sq2) * Real.cos t)
        (Real.cos (t / sq2) * Real.sin t / sq2)]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsabs : |s| ≤ 1 := abs_le.2 hs
    nlinarith [abs_nonneg s, abs_nonneg (-Real.sin (t / sq2) * Real.cos t +
      Real.cos (t / sq2) * Real.sin t / sq2)]
  have hge := (abs_le.1 hterm).1
  linarith

end OMA.S_arxiv_2104_12382

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_12382.main) := by
  intro H
  have hEq := H (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    OMA.S_arxiv_2104_12382.helix (fun _ => Real.pi / 2)
    OMA.S_arxiv_2104_12382.contDiff_helix
    (fun t _ h => by
      have h2 := congrFun h 2
      rw [OMA.S_arxiv_2104_12382.deriv_helix] at h2
      simp [OMA.S_arxiv_2104_12382.helix'] at h2)
    (fun _ _ => ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩)
    (OMA.S_arxiv_2104_12382.ruling 0)
    (OMA.S_arxiv_2104_12382.ruling (Real.pi / 2))
    (OMA.S_arxiv_2104_12382.isRibbon_ruling 0)
    (OMA.S_arxiv_2104_12382.isRibbon_ruling (Real.pi / 2))
    (fun t _ => OMA.S_arxiv_2104_12382.ruling_angle_eq 0 t)
    (fun t _ => OMA.S_arxiv_2104_12382.ruling_angle_eq (Real.pi / 2) t)
  exact OMA.S_arxiv_2104_12382.surfaces_ne hEq
