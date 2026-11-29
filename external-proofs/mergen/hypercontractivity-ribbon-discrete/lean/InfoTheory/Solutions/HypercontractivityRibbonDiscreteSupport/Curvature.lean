import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace InfoTheory.HypercontractivityRibbonDiscreteSupport

noncomputable def inputGap (p z : ℝ) : ℝ := (1 + z) ^ p - 1 - p * z

noncomputable def outputGap (q ρ z : ℝ) : ℝ := (1 + ρ * z) ^ q - 1 - q * ρ * z

private noncomputable def affineGap (p c t : ℝ) : ℝ := (1 + c * t) ^ p - 1 - p * c * t

private lemma hasDerivAt_affineGap {p c t : ℝ} (hp : 1 ≤ p) :
    HasDerivAt (affineGap p c) (p * c * ((1 + c * t) ^ (p - 1) - 1)) t := by
  have h := ((hasDerivAt_id t).const_mul c).const_add (1 : ℝ)
  have hd := (((h.rpow_const (p := p) (Or.inr hp)).sub (hasDerivAt_const t (1 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (p * c)))
  convert hd using 1
  · rfl
  · simp only [id_eq]
    ring

private lemma hasDerivAt_deriv_affineGap {p c t : ℝ} (hp : 1 ≤ p) (ht : 0 < 1 + c * t) :
    HasDerivAt (deriv (affineGap p c)) (p * (p - 1) * c ^ 2 * (1 + c * t) ^ (p - 2)) t := by
  have h := ((hasDerivAt_id t).const_mul c).const_add (1 : ℝ)
  have hd := ((h.rpow_const (p := p - 1) (Or.inl ht.ne')).sub (hasDerivAt_const t (1 : ℝ))).const_mul (p * c)
  have heq : deriv (affineGap p c) = fun s => p * c * ((1 + c * s) ^ (p - 1) - 1) :=
    funext fun _ => (hasDerivAt_affineGap hp).deriv
  rw [heq]
  convert hd using 1
  · rfl
  · simp only [id_eq]
    rw [show p - 1 - 1 = p - 2 by ring]
    ring

private lemma convex_affineGap {p q ρ L R s : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hL : q / p ≤ L)
    (hcurv : ρ ^ 2 * (q - 1) ≤ p - 1)
    (ht : ∀ t ∈ Set.Ioo 0 R, 0 < 1 + s * t ∧ 0 < 1 + (ρ * s) * t ∧
      (1 + s * t) ^ (2 - p) * (1 + (ρ * s) * t) ^ (q - 2) ≤ 1) :
    ConvexOn ℝ (Set.Icc 0 R) (fun t => L * affineGap p s t - affineGap q (ρ * s) t) := by
  let G := fun t => L * affineGap p s t - affineGap q (ρ * s) t
  have hq := hp.trans_le hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hcont (r c : ℝ) (hr : 0 ≤ r) : Continuous (affineGap r c) := by
    unfold affineGap
    have h_aff : Continuous (fun t : ℝ => 1 + c * t) := by fun_prop
    have h_power : Continuous (fun t : ℝ => (1 + c * t) ^ r) :=
      (Real.continuous_rpow_const hr).comp h_aff
    fun_prop
  have hd (t : ℝ) :
      HasDerivAt G (L * deriv (affineGap p s) t - deriv (affineGap q (ρ * s)) t) t := by
    rw [(hasDerivAt_affineGap (c := s) (t := t) hp.le).deriv,
      (hasDerivAt_affineGap (c := ρ * s) (t := t) hq.le).deriv]
    exact ((hasDerivAt_affineGap hp.le).const_mul L).sub (hasDerivAt_affineGap hq.le)
  have hdd (t : ℝ) (hx : 0 < 1 + s * t) (hy : 0 < 1 + (ρ * s) * t) :
      HasDerivAt (deriv G)
        (L * (p * (p - 1) * s ^ 2 * (1 + s * t) ^ (p - 2)) -
          q * (q - 1) * (ρ * s) ^ 2 * (1 + (ρ * s) * t) ^ (q - 2)) t := by
    rw [show deriv G = fun u => L * deriv (affineGap p s) u - deriv (affineGap q (ρ * s)) u
      from funext fun u => (hd u).deriv]
    exact ((hasDerivAt_deriv_affineGap hp.le hx).const_mul L).sub
      (hasDerivAt_deriv_affineGap hq.le hy)
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact (((hcont p s hp0.le).const_mul L).sub (hcont q (ρ * s) hq0.le)).continuousOn
  · intro t _
    exact (hd t).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t hm
    obtain ⟨hx, hy, _⟩ := ht t hm
    exact (hdd t hx hy).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t hm
    obtain ⟨hx, hy, hxy⟩ := ht t hm
    change 0 ≤ deriv (deriv G) t
    rw [(hdd t hx hy).deriv]
    have hpow : (1 + (ρ * s) * t) ^ (q - 2) ≤ (1 + s * t) ^ (p - 2) := by
      have hpneg : 2 - p = -(p - 2) := by ring
      rw [hpneg, Real.rpow_neg hx.le, inv_mul_eq_div] at hxy
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp hxy |>.trans_eq (one_mul _)
    have hcoef : q * ((q - 1) * ρ ^ 2) ≤ L * (p * (p - 1)) := by
      have hLp : q ≤ L * p := (div_le_iff₀ hp0).mp hL
      calc
        q * ((q - 1) * ρ ^ 2) ≤ q * (p - 1) := by
          apply mul_le_mul_of_nonneg_left _ hq0.le
          rwa [mul_comm]
        _ ≤ (L * p) * (p - 1) := mul_le_mul_of_nonneg_right hLp (by linarith)
        _ = L * (p * (p - 1)) := by ring
    have hc := mul_le_mul_of_nonneg_right hcoef (sq_nonneg s)
    have hn : 0 ≤ q * (q - 1) * (ρ * s) ^ 2 := by
      exact mul_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr hq.le)) (sq_nonneg _)
    apply sub_nonneg.mpr
    calc
      q * (q - 1) * (ρ * s) ^ 2 * (1 + (ρ * s) * t) ^ (q - 2)
        ≤ q * (q - 1) * (ρ * s) ^ 2 * (1 + s * t) ^ (p - 2) :=
          mul_le_mul_of_nonneg_left hpow hn
      _ = q * ((q - 1) * ρ ^ 2) * s ^ 2 * (1 + s * t) ^ (p - 2) := by ring
      _ ≤ L * (p * (p - 1)) * s ^ 2 * (1 + s * t) ^ (p - 2) :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx.le _)
      _ = L * (p * (p - 1) * s ^ 2 * (1 + s * t) ^ (p - 2)) := by ring

private lemma product_le_one {x y a b : ℝ}
    (hy : 0 < y) (ha : x ^ a ≤ 1) (hb : y ^ b ≤ 1) :
    x ^ a * y ^ b ≤ 1 := by
  calc
    _ ≤ 1 * (y ^ b) := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hy.le _)
    _ ≤ 1 := by simpa only [one_mul] using hb

private lemma product_rpow_le_one_log {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * (x - 1) + b * (y - 1) ≤ 0) : x ^ a * y ^ b ≤ 1 := by
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add, Real.exp_le_one_iff]
  linarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hx) ha,
    mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hy) hb]

/-- The centered power defect is convex on at least one side of the mean. -/
theorem one_sided_convex {p q M ρ L : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hM : 1 ≤ M)
    (hl : -1 / M ≤ ρ) (hu : ρ ≤ 1) (hcurv : ρ ^ 2 * (q - 1) ≤ p - 1)
    (hL : q / p ≤ L) (hd : ρ ≤ 0 ∨ p ≤ 2) :
    ConvexOn ℝ (Set.Icc 0 M) (fun t => L * inputGap p t - outputGap q ρ t) ∨
      ConvexOn ℝ (Set.Icc 0 1) (fun t => L * inputGap p (-t) - outputGap q ρ (-t)) := by
  have hM0 : 0 < M := by linarith
  have hpos (t : ℝ) (ht : t ∈ Set.Ioo 0 M) : 0 < 1 + ρ * t := by
    have ht0 := ht.1
    have htM := ht.2
    have hρ : -1 ≤ ρ * M := (div_le_iff₀ hM0).mp hl
    by_cases hρ0 : 0 ≤ ρ
    · nlinarith [mul_nonneg hρ0 ht0.le]
    · nlinarith [mul_pos_of_neg_of_neg (lt_of_not_ge hρ0) (sub_neg.mpr htM)]
  have hneg (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : 0 < 1 + ρ * (-t) := by
    have ht0 := ht.1
    have ht1 := ht.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) ht0.le]
  have hplus (hb : ∀ t ∈ Set.Ioo 0 M, (1 + t) ^ (2 - p) * (1 + ρ * t) ^ (q - 2) ≤ 1) :
      ConvexOn ℝ (Set.Icc 0 M) (fun t => L * inputGap p t - outputGap q ρ t) := by
    have h' := convex_affineGap (s := 1) hp hpq hL hcurv
      (R := M) (fun t ht => by
        simp only [one_mul, mul_one]
        exact ⟨by linarith [ht.1], hpos t ht, hb t ht⟩)
    simpa only [affineGap, inputGap, outputGap, one_mul, mul_one] using h'
  have hminus (hb : ∀ t ∈ Set.Ioo 0 1, (1 + -t) ^ (2 - p) * (1 + ρ * (-t)) ^ (q - 2) ≤ 1) :
      ConvexOn ℝ (Set.Icc 0 1) (fun t => L * inputGap p (-t) - outputGap q ρ (-t)) := by
    have h' := convex_affineGap (s := -1) hp hpq hL hcurv
      (R := 1) (fun t ht => by
        simp only [neg_mul, one_mul, mul_neg, mul_one]
        exact ⟨by linarith [ht.2], by simpa only [mul_neg] using hneg t ht,
          by simpa only [mul_neg] using hb t ht⟩)
    simpa only [affineGap, inputGap, outputGap, neg_mul, one_mul, mul_neg, mul_one] using h'
  by_cases hρ0 : ρ = 0
  · subst ρ
    by_cases hP : p ≤ 2
    · right
      apply hminus
      intro t ht
      have hx : 0 < 1 + -t := by linarith [ht.2]
      simpa using Real.rpow_le_one hx.le (by linarith [ht.1]) (sub_nonneg.mpr hP)
    · left
      apply hplus
      intro t ht
      simpa using Real.rpow_le_one_of_one_le_of_nonpos
        (x := 1 + t) (by linarith [ht.1]) (show 2 - p ≤ 0 by linarith)
  by_cases hρ : 0 ≤ ρ
  · have hP : p ≤ 2 := hd.resolve_left (not_le.mpr (lt_of_le_of_ne hρ (Ne.symm hρ0)))
    right
    apply hminus
    intro t ht
    have hx : 0 < 1 + -t := by linarith [ht.2]
    have hy := hneg t ht
    have hxy : 1 + -t ≤ 1 + ρ * (-t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) ht.1.le]
    have hy1 : 1 + ρ * (-t) ≤ 1 := by nlinarith [mul_nonneg hρ ht.1.le]
    by_cases hQ : 2 ≤ q
    · exact product_le_one hy
        (Real.rpow_le_one hx.le (by linarith [ht.1]) (sub_nonneg.mpr hP))
        (Real.rpow_le_one hy.le hy1 (sub_nonneg.mpr hQ))
    · calc
        _ ≤ (1 + -t) ^ (2 - p) * (1 + -t) ^ (q - 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))
            (Real.rpow_nonneg hx.le _)
        _ = (1 + -t) ^ (q - p) := by rw [← Real.rpow_add hx]; congr 1; ring
        _ ≤ 1 := Real.rpow_le_one hx.le (by linarith [ht.1]) (sub_nonneg.mpr hpq)
  · have hρ' : ρ ≤ 0 := le_of_not_ge hρ
    by_cases hQ : q ≤ 2
    · right
      apply hminus
      intro t ht
      have hx : 0 < 1 + -t := by linarith [ht.2]
      have hy := hneg t ht
      exact product_le_one hy
        (Real.rpow_le_one hx.le (by linarith [ht.1]) (by linarith))
        (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hρ' ht.1.le])
          (sub_nonpos.mpr hQ))
    · by_cases hP : 2 ≤ p
      · left
        apply hplus
        intro t ht
        have hy := hpos t ht
        exact product_le_one hy
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (sub_nonpos.mpr hP))
          (Real.rpow_le_one hy.le (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hρ' ht.1.le])
            (by linarith))
      · by_cases hs : 2 - p + ρ * (q - 2) ≤ 0
        · left
          apply hplus
          intro t ht
          have hx : 0 < 1 + t := by linarith [ht.1]
          apply product_rpow_le_one_log hx (hpos t ht) (by linarith) (by linarith)
          convert mul_nonpos_of_nonpos_of_nonneg hs ht.1.le using 1
          ring
        · right
          apply hminus
          intro t ht
          have hx : 0 < 1 + -t := by linarith [ht.2]
          apply product_rpow_le_one_log hx (hneg t ht) (by linarith) (by linarith)
          convert mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge hs) (neg_nonpos.mpr ht.1.le)
            using 1
          ring

end InfoTheory.HypercontractivityRibbonDiscreteSupport
