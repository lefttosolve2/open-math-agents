import OMAStatements.S_mo_482961

open Filter Topology

namespace OMA.Mo482961Proof

private lemma nrm_nonneg {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x : E) : 0 ≤ OMA.S_mo_482961.nrm c x :=
  Real.sqrt_nonneg _

private lemma nrm_sq {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x : E) :
    OMA.S_mo_482961.nrm c x ^ 2 = (c.inner x x).re := by
  unfold OMA.S_mo_482961.nrm
  exact Real.sq_sqrt (c.re_inner_nonneg x)

private lemma c_add_right {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x y z : E) :
    c.inner x (y + z) = c.inner x y + c.inner x z := by
  have h := congr_arg (starRingEnd ℂ) (c.add_left y z x)
  simp only [map_add, c.conj_inner_symm] at h
  exact h

private lemma c_smul_right {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (r : ℂ) (x y : E) :
    c.inner x (r • y) = r * c.inner x y := by
  have h := congr_arg (starRingEnd ℂ) (c.smul_left y x r)
  simp only [map_mul, c.conj_inner_symm, RingHomCompTriple.comp_apply, RingHom.id_apply] at h
  simpa using h

private lemma c_neg_left {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x y : E) :
    c.inner (-x) y = -c.inner x y := by
  have h := c.smul_left x y (-1)
  simpa using h

private lemma c_neg_right {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x y : E) :
    c.inner x (-y) = -c.inner x y := by
  have h := c_smul_right c (-1) x y
  simpa using h

private lemma inner_re_add_sub {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x y : E) :
    4 * (c.inner x y).re =
      OMA.S_mo_482961.nrm c (x + y) ^ 2 - OMA.S_mo_482961.nrm c (x - y) ^ 2 := by
  rw [nrm_sq, nrm_sq]
  have hadd : c.inner (x + y) (x + y) =
      c.inner x x + c.inner x y + c.inner y x + c.inner y y := by
    rw [c.add_left, c_add_right, c_add_right]; ring
  have hsub : c.inner (x - y) (x - y) =
      c.inner x x - c.inner x y - c.inner y x + c.inner y y := by
    rw [sub_eq_add_neg, c.add_left, c_add_right, c_add_right, c_neg_left, c_neg_right,
      c_neg_right, c_neg_left, neg_neg]
    ring
  have hsymm : (c.inner y x).re = (c.inner x y).re := by
    have h := congr_arg Complex.re (c.conj_inner_symm x y)
    simpa using h
  rw [hadd, hsub]
  simp [hsymm]
  ring

private lemma parallelogram {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x y : E) :
    OMA.S_mo_482961.nrm c (x + y) ^ 2 + OMA.S_mo_482961.nrm c (x - y) ^ 2 =
      2 * (OMA.S_mo_482961.nrm c x ^ 2 + OMA.S_mo_482961.nrm c y ^ 2) := by
  rw [nrm_sq, nrm_sq, nrm_sq, nrm_sq]
  have hadd : c.inner (x + y) (x + y) =
      c.inner x x + c.inner x y + c.inner y x + c.inner y y := by
    rw [c.add_left, c_add_right, c_add_right]; ring
  have hsub : c.inner (x - y) (x - y) =
      c.inner x x - c.inner x y - c.inner y x + c.inner y y := by
    rw [sub_eq_add_neg, c.add_left, c_add_right, c_add_right, c_neg_left, c_neg_right,
      c_neg_right, c_neg_left, neg_neg]
    ring
  rw [hadd, hsub]
  simp
  ring

private lemma norm_inner_le_nrm {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (x y : E) :
    ‖c.inner x y‖ ≤ OMA.S_mo_482961.nrm c x * OMA.S_mo_482961.nrm c y := by
  let z : ℂ := c.inner x y
  by_cases hz : z = 0
  · rw [show c.inner x y = 0 from hz, norm_zero]
    exact mul_nonneg (nrm_nonneg c x) (nrm_nonneg c y)
  · let u : ℂ := star z / (‖z‖ : ℂ)
    have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
    have hu_mul : u * z = (‖z‖ : ℂ) := by
      simp only [u, div_mul_eq_mul_div]
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, sq,
        Complex.ofReal_mul, mul_div_cancel_right₀ _ hnorm_ne]
    have hu_norm : star u * u = 1 := by
      simp only [u, Complex.star_def, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply]
      rw [div_mul_div_comm, Complex.mul_conj', ← Complex.ofReal_pow, sq,
        Complex.ofReal_mul, div_self (mul_ne_zero hnorm_ne hnorm_ne)]
    have hquad : ∀ t : ℝ, 0 ≤ OMA.S_mo_482961.nrm c x ^ 2 - 2 * t * ‖z‖ +
        t ^ 2 * OMA.S_mo_482961.nrm c y ^ 2 := by
      intro t
      let v : ℂ := (t : ℂ) * u
      have h0 : 0 ≤ (c.inner (x - v • y) (x - v • y)).re := c.re_inner_nonneg _
      have hexp : c.inner (x - v • y) (x - v • y) =
          c.inner x x - v * c.inner x y - star v * c.inner y x +
            (star v * v) * c.inner y y := by
        rw [sub_eq_add_neg, c.add_left, c_add_right, c_add_right, c_neg_left, c_neg_right,
          c_neg_right, c_neg_left, neg_neg, c.smul_left, c_smul_right,
          c.smul_left, c_smul_right]
        simp only [Complex.star_def]
        ring
      have hre1 : (v * c.inner x y).re = t * ‖z‖ := by
        have hvz : v * c.inner x y = ((t * ‖z‖ : ℝ) : ℂ) := by
          simp only [v, z, mul_assoc, hu_mul, Complex.ofReal_mul]
        rw [hvz, Complex.ofReal_re]
      have hre2 : (star v * c.inner y x).re = t * ‖z‖ := by
        have hconj : star v * c.inner y x = star (v * c.inner x y) := by
          rw [← c.conj_inner_symm]
          simp only [Complex.star_def, map_mul]
        rw [hconj, Complex.star_def, Complex.conj_re, hre1]
      have hvv : star v * v = ((t ^ 2 : ℝ) : ℂ) := by
        have hst : star v = (t : ℂ) * star u := by
          simp only [v, Complex.star_def, map_mul, Complex.conj_ofReal]
        calc
          star v * v = ((t : ℂ) * star u) * ((t : ℂ) * u) := by rw [hst]
          _ = ((t : ℂ) * (t : ℂ)) * (star u * u) := by ring
          _ = ((t ^ 2 : ℝ) : ℂ) * 1 := by rw [hu_norm, Complex.ofReal_pow, sq]
          _ = ((t ^ 2 : ℝ) : ℂ) := mul_one _
      rw [hexp] at h0
      simp only [Complex.add_re, Complex.sub_re, hre1, hre2, hvv, Complex.re_ofReal_mul] at h0
      rw [← nrm_sq, ← nrm_sq] at h0
      linarith
    have hsq : ‖z‖ ^ 2 ≤ (OMA.S_mo_482961.nrm c x * OMA.S_mo_482961.nrm c y) ^ 2 := by
      by_cases hy : OMA.S_mo_482961.nrm c y = 0
      · have hlin := hquad ((OMA.S_mo_482961.nrm c x ^ 2 + 1) / (2 * ‖z‖))
        rw [hy] at hlin
        have hcalc : 2 * ((OMA.S_mo_482961.nrm c x ^ 2 + 1) / (2 * ‖z‖)) * ‖z‖ =
            OMA.S_mo_482961.nrm c x ^ 2 + 1 := by
          field_simp [ne_of_gt hnorm_pos]
        rw [hcalc] at hlin
        linarith
      · have hy_pos : 0 < OMA.S_mo_482961.nrm c y ^ 2 := sq_pos_of_ne_zero hy
        have hmin := hquad (‖z‖ / OMA.S_mo_482961.nrm c y ^ 2)
        have hmul := mul_nonneg hmin (le_of_lt hy_pos)
        have hring : (OMA.S_mo_482961.nrm c x ^ 2 -
            2 * (‖z‖ / OMA.S_mo_482961.nrm c y ^ 2) * ‖z‖ +
            (‖z‖ / OMA.S_mo_482961.nrm c y ^ 2) ^ 2 * OMA.S_mo_482961.nrm c y ^ 2) *
            OMA.S_mo_482961.nrm c y ^ 2 =
            (OMA.S_mo_482961.nrm c x * OMA.S_mo_482961.nrm c y) ^ 2 - ‖z‖ ^ 2 := by
          field_simp [ne_of_gt hy_pos]; ring
        rw [hring] at hmul
        linarith
    nlinarith [norm_nonneg z, mul_nonneg (nrm_nonneg c x) (nrm_nonneg c y)]

end OMA.Mo482961Proof

open OMA.S_mo_482961 OMA.Mo482961Proof

theorem OMA.solution : type_of% @OMA.S_mo_482961.main := by
  intro X H c cn k kn ε _hcomp hk hkn hequiv hdiff hε z w
  obtain ⟨a0, b0, ha0, _hb0, h0equiv⟩ := hequiv 0
  have ha0sq : 0 < a0 ^ 2 / 2 := by positivity
  have hev : ∀ᶠ n in atTop, ε n ≤ a0 ^ 2 / 2 := by
    filter_upwards [hε.eventually (gt_mem_nhds ha0sq)] with n hn using le_of_lt hn
  have hlower : ∀ᶠ n in atTop, ∀ x : H, (a0 ^ 2 / 2) * nrm c x ^ 2 ≤ nrm (cn n) x ^ 2 := by
    filter_upwards [hev] with n hn x
    have h1 := (abs_le.mp (hdiff n x)).1
    have h2 : a0 ^ 2 * nrm c x ^ 2 ≤ nrm (cn 0) x ^ 2 := by
      have hle := (h0equiv x).1
      have hnn : 0 ≤ a0 * nrm c x := mul_nonneg (le_of_lt ha0) (nrm_nonneg c x)
      nlinarith [nrm_nonneg (cn 0) x]
    have h3 : ε n * nrm c x ^ 2 ≤ (a0 ^ 2 / 2) * nrm c x ^ 2 :=
      mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    linarith
  let M : ℝ := (2 / a0 ^ 2) * nrm c (k w)
  have hM_nonneg : 0 ≤ M := by positivity [nrm_nonneg c (k w)]
  have hkn_bound : ∀ᶠ n in atTop, nrm c (kn n w) ≤ M := by
    filter_upwards [hlower] with n hn
    have hlow := hn (kn n w)
    have heval : nrm (cn n) (kn n w) ^ 2 = (c.inner (k w) (kn n w)).re := by
      rw [nrm_sq, hkn n w (kn n w), ← hk w (kn n w)]
    have hcs : (c.inner (k w) (kn n w)).re ≤ nrm c (k w) * nrm c (kn n w) :=
      le_trans (Complex.re_le_norm _) (norm_inner_le_nrm c (k w) (kn n w))
    have hineq : (a0 ^ 2 / 2) * nrm c (kn n w) ^ 2 ≤ nrm c (k w) * nrm c (kn n w) := by
      linarith
    by_cases hz : nrm c (kn n w) = 0
    · rw [hz]; exact hM_nonneg
    · have hpos : 0 < nrm c (kn n w) := lt_of_le_of_ne (nrm_nonneg c _) (Ne.symm hz)
      have hmul : (a0 ^ 2 / 2) * nrm c (kn n w) ≤ nrm c (k w) := by
        nlinarith
      have h2 : nrm c (kn n w) ≤ (2 / a0 ^ 2) * nrm c (k w) := by
        have ha0ne : a0 ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ha0)
        calc
          nrm c (kn n w) = (2 / a0 ^ 2) * ((a0 ^ 2 / 2) * nrm c (kn n w)) := by
            field_simp [ha0ne]
          _ ≤ (2 / a0 ^ 2) * nrm c (k w) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      exact h2
  let C : ℝ := (3 * M ^ 2 + 2 * nrm c (kn 0 w) ^ 2) / (2 * a0 ^ 2)
  have hC_nonneg : 0 ≤ C := by positivity [nrm_nonneg c (kn 0 w)]
  have hdn_sq : ∀ᶠ n in atTop, nrm c (kn n w - kn 0 w) ^ 2 ≤ C * |ε n| := by
    filter_upwards [hkn_bound] with n hMn
    let d : H := kn n w - kn 0 w
    have h0low : a0 ^ 2 * nrm c d ^ 2 ≤ nrm (cn 0) d ^ 2 := by
      have hle := (h0equiv d).1
      have hnn : 0 ≤ a0 * nrm c d := mul_nonneg (le_of_lt ha0) (nrm_nonneg c d)
      nlinarith [nrm_nonneg (cn 0) d]
    have hrepr : nrm (cn 0) d ^ 2 =
        ((cn 0).inner (kn n w) d).re - ((cn n).inner (kn n w) d).re := by
      rw [nrm_sq]
      have hlin : (cn 0).inner d d = (cn 0).inner (kn n w) d - (cn 0).inner (kn 0 w) d := by
        simp only [d, sub_eq_add_neg, (cn 0).add_left, c_neg_left]
      rw [hlin, hkn 0 w d, ← hkn n w d]
      simp
    have hpol : |((cn 0).inner (kn n w) d).re - ((cn n).inner (kn n w) d).re| ≤
        (1 / 2) * |ε n| * (nrm c (kn n w) ^ 2 + nrm c d ^ 2) := by
      have hp0 := inner_re_add_sub (cn 0) (kn n w) d
      have hpn := inner_re_add_sub (cn n) (kn n w) d
      have h1 := hdiff n (kn n w + d)
      have h2 := hdiff n (kn n w - d)
      have hpar := parallelogram c (kn n w) d
      have hsub : 4 * (((cn 0).inner (kn n w) d).re - ((cn n).inner (kn n w) d).re) =
          -(nrm (cn n) (kn n w + d) ^ 2 - nrm (cn 0) (kn n w + d) ^ 2) +
           (nrm (cn n) (kn n w - d) ^ 2 - nrm (cn 0) (kn n w - d) ^ 2) := by linarith
      have habs : 4 * |((cn 0).inner (kn n w) d).re - ((cn n).inner (kn n w) d).re| ≤
          |nrm (cn n) (kn n w + d) ^ 2 - nrm (cn 0) (kn n w + d) ^ 2| +
          |nrm (cn n) (kn n w - d) ^ 2 - nrm (cn 0) (kn n w - d) ^ 2| := by
        calc
          4 * |((cn 0).inner (kn n w) d).re - ((cn n).inner (kn n w) d).re|
              = |4 * (((cn 0).inner (kn n w) d).re - ((cn n).inner (kn n w) d).re)| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          _ = |-(nrm (cn n) (kn n w + d) ^ 2 - nrm (cn 0) (kn n w + d) ^ 2) +
                (nrm (cn n) (kn n w - d) ^ 2 - nrm (cn 0) (kn n w - d) ^ 2)| := by rw [hsub]
          _ ≤ |-(nrm (cn n) (kn n w + d) ^ 2 - nrm (cn 0) (kn n w + d) ^ 2)| +
              |nrm (cn n) (kn n w - d) ^ 2 - nrm (cn 0) (kn n w - d) ^ 2| := abs_add_le _ _
          _ = _ := by rw [abs_neg]
      have hε_le : ε n ≤ |ε n| := le_abs_self _
      have hsum_le : ε n * nrm c (kn n w + d) ^ 2 + ε n * nrm c (kn n w - d) ^ 2 ≤
          |ε n| * (2 * (nrm c (kn n w) ^ 2 + nrm c d ^ 2)) := by
        rw [← mul_add, hpar]
        exact mul_le_mul_of_nonneg_right hε_le (by positivity)
      linarith
    have hd_sq_bound : nrm c d ^ 2 ≤ 2 * (nrm c (kn n w) ^ 2 + nrm c (kn 0 w) ^ 2) := by
      have hpar := parallelogram c (kn n w) (kn 0 w)
      have hpos : 0 ≤ nrm c (kn n w + kn 0 w) ^ 2 := sq_nonneg _
      linarith
    have hkn_sq : nrm c (kn n w) ^ 2 ≤ M ^ 2 := by
      nlinarith [nrm_nonneg c (kn n w)]
    have hsum_bound : nrm c (kn n w) ^ 2 + nrm c d ^ 2 ≤ 3 * M ^ 2 + 2 * nrm c (kn 0 w) ^ 2 := by
      linarith
    have hmain_le : a0 ^ 2 * nrm c d ^ 2 ≤ (1 / 2) * |ε n| * (3 * M ^ 2 + 2 * nrm c (kn 0 w) ^ 2) := by
      have h1 := (abs_le.mp hpol).2
      have h2 := mul_le_mul_of_nonneg_left hsum_bound (by positivity : 0 ≤ (1 / 2 : ℝ) * |ε n|)
      linarith
    have ha0sq_pos : 0 < a0 ^ 2 := sq_pos_of_pos ha0
    rw [show C * |ε n| = ((1 / 2) * |ε n| * (3 * M ^ 2 + 2 * nrm c (kn 0 w) ^ 2)) / a0 ^ 2 by
      simp only [C]; ring]
    exact (le_div_iff₀' ha0sq_pos).mpr hmain_le
  have hnorm_tendsto : Tendsto (fun n => ‖((kn n w : H) : X → ℂ) z - ((kn 0 w : H) : X → ℂ) z‖)
      atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n => nrm c (k z) * Real.sqrt (C * |ε n|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => C * |ε n|) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (hε.abs)
      have h2 : Tendsto (fun n => Real.sqrt (C * |ε n|)) atTop (𝓝 0) := by
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp h1
        rw [Real.sqrt_zero] at hcomp
        exact hcomp
      simpa using tendsto_const_nhds.mul h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hdn_sq] with n hn
    have hsub_eq : ((kn n w : H) : X → ℂ) z - ((kn 0 w : H) : X → ℂ) z =
        c.inner (k z) (kn n w - kn 0 w) := by
      rw [hk z (kn n w - kn 0 w)]
      rfl
    rw [hsub_eq]
    have h1 := norm_inner_le_nrm c (k z) (kn n w - kn 0 w)
    have h2 : nrm c (kn n w - kn 0 w) ≤ Real.sqrt (C * |ε n|) := by
      rw [← Real.sqrt_sq (nrm_nonneg c _)]
      exact Real.sqrt_le_sqrt hn
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (nrm_nonneg c (k z)))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto
