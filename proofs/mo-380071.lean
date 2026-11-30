import OMAStatements.S_mo_380071
import Mathlib

namespace OMA.S_mo_380071.Proof

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def mkVec (a b : ℝ) : E2 :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

@[simp]
private lemma mkVec_zero (a b : ℝ) : mkVec a b 0 = a := by
  simp [mkVec]

@[simp]
private lemma mkVec_one (a b : ℝ) : mkVec a b 1 = b := by
  simp [mkVec]

private lemma sq_norm_eq (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private def phi (x : E2) : ℝ :=
  -2 * x 0 - (x 0) ^ 2 + (x 1) ^ 2 - (x 1) ^ 4

private noncomputable def psi (x : E2) : ℝ :=
  (x 1) ^ 2 / (1 + (x 1) ^ 2)

private noncomputable def fTheta (θ : ℝ) (x : E2) : ℝ :=
  phi x + θ * psi x

private lemma fTheta_zero : fTheta 0 = phi := by
  ext x
  simp [fTheta]

private noncomputable def x0 : E2 := mkVec 1 0

private lemma contDiff_coord (i : Fin 2) : ContDiff ℝ 1 (fun x : E2 => x i) := by
  change ContDiff ℝ 1 (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_phi : ContDiff ℝ 1 phi := by
  unfold phi
  have h0 := contDiff_coord 0
  have h1 := contDiff_coord 1
  exact ((((contDiff_const.mul h0).sub (h0.pow 2)).add (h1.pow 2)).sub (h1.pow 4))

private lemma contDiff_psi : ContDiff ℝ 1 psi := by
  unfold psi
  have h1 := contDiff_coord 1
  refine (h1.pow 2).div (contDiff_const.add (h1.pow 2)) ?_
  intro x
  positivity

private lemma contDiff_fTheta (θ : ℝ) : ContDiff ℝ 1 (fTheta θ) :=
  contDiff_phi.add (contDiff_const.mul contDiff_psi)

private lemma hasFDerivAt_phi (x : E2) :
    HasFDerivAt phi
      ((-2 - 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (2 * x 1 - 4 * (x 1) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  unfold phi
  have h0 : HasFDerivAt (fun y : E2 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E2 => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have ha : HasFDerivAt (fun y : E2 => -2 * y 0)
      ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := h0.const_mul (-2)
  have hb : HasFDerivAt (fun y : E2 => (y 0) ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    simpa [pow_one, mul_comm] using h0.pow 2
  have hc : HasFDerivAt (fun y : E2 => (y 1) ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    simpa [pow_one, mul_comm] using h1.pow 2
  have hd : HasFDerivAt (fun y : E2 => (y 1) ^ 4)
      ((4 * (x 1) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    simpa [mul_comm] using h1.pow 4
  have hcomb := ((ha.sub hb).add hc).sub hd
  have hfun : ((((fun y : E2 => -2 * y 0) - fun y : E2 => (y 0) ^ 2) +
      fun y : E2 => (y 1) ^ 2) - fun y : E2 => (y 1) ^ 4) = phi := rfl
  have hder :
      (((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) -
        (4 * (x 1) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
      (-2 - 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 1 - 4 * (x 1) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    ext v
    simp [smul_eq_mul]
    ring
  rw [hfun, hder] at hcomb
  exact hcomb

private lemma hasFDerivAt_psi (x : E2) :
    HasFDerivAt psi
      ((2 * x 1 / (1 + (x 1) ^ 2) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have h1 : HasFDerivAt (fun y : E2 => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ => t ^ 2 / (1 + t ^ 2))
      (2 * x 1 / (1 + (x 1) ^ 2) ^ 2) (x 1) := by
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
      simpa [pow_one] using hasDerivAt_pow 2 (x 1)
    have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x 1) (x 1) := by
      have h := (hasDerivAt_const (x 1) (1 : ℝ)).add hnum
      rw [zero_add] at h
      exact h
    have hne : 1 + (x 1) ^ 2 ≠ 0 := by positivity
    have hq := hnum.div hden hne
    have hval : (2 * x 1 * (1 + (x 1) ^ 2) - (x 1) ^ 2 * (2 * x 1)) / (1 + (x 1) ^ 2) ^ 2 =
        2 * x 1 / (1 + (x 1) ^ 2) ^ 2 := by
      field_simp [hne]
      ring
    rw [hval] at hq
    exact hq
  exact hg.comp_hasFDerivAt x h1

private lemma hasFDerivAt_fTheta (θ : ℝ) (x : E2) :
    HasFDerivAt (fTheta θ)
      ((-2 - 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (2 * x 1 - 4 * (x 1) ^ 3 + θ * (2 * x 1 / (1 + (x 1) ^ 2) ^ 2)) •
         EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hcomb := (hasFDerivAt_phi x).add ((hasFDerivAt_psi x).const_mul θ)
  have hfun : (phi + fun y => θ * psi y) = fTheta θ := rfl
  have hder :
      ((-2 - 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 1 - 4 * (x 1) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
        θ • ((2 * x 1 / (1 + (x 1) ^ 2) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
      (-2 - 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 1 - 4 * (x 1) ^ 3 + θ * (2 * x 1 / (1 + (x 1) ^ 2) ^ 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    ext v
    simp [smul_eq_mul]
    ring
  rw [hfun, hder] at hcomb
  exact hcomb

private lemma fderiv_fTheta_ne_zero {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 4)
    (x : E2) (hx : fTheta θ x = 0) : fderiv ℝ (fTheta θ) x ≠ 0 := by
  intro hzero
  have hf := (hasFDerivAt_fTheta θ x).fderiv
  rw [hzero] at hf
  have h0 : (-2 - 2 * x 0 : ℝ) = 0 := by
    have := congr_arg (fun L : E2 →L[ℝ] ℝ => L (mkVec 1 0)) hf.symm
    simpa using this
  have h1 : 2 * x 1 - 4 * (x 1) ^ 3 + θ * (2 * x 1 / (1 + (x 1) ^ 2) ^ 2) = 0 := by
    have := congr_arg (fun L : E2 →L[ℝ] ℝ => L (mkVec 0 1)) hf.symm
    simpa using this
  have ha : x 0 = -1 := by linarith
  by_cases hb : x 1 = 0
  · simp only [fTheta, phi, psi, ha, hb] at hx
    norm_num at hx
  · have hpos : (0 : ℝ) < (1 + (x 1) ^ 2) ^ 2 := by positivity
    have hfac : 2 * x 1 * (1 - 2 * (x 1) ^ 2 + θ / (1 + (x 1) ^ 2) ^ 2) = 0 := by
      have : 2 * x 1 - 4 * (x 1) ^ 3 + θ * (2 * x 1 / (1 + (x 1) ^ 2) ^ 2) =
          2 * x 1 * (1 - 2 * (x 1) ^ 2 + θ / (1 + (x 1) ^ 2) ^ 2) := by ring
      linarith
    have hbr : 1 - 2 * (x 1) ^ 2 + θ / (1 + (x 1) ^ 2) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hfac with h2 | h3
      · exfalso; exact hb (by linarith)
      · exact h3
    have hq_nonneg : 0 ≤ θ / (1 + (x 1) ^ 2) ^ 2 := by positivity
    have hden_ge : (1 : ℝ) ≤ (1 + (x 1) ^ 2) ^ 2 := by nlinarith
    have hq_le : θ / (1 + (x 1) ^ 2) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hpos]
      nlinarith
    have hb2_ge : 1 / 2 ≤ (x 1) ^ 2 := by linarith
    have hb2_le : (x 1) ^ 2 ≤ 5 / 8 := by linarith
    have hpsi_nonneg : 0 ≤ θ * psi x := by
      unfold psi; positivity
    have hphi_val : phi x = 1 + (x 1) ^ 2 - (x 1) ^ 4 := by
      unfold phi; rw [ha]; ring
    have hphi_pos : 0 < phi x := by
      rw [hphi_val]
      nlinarith
    unfold fTheta at hx
    linarith

private lemma zero_set_eq_frontier {f : E2 → ℝ} (hf : ContDiff ℝ 1 f)
    (hgrad : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0) :
    f ⁻¹' {0} = frontier (OMA.S_mo_380071.omega f) := by
  have hcont : Continuous f := hf.continuous
  have hopen : IsOpen (OMA.S_mo_380071.omega f) := isOpen_lt continuous_const hcont
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, frontier, Set.mem_sdiff,
    hopen.interior_eq]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      have hne : fderiv ℝ f x ≠ 0 := hgrad x hx
      have ⟨v, hv⟩ : ∃ v : E2, 0 < fderiv ℝ f x v := by
        by_contra hall
        push Not at hall
        apply hne
        ext w
        have h1 := hall w
        have h2 := hall (-w)
        simp only [map_neg, neg_nonpos] at h2
        exact le_antisymm h1 h2
      have hdiff : HasFDerivAt f (fderiv ℝ f x) x :=
        (hf.differentiable (by simp) x).hasFDerivAt
      have hg : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
        have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
        have hdiff0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hdiff
        exact hdiff0.comp_hasDerivAt 0 hline
      have hlim := hg.tendsto_slope_zero_right
      have h0 : f (x + (0 : ℝ) • v) = 0 := by simpa using hx
      have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < (f (x + t • v) - f (x + (0 : ℝ) • v)) / t := by
        have := hlim.eventually (lt_mem_nhds hv)
        filter_upwards [this] with t ht
        simpa [slope_def_field, div_eq_inv_mul] using ht
      have hsmall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t * ‖v‖ < ε := by
        have hcont_t : Continuous (fun t : ℝ => t * ‖v‖) := continuous_id.mul continuous_const
        have hlt : (0 : ℝ) * ‖v‖ < ε := by simpa using hε
        exact (hcont_t.continuousAt.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
      have hpos_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
      rcases (hev.and (hsmall.and hpos_ev)).exists with ⟨t, ht1, ht2, ht3⟩
      refine ⟨x + t • v, ?_, ?_⟩
      · show 0 < f (x + t • v)
        rw [h0, sub_zero, div_pos_iff_of_pos_right ht3] at ht1
        exact ht1
      · rw [dist_eq_norm, show x - (x + t • v) = -(t • v) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg ht3.le]
        exact ht2
    · show ¬ (0 < f x)
      linarith
  · rintro ⟨hcl, hnot⟩
    have hle : 0 ≤ f x := by
      have hsub : closure (OMA.S_mo_380071.omega f) ⊆ {y | 0 ≤ f y} :=
        closure_minimal (fun y (hy : 0 < f y) => show 0 ≤ f y from le_of_lt hy)
          (isClosed_le continuous_const hcont)
      exact hsub hcl
    have hge : ¬ (0 < f x) := hnot
    linarith

private lemma isBounded_omega_phi : Bornology.IsBounded (OMA.S_mo_380071.omega phi) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E2)]
  refine ⟨4, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hphi : 0 < -2 * x 0 - (x 0) ^ 2 + (x 1) ^ 2 - (x 1) ^ 4 := hx
  have hsq : (x 0 + 1) ^ 2 + ((x 1) ^ 2 - 1 / 2) ^ 2 < 5 / 4 := by nlinarith
  have hx0 : (x 0 + 1) ^ 2 < 5 / 4 := by nlinarith [sq_nonneg ((x 1) ^ 2 - 1 / 2)]
  have hx1 : ((x 1) ^ 2 - 1 / 2) ^ 2 < 5 / 4 := by nlinarith [sq_nonneg (x 0 + 1)]
  have ha : (x 0) ^ 2 < 9 := by nlinarith
  have hb : (x 1) ^ 2 < 4 := by nlinarith
  have hnorm2 : ‖x‖ ^ 2 ≤ 16 := by
    rw [sq_norm_eq]; linarith
  nlinarith [norm_nonneg x]

private lemma norm_sq_sub_x0 (x : E2) :
    ‖x0 - x‖ ^ 2 = 1 + 2 * (x 0) ^ 2 + (x 1) ^ 4 + phi x := by
  rw [sq_norm_eq]
  simp only [PiLp.sub_apply, x0, mkVec_zero, mkVec_one, phi]
  ring

private lemma x0_not_mem_closure_fTheta (θ : ℝ) :
    x0 ∉ closure (OMA.S_mo_380071.omega (fTheta θ)) := by
  intro hcl
  have hsub : closure (OMA.S_mo_380071.omega (fTheta θ)) ⊆ {y | 0 ≤ fTheta θ y} :=
    closure_minimal (fun y (hy : 0 < fTheta θ y) => show 0 ≤ fTheta θ y from le_of_lt hy)
      (isClosed_le continuous_const (contDiff_fTheta θ).continuous)
  have h0 : 0 ≤ fTheta θ x0 := hsub hcl
  simp only [fTheta, phi, psi, x0, mkVec_zero, mkVec_one] at h0
  norm_num at h0

private lemma signedDist_fTheta_x0 {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 4) :
    OMA.S_mo_380071.signedDist (fTheta θ) x0 = Metric.infDist x0 (fTheta θ ⁻¹' {0}) := by
  have hnotcl := x0_not_mem_closure_fTheta θ
  have hnotom : x0 ∉ OMA.S_mo_380071.omega (fTheta θ) :=
    fun h => hnotcl (subset_closure h)
  have hnotfr : x0 ∉ frontier (OMA.S_mo_380071.omega (fTheta θ)) :=
    fun h => hnotcl h.1
  rw [OMA.S_mo_380071.signedDist, if_neg hnotom, if_neg hnotfr,
    ← zero_set_eq_frontier (contDiff_fTheta θ) (fderiv_fTheta_ne_zero hθ0 hθ1)]

private lemma frontier_phi_eq : phi ⁻¹' {0} = frontier (OMA.S_mo_380071.omega phi) := by
  have h := zero_set_eq_frontier (contDiff_fTheta 0) (fderiv_fTheta_ne_zero le_rfl (by norm_num))
  rwa [fTheta_zero] at h

private lemma infDist_phi_x0 : Metric.infDist x0 (frontier (OMA.S_mo_380071.omega phi)) = 1 := by
  rw [← frontier_phi_eq]
  have h0mem : (0 : E2) ∈ phi ⁻¹' {0} := by
    simp [phi]
  have hnorm0 : ‖x0 - (0 : E2)‖ = 1 := by
    have hsq : ‖x0 - (0 : E2)‖ ^ 2 = 1 := by
      rw [norm_sq_sub_x0]; simp [phi]
    nlinarith [norm_nonneg (x0 - (0 : E2))]
  apply le_antisymm
  · calc Metric.infDist x0 (phi ⁻¹' {0}) ≤ dist x0 (0 : E2) := Metric.infDist_le_dist_of_mem h0mem
      _ = ‖x0 - (0 : E2)‖ := dist_eq_norm x0 0
      _ = 1 := hnorm0
  · rw [Metric.le_infDist ⟨0, h0mem⟩]
    intro y hy
    rw [dist_eq_norm]
    have hsq : ‖x0 - y‖ ^ 2 = 1 + 2 * (y 0) ^ 2 + (y 1) ^ 4 := by
      rw [norm_sq_sub_x0]
      have : phi y = 0 := hy
      linarith
    have hge : 1 ≤ ‖x0 - y‖ ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg ((y 1) ^ 2)]
    nlinarith [norm_nonneg (x0 - y)]

private lemma unique_minimizer_phi :
    ∃! y₀, y₀ ∈ frontier (OMA.S_mo_380071.omega phi) ∧
      ‖x0 - y₀‖ = Metric.infDist x0 (frontier (OMA.S_mo_380071.omega phi)) := by
  refine ⟨0, ⟨?_, ?_⟩, ?_⟩
  · rw [← frontier_phi_eq]; simp [phi]
  · rw [infDist_phi_x0]
    have hsq : ‖x0 - (0 : E2)‖ ^ 2 = 1 := by rw [norm_sq_sub_x0]; simp [phi]
    nlinarith [norm_nonneg (x0 - (0 : E2))]
  · rintro y ⟨hy, hdist⟩
    rw [infDist_phi_x0] at hdist
    rw [← frontier_phi_eq] at hy
    have hphi0 : phi y = 0 := hy
    have hsq : 1 + 2 * (y 0) ^ 2 + (y 1) ^ 4 = 1 := by
      have := norm_sq_sub_x0 y
      rw [hdist, hphi0] at this
      linarith
    have hy0 : y 0 = 0 := by nlinarith [sq_nonneg ((y 1) ^ 2)]
    have hy1 : y 1 = 0 := by
      have h4 : ((y 1) ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (y 0)]
      have h2 : (y 1) ^ 2 = 0 := by nlinarith
      nlinarith
    ext i
    fin_cases i
    · simpa using hy0
    · simpa using hy1

private lemma witness_point {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 4) :
    ∃ z : E2, fTheta θ z = 0 ∧ ‖x0 - z‖ ^ 2 ≤ 1 - θ ^ 2 / 10 := by
  set v : ℝ := Real.sqrt (θ / 3)
  have hv2 : v ^ 2 = θ / 3 := Real.sq_sqrt (by linarith)
  set c : ℝ := v ^ 2 - v ^ 4 + θ * (v ^ 2 / (1 + v ^ 2))
  have hc_pos : 0 < c := by
    have h1 : 0 < v ^ 2 - v ^ 4 := by
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2]
      nlinarith
    have h2 : 0 ≤ θ * (v ^ 2 / (1 + v ^ 2)) := by positivity
    linarith
  set u : ℝ := Real.sqrt (1 + c) - 1
  have hz_zero : fTheta θ (mkVec u v) = 0 := by
    have hu1 : (u + 1) ^ 2 = 1 + c := by
      simp only [u, sub_add_cancel]
      exact Real.sq_sqrt (by linarith)
    simp only [fTheta, phi, psi, mkVec_zero, mkVec_one]
    have : -2 * u - u ^ 2 + v ^ 2 - v ^ 4 + θ * (v ^ 2 / (1 + v ^ 2)) =
        1 + c - (u + 1) ^ 2 := by
      simp only [c]; ring
    linarith
  refine ⟨mkVec u v, hz_zero, ?_⟩
  have hu_nonneg : 0 ≤ u := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + c) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + c) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hu_le : u ≤ c / 2 := by
    have hsq : Real.sqrt (1 + c) ≤ 1 + c / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    linarith
  have hc_le : c ≤ 5 / 12 * θ := by
    have hfrac : v ^ 2 / (1 + v ^ 2) ≤ v ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg v]
    have hv4 : v ^ 4 = (v ^ 2) ^ 2 := by ring
    have : c ≤ v ^ 2 + θ * v ^ 2 := by
      simp only [c]; nlinarith [sq_nonneg (v ^ 2)]
    rw [hv2] at this
    nlinarith
  have hu2_le : 2 * u ^ 2 ≤ 25 / 288 * θ ^ 2 := by
    have h1 : u ^ 2 ≤ (c / 2) ^ 2 := by nlinarith
    have h2 : c ^ 2 ≤ (5 / 12 * θ) ^ 2 := by nlinarith
    nlinarith
  have hfrac_ge : 4 / 13 * θ ^ 2 ≤ θ * (v ^ 2 / (1 + v ^ 2)) := by
    have hden_pos : (0 : ℝ) < 1 + v ^ 2 := by positivity
    have hden_le : 1 + v ^ 2 ≤ 13 / 12 := by rw [hv2]; linarith
    have h1 : v ^ 2 / (13 / 12) ≤ v ^ 2 / (1 + v ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg v) hden_pos hden_le
    have h2 : θ * (v ^ 2 / (13 / 12)) ≤ θ * (v ^ 2 / (1 + v ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 hθ0.le
    have h3 : θ * (v ^ 2 / (13 / 12)) = 4 / 13 * θ ^ 2 := by
      rw [hv2]; ring
    linarith
  have hnorm : ‖x0 - mkVec u v‖ ^ 2 = 1 + 2 * u ^ 2 + v ^ 4 - θ * (v ^ 2 / (1 + v ^ 2)) := by
    have hphi_eq : phi (mkVec u v) = -(θ * (v ^ 2 / (1 + v ^ 2))) := by
      simp only [fTheta, psi, mkVec_one] at hz_zero
      linarith
    rw [norm_sq_sub_x0, hphi_eq]
    simp only [mkVec_zero, mkVec_one]
    ring
  have hv4_eq : v ^ 4 = θ ^ 2 / 9 := by
    calc v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = (θ / 3) ^ 2 := by rw [hv2]
      _ = θ ^ 2 / 9 := by ring
  rw [hnorm, hv4_eq]
  nlinarith

end OMA.S_mo_380071.Proof

theorem OMA.solution : type_of% @OMA.S_mo_380071.main := by
  open OMA.S_mo_380071 OMA.S_mo_380071.Proof in
  intro hmain
  have hne_fr : (frontier (omega phi)).Nonempty := ⟨0, by rw [← frontier_phi_eq]; simp [phi]⟩
  have hgrad_phi : ∀ x ∈ frontier (omega phi), fderiv ℝ phi x ≠ 0 := by
    intro x hx
    rw [← frontier_phi_eq] at hx
    have h := fderiv_fTheta_ne_zero le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 4) x
    rw [fTheta_zero] at h
    exact h hx
  have hpsi_bdd : ∃ M : ℝ, ∀ x : E2, |psi x| < M := by
    refine ⟨1, fun x => ?_⟩
    rw [abs_of_nonneg (by unfold psi; positivity)]
    unfold psi
    rw [div_lt_one (by positivity)]
    linarith
  have hnotcl0 : x0 ∉ closure (omega phi) := by
    have h := x0_not_mem_closure_fTheta 0
    rwa [fTheta_zero] at h
  rcases hmain 2 (by norm_num) phi psi x0 contDiff_phi isBounded_omega_phi hne_fr frontier_phi_eq
    hgrad_phi hnotcl0 unique_minimizer_phi contDiff_psi hpsi_bdd with
    ⟨θ₀, hθ₀_pos, y, hy_mem, _, hy_diff⟩
  have hy0_eq : y 0 = 0 := by
    have h0mem := hy_mem 0 ⟨le_rfl, hθ₀_pos⟩
    rcases h0mem with ⟨hphi0, hdist0⟩
    simp only [zero_mul, add_zero] at hphi0 hdist0
    have hsd : signedDist phi x0 = Metric.infDist x0 (frontier (omega phi)) := by
      have h := signedDist_fTheta_x0 le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [fTheta_zero, frontier_phi_eq] at h
    rw [hsd] at hdist0
    rcases unique_minimizer_phi with ⟨y₀, ⟨hy₀_fr, hy₀_d⟩, huniq⟩
    have h1 := huniq (y 0) ⟨by rw [← frontier_phi_eq]; exact hphi0, hdist0.symm⟩
    have h2 := huniq 0 ⟨by rw [← frontier_phi_eq]; simp [phi], by
      rw [infDist_phi_x0]
      have hsq : ‖x0 - (0 : E2)‖ ^ 2 = 1 := by rw [norm_sq_sub_x0]; simp [phi]
      nlinarith [norm_nonneg (x0 - (0 : E2))]⟩
    exact h1.trans h2.symm
  have hg_diff : DifferentiableWithinAt ℝ (fun θ => y θ 1) (Set.Ico 0 θ₀) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp_differentiableWithinAt 0
      (hy_diff 0 ⟨le_rfl, hθ₀_pos⟩)
  have hderiv := hg_diff.hasDerivWithinAt
  set L : ℝ := derivWithin (fun θ => y θ 1) (Set.Ico 0 θ₀) 0
  have hlim : Filter.Tendsto (fun θ => (y θ 1 - y 0 1) / θ)
      (nhdsWithin 0 (Set.Ioo 0 (min θ₀ (1 / 4)))) (nhds L) := by
    have hsub : Set.Ioo (0 : ℝ) (min θ₀ (1 / 4)) ⊆ Set.Ico 0 θ₀ \ {0} := by
      intro t ht
      exact ⟨⟨ht.1.le, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩, ne_of_gt ht.1⟩
    have h2 : Filter.Tendsto (slope (fun θ => y θ 1) 0)
        (nhdsWithin 0 (Set.Ico 0 θ₀ \ {0})) (nhds L) := by
      simpa [hasDerivWithinAt_iff_tendsto_slope] using hderiv
    have h3 := h2.mono_left (nhdsWithin_mono 0 hsub)
    exact h3.congr (fun t => by simp [slope_def_field])
  have hlim_sq : Filter.Tendsto (fun θ => ((y θ 1) / θ) ^ 2)
      (nhdsWithin 0 (Set.Ioo 0 (min θ₀ (1 / 4)))) (nhds (L ^ 2)) := by
    have := hlim.pow 2
    simpa [hy0_eq] using this
  have hev1 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioo 0 (min θ₀ (1 / 4))),
      ((y θ 1) / θ) ^ 2 < L ^ 2 + 1 :=
    hlim_sq.eventually (gt_mem_nhds (show L ^ 2 < L ^ 2 + 1 by linarith))
  have hm_pos : 0 < min θ₀ (1 / 4) := lt_min hθ₀_pos (by norm_num)
  have hev2 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioo 0 (min θ₀ (1 / 4))),
      θ < 1 / (10 * (L ^ 2 + 2)) := by
    have hpos : (0 : ℝ) < 1 / (10 * (L ^ 2 + 2)) := by positivity
    exact (gt_mem_nhds hpos).filter_mono nhdsWithin_le_nhds
  have hev3 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioo 0 (min θ₀ (1 / 4))),
      θ ∈ Set.Ioo 0 (min θ₀ (1 / 4)) := self_mem_nhdsWithin
  have hne_f : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (min θ₀ (1 / 4)))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ne_of_lt hm_pos)]
    exact ⟨le_rfl, hm_pos.le⟩
  rcases (hev1.and (hev2.and hev3)).exists with ⟨θ, hlt1, hlt2, ⟨hθ_pos, hθ_lt⟩⟩
  have hθ_lt_θ₀ : θ < θ₀ := lt_of_lt_of_le hθ_lt (min_le_left _ _)
  have hθ_le_q : θ ≤ 1 / 4 := le_of_lt (lt_of_lt_of_le hθ_lt (min_le_right _ _))
  rcases hy_mem θ ⟨hθ_pos.le, hθ_lt_θ₀⟩ with ⟨hy_zero, hy_sd⟩
  rcases witness_point hθ_pos hθ_le_q with ⟨z, hz_zero, hz_norm⟩
  have hy_norm_le : ‖x0 - y θ‖ ^ 2 ≤ 1 - θ ^ 2 / 10 := by
    have hsd_eq := signedDist_fTheta_x0 hθ_pos.le hθ_le_q
    have hle : ‖x0 - y θ‖ ≤ ‖x0 - z‖ := by
      calc ‖x0 - y θ‖ = signedDist (fTheta θ) x0 := hy_sd.symm
        _ = Metric.infDist x0 (fTheta θ ⁻¹' {0}) := hsd_eq
        _ ≤ dist x0 z := Metric.infDist_le_dist_of_mem hz_zero
        _ = ‖x0 - z‖ := dist_eq_norm x0 z
    have hsq_le : ‖x0 - y θ‖ ^ 2 ≤ ‖x0 - z‖ ^ 2 := by
      nlinarith [norm_nonneg (x0 - y θ), norm_nonneg (x0 - z)]
    exact hsq_le.trans hz_norm
  have hy_norm_ge : 1 - θ * (y θ 1) ^ 2 ≤ ‖x0 - y θ‖ ^ 2 := by
    have hphi_eq : phi (y θ) = -(θ * psi (y θ)) := by
      have : phi (y θ) + θ * psi (y θ) = 0 := hy_zero
      linarith
    have hpsi_le : psi (y θ) ≤ (y θ 1) ^ 2 := by
      unfold psi
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (y θ 1)]
    rw [norm_sq_sub_x0, hphi_eq]
    nlinarith [sq_nonneg (y θ 0), sq_nonneg ((y θ 1) ^ 2)]
  have hv2_ge : θ / 10 ≤ (y θ 1) ^ 2 := by
    have : θ ^ 2 / 10 ≤ θ * (y θ 1) ^ 2 := by linarith
    nlinarith
  have hrat_ge : 1 / (10 * θ) ≤ ((y θ 1) / θ) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hbig : L ^ 2 + 2 < 1 / (10 * θ) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : θ * (10 * (L ^ 2 + 2)) < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 10 * (L ^ 2 + 2))).mp hlt2
      linarith
    linarith
  linarith
