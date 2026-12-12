import OMAReductions.R_mo_296585_R2

-- Step mo-296585.R2.H2: hypothesis H2 of reduction mo-296585.R2
-- Credit: @josephabickel
-- H2 := ∀ (G D : Set Plane) (γ δ : Circle → Plane),     IsConvexBody G → IsConvexBody D →       Set.range γ = frontier G → Set.range δ = frontier D →         (∀ s : Circle, Set.range (fun t => γ t - γ s + δ s) ∩ Set.range δ = {δ s}) →         ∀ s : Circle,           D ⊆ (fun x : Plane => x + (δ s - γ s)) '' G ∨             (fun x : Plane => x + (δ s - γ s)) '' G ⊆ D ∨               ((fun x : Plane => x + (δ s - γ s)) '' G) ∩ interior D = ∅

namespace OMA_mo296585_R2_H2

open OMA.S_mo_296585 Set Metric Topology

private noncomputable def rad (A : Set Plane) (a₀ u : Plane) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ a₀ + t • u ∈ A}

private lemma isConvexBody_translate {G : Set Plane} (hG : IsConvexBody G) (v : Plane) :
    IsConvexBody ((fun x : Plane => x + v) '' G) := by
  obtain ⟨hcomp, hconv, hint⟩ := hG
  refine ⟨hcomp.image (continuous_add_const v), by simpa [add_comm] using hconv.translate v, ?_⟩
  have hhomeo : (Homeomorph.addRight v) '' interior G =
      interior ((Homeomorph.addRight v) '' G) :=
    (Homeomorph.addRight v).image_interior G
  obtain ⟨x, hx⟩ := hint
  refine ⟨x + v, ?_⟩
  have : x + v ∈ (Homeomorph.addRight v) '' interior G := ⟨x, hx, rfl⟩
  rw [hhomeo] at this
  exact this

private lemma frontier_translate (G : Set Plane) (v : Plane) :
    frontier ((fun x : Plane => x + v) '' G) = (fun x : Plane => x + v) '' frontier G := by
  have h := (Homeomorph.addRight v).image_frontier G
  exact h.symm

private lemma closure_interior_eq_self {K : Set Plane} (hK : IsConvexBody K) :
    closure (interior K) = K := by
  rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2, hK.1.isClosed.closure_eq]

private lemma mem_interior_of_openSegment_ball {A : Set Plane} (hconv : Convex ℝ A)
    {a₀ q z : Plane} {δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball a₀ δ ⊆ A)
    (hz : z ∈ A) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hq : q = (1 - t) • a₀ + t • z) : q ∈ interior A := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨(1 - t) * δ, by positivity, ?_⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let w : Plane := a₀ + (1 - t)⁻¹ • (y - q)
  have hw_ball : w ∈ Metric.ball a₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : w - a₀ = (1 - t)⁻¹ • (y - q) := by simp [w]
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    have hpos : 0 < 1 - t := by linarith
    rw [inv_mul_lt_iff₀ hpos]
    linarith
  have hwA : w ∈ A := hball hw_ball
  have hy_eq : y = (1 - t) • w + t • z := by
    have h1t : (1 - t) ≠ 0 := by linarith
    calc y = q + (y - q) := by abel
      _ = (1 - t) • a₀ + t • z + ((1 - t) * (1 - t)⁻¹) • (y - q) := by
          rw [hq, mul_inv_cancel₀ h1t, one_smul]
      _ = (1 - t) • a₀ + (1 - t) • ((1 - t)⁻¹ • (y - q)) + t • z := by
          rw [mul_smul]; abel
      _ = (1 - t) • (a₀ + (1 - t)⁻¹ • (y - q)) + t • z := by
          rw [smul_add]
      _ = (1 - t) • w + t • z := rfl
  rw [hy_eq]
  exact hconv hwA hz (by linarith) (by linarith) (by ring)

private lemma rad_bounds {A : Set Plane} (hA : IsConvexBody A) {a₀ : Plane}
    (ha₀ : a₀ ∈ interior A) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧ Metric.ball a₀ δ ⊆ A ∧
      (∀ x ∈ A, ‖x - a₀‖ ≤ R) ∧
      ∀ u : Plane, ‖u‖ = 1 →
        BddAbove {t : ℝ | 0 ≤ t ∧ a₀ + t • u ∈ A} ∧
        δ / 2 ≤ rad A a₀ u ∧ rad A a₀ u ≤ R ∧
        a₀ + rad A a₀ u • u ∈ frontier A := by
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha₀)
  obtain ⟨R₀, hR₀⟩ := hA.1.isBounded.subset_ball a₀
  let R := max R₀ 1
  have hRpos : 0 < R := by positivity
  have hA_le : ∀ x ∈ A, ‖x - a₀‖ ≤ R := fun x hx => by
    have := Metric.mem_ball.mp (hR₀ hx)
    rw [dist_eq_norm] at this
    exact le_trans this.le (le_max_left _ _)
  refine ⟨δ, R, hδpos, hRpos, hball, hA_le, ?_⟩
  intro u hu
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ a₀ + t • u ∈ A}
  have hbdd : BddAbove S := by
    refine ⟨R, ?_⟩
    rintro t ⟨ht0, htu⟩
    have hnorm := hA_le _ htu
    have h1 : ‖a₀ + t • u - a₀‖ = t := by
      rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg ht0]
    linarith
  have hmem_half : δ / 2 ∈ S := by
    refine ⟨by positivity, hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hne : S.Nonempty := ⟨δ / 2, hmem_half⟩
  have hlo : δ / 2 ≤ rad A a₀ u := le_csSup hbdd hmem_half
  have hhi : rad A a₀ u ≤ R := csSup_le hne (fun t ht => by
    have hnorm := hA_le _ ht.2
    have h1 : ‖a₀ + t • u - a₀‖ = t := by
      rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1]
    linarith)
  have hSclosed : IsClosed S := by
    have h1 : S = Set.Ici (0 : ℝ) ∩ (fun t : ℝ => a₀ + t • u) ⁻¹' A := rfl
    rw [h1]
    exact isClosed_Ici.inter (hA.1.isClosed.preimage (by fun_prop))
  have hrad_mem : rad A a₀ u ∈ S := hSclosed.csSup_mem hne hbdd
  have hfront : a₀ + rad A a₀ u • u ∈ frontier A := by
    rw [frontier, hA.1.isClosed.closure_eq]
    refine ⟨hrad_mem.2, ?_⟩
    intro hint
    obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hnext : rad A a₀ u + ε / 2 ∈ S := by
      refine ⟨by linarith, hεball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have : a₀ + (rad A a₀ u + ε / 2) • u - (a₀ + rad A a₀ u • u) = (ε / 2) • u := by
        rw [add_smul]; abel
      rw [this, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have : rad A a₀ u + ε / 2 ≤ rad A a₀ u := le_csSup hbdd hnext
    linarith
  exact ⟨hbdd, hlo, hhi, hfront⟩

private lemma rad_eq_norm_of_mem_frontier {A : Set Plane} (hA : IsConvexBody A)
    {a₀ q : Plane} (ha₀ : a₀ ∈ interior A) (hq : q ∈ frontier A) :
    q ≠ a₀ ∧
    let u := ‖q - a₀‖⁻¹ • (q - a₀)
    ‖u‖ = 1 ∧ a₀ + rad A a₀ u • u = q := by
  obtain ⟨δ, R, hδpos, hRpos, hball, hA_le, hrad⟩ := rad_bounds hA ha₀
  have hqA : q ∈ A := by
    have := frontier_subset_closure hq
    rwa [hA.1.isClosed.closure_eq] at this
  have hqnot : q ∉ interior A := hq.2
  have hne : q ≠ a₀ := fun h => hqnot (h ▸ ha₀)
  have hdpos : 0 < ‖q - a₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u : Plane := ‖q - a₀‖⁻¹ • (q - a₀)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le), inv_mul_cancel₀ hdpos.ne']
  have hqu : a₀ + ‖q - a₀‖ • u = q := by
    simp only [u, smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul, add_sub_cancel]
  have hbdd := (hrad u hu).1
  have hle : ‖q - a₀‖ ≤ rad A a₀ u := le_csSup hbdd ⟨hdpos.le, by rw [hqu]; exact hqA⟩
  have hge : rad A a₀ u ≤ ‖q - a₀‖ := by
    by_contra hlt
    push Not at hlt
    let t₁ := rad A a₀ u
    have ht₁pos : 0 < t₁ := lt_trans hdpos hlt
    have hz : a₀ + t₁ • u ∈ A := by
      have := frontier_subset_closure (hrad u hu).2.2.2
      rwa [hA.1.isClosed.closure_eq] at this
    let lam : ℝ := ‖q - a₀‖ / t₁
    have hlam0 : 0 < lam := div_pos hdpos ht₁pos
    have hlam1 : lam < 1 := (div_lt_one ht₁pos).mpr hlt
    have hq_comb : q = (1 - lam) • a₀ + lam • (a₀ + t₁ • u) := by
      rw [smul_add, smul_smul]
      have hlam_t : lam * t₁ = ‖q - a₀‖ := div_mul_cancel₀ _ ht₁pos.ne'
      rw [hlam_t, ← add_assoc, ← add_smul]
      simp [hqu]
    exact hqnot (mem_interior_of_openSegment_ball hA.2.1 hδpos hball hz hlam0 hlam1 hq_comb)
  have heq : rad A a₀ u = ‖q - a₀‖ := le_antisymm hge hle
  exact ⟨hne, hu, by rw [heq, hqu]⟩

private lemma continuousOn_rad {A : Set Plane} (hA : IsConvexBody A) {a₀ : Plane}
    (ha₀ : a₀ ∈ interior A) :
    ContinuousOn (rad A a₀) {u : Plane | ‖u‖ = 1} := by
  obtain ⟨δ, R, hδpos, hRpos, hball, hA_le, hrad⟩ := rad_bounds hA ha₀
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  let lam : ℝ := max (1 / 2) (1 - ε / (2 * R))
  have hlam_ge : 1 / 2 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := by linarith
  have hlam_lt : lam < 1 := by
    apply max_lt (by norm_num)
    have : 0 < ε / (2 * R) := by positivity
    linarith
  have h1mlam_pos : 0 < 1 - lam := by linarith
  have h1mlam_R : (1 - lam) * R < ε := by
    have h1 : 1 - ε / (2 * R) ≤ lam := le_max_right _ _
    have h2 : 1 - lam ≤ ε / (2 * R) := by linarith
    calc (1 - lam) * R ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_right h2 hRpos.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  let η : ℝ := δ * (1 - lam) / (2 * lam * R)
  have hηpos : 0 < η := by positivity
  refine ⟨η, hηpos, ?_⟩
  intro v hv hdist
  rw [dist_eq_norm] at hdist
  have hstep : ∀ x y : Plane, ‖x‖ = 1 → ‖y‖ = 1 → ‖y - x‖ < η →
      lam * rad A a₀ x ≤ rad A a₀ y := by
    intro x y hx hy hxy
    have hrx_le : rad A a₀ x ≤ R := (hrad x hx).2.2.1
    have hrx_nonneg : 0 ≤ rad A a₀ x := le_trans (by positivity) (hrad x hx).2.1
    have hrx_mem : a₀ + rad A a₀ x • x ∈ A := by
      have := frontier_subset_closure (hrad x hx).2.2.2
      rwa [hA.1.isClosed.closure_eq] at this
    let c : ℝ := lam / (1 - lam) * rad A a₀ x
    let w : Plane := a₀ + c • (y - x)
    have hwA : w ∈ A := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, show w - a₀ = c • (y - x) by simp [w],
        norm_smul, Real.norm_of_nonneg (by positivity)]
      have hc_le : c ≤ lam / (1 - lam) * R :=
        mul_le_mul_of_nonneg_left hrx_le (by positivity)
      calc c * ‖y - x‖ ≤ (lam / (1 - lam) * R) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
        _ ≤ (lam / (1 - lam) * R) * η :=
            mul_le_mul_of_nonneg_left hxy.le (by positivity)
        _ = δ / 2 := by
            simp only [η]
            field_simp
        _ < δ := by linarith
    have hcomb : lam • (a₀ + rad A a₀ x • x) + (1 - lam) • w =
        a₀ + (lam * rad A a₀ x) • y := by
      have h1mlam_ne : (1 - lam) ≠ 0 := h1mlam_pos.ne'
      have h1mc : (1 - lam) * c = lam * rad A a₀ x := by
        simp only [c]; field_simp
      calc lam • (a₀ + rad A a₀ x • x) + (1 - lam) • w
          = lam • a₀ + (lam * rad A a₀ x) • x +
              ((1 - lam) • a₀ + ((1 - lam) * c) • (y - x)) := by
            simp only [w, smul_add, smul_smul]
        _ = (lam + (1 - lam)) • a₀ +
              (lam * rad A a₀ x) • x + (lam * rad A a₀ x) • (y - x) := by
            rw [h1mc, add_smul]; abel
        _ = a₀ + (lam * rad A a₀ x) • (x + (y - x)) := by
            rw [show lam + (1 - lam) = 1 by ring, one_smul, add_assoc, ← smul_add]
        _ = a₀ + (lam * rad A a₀ x) • y := by
            rw [add_sub_cancel]
    have hmem : a₀ + (lam * rad A a₀ x) • y ∈ A := by
      rw [← hcomb]
      exact hA.2.1 hrx_mem hwA hlam_pos.le h1mlam_pos.le (by ring)
    exact le_csSup (hrad y hy).1 ⟨by positivity, hmem⟩
  have h1 : lam * rad A a₀ u ≤ rad A a₀ v := hstep u v hu hv hdist
  have h2 : lam * rad A a₀ v ≤ rad A a₀ u := hstep v u hv hu (by rw [norm_sub_rev]; exact hdist)
  have hru_le : rad A a₀ u ≤ R := (hrad u hu).2.2.1
  have hrv_le : rad A a₀ v ≤ R := (hrad v hv).2.2.1
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : rad A a₀ u - rad A a₀ v ≤ (1 - lam) * rad A a₀ u := by linarith
    have : (1 - lam) * rad A a₀ u ≤ (1 - lam) * R :=
      mul_le_mul_of_nonneg_left hru_le h1mlam_pos.le
    linarith
  · have : rad A a₀ v - rad A a₀ u ≤ (1 - lam) * rad A a₀ v := by linarith
    have : (1 - lam) * rad A a₀ v ≤ (1 - lam) * R :=
      mul_le_mul_of_nonneg_left hrv_le h1mlam_pos.le
    linarith

private lemma plane_unit_angle_surj {e₁ w : Plane} (he₁ : ‖e₁‖ = 1) (hw : ‖w‖ = 1) (hne : w ≠ e₁) :
    let e₂ : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(e₁ 1), e₁ 0]
    ∃ θ ∈ Ioo 0 (2 * Real.pi), Real.cos θ • e₁ + Real.sin θ • e₂ = w := by
  intro e₂
  have he₁_sq : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by
    have h := congr_arg (fun x : ℝ => x ^ 2) he₁
    rw [EuclideanSpace.norm_eq] at h
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, one_pow] at h
    rw [Real.sq_sqrt (by positivity)] at h
    exact h
  have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 = 1 := by
    have h := congr_arg (fun x : ℝ => x ^ 2) hw
    rw [EuclideanSpace.norm_eq] at h
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, one_pow] at h
    rw [Real.sq_sqrt (by positivity)] at h
    exact h
  have he₂0 : e₂ 0 = -(e₁ 1) := by simp [e₂]
  have he₂1 : e₂ 1 = e₁ 0 := by simp [e₂]
  let c : ℝ := w 0 * e₁ 0 + w 1 * e₁ 1
  let s : ℝ := -(w 0 * e₁ 1) + w 1 * e₁ 0
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hmul : c ^ 2 + s ^ 2 = ((w 0) ^ 2 + (w 1) ^ 2) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by
      simp only [c, s]; ring
    rw [hmul, hw_sq, he₁_sq, mul_one]
  have hw_decomp : c • e₁ + s • e₂ = w := by
    ext i
    fin_cases i
    · change c * e₁ 0 + s * e₂ 0 = w 0
      rw [he₂0]
      calc c * e₁ 0 + s * -(e₁ 1) = w 0 * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by simp only [c, s]; ring
        _ = w 0 := by rw [he₁_sq, mul_one]
    · change c * e₁ 1 + s * e₂ 1 = w 1
      rw [he₂1]
      calc c * e₁ 1 + s * e₁ 0 = w 1 * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by simp only [c, s]; ring
        _ = w 1 := by rw [he₁_sq, mul_one]
  have hc_lt1 : c < 1 := by
    have hc_le : c ≤ 1 := by nlinarith [hcs]
    rcases lt_or_eq_of_le hc_le with hlt | heq
    · exact hlt
    · exfalso
      have hs0 : s = 0 := by nlinarith [hcs, heq]
      apply hne
      rw [← hw_decomp, heq, hs0, one_smul, zero_smul, add_zero]
  have hc_ge : -1 ≤ c := by nlinarith [hcs]
  by_cases hs0 : 0 ≤ s
  · let θ := Real.arccos c
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hc_lt1
    have hθ_le : θ ≤ Real.pi := Real.arccos_le_pi c
    have hθ_mem : θ ∈ Ioo 0 (2 * Real.pi) := ⟨hθ_pos, by linarith [Real.pi_pos]⟩
    have hcos : Real.cos θ = c := Real.cos_arccos hc_ge hc_lt1.le
    have hsin : Real.sin θ = s := by
      rw [Real.sin_arccos]
      have : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [this, Real.sqrt_sq hs0]
    exact ⟨θ, hθ_mem, by rw [hcos, hsin, hw_decomp]⟩
  · push Not at hs0
    have hc_gt : -1 < c := by
      by_contra hle; push Not at hle
      have hc_eq : c = -1 := le_antisymm hle hc_ge
      nlinarith [hcs]
    let θ := 2 * Real.pi - Real.arccos c
    have harc_pos : 0 < Real.arccos c := Real.arccos_pos.mpr hc_lt1
    have harc_lt : Real.arccos c < Real.pi := Real.arccos_lt_pi.mpr hc_gt
    have hθ_mem : θ ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    have hcos : Real.cos θ = c := by
      rw [show θ = 2 * Real.pi - Real.arccos c from rfl, Real.cos_two_pi_sub,
        Real.cos_arccos hc_ge hc_lt1.le]
    have hsin : Real.sin θ = s := by
      rw [show θ = 2 * Real.pi - Real.arccos c from rfl, Real.sin_two_pi_sub,
        Real.sin_arccos]
      have : 1 - c ^ 2 = (-s) ^ 2 := by linarith
      rw [this, Real.sqrt_sq (by linarith)]
      ring
    exact ⟨θ, hθ_mem, by rw [hcos, hsin, hw_decomp]⟩

private lemma plane_rot_ne_base {e₁ : Plane} (he₁ : ‖e₁‖ = 1) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    let e₂ : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(e₁ 1), e₁ 0]
    Real.cos θ • e₁ + Real.sin θ • e₂ ≠ e₁ := by
  intro e₂ hueq
  have he₁_sq : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by
    have h := congr_arg (fun x : ℝ => x ^ 2) he₁
    rw [EuclideanSpace.norm_eq] at h
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, one_pow] at h
    rw [Real.sq_sqrt (by positivity)] at h
    exact h
  have he₂0 : e₂ 0 = -(e₁ 1) := by simp [e₂]
  have he₂1 : e₂ 1 = e₁ 0 := by simp [e₂]
  have h0 : Real.cos θ * e₁ 0 + Real.sin θ * -(e₁ 1) = e₁ 0 := by
    have := congr_arg (fun x : Plane => x 0) hueq
    simpa [he₂0] using this
  have h1 : Real.cos θ * e₁ 1 + Real.sin θ * e₁ 0 = e₁ 1 := by
    have := congr_arg (fun x : Plane => x 1) hueq
    simpa [he₂1] using this
  have hcos1 : Real.cos θ = 1 := by
    have hcomb : Real.cos θ * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) = (e₁ 0) ^ 2 + (e₁ 1) ^ 2 := by
      calc Real.cos θ * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2)
          = e₁ 0 * (Real.cos θ * e₁ 0 + Real.sin θ * -(e₁ 1)) +
              e₁ 1 * (Real.cos θ * e₁ 1 + Real.sin θ * e₁ 0) := by ring
        _ = e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 := by rw [h0, h1]
        _ = (e₁ 0) ^ 2 + (e₁ 1) ^ 2 := by ring
    rw [he₁_sq, mul_one] at hcomb
    exact hcomb
  rcases hθ with ⟨hθ0, hθ2⟩
  have hsin_eq : Real.sin θ = 0 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    rw [hcos1] at hcs
    nlinarith
  have hθ_ne_pi : θ ≠ Real.pi := by
    intro hpi; rw [hpi, Real.cos_pi] at hcos1; norm_num at hcos1
  rcases lt_or_gt_of_ne hθ_ne_pi with hlt | hgt
  · exact (Real.sin_pos_of_pos_of_lt_pi hθ0 hlt).ne' hsin_eq
  · have hneg : Real.sin (2 * Real.pi - θ) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_two_pi_sub] at hneg
    linarith

private lemma plane_rot_norm {e₁ : Plane} (he₁ : ‖e₁‖ = 1) (θ : ℝ) :
    let e₂ : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(e₁ 1), e₁ 0]
    ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ = 1 := by
  intro e₂
  have he₁_sq : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by
    have h := congr_arg (fun x : ℝ => x ^ 2) he₁
    rw [EuclideanSpace.norm_eq] at h
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, one_pow] at h
    rw [Real.sq_sqrt (by positivity)] at h
    exact h
  have he₂0 : e₂ 0 = -(e₁ 1) := by simp [e₂]
  have he₂1 : e₂ 1 = e₁ 0 := by simp [e₂]
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h0 : (Real.cos θ • e₁ + Real.sin θ • e₂) 0 = Real.cos θ * e₁ 0 - Real.sin θ * e₁ 1 := by
    change Real.cos θ * e₁ 0 + Real.sin θ * e₂ 0 = _
    rw [he₂0]; ring
  have h1 : (Real.cos θ • e₁ + Real.sin θ • e₂) 1 = Real.cos θ * e₁ 1 + Real.sin θ * e₁ 0 := by
    change Real.cos θ * e₁ 1 + Real.sin θ * e₂ 1 = _
    rw [he₂1]
  rw [h0, h1]
  have hsum : (Real.cos θ * e₁ 0 - Real.sin θ * e₁ 1) ^ 2 +
      (Real.cos θ * e₁ 1 + Real.sin θ * e₁ 0) ^ 2 = 1 := by
    calc (Real.cos θ * e₁ 0 - Real.sin θ * e₁ 1) ^ 2 +
          (Real.cos θ * e₁ 1 + Real.sin θ * e₁ 0) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by ring
      _ = 1 * 1 := by rw [Real.cos_sq_add_sin_sq, he₁_sq]
      _ = 1 := mul_one 1
  rw [hsum, Real.sqrt_one]

private lemma isPreconnected_frontier_diff_singleton {A : Set Plane} (hA : IsConvexBody A)
    {p : Plane} (hp : p ∈ frontier A) :
    IsPreconnected (frontier A \ {p}) := by
  obtain ⟨a₀, ha₀⟩ := hA.2.2
  obtain ⟨_, he₁_norm, he₁_eq⟩ := rad_eq_norm_of_mem_frontier hA ha₀ hp
  set e₁ : Plane := ‖p - a₀‖⁻¹ • (p - a₀) with he₁_def
  set e₂ : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(e₁ 1), e₁ 0]
  let u : ℝ → Plane := fun θ => Real.cos θ • e₁ + Real.sin θ • e₂
  have hu_norm : ∀ θ : ℝ, ‖u θ‖ = 1 := fun θ => plane_rot_norm he₁_norm θ
  let F : ℝ → Plane := fun θ => a₀ + rad A a₀ (u θ) • u θ
  have hF_cont : ContinuousOn F (Ioo 0 (2 * Real.pi)) := by
    have hu_cont : Continuous u := by
      unfold u
      fun_prop
    have hrad_cont : ContinuousOn (fun θ => rad A a₀ (u θ)) (Ioo 0 (2 * Real.pi)) :=
      (continuousOn_rad hA ha₀).comp hu_cont.continuousOn (fun θ _ => hu_norm θ)
    exact continuousOn_const.add (hrad_cont.smul hu_cont.continuousOn)
  have hF_img : F '' Ioo 0 (2 * Real.pi) = frontier A \ {p} := by
    ext q
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      obtain ⟨_, _, hδpos, _, _, _, hrad⟩ := rad_bounds hA ha₀
      have hqf : F θ ∈ frontier A := (hrad (u θ) (hu_norm θ)).2.2.2
      refine ⟨hqf, ?_⟩
      intro hqp
      rw [mem_singleton_iff] at hqp
      have hpos : 0 < rad A a₀ (u θ) := lt_of_lt_of_le (by positivity) (hrad (u θ) (hu_norm θ)).2.1
      have hsub : rad A a₀ (u θ) • u θ = p - a₀ := by
        have := congr_arg (fun x => x - a₀) hqp
        simpa [F] using this
      have hnorm_eq : rad A a₀ (u θ) = ‖p - a₀‖ := by
        have := congr_arg norm hsub
        rw [norm_smul, hu_norm θ, mul_one, Real.norm_of_nonneg hpos.le] at this
        exact this
      have hueq : u θ = e₁ := by
        rw [he₁_def, ← hnorm_eq, ← hsub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      exact plane_rot_ne_base he₁_norm hθ hueq
    · rintro ⟨hqf, hqne⟩
      rw [mem_singleton_iff] at hqne
      obtain ⟨_, hw_norm, hw_eq⟩ := rad_eq_norm_of_mem_frontier hA ha₀ hqf
      set w : Plane := ‖q - a₀‖⁻¹ • (q - a₀)
      have hw_ne_e₁ : w ≠ e₁ := by
        intro hwe
        apply hqne
        calc q = a₀ + rad A a₀ w • w := hw_eq.symm
          _ = a₀ + rad A a₀ e₁ • e₁ := by rw [hwe]
          _ = p := he₁_eq
      obtain ⟨θ, hθ_mem, hθ_eq⟩ := plane_unit_angle_surj he₁_norm hw_norm hw_ne_e₁
      refine ⟨θ, hθ_mem, ?_⟩
      change a₀ + rad A a₀ (u θ) • u θ = q
      have hu_eq : u θ = w := hθ_eq
      rw [hu_eq, hw_eq]
  rw [← hF_img]
  exact isPreconnected_Ioo.image F hF_cont

private lemma convex_nesting_core {A B : Set Plane} {p : Plane}
    (hA : IsConvexBody A) (hB : IsConvexBody B)
    (hinter : frontier A ∩ frontier B = {p}) :
    B ⊆ A ∨ A ⊆ B ∨ A ∩ interior B = ∅ := by
  by_contra h
  push Not at h
  obtain ⟨hBA, hAB, hne_AB⟩ := h
  have hclA : closure (interior A) = A := closure_interior_eq_self hA
  have hclB : closure (interior B) = B := closure_interior_eq_self hB
  -- Step 1: x₀ ∈ interior A ∩ interior B
  obtain ⟨z, hzA, hzB⟩ := hne_AB
  rw [← hclA] at hzA
  obtain ⟨x₀, hx₀B, hx₀A⟩ := mem_closure_iff.mp hzA (interior B) isOpen_interior hzB
  -- Step 2: a₁ ∈ interior A \ B and b₁ ∈ interior B \ A
  have ha₁_ex : ∃ a₁ ∈ interior A, a₁ ∉ B := by
    by_contra hall
    push Not at hall
    apply hAB
    rw [← hclA]
    exact closure_minimal hall hB.1.isClosed
  obtain ⟨a₁, ha₁A, ha₁nB⟩ := ha₁_ex
  have hb₁_ex : ∃ b₁ ∈ interior B, b₁ ∉ A := by
    by_contra hall
    push Not at hall
    apply hBA
    rw [← hclB]
    exact closure_minimal hall hA.1.isClosed
  obtain ⟨b₁, hb₁B, hb₁nA⟩ := hb₁_ex
  -- Facts about p
  have hp_mem : p ∈ frontier A ∩ frontier B := by rw [hinter]; exact mem_singleton p
  have hpA : p ∈ frontier A := hp_mem.1
  have hpB : p ∈ frontier B := hp_mem.2
  have hp_in_B : p ∈ B := by
    have := frontier_subset_closure hpB
    rwa [hB.1.isClosed.closure_eq] at this
  have hp_notin_intB : p ∉ interior B := hpB.2
  -- Step 3: q₁ ∈ (frontier A \ {p}) ∩ interior B along [x₀, b₁]
  have hq₁_ex : ∃ q₁ ∈ frontier A \ {p}, q₁ ∈ interior B := by
    let g : ℝ → Plane := fun t => (1 - t) • x₀ + t • b₁
    let S₁ : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ g t ∈ A}
    have h0S₁ : (0 : ℝ) ∈ S₁ := ⟨⟨le_rfl, zero_le_one⟩, by simpa [g] using interior_subset hx₀A⟩
    have hbdd₁ : BddAbove S₁ := ⟨1, fun t ht => ht.1.2⟩
    have hclS₁ : IsClosed S₁ :=
      isClosed_Icc.inter (hA.1.isClosed.preimage (by fun_prop))
    let t₁ := sSup S₁
    have ht₁_mem : t₁ ∈ S₁ := hclS₁.csSup_mem ⟨0, h0S₁⟩ hbdd₁
    have ht₁_lt1 : t₁ < 1 := by
      rcases lt_or_eq_of_le ht₁_mem.1.2 with hlt | heq
      · exact hlt
      · exfalso; apply hb₁nA
        have := ht₁_mem.2
        simpa [g, heq] using this
    have hq₁_front : g t₁ ∈ frontier A := by
      rw [frontier, hA.1.isClosed.closure_eq]
      refine ⟨ht₁_mem.2, ?_⟩
      intro hint
      have hg_cont : Continuous g := by fun_prop
      have hnhds : g ⁻¹' interior A ∈ 𝓝 t₁ := hg_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
      obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hnhds
      let t' := min 1 (t₁ + ε / 2)
      have ht'_gt : t₁ < t' := lt_min ht₁_lt1 (by linarith)
      have ht'_S₁ : t' ∈ S₁ := by
        refine ⟨⟨by linarith [ht₁_mem.1.1], min_le_left _ _⟩, interior_subset (hε ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : t' ≤ t₁ + ε / 2 := min_le_right _ _
        constructor <;> linarith
      have := le_csSup hbdd₁ ht'_S₁
      linarith
    have hq₁_intB : g t₁ ∈ interior B :=
      hB.2.1.interior hx₀B hb₁B (by linarith [ht₁_mem.1.2]) ht₁_mem.1.1 (by ring)
    refine ⟨g t₁, ⟨hq₁_front, fun h => hp_notin_intB (h ▸ hq₁_intB)⟩, hq₁_intB⟩
  obtain ⟨q₁, hq₁_mem, hq₁_intB⟩ := hq₁_ex
  -- Step 4: q₂ ∈ (frontier A \ {p}) ∩ Bᶜ along ray x₀ + t • (a₁ - x₀), t ≥ 1
  have hq₂_ex : ∃ q₂ ∈ frontier A \ {p}, q₂ ∈ Bᶜ := by
    let hray : ℝ → Plane := fun t => x₀ + t • (a₁ - x₀)
    let S₂ : Set ℝ := {t : ℝ | 1 ≤ t ∧ hray t ∈ A}
    have h1S₂ : (1 : ℝ) ∈ S₂ := ⟨le_rfl, by simpa [hray] using interior_subset hx₀A |> fun _ => interior_subset ha₁A⟩
    have ha₁_ne : a₁ ≠ x₀ := fun heq => ha₁nB (heq ▸ interior_subset hx₀B)
    have hdn_pos : 0 < ‖a₁ - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha₁_ne)
    obtain ⟨R₀, hR₀⟩ := hA.1.isBounded.subset_ball x₀
    have hbdd₂ : BddAbove S₂ := by
      refine ⟨R₀ / ‖a₁ - x₀‖, ?_⟩
      rintro t ⟨ht1, htA⟩
      have h1 := Metric.mem_ball.mp (hR₀ htA)
      rw [dist_eq_norm, show hray t - x₀ = t • (a₁ - x₀) by simp [hray],
        norm_smul, Real.norm_of_nonneg (by linarith)] at h1
      exact (le_div_iff₀ hdn_pos).mpr h1.le
    have hclS₂ : IsClosed S₂ :=
      isClosed_Ici.inter (hA.1.isClosed.preimage (by fun_prop))
    let t₂ := sSup S₂
    have ht₂_mem : t₂ ∈ S₂ := hclS₂.csSup_mem ⟨1, h1S₂⟩ hbdd₂
    have hq₂_front : hray t₂ ∈ frontier A := by
      rw [frontier, hA.1.isClosed.closure_eq]
      refine ⟨ht₂_mem.2, ?_⟩
      intro hint
      have hcont : Continuous hray := by fun_prop
      have hnhds : hray ⁻¹' interior A ∈ 𝓝 t₂ :=
        hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
      obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hnhds
      have ht'_S₂ : t₂ + ε / 2 ∈ S₂ := by
        refine ⟨by linarith [ht₂_mem.1], interior_subset (hε ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have := le_csSup hbdd₂ ht'_S₂
      linarith
    have hq₂_notinB : hray t₂ ∉ B := by
      intro hBmem
      apply ha₁nB
      have ht₂_pos : 0 < t₂ := by linarith [ht₂_mem.1]
      have hcomb : a₁ = (1 - t₂⁻¹) • x₀ + t₂⁻¹ • hray t₂ := by
        simp only [hray, smul_add, smul_smul, inv_mul_cancel₀ ht₂_pos.ne', one_smul]
        rw [sub_smul, one_smul]; abel
      rw [hcomb]
      have hinv_le : t₂⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht₂_mem.1
      exact hB.2.1 (interior_subset hx₀B) hBmem (by linarith) (inv_nonneg.mpr ht₂_pos.le) (by ring)
    refine ⟨hray t₂, ⟨hq₂_front, fun h => hq₂_notinB (h ▸ hp_in_B)⟩, hq₂_notinB⟩
  obtain ⟨q₂, hq₂_mem, hq₂_compl⟩ := hq₂_ex
  -- Step 5: Connectedness contradiction on frontier A \ {p}
  have hconn : IsPreconnected (frontier A \ {p}) :=
    isPreconnected_frontier_diff_singleton hA hpA
  have hcover : frontier A \ {p} ⊆ interior B ∪ Bᶜ := by
    intro q ⟨hqA, hqp⟩
    by_cases hqB : q ∈ B
    · left
      by_contra hnotint
      have hq_frB : q ∈ frontier B := by
        rw [frontier, hB.1.isClosed.closure_eq]
        exact ⟨hqB, hnotint⟩
      have hq_inter : q ∈ frontier A ∩ frontier B := ⟨hqA, hq_frB⟩
      rw [hinter] at hq_inter
      exact hqp hq_inter
    · exact Or.inr hqB
  have hmeet := hconn (interior B) Bᶜ isOpen_interior hB.1.isClosed.isOpen_compl hcover
    ⟨q₁, hq₁_mem, hq₁_intB⟩ ⟨q₂, hq₂_mem, hq₂_compl⟩
  obtain ⟨q, _, hq_in, hq_out⟩ := hmeet
  exact hq_out (interior_subset hq_in)

end OMA_mo296585_R2_H2

theorem OMA.solution : OMA.R_mo_296585_R2.H2 := by
  intro G D γ δ hG hD hγ hδ hslide s
  let v : OMA.S_mo_296585.Plane := δ s - γ s
  let A : Set OMA.S_mo_296585.Plane := (fun x => x + v) '' G
  have hA : OMA.S_mo_296585.IsConvexBody A :=
    OMA_mo296585_R2_H2.isConvexBody_translate hG v
  have hfrA : frontier A = Set.range (fun t => γ t - γ s + δ s) := by
    rw [OMA_mo296585_R2_H2.frontier_translate, ← hγ]
    ext y
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t, ?_⟩
      simp only [v]; abel
    · rintro ⟨t, rfl⟩
      refine ⟨γ t, ⟨t, rfl⟩, ?_⟩
      simp only [v]; abel
  have hinter : frontier A ∩ frontier D = {δ s} := by
    rw [hfrA, ← hδ]
    exact hslide s
  exact OMA_mo296585_R2_H2.convex_nesting_core hA hD hinter
