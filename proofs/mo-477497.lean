import OMAStatements.S_mo_477497

namespace OMA.X_mo_477497

open Complex
open scoped ComplexConjugate

noncomputable section

private def slope (x y : ℂ) : ℂ := (y-x)/conj (y-x)
private def offset (x y : ℂ) : ℂ := x - slope x y * conj x
private def onLine (t b z : ℂ) : Prop := z = t * conj z + b

private theorem slope_norm {x y : ℂ} (h : x ≠ y) : ‖slope x y‖ = 1 := by
  rw [slope, norm_div, norm_conj, div_self]
  simpa [sub_ne_zero] using h.symm

private theorem on_left (x y : ℂ) : onLine (slope x y) (offset x y) x := by
  unfold onLine offset
  ring

private theorem on_right {x y : ℂ} (h : x ≠ y) : onLine (slope x y) (offset x y) y := by
  unfold onLine offset slope
  have hd : conj (y-x) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr h.symm)
  field_simp
  simp only [map_sub]
  ring

private theorem mem_line_equation {z x y : ℂ} (hxy : x ≠ y) (h : z ∈ line[ℝ,x,y]) :
    onLine (slope x y) (offset x y) z := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have hx := on_left x y
  have hy := on_right hxy
  unfold onLine at *
  simp only [AffineMap.lineMap_apply_module, real_smul, map_add, map_sub, map_mul, map_one, conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination (1 - (r:ℂ)) * hx + (r:ℂ) * hy

private theorem equation_mem_line {t b x y z : ℂ} (hxy : x ≠ y)
    (hx : onLine t b x) (hy : onLine t b y) (hz : onLine t b z) :
    z ∈ line[ℝ,x,y] := by
  unfold onLine at hx hy hz
  have h0 := sub_ne_zero.mpr hxy.symm
  have h1 := sub_ne_zero.mpr (show conj y ≠ conj x from fun h => hxy (Complex.conjAe.injective h).symm)
  let q := (z-x)/(y-x)
  have hq : q = conj q := by
    dsimp [q]
    rw [map_div₀, map_sub, map_sub]
    field_simp
    linear_combination (conj y - conj x) * (hz - hx) -
      (conj z - conj x) * (hy - hx)
  have hqr : (q.re : ℂ) = q := by
    apply Complex.ext
    · simp
    · have hm := congrArg Complex.im hq
      simp only [conj_im] at hm
      simp
      linarith
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨q.re, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  simp only [real_smul, Complex.ofReal_sub, Complex.ofReal_one, hqr]
  dsimp [q]
  field_simp
  ring

private theorem distinct_line {t s b d x y z : ℂ}
    (h : ¬Collinear ℝ ({x,y,z} : Set ℂ)) (hxy : x ≠ y)
    (hxt : onLine t b x) (hxs : onLine s d x) (hyt : onLine t b y) (hzs : onLine s d z) :
    t ≠ s := by
  rintro rfl
  have hbd : b = d := by unfold onLine at hxt hxs; linear_combination hxs - hxt
  subst d
  apply h
  rw [show ({x,y,z} : Set ℂ) = {z,x,y} by ext w; simp; tauto]
  exact collinear_insert_of_mem_affineSpan_pair (equation_mem_line hxy hxt hyt hzs)

private theorem coeffs (r s t u b c d e : ℂ)
    (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u) (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) :
    ∃ a₀ a₁ a₂ a₃ : ℂ,
      b = a₀+a₁*r+a₂*r^2+a₃*r^3 ∧ c = a₀+a₁*s+a₂*s^2+a₃*s^3 ∧
      d = a₀+a₁*t+a₂*t^2+a₃*t^3 ∧ e = a₀+a₁*u+a₂*u^2+a₃*u^3 := by
  let c₁ := (c-b)/(s-r)
  let c₂ := (d-b-c₁*(t-r))/((t-r)*(t-s))
  let c₃ := (e-b-c₁*(u-r)-c₂*(u-r)*(u-s))/((u-r)*(u-s)*(u-t))
  have h₁ : c₁ * (s-r) = c-b := by
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hrs.symm)
  have h₂ : c₂ * (t-r) * (t-s) = d-b-c₁*(t-r) := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hrt.symm) (sub_ne_zero.mpr hst.symm))
  have h₃ : c₃ * (u-r) * (u-s) * (u-t) = e-b-c₁*(u-r)-c₂*(u-r)*(u-s) := by
    rw [mul_assoc c₃ (u-r), mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hru.symm)
      (sub_ne_zero.mpr hsu.symm)) (sub_ne_zero.mpr htu.symm))
  refine ⟨b-c₁*r+c₂*r*s-c₃*r*s*t, c₁-c₂*(r+s)+c₃*(r*s+r*t+s*t),
    c₂-c₃*(r+s+t), c₃, ?_, ?_, ?_, ?_⟩
  · ring
  · linear_combination -h₁
  · linear_combination -h₂
  · linear_combination -h₃

private def poly (a₀ a₁ a₂ a₃ t : ℂ) : ℂ := a₀+a₁*t+a₂*t^2+a₃*t^3
private def conjMeet (a₁ a₂ a₃ r s : ℂ) : ℂ :=
  -a₁-a₂*(r+s)-a₃*(r^2+r*s+s^2)

private theorem meet_eq {a₀ a₁ a₂ a₃ r s x : ℂ} (h : r ≠ s)
    (hr : onLine r (poly a₀ a₁ a₂ a₃ r) x)
    (hs : onLine s (poly a₀ a₁ a₂ a₃ s) x) :
    conj x = conjMeet a₁ a₂ a₃ r s ∧ x = a₀-r*s*(a₂+a₃*(r+s)) := by
  unfold onLine poly at hr hs
  have hw : conj x = conjMeet a₁ a₂ a₃ r s := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h) (b := conj x)
    unfold conjMeet
    linear_combination hs - hr
  refine ⟨hw, ?_⟩
  rw [hw] at hr
  unfold conjMeet at hr
  linear_combination hr

private theorem chord_center {t b o x y : ℂ} (hxy : x ≠ y)
    (hx : onLine t b x) (hy : onLine t b y) (h : dist o x = dist o y) :
    o + t*conj o = t*(conj x+conj y)+b := by
  unfold onLine at hx hy
  rw [dist_eq_norm, dist_eq_norm] at h
  have hh : (o-x)*conj (o-x) = (o-y)*conj (o-y) := by
    simp only [Complex.mul_conj', h]
  simp only [map_sub] at hh
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show conj x ≠ conj y from fun h => hxy (Complex.conjAe.injective h)))
  linear_combination -hh + (conj x - conj o) * hx + (conj o - conj y) * hy

private def centerRepr (a₀ a₃ r s t : ℂ) : ℂ := a₀+a₃*r*s*t
private def centerConj (a₁ a₂ a₃ r s t : ℂ) : ℂ :=
  -a₁-a₂*(r+s+t)-a₃*((r+s+t)^2-(r*s+r*t+s*t))

private theorem center_eq {a₀ a₁ a₂ a₃ r s t x y z o : ℂ}
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (hxy : x ≠ y) (hxz : x ≠ z)
    (hrx : onLine r (poly a₀ a₁ a₂ a₃ r) x)
    (hsx : onLine s (poly a₀ a₁ a₂ a₃ s) x)
    (hry : onLine r (poly a₀ a₁ a₂ a₃ r) y)
    (hty : onLine t (poly a₀ a₁ a₂ a₃ t) y)
    (hsz : onLine s (poly a₀ a₁ a₂ a₃ s) z)
    (htz : onLine t (poly a₀ a₁ a₂ a₃ t) z)
    (hox : dist o x = dist o y) (hoy : dist o x = dist o z) :
    o = centerRepr a₀ a₃ r s t ∧ conj o = centerConj a₁ a₂ a₃ r s t := by
  have h₁ := chord_center hxy hrx hry hox
  have h₂ := chord_center hxz hsx hsz hoy
  rw [(meet_eq hrs hrx hsx).1, (meet_eq hrt hry hty).1] at h₁
  rw [(meet_eq hrs hrx hsx).1, (meet_eq hst hsz htz).1] at h₂
  unfold conjMeet poly at h₁ h₂
  have hc : conj o = centerConj a₁ a₂ a₃ r s t := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
    unfold centerConj
    linear_combination h₁ - h₂
  refine ⟨?_, hc⟩
  rw [hc] at h₁
  unfold centerRepr centerConj at *
  linear_combination h₁

private theorem norm_poly_coeff {a₀ a₁ a₂ a₃ r s t u o₁ o₂ : ℂ}
    (htu : t ≠ u) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hu : ‖u‖ = 1)
    (h₁ : o₁ = centerRepr a₀ a₃ r s t ∧ conj o₁ = centerConj a₁ a₂ a₃ r s t)
    (h₂ : o₂ = centerRepr a₀ a₃ r s u ∧ conj o₂ = centerConj a₁ a₂ a₃ r s u) :
    ‖a₂+a₃*(r+s+t+u)‖ = ‖a₃‖ := by
  have hstar : ∀ z : ℂ, ‖z‖ = 1 → z * conj z = 1 := by
    intro z hz
    rw [Complex.mul_conj', hz]
    norm_num
  have hp : (t-u) * (a₂+a₃*(r+s+t+u)) =
      (t-u) * (conj a₃ * conj r * conj s * conj t * conj u) := by
    have he₁ := (congrArg conj h₁.1).symm.trans h₁.2
    have he₂ := (congrArg conj h₂.1).symm.trans h₂.2
    unfold centerRepr centerConj at he₁ he₂
    simp only [map_add, map_mul] at he₁ he₂
    linear_combination he₁ - he₂ +
      (conj a₃ * conj r * conj s * conj t) * hstar u hu -
      (conj a₃ * conj r * conj s * conj u) * hstar t ht
  rw [mul_left_cancel₀ (sub_ne_zero.mpr htu) hp]
  simp [hr, hs, ht, hu]

private theorem twin {a₀ a₂ a₃ r s t u x o₁ o₂ : ℂ}
    (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hu : ‖u‖ = 1)
    (hₓ : x = a₀-r*s*(a₂+a₃*(r+s)))
    (h₁ : o₁ = centerRepr a₀ a₃ r s t)
    (h₂ : o₂ = centerRepr a₀ a₃ r s u)
    (hc : ‖a₂+a₃*(r+s+t+u)‖ = ‖a₃‖) :
    ∃ X : ℂ, dist X x = ‖a₃‖ ∧ dist X o₁ = ‖a₃‖ ∧ dist X o₂ = ‖a₃‖ := by
  refine ⟨a₀+a₃*r*s*(t+u), ?_, ?_, ?_⟩ <;> rw [dist_eq_norm]
  · rw [hₓ, show a₀+a₃*r*s*(t+u) - (a₀-r*s*(a₂+a₃*(r+s))) =
      r*s*(a₂+a₃*(r+s+t+u)) by ring]
    simp [hr, hs, hc]
  · rw [h₁, centerRepr, show a₀+a₃*r*s*(t+u) - (a₀+a₃*r*s*t) = a₃*r*s*u by ring]
    simp [hr, hs, hu]
  · rw [h₂, centerRepr, show a₀+a₃*r*s*(t+u) - (a₀+a₃*r*s*u) = a₃*r*s*t by ring]
    simp [hr, hs, ht]

private theorem steiner {a₀ a₃ r s t o : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1)
    (ht : ‖t‖ = 1) (h : o = centerRepr a₀ a₃ r s t) :
    dist a₀ o = ‖a₃‖ := by
  rw [dist_eq_norm, h, centerRepr, show a₀-(a₀+a₃*r*s*t) = -(a₃*r*s*t) by ring]
  simp [hr, hs, ht]


private theorem triangle_ne {x y z : ℂ} (h : AffineIndependent ℝ ![x,y,z]) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    exact (by decide : (0 : Fin 3) ≠ 1) (h.injective (by simpa using he))
  · intro he
    exact (by decide : (0 : Fin 3) ≠ 2) (h.injective (by simpa using he))
  · intro he
    exact (by decide : (1 : Fin 3) ≠ 2) (h.injective (by simpa using he))

private theorem complex_result (A B C D E F O₁ O₂ O₃ O₄ : ℂ)
    (hEAB : E ∈ line[ℝ,A,B]) (hECD : E ∈ line[ℝ,C,D])
    (hFAD : F ∈ line[ℝ,A,D]) (hFBC : F ∈ line[ℝ,B,C])
    (h₁ : AffineIndependent ℝ ![E,A,D]) (h₂ : AffineIndependent ℝ ![E,B,C])
    (h₃ : AffineIndependent ℝ ![F,A,B]) (h₄ : AffineIndependent ℝ ![F,C,D])
    (hO₁ : dist O₁ E = dist O₁ A ∧ dist O₁ E = dist O₁ D)
    (hO₂ : dist O₂ E = dist O₂ B ∧ dist O₂ E = dist O₂ C)
    (hO₃ : dist O₃ F = dist O₃ A ∧ dist O₃ F = dist O₃ B)
    (hO₄ : dist O₄ F = dist O₄ C ∧ dist O₄ F = dist O₄ D) :
    ∃ X Y Z : ℂ, ∃ R : ℝ,
      dist X E = R ∧ dist X O₁ = R ∧ dist X O₂ = R ∧ dist Y F = R ∧
      dist Y O₃ = R ∧ dist Y O₄ = R ∧ dist Z O₁ = R ∧ dist Z O₂ = R ∧
      dist Z O₃ = R ∧ dist Z O₄ = R := by
  let r := slope A B
  let s := slope A D
  let t := slope C D
  let u := slope B C
  let b := offset A B
  let c := offset A D
  let d := offset C D
  let e := offset B C
  obtain ⟨hEA, hED, hAD⟩ := triangle_ne h₁
  obtain ⟨hEB, hEC, hBC⟩ := triangle_ne h₂
  obtain ⟨hFA, hFB, hAB⟩ := triangle_ne h₃
  obtain ⟨hFC, hFD, hCD⟩ := triangle_ne h₄
  have rA : onLine r b A := on_left A B
  have rB : onLine r b B := on_right hAB
  have rE : onLine r b E := mem_line_equation hAB hEAB
  have sA : onLine s c A := on_left A D
  have sD : onLine s c D := on_right hAD
  have sF : onLine s c F := mem_line_equation hAD hFAD
  have tC : onLine t d C := on_left C D
  have tD : onLine t d D := on_right hCD
  have tE : onLine t d E := mem_line_equation hCD hECD
  have uB : onLine u e B := on_left B C
  have uC : onLine u e C := on_right hBC
  have uF : onLine u e F := mem_line_equation hBC hFBC
  have n₁ := affineIndependent_iff_not_collinear_set.mp h₁
  have n₃ := affineIndependent_iff_not_collinear_set.mp h₃
  have n₄ := affineIndependent_iff_not_collinear_set.mp h₄
  have hrs : r ≠ s := distinct_line (by
    rw [show ({A,E,D} : Set ℂ) = {E,A,D} by ext z; simp; tauto]
    exact n₁) hEA.symm rA sA rE sD
  have hrt : r ≠ t := distinct_line n₁ hEA rE tE rA tD
  have hru : r ≠ u := distinct_line (by
    rw [show ({B,A,F} : Set ℂ) = {F,A,B} by ext z; simp; tauto]
    exact n₃) hAB.symm rB uB rA uF
  have hst : s ≠ t := distinct_line (by
    rw [show ({D,A,E} : Set ℂ) = {E,A,D} by ext z; simp; tauto]
    exact n₁) hAD.symm sD tD sA tE
  have hsu : s ≠ u := distinct_line n₃ hFA sF uF sA uB
  have htu : t ≠ u := distinct_line (by
    rw [show ({C,D,F} : Set ℂ) = {F,C,D} by ext z; simp; tauto]
    exact n₄) hCD tC uC tD uF
  have hr : ‖r‖ = 1 := slope_norm hAB
  have hs : ‖s‖ = 1 := slope_norm hAD
  have ht : ‖t‖ = 1 := slope_norm hCD
  have hu : ‖u‖ = 1 := slope_norm hBC
  obtain ⟨a₀, a₁, a₂, a₃, hb, hc, hd, he⟩ := coeffs r s t u b c d e hrs hrt hru hst hsu htu
  change b = poly a₀ a₁ a₂ a₃ r at hb
  change c = poly a₀ a₁ a₂ a₃ s at hc
  change d = poly a₀ a₁ a₂ a₃ t at hd
  change e = poly a₀ a₁ a₂ a₃ u at he
  rw [hb] at rA rB rE
  rw [hc] at sA sD sF
  rw [hd] at tC tD tE
  rw [he] at uB uC uF
  have hC₁ := center_eq hrt hrs hst.symm hEA hED rE tE rA sA tD sD hO₁.1 hO₁.2
  have hC₂ := center_eq hrt hru htu hEB hEC rE tE rB uB tC uC hO₂.1 hO₂.2
  have hC₃ := center_eq hsu hrs.symm hru.symm hFA hFB sF uF sA rA uB rB hO₃.1 hO₃.2
  have hC₄ := center_eq hsu hst htu.symm hFD hFC sF uF sD tD uC tC hO₄.2 hO₄.1
  have hnorm := norm_poly_coeff hsu hr ht hs hu hC₁ hC₂
  obtain ⟨X, hXE, hX₁, hX₂⟩ := twin hr ht hs hu (meet_eq hrt rE tE).2 hC₁.1 hC₂.1 hnorm
  have hnorm' : ‖a₂+a₃*(s+u+r+t)‖ = ‖a₃‖ := by
    simpa only [show s+u+r+t=r+t+s+u by ring] using hnorm
  obtain ⟨Y, hYF, hY₃, hY₄⟩ := twin hs hu hr ht (meet_eq hsu sF uF).2 hC₃.1 hC₄.1 hnorm'
  exact ⟨X, Y, a₀, ‖a₃‖, hXE, hX₁, hX₂, hYF, hY₃, hY₄,
    steiner hr ht hs hC₁.1, steiner hr ht hu hC₂.1,
    steiner hs hu hr hC₃.1, steiner hs hu ht hC₄.1⟩

private abbrev plane := EuclideanSpace ℝ (Fin 2)
private noncomputable def planeIso : plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem transport_line {x y z : plane} (h : z ∈ line[ℝ,x,y]) :
    planeIso z ∈ line[ℝ,planeIso x,planeIso y] := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r, ?_⟩
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul]

private theorem transport_independent {x y z : plane} (h : AffineIndependent ℝ ![x,y,z]) :
    AffineIndependent ℝ ![planeIso x,planeIso y,planeIso z] := by
  let f : plane →ᵃ[ℝ] ℂ := planeIso.toLinearEquiv.toAffineEquiv.toAffineMap
  have hf : Function.Injective f := planeIso.injective
  have he : f ∘ ![x,y,z] = ![planeIso x,planeIso y,planeIso z] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact h.map' f hf

end

end OMA.X_mo_477497

theorem OMA.solution : type_of% @OMA.S_mo_477497.main := by
  open OMA.X_mo_477497 in
  intro A B C D E F O₁ O₂ O₃ O₄ hEAB hECD hFAD hFBC h₁ h₂ h₃ h₄ hO₁ hO₂ hO₃ hO₄
  let g := OMA.X_mo_477497.planeIso
  have he (x y : OMA.X_mo_477497.plane) : dist (g x) (g y) = dist x y := g.isometry.dist_eq _ _
  obtain ⟨X, Y, Z, R, h⟩ := OMA.X_mo_477497.complex_result
    (g A) (g B) (g C) (g D) (g E) (g F) (g O₁) (g O₂) (g O₃) (g O₄)
    (OMA.X_mo_477497.transport_line hEAB) (OMA.X_mo_477497.transport_line hECD)
    (OMA.X_mo_477497.transport_line hFAD) (OMA.X_mo_477497.transport_line hFBC)
    (OMA.X_mo_477497.transport_independent h₁) (OMA.X_mo_477497.transport_independent h₂)
    (OMA.X_mo_477497.transport_independent h₃) (OMA.X_mo_477497.transport_independent h₄)
    (by simpa only [he] using hO₁) (by simpa only [he] using hO₂)
    (by simpa only [he] using hO₃) (by simpa only [he] using hO₄)
  refine ⟨g.symm X, g.symm Y, g.symm Z, R, ?_⟩
  simpa only [← g.isometry.dist_eq, g.apply_symm_apply] using h
