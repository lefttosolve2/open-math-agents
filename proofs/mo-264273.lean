import OMAStatements.S_mo_264273
import Mathlib

noncomputable section

namespace OMA.P264273

open OMA.S_mo_264273

/-! ## Parts 1–4: algebra of the change of coordinates -/

lemma model_Δ : model.Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, model]
  norm_num

lemma part1 (a b c : ℝ) (hz : z a b c ≠ 0) :
    model.Nonsingular (wx a b c) (wy a b c) ↔ cubic a b c = 0 := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero model_Δ,
    WeierstrassCurve.Affine.equation_iff]
  have key : (wy a b c)^2 - ((wx a b c)^3 + 29*(wx a b c)^2 + 240*(wx a b c) + 576)
      = 576 * cubic a b c / (z a b c)^3 := by
    unfold wx wy
    field_simp
    unfold cubic z
    ring
  show (wy a b c)^2 + 0 * wx a b c * wy a b c + 0 * wy a b c
      = (wx a b c)^3 + 29*(wx a b c)^2 + 240*(wx a b c) + 576 ↔ _
  have hz3 : (z a b c)^3 ≠ 0 := pow_ne_zero 3 hz
  constructor
  · intro h
    have h0 : 576 * cubic a b c / (z a b c)^3 = 0 := by rw [← key]; linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · linarith
    · exact absurd h0 hz3
  · intro h
    have h0 : 576 * cubic a b c / (z a b c)^3 = 0 := by rw [h]; simp
    linarith

lemma part2 (a b c : ℝ) (h : cubic a b c = 0) (hz : z a b c = 0) : b = -a ∧ c = 0 := by
  unfold z at hz
  have hc : c = -2*(a+b) := by linarith
  subst hc
  have h3 : (a+b)^3 = 0 := by unfold cubic at h; linear_combination h/3
  have hab : a + b = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h3
  constructor <;> linarith

lemma part3 (x y : ℝ) : z (y-x) (-x-y) (24+4*x) = 24 ∧
    wx (y-x) (-x-y) (24+4*x) = x ∧ wy (y-x) (-x-y) (24+4*x) = y := by
  have hz : z (y-x) (-x-y) (24+4*x) = 24 := by unfold z; ring
  refine ⟨hz, ?_, ?_⟩
  · unfold wx; rw [hz]; ring
  · unfold wy; rw [hz]; ring

lemma part4 (a b c : ℝ) (hz : z a b c ≠ 0) : decode (wx a b c) (wy a b c) =
    (24*a/z a b c, 24*b/z a b c, 24*c/z a b c) := by
  obtain ⟨Z, hZ, rfl⟩ : ∃ Z, Z ≠ 0 ∧ c = Z - 2*(a+b) := ⟨c + 2*(a+b), hz, by ring⟩
  have e : Z - 2*(a+b) + 2*(a+b) = Z := by ring
  simp only [decode, wx, wy, z, e]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> ring

/-! ## Part 5: the explicit chord construction is the group law -/

lemma slope_eq (x X y Y : ℝ) (hxy : ¬(x = X ∧ y = -Y)) :
    model.slope x X y Y = (if x = X then (3*x^2+58*x+240)/(2*y) else (y-Y)/(x-X)) := by
  by_cases hx : x = X
  · subst hx
    have hy : ¬ y = model.negY x Y := by
      simpa [WeierstrassCurve.Affine.negY, model] using hxy
    rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hy, if_pos rfl]
    simp only [WeierstrassCurve.Affine.negY, model]
    congr 1 <;> ring
  · rw [WeierstrassCurve.Affine.slope, if_neg hx, if_neg hx]

lemma part5 (P Q : model.Point) :
    constructSum (coordinates P) (coordinates Q) = coordinates (P + Q) := by
  cases P with
  | zero => cases Q <;> rfl
  | some x y h =>
    cases Q with
    | zero => rfl
    | some X Y h' =>
      by_cases hxy : x = X ∧ y = -Y
      · have hxy' : x = X ∧ y = model.negY X Y := by
          simpa [WeierstrassCurve.Affine.negY, model] using hxy
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
        simp only [constructSum, coordinates, chord, if_pos hxy]
      · have hxy' : ¬(x = X ∧ y = model.negY X Y) := by
          simpa [WeierstrassCurve.Affine.negY, model] using hxy
        rw [WeierstrassCurve.Affine.Point.add_some hxy']
        simp only [constructSum, coordinates, chord, if_neg hxy]
        rw [slope_eq x X y Y hxy]
        generalize (if x = X then (3*x^2+58*x+240)/(2*y) else (y-Y)/(x-X)) = m
        simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, model]
        congr 1
        refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-! ## Part 6: circle intersection -/

lemma part6 (a b : ℝ) (h : ∃ x y : ℝ, distSq x y = b^2 ∧ distSq (x-1) y = a^2) :
    distSq (apexX a b) (apexY a b) = b^2 ∧ distSq (apexX a b-1) (apexY a b) = a^2 := by
  obtain ⟨x, y, h1, h2⟩ := h
  unfold distSq at h1 h2
  have hx : x = apexX a b := by unfold apexX; linarith
  have hnn : 0 ≤ b^2 - (apexX a b)^2 := by rw [← hx]; nlinarith [sq_nonneg y]
  unfold distSq apexY
  rw [Real.sq_sqrt hnn]
  constructor
  · ring
  · unfold apexX; ring

/-! ## Part 7: the four-bar linkage and the bounded oval -/

lemma hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
lemma hs4 : 4 < Real.sqrt 17 := by nlinarith [hs, Real.sqrt_nonneg 17]
lemma hs5 : Real.sqrt 17 < 5 := by nlinarith [hs, Real.sqrt_nonneg 17]
lemma lo_pos : 0 < lo := by unfold lo; linarith [hs5]
lemma lo_lt_hi : lo < hi := by unfold lo hi; linarith [hs4]
lemma hi_lt_outer : hi < outer := by unfold hi outer; linarith [hs4]
lemma hprod : lo * outer = 2 := by unfold lo outer; linear_combination (-1/16 : ℝ) * hs
lemma hsum : lo + outer = 7/2 := by unfold lo outer; ring
lemma hP : Real.sqrt hi ^ 2 = hi := Real.sq_sqrt (by unfold hi; norm_num)
lemma hQ : Real.sqrt lo ^ 2 = lo := Real.sq_sqrt lo_pos.le
lemma hA : barA ^ 2 = outer / 4 := by
  unfold barA
  rw [div_pow, Real.sq_sqrt (by linarith [lo_pos, lo_lt_hi, hi_lt_outer])]
  norm_num
lemma hr : leftRoot^2 + 21*leftRoot + 72 = 0 := by
  unfold leftRoot; linear_combination (9/4 : ℝ) * hs
lemma hr8 : leftRoot < -8 := by unfold leftRoot; linarith [hs4]
lemma hfac (x : ℝ) : polynomial x = (x+8)*(x^2+21*x+72) := by unfold polynomial; ring
lemma poly_left : polynomial leftRoot = 0 := by rw [hfac, hr, mul_zero]

lemma poly_u (u : ℝ) (hu : u ≠ 0) :
    polynomial (-12/u) = 576*(hi-u)*((outer-u)*(u-lo))/u^3 := by
  rw [show (outer-u)*(u-lo) = -u^2+7/2*u-2 by linear_combination u * hsum - hprod]
  unfold polynomial hi
  field_simp
  ring

lemma oval_bounds {x y : ℝ} (h : y^2 = polynomial x) (hx : x < -6) :
    leftRoot ≤ x ∧ x ≤ -8 := by
  have hp : 0 ≤ polynomial x := h ▸ sq_nonneg y
  rw [hfac] at hp
  constructor
  · by_contra hlt
    push_neg at hlt
    have h1 : x^2+21*x+72 = (x - leftRoot)*(x + 21 + leftRoot) := by linear_combination hr
    have h2 : x + 21 + leftRoot < 0 := by
      have : 2*leftRoot + 21 < 0 := by unfold leftRoot; linarith [hs4]
      linarith
    have hq : 0 < x^2+21*x+72 := by
      rw [h1]; exact mul_pos_of_neg_of_neg (by linarith) h2
    have := mul_neg_of_neg_of_pos (by linarith [hr8] : x + 8 < 0) hq
    linarith
  · by_contra hgt
    push_neg at hgt
    have hq : x^2+21*x+72 < 0 := by nlinarith
    have := mul_neg_of_pos_of_neg (by linarith : 0 < x + 8) hq
    linarith

lemma poly_nonneg {t : ℝ} (h1 : leftRoot ≤ t) (h2 : t ≤ -8) : 0 ≤ polynomial t := by
  rw [hfac]
  have e : t^2+21*t+72 = (t - leftRoot)*(t + 21 + leftRoot) := by linear_combination hr
  have h3 : t + 21 + leftRoot ≤ 0 := by unfold leftRoot at *; linarith [hs4]
  have hq : t^2+21*t+72 ≤ 0 := by
    rw [e]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h3
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hq

def oval : Set (ℝ × ℝ) := {w | w.2^2 = polynomial w.1 ∧ w.1 < -6}

def fpos (t : ℝ) : ℝ × ℝ := (t, Real.sqrt (polynomial t))
def fneg (t : ℝ) : ℝ × ℝ := (t, -Real.sqrt (polynomial t))

lemma oval_eq : oval = fpos '' Set.Icc leftRoot (-8) ∪ fneg '' Set.Icc leftRoot (-8) := by
  ext ⟨x, y⟩
  simp only [oval, Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Set.mem_Icc, fpos, fneg,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h, hx⟩
    obtain ⟨h1, h2⟩ := oval_bounds h hx
    rcases le_total 0 y with hy | hy
    · left; exact ⟨x, ⟨h1, h2⟩, rfl, by rw [← h, Real.sqrt_sq hy]⟩
    · right
      exact ⟨x, ⟨h1, h2⟩, rfl, by rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonpos hy, neg_neg]⟩
  · rintro (⟨t, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨t, ⟨h1, h2⟩, rfl, rfl⟩)
    · exact ⟨Real.sq_sqrt (poly_nonneg h1 h2), by linarith⟩
    · exact ⟨by rw [neg_sq, Real.sq_sqrt (poly_nonneg h1 h2)], by linarith⟩

lemma oval_pre : IsPreconnected oval := by
  rw [oval_eq]
  have hc1 : Continuous fpos := by unfold fpos polynomial; fun_prop
  have hc2 : Continuous fneg := by unfold fneg polynomial; fun_prop
  have hl : (leftRoot, (0:ℝ)) ∈ fpos '' Set.Icc leftRoot (-8) :=
    ⟨leftRoot, ⟨le_rfl, hr8.le⟩, by simp [fpos, poly_left]⟩
  have hr' : (leftRoot, (0:ℝ)) ∈ fneg '' Set.Icc leftRoot (-8) :=
    ⟨leftRoot, ⟨le_rfl, hr8.le⟩, by simp [fneg, poly_left]⟩
  exact IsPreconnected.union (leftRoot, 0) hl hr'
    (isPreconnected_Icc.image _ hc1.continuousOn) (isPreconnected_Icc.image _ hc2.continuousOn)

lemma comp_eq : connectedComponentIn realCurve (leftRoot, 0) = oval := by
  have hmem : (leftRoot, (0:ℝ)) ∈ oval :=
    ⟨by simp [poly_left], by linarith [hr8]⟩
  have hsub : oval ⊆ realCurve := fun w hw => hw.1
  apply Set.Subset.antisymm
  · have hpre := isPreconnected_connectedComponentIn (F := realCurve) (x := (leftRoot, (0:ℝ)))
    have hcsub := connectedComponentIn_subset realCurve (leftRoot, (0:ℝ))
    have hu : connectedComponentIn realCurve (leftRoot, (0:ℝ)) ⊆ {w : ℝ × ℝ | w.1 < -6} := by
      refine hpre.subset_left_of_subset_union (isOpen_lt continuous_fst continuous_const)
        (isOpen_lt continuous_const continuous_fst : IsOpen {w : ℝ × ℝ | (-6:ℝ) < w.1}) ?_ ?_ ?_
      · exact Set.disjoint_left.2 fun w h1 h2 => by
          simp only [Set.mem_setOf_eq] at h1 h2; linarith
      · intro w hw
        have h := hcsub hw
        change w.2^2 = polynomial w.1 at h
        simp only [Set.mem_union, Set.mem_setOf_eq]
        rcases lt_trichotomy w.1 (-6) with h1 | h1 | h1
        · exact Or.inl h1
        · rw [h1] at h; unfold polynomial at h; nlinarith [sq_nonneg w.2]
        · exact Or.inr h1
      · exact ⟨(leftRoot, 0), mem_connectedComponentIn (hsub hmem), hmem.2⟩
    exact fun w hw => ⟨hcsub hw, hu hw⟩
  · exact oval_pre.subset_connectedComponentIn hmem hsub

lemma key_alg (u P Q fx fy : ℝ) (hP : P^2 = hi) (hQ : Q^2 = lo) (hu : u ≠ 0)
    (hfx : 4*u*fx^2 = (u+P*Q)^2) :
    fx^2 + fy^2 = ((P+Q)/2)^2 ↔ 4*u*fy^2 = (hi-u)*(u-lo) := by
  constructor
  · intro h
    linear_combination 4*u*h - hfx + (u - Q^2)*hP + (u - hi)*hQ
  · intro h
    have h4 : (4*u) * (fx^2 + fy^2) = (4*u) * ((P+Q)/2)^2 := by
      linear_combination hfx + h - (u - Q^2)*hP - (u - hi)*hQ
    exact mul_left_cancel₀ (by positivity) h4

lemma key_y (u ey fy : ℝ) (hu : 0 < u) (hou : u < outer) (hey : 4*ey^2 = outer - u) :
    (96*ey*fy/u)^2 = polynomial (-12/u) ↔ 4*u*fy^2 = (hi-u)*(u-lo) := by
  have e1 : (96*ey*fy/u)^2 = 2304*(outer-u)*fy^2/u^2 := by
    rw [div_pow]; congr 1; linear_combination 2304*fy^2*hey
  rw [e1, poly_u u hu.ne', div_eq_div_iff (by positivity) (by positivity)]
  have hne : 576*(outer-u)*u^2 ≠ 0 := by
    have : 0 < outer - u := by linarith
    positivity
  constructor
  · intro h
    have h0 : 576*(outer-u)*u^2*(4*u*fy^2 - (hi-u)*(u-lo)) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hne)
  · intro h
    linear_combination 576*(outer-u)*u^2*h

lemma fwd_props (s : Placement) : s.ex = s.d/2 ∧ 4*s.ey^2 = outer - s.d^2 ∧
    2*s.d*s.fx = s.d^2 + Real.sqrt hi * Real.sqrt lo ∧
    4*s.d^2*s.fy^2 = (hi - s.d^2)*(s.d^2-lo) := by
  have ae := s.ae
  have be := s.be
  have af := s.af
  have bf := s.bf
  have hd := s.diagPos
  unfold distSq at ae be af bf
  unfold barC at af
  unfold barD at bf
  have hex : s.ex = s.d/2 := by
    have : s.d*(2*s.ex - s.d) = 0 := by linear_combination ae - be
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hfx : 2*s.d*s.fx = s.d^2 + Real.sqrt hi * Real.sqrt lo := by
    linear_combination af - bf
  refine ⟨hex, ?_, hfx, ?_⟩
  · rw [hex] at ae; linear_combination 4*ae + 4*hA
  · have h4 : 4*s.d^2*s.fx^2 = (s.d^2 + Real.sqrt hi * Real.sqrt lo)^2 := by
      rw [← hfx]; ring
    exact (key_alg (s.d^2) _ _ s.fx s.fy hP hQ (by positivity) h4).1 af

lemma y_rewrite (d ey fy : ℝ) (hd : 0 < d) :
    24*(2*d*ey)*(2*d*fy)/(d^2)^2 = 96*ey*fy/d^2 := by
  field_simp; ring

lemma fwd_mem (s : Placement) :
    (-12/s.d^2, 24*(2*s.d*s.ey)*(2*s.d*s.fy)/(s.d^2)^2) ∈ oval := by
  obtain ⟨_, hey, _, hfy⟩ := fwd_props s
  have hd := s.diagPos
  have hep := s.elbowPos
  have hu : 0 < s.d^2 := by positivity
  have hou : s.d^2 < outer := by nlinarith
  have hhi : s.d^2 ≤ hi := by
    by_contra hc
    push_neg at hc
    have : (hi - s.d^2)*(s.d^2-lo) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith [lo_lt_hi])
    nlinarith [sq_nonneg s.fy]
  refine ⟨?_, ?_⟩
  · show (24*(2*s.d*s.ey)*(2*s.d*s.fy)/(s.d^2)^2)^2 = polynomial (-12/s.d^2)
    rw [y_rewrite _ _ _ hd]
    exact (key_y _ _ _ hu hou hey).2 hfy
  · show -12/s.d^2 < -6
    rw [div_lt_iff₀ hu]
    unfold hi at hhi
    linarith

lemma inv_props (u y : ℝ) (hlo : lo ≤ u) (hhi : u ≤ hi) (hy : y^2 = polynomial (-12/u)) :
    0 < Real.sqrt u ∧ 0 < Real.sqrt (outer - u) / 2 ∧
    distSq (Real.sqrt u / 2) (Real.sqrt (outer - u) / 2) = barA^2 ∧
    distSq (Real.sqrt u / 2 - Real.sqrt u) (Real.sqrt (outer - u) / 2) = barA^2 ∧
    distSq ((u + Real.sqrt hi * Real.sqrt lo) / (2 * Real.sqrt u))
      (y * u / (96 * (Real.sqrt (outer - u) / 2))) = barC^2 ∧
    distSq ((u + Real.sqrt hi * Real.sqrt lo) / (2 * Real.sqrt u) - Real.sqrt u)
      (y * u / (96 * (Real.sqrt (outer - u) / 2))) = barD^2 := by
  have hu : 0 < u := lt_of_lt_of_le lo_pos hlo
  have hou : 0 < outer - u := by linarith [hi_lt_outer]
  have hd : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hd2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have he : 0 < Real.sqrt (outer - u) / 2 := by positivity
  have he2 : 4*(Real.sqrt (outer - u) / 2)^2 = outer - u := by
    rw [div_pow, Real.sq_sqrt hou.le]; ring
  set d := Real.sqrt u
  set ey := Real.sqrt (outer - u) / 2
  set fx := (u + Real.sqrt hi * Real.sqrt lo) / (2 * d)
  set fy := y * u / (96 * ey)
  have hyfy : y = 96*ey*fy/u := by
    simp only [fy]; field_simp
  have hfy : 4*u*fy^2 = (hi-u)*(u-lo) := by
    rw [hyfy] at hy
    exact (key_y u ey fy hu (by linarith) he2).1 hy
  have hfx' : 2*d*fx = u + Real.sqrt hi * Real.sqrt lo := by
    simp only [fx]; field_simp
  have hfx : 4*u*fx^2 = (u + Real.sqrt hi * Real.sqrt lo)^2 := by
    rw [← hfx', ← hd2]; ring
  have haf := (key_alg u _ _ fx fy hP hQ hu.ne' hfx).2 hfy
  refine ⟨hd, he, ?_, ?_, ?_, ?_⟩
  · unfold distSq; rw [hA]; linear_combination hd2/4 + he2/4
  · unfold distSq; rw [hA]; linear_combination hd2/4 + he2/4
  · unfold distSq barC; exact haf
  · unfold distSq barD
    linear_combination haf - hfx' + hd2

lemma inv_hy {w : ℝ × ℝ} (hw : w ∈ oval) : w.2^2 = polynomial (-12/(-12/w.1)) := by
  have hx : w.1 ≠ 0 := by linarith [hw.2]
  rw [show -12/(-12/w.1) = w.1 by field_simp]
  exact hw.1

lemma inv_u {w : ℝ × ℝ} (hw : w ∈ oval) : lo ≤ -12/w.1 ∧ -12/w.1 ≤ hi := by
  obtain ⟨h1, h2⟩ := oval_bounds hw.1 hw.2
  have hx : w.1 < 0 := by linarith
  have hlr : leftRoot * lo = -12 := by unfold leftRoot lo; linear_combination (3/8 : ℝ) * hs
  constructor
  · rw [le_div_iff_of_neg hx]; nlinarith [lo_pos]
  · rw [div_le_iff_of_neg hx]; unfold hi; linarith

def toPl (w : ℝ × ℝ) (hw : w ∈ oval) : Placement :=
  let u := -12/w.1
  have H := inv_props u w.2 (inv_u hw).1 (inv_u hw).2 (inv_hy hw)
  { d := Real.sqrt u
    ex := Real.sqrt u / 2
    ey := Real.sqrt (outer - u) / 2
    fx := (u + Real.sqrt hi * Real.sqrt lo) / (2 * Real.sqrt u)
    fy := w.2 * u / (96 * (Real.sqrt (outer - u) / 2))
    diagPos := H.1
    elbowPos := H.2.1
    ae := H.2.2.1
    be := H.2.2.2.1
    af := H.2.2.2.2.1
    bf := H.2.2.2.2.2 }

lemma Placement.ext' {s t : Placement} (h1 : s.d = t.d) (h2 : s.ex = t.ex) (h3 : s.ey = t.ey)
    (h4 : s.fx = t.fx) (h5 : s.fy = t.fy) : s = t := by
  cases s; cases t
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

def ovalEquiv : Placement ≃ oval where
  toFun s := ⟨(-12/s.d^2, 24*(2*s.d*s.ey)*(2*s.d*s.fy)/(s.d^2)^2), fwd_mem s⟩
  invFun w := toPl w.1 w.2
  left_inv s := by
    obtain ⟨hex, hey, hfx, _⟩ := fwd_props s
    have hd := s.diagPos
    have hep := s.elbowPos
    have hu : -12/(-12/s.d^2) = s.d^2 := by field_simp
    have hsd : Real.sqrt (s.d^2) = s.d := Real.sqrt_sq hd.le
    have hse : Real.sqrt (outer - s.d^2) / 2 = s.ey := by
      rw [← hey, show 4*s.ey^2 = (2*s.ey)^2 by ring, Real.sqrt_sq (by linarith)]; ring
    apply Placement.ext' <;> simp only [toPl] <;> rw [hu]
    · exact hsd
    · rw [hsd, hex]
    · exact hse
    · rw [hsd, ← hfx]; field_simp
    · rw [hse]; field_simp; ring
  right_inv w := by
    obtain ⟨⟨x, y⟩, hw⟩ := w
    have hx : x < 0 := by have := hw.2; simp only at this; linarith
    have hu : 0 < -12/x := div_pos_of_neg_of_neg (by norm_num) hx
    have he : 0 < Real.sqrt (outer - (-12/x)) / 2 := (inv_props _ y (inv_u hw).1 (inv_u hw).2
      (inv_hy hw)).2.1
    apply Subtype.ext
    simp only [toPl]
    refine Prod.ext ?_ ?_
    · simp only; rw [Real.sq_sqrt hu.le]; field_simp
    · simp only
      rw [y_rewrite _ _ _ (Real.sqrt_pos.2 hu), Real.sq_sqrt hu.le]
      field_simp
      have he' : 0 < Real.sqrt (outer - -(12/x)) := by rw [← neg_div]; linarith
      exact mul_div_cancel_left₀ y (mul_ne_zero hx.ne he'.ne')

lemma part7 : ∃ F : Placement ≃ connectedComponentIn realCurve (leftRoot,0), ∀ s : Placement,
    (F s).val = (-12/s.d^2,24*(2*s.d*s.ey)*(2*s.d*s.fy)/(s.d^2)^2) :=
  ⟨ovalEquiv.trans (Equiv.setCongr comp_eq.symm), fun _ => rfl⟩

end OMA.P264273

open OMA.P264273 in
theorem OMA.solution : type_of% @OMA.S_mo_264273.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7⟩
