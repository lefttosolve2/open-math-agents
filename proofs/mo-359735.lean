import OMAStatements.S_mo_359735
import Mathlib

namespace D8Ellipse
open MeasureTheory Set
noncomputable section

lemma sqrt_sum_le_iff (A B L : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    Real.sqrt A+Real.sqrt B ≤ L ↔
      A+B ≤ L^2 ∧ 4*A*B ≤ (L^2-A-B)^2 := by
  let a := Real.sqrt A
  let b := Real.sqrt B
  have ha : 0 ≤ a := Real.sqrt_nonneg A
  have hb : 0 ≤ b := Real.sqrt_nonneg B
  have ha2 : a^2=A := Real.sq_sqrt hA
  have hb2 : b^2=B := Real.sq_sqrt hB
  have hp : 0 ≤ 2*a*b := by positivity
  have he : (2*a*b)^2=4*A*B := by
    simp only [mul_pow,ha2,hb2]
    ring
  change a+b ≤ L ↔ _
  constructor
  · intro h
    have hs : (a+b)^2 ≤ L^2 := (sq_le_sq₀ (by positivity) hL).2 h
    have hgap : 2*a*b ≤ L^2-A-B := by nlinarith only [hs,ha2,hb2]
    have hgap0 : 0 ≤ L^2-A-B := hp.trans hgap
    refine ⟨by nlinarith only [ha2,hb2,hs,hp],?_⟩
    have hs2 := (sq_le_sq₀ hp hgap0).2 hgap
    simpa only [he] using hs2
  · rintro ⟨hs,ht⟩
    have hgap0 : 0 ≤ L^2-A-B := by linarith
    have hab : 2*a*b ≤ L^2-A-B := (sq_le_sq₀ hp hgap0).1 (by simpa only [he] using ht)
    have hs2 : (a+b)^2 ≤ L^2 := by nlinarith only [ha2,hb2,hab]
    exact (sq_le_sq₀ (by positivity) hL).1 hs2

lemma focal_quadratic (X Y hx hy L : ℝ) (hL : 0 < L)
    (hK : 0 < L^2-hx^2-hy^2) :
    Real.sqrt ((X+hx/2)^2+(Y+hy/2)^2)+
      Real.sqrt ((X-hx/2)^2+(Y-hy/2)^2) ≤ L ↔
      4*((L^2-hx^2)*X^2+(L^2-hy^2)*Y^2-2*hx*hy*X*Y) ≤
        L^2*(L^2-hx^2-hy^2) := by
  let A := (X+hx/2)^2+(Y+hy/2)^2
  let B := (X-hx/2)^2+(Y-hy/2)^2
  let Q := (L^2-hx^2)*X^2+(L^2-hy^2)*Y^2-2*hx*hy*X*Y
  let K := L^2-hx^2-hy^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hid : (L^2-A-B)^2-4*A*B=L^2*K-4*Q := by
    dsimp [A,B,K,Q]
    ring
  change Real.sqrt A+Real.sqrt B ≤ L ↔ 4*Q ≤ L^2*K
  rw [sqrt_sum_le_iff A B L hA hB hL.le]
  constructor
  · rintro ⟨hs,ht⟩
    linarith only [hid,ht]
  · intro hq
    have hm : K*(4*(X^2+Y^2)) ≤ K*L^2 := by
      dsimp [Q,K] at hq ⊢
      nlinarith only [hq,sq_nonneg (X*hy-Y*hx)]
    have hr : 4*(X^2+Y^2) ≤ L^2 := (mul_le_mul_iff_right₀ hK).1 (by simpa only [mul_comm] using hm)
    have hsum : A+B ≤ L^2 := by
      dsimp [A,B]
      nlinarith only [hr,hK]
    exact ⟨hsum,by linarith only [hid,hq]⟩

lemma quadratic_interval (A B C D Y : ℝ) (hA : 0 < A) (hD : D=B^2-A*C) :
    A*Y^2-2*B*Y+C ≤ 0 ↔
      Y ∈ (if D < 0 then Set.Icc (1:ℝ) 0 else
        Set.Icc ((B-Real.sqrt D)/A) ((B+Real.sqrt D)/A)) := by
  have hid : (A*Y-B)^2-D=A*(A*Y^2-2*B*Y+C) := by rw [hD]; ring
  have hsq : A*Y^2-2*B*Y+C ≤ 0 ↔ (A*Y-B)^2 ≤ D := by
    constructor
    · intro h
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hA.le h,hid]
    · intro h
      have hm : A*(A*Y^2-2*B*Y+C) ≤ 0 := by linarith only [hid,h]
      exact (mul_le_mul_iff_right₀ hA).1 (by simpa only [mul_zero] using hm)
  rw [hsq]
  split_ifs with hn
  · have hempty : Set.Icc (1:ℝ) 0=∅ := Set.Icc_eq_empty_of_lt (by norm_num)
    rw [hempty]
    simp only [Set.mem_empty_iff_false,iff_false]
    intro hs
    nlinarith only [sq_nonneg (A*Y-B),hs,hn]
  · have hD0 : 0 ≤ D := le_of_not_gt hn
    rw [Real.sq_le hD0,Set.mem_Icc]
    constructor
    · rintro ⟨hl,hu⟩
      constructor
      · apply (div_le_iff₀ hA).2
        linarith
      · apply (le_div_iff₀ hA).2
        linarith
    · rintro ⟨hl,hu⟩
      have hl' := (div_le_iff₀ hA).1 hl
      have hu' := (le_div_iff₀ hA).1 hu
      constructor <;> linarith

lemma filled_section (e : OMA.S_mo_359735.Oval) (hL : 0 < e.major)
    (hK : 0 < e.major^2-e.hx^2-e.hy^2) (x y : ℝ) :
    OMA.S_mo_359735.filled e (x,y) ↔ y ∈ Set.Icc (OMA.S_mo_359735.bounds e x).1 (OMA.S_mo_359735.bounds e x).2 := by
  let X := x-e.mx
  let Y := y-e.my
  let A := e.major^2-e.hy^2
  let B := e.hx*e.hy*X
  let C := (e.major^2-e.hx^2)*X^2-e.major^2*(e.major^2-e.hx^2-e.hy^2)/4
  let D := e.major^2*(e.major^2-e.hx^2-e.hy^2)*(A/4-X^2)
  have hA : 0 < A := by dsimp [A]; nlinarith only [hK,sq_nonneg e.hx]
  have hD : D=B^2-A*C := by dsimp [A,B,C,D]; ring
  have hquad : OMA.S_mo_359735.filled e (x,y) ↔ A*Y^2-2*B*Y+C ≤ 0 := by
    unfold OMA.S_mo_359735.filled
    change Real.sqrt ((X+e.hx/2)^2+(Y+e.hy/2)^2)+
      Real.sqrt ((X-e.hx/2)^2+(Y-e.hy/2)^2) ≤ e.major ↔ _
    rw [focal_quadratic X Y e.hx e.hy e.major hL hK]
    dsimp [A,B,C]
    constructor <;> intro h <;> nlinarith only [h]
  rw [hquad,quadratic_interval A B C D Y hA hD]
  by_cases hn : D < 0
  · have hb : OMA.S_mo_359735.bounds e x=(1,0) := by
      dsimp only [OMA.S_mo_359735.bounds]
      exact if_pos hn
    rw [if_pos hn,hb]
    have hempty : Set.Icc (1:ℝ) 0=∅ := Set.Icc_eq_empty_of_lt (by norm_num)
    simp only [hempty,Set.mem_empty_iff_false]
  · have hb : OMA.S_mo_359735.bounds e x=(e.my+(B-Real.sqrt D)/A,e.my+(B+Real.sqrt D)/A) := by
      dsimp only [OMA.S_mo_359735.bounds]
      exact if_neg hn
    rw [if_neg hn,hb]
    simp only [Set.mem_Icc]
    dsimp [Y]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

lemma apex_metrics (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hca : c < a+b) (hab : a < b+c) (hbc : b < c+a) :
    (OMA.S_mo_359735.apexX a b c)^2+(OMA.S_mo_359735.apexY a b c)^2=b^2 ∧
      (OMA.S_mo_359735.apexX a b c-c)^2+(OMA.S_mo_359735.apexY a b c)^2=a^2 := by
  let x := OMA.S_mo_359735.apexX a b c
  have hx : 2*c*x=b^2+c^2-a^2 := by
    dsimp [x,OMA.S_mo_359735.apexX]
    field_simp
  have hl : -b < x := by
    apply (mul_lt_mul_iff_right₀ hc).1
    have hp : 0 < (b+c-a)*(b+c+a) := mul_pos (by linarith) (by linarith)
    nlinarith only [hx,hp]
  have hu : x < b := by
    apply (mul_lt_mul_iff_right₀ hc).1
    have hp : 0 < (a-b+c)*(a+b-c) := mul_pos (by linarith) (by linarith)
    nlinarith only [hx,hp]
  have hrad : 0 ≤ b^2-x^2 := by
    have hp : 0 < (x+b)*(b-x) := mul_pos (by linarith) (by linarith)
    nlinarith only [hp]
  have hy : (OMA.S_mo_359735.apexY a b c)^2=b^2-x^2 := Real.sq_sqrt hrad
  change x^2+(OMA.S_mo_359735.apexY a b c)^2=b^2 ∧ (x-c)^2+(OMA.S_mo_359735.apexY a b c)^2=a^2
  constructor <;> nlinarith only [hx,hy]

lemma good_ovals (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hca : c < a+b) (hab : a < b+c) (hbc : b < c+a) :
    (0 < (OMA.S_mo_359735.abOval a b c).major ∧
      0 < (OMA.S_mo_359735.abOval a b c).major^2-(OMA.S_mo_359735.abOval a b c).hx^2-(OMA.S_mo_359735.abOval a b c).hy^2) ∧
    (0 < (OMA.S_mo_359735.bcOval a b c).major ∧
      0 < (OMA.S_mo_359735.bcOval a b c).major^2-(OMA.S_mo_359735.bcOval a b c).hx^2-(OMA.S_mo_359735.bcOval a b c).hy^2) ∧
    (0 < (OMA.S_mo_359735.caOval a b c).major ∧
      0 < (OMA.S_mo_359735.caOval a b c).major^2-(OMA.S_mo_359735.caOval a b c).hx^2-(OMA.S_mo_359735.caOval a b c).hy^2) := by
  have hm := apex_metrics a b c ha hb hc hca hab hbc
  have h1 : 0 < (a+b-c)*(a+b+c) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < (b+c-a)*(b+c+a) := mul_pos (by linarith) (by linarith)
  have h3 : 0 < (c+a-b)*(c+a+b) := mul_pos (by linarith) (by linarith)
  dsimp only [OMA.S_mo_359735.abOval,OMA.S_mo_359735.bcOval,OMA.S_mo_359735.caOval,OMA.S_mo_359735.oval]
  refine ⟨⟨by positivity,?_⟩,⟨by positivity,?_⟩,⟨by positivity,?_⟩⟩
  · nlinarith only [h1]
  · nlinarith only [h2,hm.2]
  · nlinarith only [h3,hm.1]

lemma filled_closed (e : OMA.S_mo_359735.Oval) : IsClosed {p : OMA.S_mo_359735.Pt | OMA.S_mo_359735.filled e p} := by
  unfold OMA.S_mo_359735.filled
  apply isClosed_le <;> fun_prop

lemma common_measurable (e f g : OMA.S_mo_359735.Oval) : MeasurableSet (OMA.S_mo_359735.common e f g) := by
  have h : IsClosed (OMA.S_mo_359735.common e f g) :=
    (filled_closed e).inter ((filled_closed f).inter (filled_closed g))
  exact h.measurableSet

lemma slice_intersection (e f g : OMA.S_mo_359735.Oval)
    (heL : 0 < e.major) (heK : 0 < e.major^2-e.hx^2-e.hy^2)
    (hfL : 0 < f.major) (hfK : 0 < f.major^2-f.hx^2-f.hy^2)
    (hgL : 0 < g.major) (hgK : 0 < g.major^2-g.hx^2-g.hy^2) (x : ℝ) :
    Prod.mk x ⁻¹' OMA.S_mo_359735.common e f g =
      Set.Icc (max (OMA.S_mo_359735.bounds e x).1 (max (OMA.S_mo_359735.bounds f x).1 (OMA.S_mo_359735.bounds g x).1))
        (min (OMA.S_mo_359735.bounds e x).2 (min (OMA.S_mo_359735.bounds f x).2 (OMA.S_mo_359735.bounds g x).2)) := by
  ext y
  change (OMA.S_mo_359735.filled e (x,y) ∧ OMA.S_mo_359735.filled f (x,y) ∧ OMA.S_mo_359735.filled g (x,y)) ↔ _
  rw [filled_section e heL heK x y,filled_section f hfL hfK x y,
    filled_section g hgL hgK x y]
  simp only [Set.mem_Icc,max_le_iff,le_min_iff]
  tauto

lemma area_quadrature (e f g : OMA.S_mo_359735.Oval)
    (heL : 0 < e.major) (heK : 0 < e.major^2-e.hx^2-e.hy^2)
    (hfL : 0 < f.major) (hfK : 0 < f.major^2-f.hx^2-f.hy^2)
    (hgL : 0 < g.major) (hgK : 0 < g.major^2-g.hx^2-g.hy^2) :
    volume (OMA.S_mo_359735.common e f g)=∫⁻ x : ℝ,OMA.S_mo_359735.width e f g x := by
  calc
    volume (OMA.S_mo_359735.common e f g)=∫⁻ x : ℝ,volume (Prod.mk x ⁻¹' OMA.S_mo_359735.common e f g) := by
      rw [Measure.volume_eq_prod,Measure.prod_apply (common_measurable e f g)]
    _ = ∫⁻ x : ℝ,OMA.S_mo_359735.width e f g x := by
      apply lintegral_congr
      intro x
      rw [slice_intersection e f g heL heK hfL hfK hgL hgK x,Real.volume_Icc]
      rfl

lemma whole : ∀ a b c : ℝ,0 < a → 0 < b → 0 < c → c < a+b → a < b+c → b < c+a →
    volume (OMA.S_mo_359735.common (OMA.S_mo_359735.abOval a b c) (OMA.S_mo_359735.bcOval a b c) (OMA.S_mo_359735.caOval a b c))=OMA.S_mo_359735.areaFromSides a b c := by
  intro a b c ha hb hc hca hab hbc
  obtain ⟨he,hf,hg⟩ := good_ovals a b c ha hb hc hca hab hbc
  exact area_quadrature _ _ _ he.1 he.2 hf.1 hf.2 hg.1 hg.2

end
end D8Ellipse

theorem OMA.solution : type_of% @OMA.S_mo_359735.main := D8Ellipse.whole
