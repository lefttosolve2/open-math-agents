import OMAStatements.S_mo_234449
import Mathlib

namespace InteriorSystem
open Polynomial

def ratioEq (a b c u v w : ℝ) : Prop :=
  a = (1+c-Real.sqrt (b*c)*Real.sqrt u)/(1+Real.sqrt (c/b)*Real.sqrt u) ∧
  b = (2-c-Real.sqrt ((1-c)*a)*Real.sqrt v)/(1+Real.sqrt ((1-c)/a)*Real.sqrt v) ∧
  c = (2-b-Real.sqrt ((1-a)*(1-b))*Real.sqrt w)/(1+Real.sqrt ((1-b)/(1-a))*Real.sqrt w)

private theorem radical (x y z S q : ℝ) (h : 0 < y) (hz : 0 < z) (hq : 0 < q) :
    x = (S - Real.sqrt (y*z)*Real.sqrt q)/(1+Real.sqrt (z/y)*Real.sqrt q) ↔
    S-x = (x+y)*(Real.sqrt (z/y)*Real.sqrt q) := by
  have h' : Real.sqrt (y*z) = y * Real.sqrt (z/y) := by
    rw [Real.sqrt_mul h.le,Real.sqrt_div hz.le]
    field_simp
    nlinarith [Real.mul_self_sqrt h.le]
  rw [eq_div_iff (by positivity : (1+Real.sqrt (z/y)*Real.sqrt q) ≠ 0),h']
  constructor <;> intro h <;> linarith only [h]

private theorem squared (s a y z q : ℝ) (hs : 0 < s) (ha : 0 < a)
    (hy : 0 < y) (hz : 0 < z) (hq : 0 < q) :
    s = a*(Real.sqrt (z/y)*Real.sqrt q) ↔ y*s^2 = q*z*a^2 := by
  have h' := Real.sq_sqrt (div_nonneg hz.le hy.le)
  have hq' := Real.sq_sqrt hq.le
  have eq : (a*(Real.sqrt (z/y)*Real.sqrt q))^2 = a^2*(z/y)*q := by rw [mul_pow,mul_pow,h',hq']; ring
  rw [← (sq_eq_sq₀ hs.le (by positivity)),eq]
  field_simp

/-- Two cubics in the second unknown. Their coefficients are polynomial in
t, the ratio of the square roots of the third and second unknowns. -/
noncomputable def cubics {R : Type} [CommRing R] (d v w t : R) : R[X] × R[X] :=
  let D := C (1+d*t)
  let H := 1+C (1+t^2)*X
  let K := 3-H
  let A := 1+C (t^2-d*t)*X
  (D*A*K^2-C v*(1-C (t^2)*X)*H^2,
   D*(C d+C (d-t)*X)*K^2-C (w*d^2*t)*(1-X)*H^2)

private theorem degrees (d v w t : ℝ) :
    (cubics d v w t).1.natDegree ≤ 3 ∧ (cubics d v w t).2.natDegree ≤ 3 := by
  dsimp [cubics]
  constructor <;> compute_degree

noncomputable def eliminant (d v w : ℝ) : ℝ[X] :=
  let p := cubics (C d) (C v) (C w) (X : ℝ[X])
  p.1.resultant p.2 3 3

private theorem eval_eliminant (d v w t : ℝ) :
    (eliminant d v w).eval t = (cubics d v w t).1.resultant (cubics d v w t).2 3 3 := by
  unfold eliminant
  change evalRingHom t _ = _
  rw [← resultant_map_map]
  congr 1 <;> simp [cubics]

theorem nonzero_eliminant {d v w : ℝ} (hd : 0 < d) (hv : 0 < v) : eliminant d v w ≠ 0 := by
  intro he
  have hz := congrArg (eval 0) he
  rw [eval_eliminant,eval_zero] at hz
  let p := (cubics d v w 0).1
  let f : ℝ[X] := X - C (-1)
  let g : ℝ[X] := X - C 2
  have hg : (cubics d v w 0).2 = C d * (f * g^2) := by simp [cubics,f,g]; rw [show C (2:ℝ) = (2:ℝ[X]) from rfl]; ring
  have hf : f.natDegree=1 := natDegree_X_sub_C _
  have hgg : (g^2).natDegree=2 := by simp [g,natDegree_pow]
  have hdeg := (degrees d v w 0).1
  change p.resultant (cubics d v w 0).2 3 3 = 0 at hz
  rw [hg,resultant_C_mul_right, show 3 = f.natDegree+(g^2).natDegree by rw [hf,hgg]] at hz
  have hprod := resultant_mul_right p f (g^2) 3 hdeg
  have hr1 : p.resultant f 3 f.natDegree = -(p.eval (-1)) := by
    rw [hf]
    have h := resultant_X_sub_C_pow_right p (-1) 3 1 hdeg
    rw [pow_one] at h
    exact h.trans (by norm_num)
  have hr2 : p.resultant (g^2) 3 (g^2).natDegree = (p.eval 2)^2 := by
    rw [hgg]
    convert resultant_X_sub_C_pow_right p 2 3 2 hdeg using 1; norm_num [g]
  have hv1 : p.eval (-1)=9 := by norm_num [p,cubics]
  have hv2 : p.eval 2 = -9*v := by norm_num [p,cubics]; ring
  have hn : p.resultant (f*g^2) 3 (f.natDegree+(g^2).natDegree) ≠ 0 := by
    rw [hprod,hr1,hr2,hv1,hv2]; positivity
  apply hn
  rw [hf,hgg]
  exact (mul_eq_zero.mp (show d^3*p.resultant (f*g^2) 3 3 = 0 by simpa only [hf,hgg] using hz)).resolve_left (pow_ne_zero 3 hd.ne')

theorem common_root {d v w t b : ℝ} (hp : (cubics d v w t).1.eval b = 0)
    (hq : (cubics d v w t).2.eval b = 0) : (eliminant d v w).eval t = 0 := by
  rw [eval_eliminant]
  obtain ⟨p,q,-,-,he⟩ := exists_mul_add_mul_eq_C_resultant _ _ (degrees d v w t).1
    (degrees d v w t).2 (by norm_num)
  simpa [hp,hq] using (congrArg (eval b) he).symm

/-- Eliminate the square roots without introducing extraneous interior
solutions: both sides before each squaring are strictly positive. -/
theorem cube_criterion {a b c d v w : ℝ} (ha : 0<a) (ha' : a<1) (hb : 0<b)
    (hb' : b<1) (hc : 0<c) (hc' : c<1) (hd : 0<d) (hv : 0<v) (hw : 0<w) :
    ratioEq a b c (d^2) v w ↔
    1+c-a = (a+b)*(Real.sqrt (c/b)*d) ∧
    a*(2-c-b)^2 = v*(1-c)*(b+a)^2 ∧
    (1-a)*(2-b-c)^2 = w*(1-b)*(c+(1-a))^2 := by
  rw [ratioEq,mul_comm (1-c) a,radical a b c _ _ hb hc (by positivity),
    radical b a (1-c) _ _ ha (by linarith) hv,
    radical c (1-a) (1-b) _ _ (by linarith) (by linarith) hw,
    Real.sqrt_sq hd.le,
    squared (2-c-b) (b+a) a (1-c) v (by linarith) (by positivity) ha (by linarith) hv,
    squared (2-b-c) (c+(1-a)) (1-a) (1-b) w (by linarith) (by linarith) (by linarith) (by linarith) hw]

noncomputable def firstCoord (d t b : ℝ) := (1+(t^2-d*t)*b)/(1+d*t)

theorem classify {a b c d v w : ℝ} (ha : 0<a) (ha' : a<1) (hb : 0<b) (hb' : b<1)
    (hc : 0<c) (hc' : c<1) (hd : 0<d) (hv : 0<v) (hw : 0<w) :
    ratioEq a b c (d^2) v w ↔
      ∃ t > 0, (eliminant d v w).IsRoot t ∧ c=t^2*b ∧ a=firstCoord d t b ∧
        (cubics d v w t).1.IsRoot b ∧ (cubics d v w t).2.IsRoot b := by
  rw [cube_criterion ha ha' hb hb' hc hc' hd hv hw]
  let t := Real.sqrt (c/b)
  have ht : 0<t := Real.sqrt_pos.mpr (by positivity)
  have hct : c=t^2*b := by rw [show t^2=c/b from Real.sq_sqrt (by positivity)]; field_simp
  have he : (1+c-a = (a+b)*(t*d)) ↔ a=firstCoord d t b := by
    rw [firstCoord,eq_div_iff (by positivity : 1+d*t ≠ 0),hct]
    constructor <;> intro h <;> linarith only [h]
  have res (hA : a=firstCoord d t b) :
      (a*(2-c-b)^2 = v*(1-c)*(b+a)^2 ∧ (1-a)*(2-b-c)^2 = w*(1-b)*(c+(1-a))^2) ↔
      (cubics d v w t).1.IsRoot b ∧ (cubics d v w t).2.IsRoot b := by
    have hp : (cubics d v w t).1.eval b =
        (1+d*t)^2*(a*(2-c-b)^2-v*(1-c)*(b+a)^2) := by
      simp [cubics,hA,hct,firstCoord]
      field_simp; ring
    have hq : t*(cubics d v w t).2.eval b =
        (1+d*t)^2*((1-a)*(2-b-c)^2-w*(1-b)*(c+(1-a))^2) := by
      simp [cubics,hA,hct,firstCoord]
      field_simp; ring
    have hD : (1+d*t)^2 ≠ 0 := by positivity
    constructor
    · rintro ⟨e₁,e₂⟩
      exact ⟨by rw [IsRoot,hp,e₁,sub_self,mul_zero],
        (mul_eq_zero.mp (hq.trans (by rw [e₂,sub_self,mul_zero]))).resolve_left ht.ne'⟩
    · rintro ⟨e₁,e₂⟩
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (hp.symm.trans e₁)).resolve_left hD),
        sub_eq_zero.mp ((mul_eq_zero.mp (hq.symm.trans (by rw [show (cubics d v w t).2.eval b=0 from e₂,mul_zero]))).resolve_left hD)⟩
  constructor
  · rintro ⟨h₁,h₂⟩
    have hA := he.mp h₁
    obtain ⟨hP,hQ⟩ := (res hA).mp h₂
    exact ⟨t,ht,common_root hP hQ,hct,hA,hP,hQ⟩
  · rintro ⟨s,hs,_,hs',hA,hP,hQ⟩
    have hts : t=s := by
      unfold t
      rw [hs',mul_div_cancel_right₀ _ hb.ne',Real.sqrt_sq hs.le]
    subst s
    exact ⟨he.mpr hA,(res hA).mpr ⟨hP,hQ⟩⟩

/-- The first cubic is always nonzero for positive d,t. A real root of H
cannot be a root of P, since at H=0 the other factors reduce to 3 and a
strictly positive number. -/
theorem first_ne_zero {d v w t : ℝ} (hd : 0<d) (ht : 0<t) : (cubics d v w t).1 ≠ 0 := by
  intro he
  let b : ℝ := -(1/(1+t^2))
  have hH : 1+(1+t^2)*b=0 := by dsimp [b]; field_simp; ring
  have hA : 1+(t^2-d*t)*b = (1+d*t)/(1+t^2) := by dsimp [b]; field_simp; ring
  have hpos : 0 < (cubics d v w t).1.eval b := by
    simp [cubics,hH,hA]
    positivity
  simp [he] at hpos

/-- For fixed positive parameters the admissible values are given by finite
root lists. Each surviving t needs at most three candidates for b. -/
theorem finite_test {u v w : ℝ} (hu : 0<u) (hv : 0<v) (hw : 0<w) :
    (∃ a b c : ℝ, a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1 ∧ c ∈ Set.Ioo 0 1 ∧ ratioEq a b c u v w) ↔
    let d := Real.sqrt u
    ∃ t ∈ (eliminant d v w).roots, 0<t ∧
      ∃ b ∈ (cubics d v w t).1.roots, (cubics d v w t).2.eval b=0 ∧
        b ∈ Set.Ioo 0 1 ∧ t^2*b ∈ Set.Ioo 0 1 ∧ firstCoord d t b ∈ Set.Ioo 0 1 := by
  let d := Real.sqrt u
  have hd : 0<d := Real.sqrt_pos.mpr hu
  have hu' : d^2=u := Real.sq_sqrt hu.le
  dsimp only
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,H⟩
    rw [← hu'] at H
    obtain ⟨t,ht,hR,hct,hat,hP,hQ⟩ := (classify ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 hd hv hw).mp H
    exact ⟨t,(mem_roots (nonzero_eliminant hd hv)).mpr hR,ht,b,(mem_roots (first_ne_zero hd ht)).mpr hP,
      hQ,hb,hct ▸ hc,hat ▸ ha⟩
  · rintro ⟨t,hr,ht,b,hp,hq,hb,hc,ha⟩
    refine ⟨_,_,_,ha,hb,hc,?_⟩
    apply (congrArg (fun k => ratioEq (firstCoord d t b) b (t^2*b) k v w) hu').mp
    exact (classify ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 hd hv hw).mpr
      ⟨t,ht,(mem_roots (nonzero_eliminant hd hv)).mp hr,rfl,rfl,(mem_roots (first_ne_zero hd ht)).mp hp,hq⟩

end InteriorSystem

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht ht'
  dsimp only
  have h₁ : 0 < 1-t := by linarith
  have h₂ : Real.sqrt ((1-t)*t) * Real.sqrt ((1-t)/t) = 1-t := by
    rw [← Real.sqrt_mul (by positivity),show (1-t)*t*((1-t)/t) = (1-t)^2 by field_simp,
      Real.sqrt_sq h₁.le]
  rw [Real.sqrt_mul_self ht.le,Real.sqrt_mul_self h₁.le,Real.sqrt_sq (by positivity),
    Real.sqrt_sq (Real.sqrt_nonneg _),Real.sqrt_sq (by positivity),div_self ht.ne',div_self h₁.ne',
    Real.sqrt_one,one_mul,one_mul,h₂,← sq,Real.sq_sqrt (by positivity)]
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring
