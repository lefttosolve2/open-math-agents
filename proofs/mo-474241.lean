import OMAStatements.S_mo_474241
import Mathlib

open OMA.S_mo_474241
namespace MO474241

private noncomputable def ent (x y : ℝ) := x * Real.log (x/y)

private lemma ent_shift (x : ℝ) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    ent x y = ent x z + x * Real.log (z/y) := by
  by_cases h : x = 0
  · simp [h,ent]
  · simp only [ent, Real.log_div h hy.ne', Real.log_div h hz.ne', Real.log_div hz.ne' hy.ne']; ring

private lemma ent_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x-y ≤ ent x y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,ent,hy.le]
  · have hh := Real.log_le_sub_one_of_pos (div_pos hy h)
    have hz := mul_le_mul_of_nonneg_left hh h.le
    rw [Real.log_div hy.ne' h.ne'] at hz
    have hc : x * (y/x-1) = y-x := by field_simp
    rw [hc] at hz
    simp only [ent, Real.log_div h.ne' hy.ne']; linarith only [hz]

private lemma minimum {a b c m n : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hm : 0 < m) (hn : 0<n) (hs : 1-2*m=n) (hmv : m=4*a*b/3) (hnv : n=4*c/3)
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/2)) : kl (a^2) (b^2) c m ≤ kl (a^2) (b^2) c r := by
  have ha2 : 0<a^2 := sq_pos_of_pos ha
  have hb2 : 0<b^2 := sq_pos_of_pos hb
  have hprod : m/a^2 * (m/b^2) = (4/3:ℝ)^2 := by rw [hmv]; field_simp
  have hsum : Real.log (m/a^2) + Real.log (m/b^2) = 2 * Real.log (4/3:ℝ) := by
    rw [← Real.log_mul (div_pos hm ha2).ne' (div_pos hm hb2).ne', hprod, Real.log_pow]; norm_num
  have hratio : n/c = 4/3 := by rw [hnv]; field_simp
  have t1 := ent_shift r ha2 hm
  have t2 := ent_shift r hb2 hm
  have t3 := ent_shift (1-2*r) hc hn
  have t4 := ent_lower hr.1 hm
  have t5 := ent_lower (show 0 ≤ 1-2*r by linarith [hr.2]) hn
  rw [hratio] at t3
  change m * Real.log (m / a^2) + m * Real.log (m / b^2) + (1-2*m)*Real.log ((1-2*m)/c) ≤ ent r (a^2) + ent r (b^2) + ent (1-2*r) c
  rw [hs,hratio,t1,t2,t3]
  nlinarith only [t4,t5,hs,congrArg (fun x : ℝ => m*x) hsum,congrArg (fun x : ℝ => r*x) hsum,congrArg (fun x : ℝ => x*Real.log (4/3:ℝ)) hs]

private lemma distance {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hw : (a+b)^2 / 2 + c = 7/8) :
    IsLeast (hell (a^2) (b^2) c '' Set.Icc (0:ℝ) (1/2)) (2-2*Real.sqrt (7/8)) := by
  let k := Real.sqrt (7/8:ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk2 : k^2 = 7/8 := Real.sq_sqrt (by norm_num)
  have hc2 := Real.sq_sqrt hc.le
  have hf : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 2*x^2+y^2=1 →
      (a+b)*x+Real.sqrt c*y ≤ k := by
    intro x y hx hy h
    have hid : ((a+b)*x+Real.sqrt c*y)^2 + ((a+b)*y - 2*Real.sqrt c*x)^2/2 =
        ((a+b)^2/2+(Real.sqrt c)^2)*(2*x^2+y^2) := by ring
    rw [hc2,hw,h,mul_one] at hid
    nlinarith [sq_nonneg ((a+b)*y-2*Real.sqrt c*x)]
  constructor
  · let x := (a+b)/(2*k)
    let y := Real.sqrt c/k
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hxy : 2*x^2+y^2=1 := by dsimp [x,y]; field_simp; nlinarith only [hw,hk2,hc2]
    have hv : (a+b)*x+Real.sqrt c*y=k := by dsimp [x,y]; field_simp; nlinarith only [hw,hk2,hc2]
    refine ⟨x^2, ⟨sq_nonneg _,by nlinarith [sq_nonneg y]⟩, ?_⟩
    simp only [hell,Real.sqrt_sq ha.le,Real.sqrt_sq hb.le,Real.sqrt_sq hx]
    rw [show 1-2*x^2=y^2 by linarith,Real.sqrt_sq hy,hv]
  · rintro _ ⟨r,hr,rfl⟩
    have hp : 0 ≤ 1-2*r := by linarith [hr.2]
    have h := hf (Real.sqrt r) (Real.sqrt (1-2*r)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hr.1,Real.sq_sqrt hp]; ring)
    simp only [hell,Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]; dsimp [k] at h; linarith

end MO474241

theorem OMA.solution : type_of% @OMA.S_mo_474241.main := by
  intro L
  let b := min (1/16:ℝ) (Real.exp L / 8)
  let a := b + 1/2
  let c := 1-a^2-b^2
  let m := 4*a*b/3
  let n := 4*c/3
  have hb : 0<b := lt_min (by norm_num) (by positivity)
  have HB : b ≤ 1/16 := min_le_left _ _
  have HE : b ≤ Real.exp L/8 := min_le_right _ _
  have ha : 0<a := by dsimp [a]; positivity
  have hc : 0<c := by dsimp [c,a]; nlinarith [mul_nonneg hb.le (sub_nonneg.mpr HB)]
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 0<n := by dsimp [n]; positivity
  have hs : 1-2*m=n := by dsimp [n,c,m,a]; ring
  refine ⟨a^2,b^2,c,m, sq_pos_of_pos ha, sq_pos_of_pos hb,hc,by dsimp [c]; ring,
    ⟨hm.le,by linarith⟩,fun r hr => MO474241.minimum ha hb hc hm hn hs rfl rfl hr,
    MO474241.distance ha hb hc (by dsimp [c,a]; ring), ?_⟩
  rw [← Real.log_exp L]
  apply Real.log_lt_log (div_pos hm (sq_pos_of_pos ha))
  have he : 0 < Real.exp L := Real.exp_pos _
  have he' : 0 < b * Real.exp L := mul_pos hb he
  have h : 4*b/3 < Real.exp L * a := by dsimp [a]; nlinarith
  apply (div_lt_iff₀ (sq_pos_of_pos ha)).2
  have hh := mul_lt_mul_of_pos_right h ha
  dsimp [m]; nlinarith only [hh]
