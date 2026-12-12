import OMAStatements.S_mo_478366
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_478366 Set Metric Real
open scoped RealInnerProductSpace

/-!
Suppose a closest point m of the curve to p lies farther away
than π/(2√c). Move p towards m just far enough that its angular
distance d from m lies strictly between π/2 and π. The triangle
inequality keeps m closest. Take a short arc of angular half-length
a around m. In the spherical comparison triangle the cosine of the
distance from the vertex to the midpoint is the sum of the two
endpoint cosines divided by 2 cos a. The endpoint cosines are both
at most cos d, which is negative. Dividing their average by cos a
thus yields a number strictly less than cos d, contradicting
spherical comparison.
-/

namespace ClosedCurveBound

/-- In the unit sphere, a short arc's endpoint sum points precisely
along its midpoint. This calculation uses no angle or cut-locus API. -/
lemma midpoint {X Y W : Model} {a : ℝ}
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hw : ‖W‖ = 1)
    (hxy : ⟪X,Y⟫ = cos (2*a)) (hxw : ⟪X,W⟫ = cos a)
    (hyw : ⟪Y,W⟫ = cos a) : X + Y = (2*cos a) • W := by
  have xx : ⟪X,X⟫ = 1 := by simp [hx]
  have yy : ⟪Y,Y⟫ = 1 := by simp [hy]
  have ww : ⟪W,W⟫ = 1 := by simp [hw]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm X Y, real_inner_comm X W, real_inner_comm Y W]
  rw [xx,yy,ww,hxy,hxw,hyw,Real.cos_two_mul]
  ring

variable {M : Type} [MetricSpace M] {c : ℝ}

/-- A distance minimum in the open outer hemisphere is impossible at
the midpoint of a sufficiently short minimizing segment. -/
lemma forbidden (hc : 0 < c) (cmp : Comparison M c) (p x y m : M)
    (far : π/2 < √c * dist p m)
    (hx : dist p m ≤ dist p x) (hy : dist p m ≤ dist p y)
    {s : ℝ} (hs : 0 < s) (he : √c * (dist p m + 2*s) < π)
    (hxm : dist x m = s) (hmy : dist m y = s) (hxy : dist x y = 2*s) : False := by
  have hk := Real.sqrt_pos.mpr hc
  have tx : dist p x ≤ dist p m + s := by
    simpa only [dist_comm m x,hxm] using dist_triangle p m x
  have ty : dist p y ≤ dist p m + s := by
    simpa only [hmy] using dist_triangle p m y
  have tx' := mul_le_mul_of_nonneg_left tx hk.le
  have ty' := mul_le_mul_of_nonneg_left ty hk.le
  have hs' : 0 < √c * s := by positivity
  have hp : √c * (dist p x + dist p y + dist x y) < 2 * π := by
    rw [hxy]
    linarith
  obtain ⟨P,X,Y,W,_,nx,ny,nw,hpx,hpy,hxy',hxw,hyw,hpm⟩ :=
    cmp.triangle p x y m hp (by linarith)
  rw [hxy, show √c * (2*s) = 2*(√c*s) by ring] at hxy'
  rw [hxm] at hxw
  rw [hmy] at hyw
  have hsph := congrArg (fun v : Model => ⟪P,v⟫) (midpoint nx ny nw hxy' hxw hyw)
  rw [inner_add_right,real_inner_smul_right,hpx,hpy] at hsph
  have cpx : cos (√c * dist p x) ≤ cos (√c * dist p m) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
      (mul_le_mul_of_nonneg_left hx hk.le)
  have cpy : cos (√c * dist p y) ≤ cos (√c * dist p m) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
      (mul_le_mul_of_nonneg_left hy hk.le)
  have neg := cos_neg_of_pi_div_two_lt_of_lt far (by linarith [Real.pi_pos])
  have small : 0 < cos (√c*s) := cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have strict := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hs'
  rw [cos_zero] at strict
  have hh := mul_le_mul_of_nonneg_left hpm (by positivity : 0 ≤ 2*cos (√c*s))
  linarith [mul_lt_mul_of_neg_right strict neg]


/-- Move the vertex towards its nearest point until the angular distance
is in (π/2, π). The nearest point is preserved by the triangle inequality. -/
lemma approach (hc : 0 < c) (cmp : Comparison M c) {S : Set M} {p m : M}
    (near : ∀ q ∈ S, dist p m ≤ dist p q) (h : π/(2*√c) < dist p m) :
    ∃ w : M, π/2 < √c * dist w m ∧ √c * dist w m < π ∧
      ∀ q ∈ S, dist w m ≤ dist w q := by
  have hk := Real.sqrt_pos.mpr hc
  obtain ⟨r,hr,hr'⟩ := exists_between (show π/(2*√c) < min (dist p m) (π/√c) from
    lt_min h (by
      rw [div_lt_div_iff₀ (by positivity) hk]
      nlinarith [mul_pos Real.pi_pos hk]))
  obtain ⟨rd,rπ⟩ := lt_min_iff.mp hr'
  obtain ⟨w,hw,hadd⟩ := cmp.segment m p r
    ((by positivity : 0 < π/(2*√c)).trans hr).le (by rw [dist_comm m p]; exact rd.le)
  rw [dist_comm m w] at hw
  refine ⟨w,?_,?_,?_⟩
  · rw [hw]
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*√c)).mp hr]
  · rw [hw,mul_comm]
    exact (lt_div_iff₀ hk).mp rπ
  · intro q hq
    rw [dist_comm m w,dist_comm w p,dist_comm m p] at hadd
    linarith [near q hq,dist_triangle p w q]

/-- A compact set having arbitrarily short minimizing segments through
each of its points as interior midpoints obeys the same radius bound. -/
lemma radius (hc : 0 < c) (cmp : Comparison M c) {S : Set M}
    (hS : IsCompact S) (hne : S.Nonempty)
    (hmid : ∀ m ∈ S, ∀ δ : ℝ, 0 < δ →
      ∃ s : ℝ, 0 < s ∧ s ≤ δ ∧ ∃ x ∈ S, ∃ y ∈ S,
        dist x m = s ∧ dist m y = s ∧ dist x y = 2*s)
    (p : M) : infDist p S ≤ π/(2*√c) := by
  obtain ⟨m,hm,hpm⟩ := hS.exists_infDist_eq_dist hne p
  have hnear : ∀ q ∈ S, dist p m ≤ dist p q :=
    fun q hq => hpm.symm.le.trans (infDist_le_dist_of_mem hq)
  rw [hpm]
  by_contra! h
  obtain ⟨w,hfar,hsmall,hnear'⟩ := approach hc cmp hnear h
  have hk := Real.sqrt_pos.mpr hc
  let δ := (π-√c * dist w m)/(4*√c)
  have hd : 0 < δ := div_pos (sub_pos.mpr hsmall) (by positivity)
  obtain ⟨s, hs, hsd, x,hx,y,hy,hxm,hmy,hxy⟩ := hmid m hm δ hd
  have hsl := (le_div_iff₀ (by positivity : 0 < 4*√c)).mp hsd
  exact forbidden hc cmp w x y m hfar (hnear' x hx) (hnear' y hy)
    hs (by linarith) hxm hmy hxy

end ClosedCurveBound

theorem OMA.solution : type_of% @OMA.S_mo_478366.main := by
  intro M _ c hc cmp γ hγ p
  obtain ⟨cont,⟨T,hT,per⟩,loc⟩ := hγ
  apply ClosedCurveBound.radius hc cmp (per.compact_of_continuous hT.ne' cont)
    (range_nonempty γ) _ p
  rintro _ ⟨t,rfl⟩ δ hδ
  obtain ⟨r,hr,h⟩ := loc t
  let s := min r δ
  have hs : 0 < s := lt_min hr hδ
  have hsr : s ≤ r := min_le_left _ _
  have hm : t ∈ Icc (t-r) (t+r) := ⟨by linarith, by linarith⟩
  have hl : t-s ∈ Icc (t-r) (t+r) := ⟨by linarith, by linarith⟩
  have hu : t+s ∈ Icc (t-r) (t+r) := ⟨by linarith, by linarith⟩
  refine ⟨s,hs,min_le_right _ _,γ (t-s),mem_range_self _,γ (t+s),mem_range_self _,?_,?_,?_⟩
  · rw [h _ hl _ hm, abs_of_neg (by linarith)]
    ring
  · rw [h _ hm _ hu, abs_of_neg (by linarith)]
    ring
  · rw [h _ hl _ hu, abs_of_neg (by linarith)]
    ring
