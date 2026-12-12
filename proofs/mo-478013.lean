import OMAStatements.S_mo_478013
import Mathlib

/-!
# The four coordinate densities and a closed integral along the auxiliary line

Expanding the two 2-forms leaves just one complementary pair in each
chart. The repeated A kills the term containing t in the second determinant.
The squared distance is quadratic, so one explicit primitive also handles
the two exterior intervals by its limits.
-/

namespace OMA.S_mo_478013

lemma dz (a b : V) : det a b 0 = 0 ∧ det a 0 b = 0 := by
  simp [det]

lemma signs (a b c : V) : det a (-b) c = -det a b c ∧ det a b (-c) = -det a b c := by
  simp [det]
  ring

lemma shift (A B x : V) (t : ℝ) : det (B + t • A) x A = det B x A := by
  simp [det]
  ring

lemma coords : ∀ A B u v w z : V,
    (wedge A ![u,0,-w,0] B ![0,-v,0,z] =
      -(det A u w * det B v z) / (len A^3 * len B^3)) ∧
    (∀ t : ℝ,
      wedge A ![u,-v,0,0] (B+t • A) ![t • u,(1-t) • v,-w,A] =
        det A u v * det B w A / len A^3 * weight A B t ∧
      wedge A ![0,v,-w,0] (B+t • A) ![u,(t-1) • v,-t • w,A] =
        -(det A v w * det B u A) / len A^3 * weight A B t ∧
      wedge A ![-u,0,w,0] (B+t • A) ![(1-t) • u,-v,t • w,A] =
        -(det A u w * det B v A) / len A^3 * weight A B t) := by
  intro A B u v w z
  constructor
  · simp [wedge,area,(dz _ _).1,(dz _ _).2,(signs _ _ _).1,(signs _ _ _).2]
    ring
  · intro t
    simp [wedge,area,(dz _ _).1,(dz _ _).2,(signs _ _ _).1,(signs _ _ _).2,shift,weight]
    split_ands <;> ring

end OMA.S_mo_478013

namespace OMA.S_mo_478013
open Real Filter

lemma expand (A B : V) (t : ℝ) : dot (B+t • A) (B+t • A) =
    dot A A * t^2 + 2 * dot A B * t + dot B B := by
  simp [dot]
  ring

lemma iden (A B : V) (t : ℝ) : dot A A * dot (B+t • A) (B+t • A) =
    (t*dot A A + dot A B)^2 + gram A B := by
  rw [expand,gram]
  ring

lemma aa {A B : V} (h : 0 < gram A B) : 0 < dot A A := by
  by_contra! he
  have h1 : 0 ≤ dot B B := by unfold dot; nlinarith [sq_nonneg (B 0),sq_nonneg (B 1),sq_nonneg (B 2)]
  unfold gram at h
  linarith [mul_nonpos_of_nonpos_of_nonneg he h1,sq_nonneg (dot A B)]

lemma pos {A B : V} (h : 0 < gram A B) (t : ℝ) : 0 < dot (B+t • A) (B+t • A) := by
  apply pos_of_mul_pos_right _ (aa h).le
  rw [iden]
  positivity

lemma ds {A B : V} (h : 0 < gram A B) (t : ℝ) :
    HasDerivAt (fun y => len (B+y • A)) ((t*dot A A+dot A B)/len (B+t • A)) t := by
  have d : HasDerivAt (fun y => dot (B+y • A) (B+y • A))
      (2*(t*dot A A + dot A B)) t := by
    simp only [expand]
    convert (((((hasDerivAt_id' t).pow 2).const_mul (dot A A)).add
      ((hasDerivAt_id' t).const_mul (2*dot A B))).add_const (dot B B)) using 1 <;>
      first | rfl | (norm_num; ring)
  have f := d.sqrt (pos h t).ne'
  convert f using 1 <;> first | rfl | (unfold len; ring)

lemma der {A B : V} (h : 0 < gram A B) (t : ℝ) : HasDerivAt (prim A B) (weight A B t) t := by
  have hl : 0 < len (B+t • A) := sqrt_pos.mpr (pos h t)
  have d := (((hasDerivAt_id' t).mul_const (dot A A)).add_const (dot A B)).div
    ((ds h t).const_mul (gram A B)) (mul_pos h hl).ne'
  have hz : dot A A * len (B+t • A)^2 = (t*dot A A + dot A B)^2 + gram A B := by
    rw [len,Real.sq_sqrt (pos h t).le,iden]
  convert d using 1 <;> first | rfl | skip
  unfold weight
  field_simp
  nlinarith

lemma integral {A B : V} (h : 0 < gram A B) (a b : ℝ) :
    (∫ t in a..b, weight A B t) = prim A B b - prim A B a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der h x)
  have c : Continuous (weight A B) :=
    continuous_const.div
      ((continuous_iff_continuousAt.mpr (fun t => (ds h t).continuousAt)).pow 3)
      (fun t => pow_ne_zero _ (sqrt_pos.mpr (pos h t)).ne')
  exact c.intervalIntegrable _ _

end OMA.S_mo_478013

namespace OMA.S_mo_478013

open Real Filter
open scoped Topology

lemma limit (A B : V) (h : 0 < gram A B) (c : ℝ) (hc : c^2=1) :
    Tendsto (fun R : ℝ => prim A B (c*R)) atTop (𝓝 (c*len A / gram A B)) := by
  have H := aa h
  have S : 0 < √(dot A A) := Real.sqrt_pos.mpr H
  have a : Tendsto (fun R : ℝ => c * dot A A + dot A B/R) atTop (𝓝 (c * dot A A)) := by
    simpa using (tendsto_const_nhds (x := c * dot A A)).add
      ((tendsto_id (x := (atTop : Filter ℝ))).const_div_atTop (dot A B))
  have b : Tendsto (fun R : ℝ =>
      gram A B * √(dot A A + 2*dot A B*c/R + dot B B / R / R)) atTop (𝓝 (gram A B * √(dot A A))) := by
    have e := (tendsto_id (x := (atTop : Filter ℝ)))
    have q := ((tendsto_const_nhds (x := dot A A)).add
      (e.const_div_atTop (2*dot A B*c))).add ((e.const_div_atTop (dot B B)).div_atTop e)
    simpa using (tendsto_const_nhds (x := gram A B)).mul q.sqrt
  have l := a.div b (mul_pos h S).ne'
  rw [show c*len A / gram A B = c*dot A A / (gram A B * √(dot A A)) by
    unfold len; field_simp; nlinarith [congrArg (fun x => c*x) (sq_sqrt H.le)]]
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  have e : dot A A + 2*dot A B*c/R + dot B B / R / R =
      dot (B+(c*R) • A) (B+(c*R) • A) / R^2 := by
    rw [expand,mul_pow,hc]
    field_simp
  simp only [Pi.div_apply]
  rw [e,Real.sqrt_div (pos h _).le,Real.sqrt_sq hr.le,prim,len]
  have st := sqrt_pos.mpr (pos h (c*R))
  field_simp

end OMA.S_mo_478013

open OMA.S_mo_478013 Real Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_478013.main := by
  intro A B u v w z
  have L := coords A B u v w z
  refine ⟨L.1,L.2,?_⟩
  intro h
  refine ⟨integral h _ _,?_⟩
  have neg : Tendsto (fun R : ℝ => prim A B (-R)) atTop (𝓝 (-len A / gram A B)) := by
    simpa using limit A B h (-1) (by norm_num)
  have posi : Tendsto (fun R : ℝ => prim A B R) atTop (𝓝 (len A / gram A B)) := by
    simpa using limit A B h 1 (by norm_num)
  simp only [integral h]
  convert ((tendsto_const_nhds (x := prim A B 0)).sub neg).add
    (posi.sub (tendsto_const_nhds (x := prim A B 1))) using 2
  ring
