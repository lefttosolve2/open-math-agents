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

namespace OMA.S_mo_478013

def jac (F : PathMap) (s : Params) (d : D) :=
  ∀ i, HasDerivAt (fun r => F (change s i r)) (d i) 0

lemma change_zero (s : Params) (i : Fin 4) : change s i 0 = s := by
  ext j
  simp [change]

lemma projection {F : PathMap} {s : Params} {d : D} (hd : jac F s d) (i : Fin 4)
    (ne : len (F s) ≠ 0) :
    ∃ c : ℝ, deriv (fun r => unitDir (F (change s i r))) 0 =
      (len (F s))⁻¹ • d i + c • F s := by
  let g := fun r => F (change s i r)
  have g0 : g 0 = F s := by simp [g,change_zero]
  have h : HasDerivAt g (d i) 0 := hd i
  have hg : DifferentiableAt ℝ (fun r => dot (g r) (g r)) 0 := by
    have z (j : Fin 3) := (hasDerivAt_pi.mp h j).differentiableAt
    exact (((z 0).mul (z 0)).add ((z 1).mul (z 1))).add ((z 2).mul (z 2))
  have nz : dot (g 0) (g 0) ≠ 0 := by
    intro he
    exact ne (by rw [← g0,len,he,Real.sqrt_zero])
  have u : DifferentiableAt ℝ (fun r => (len (g r))⁻¹) 0 :=
    (hg.sqrt nz).inv (by change len (g 0) ≠ 0; rw [g0];exact ne)
  have hd := (u.hasDerivAt.smul h).deriv
  refine ⟨deriv (fun r => (len (g r))⁻¹) 0,?_⟩
  change deriv (fun r => (len (g r))⁻¹ • g r) 0 = _
  exact hd.trans (by rw [g0])

lemma area_project {F : PathMap} {s : Params} {d : D} (hd : jac F s d) (i j : Fin 4) :
    sphere F s i j = area (F s) d i j := by
  unfold sphere area
  by_cases he : len (F s) = 0
  · simp [unitDir,he,det]
  obtain ⟨a,ha⟩ := projection hd i he
  obtain ⟨b,hb⟩ := projection hd j he
  rw [ha,hb]
  simp only [unitDir,det,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

lemma pull_eq {F G : PathMap} {s : Params} {d e : D} (hd : jac F s d) (he : jac G s e) :
    pull F G s = wedge (F s) d (G s) e := by
  simp only [pull,area_project hd,area_project he,wedge]

lemma axis (s : Params) (i j : Fin 4) :
    HasDerivAt (fun r => change s i r j) (if j=i then (1:ℝ) else 0) 0 := by
  by_cases h : j=i
  · subst j
    simpa [change] using (hasDerivAt_id' (0:ℝ)).const_add (s i)
  · simp only [change,if_neg h]
    exact hasDerivAt_const _ _

lemma pair {γ : ℝ → V} (h : Differentiable ℝ γ) (s : Params)
    (i j : Fin 4) : jac (seg γ i j) s (fun l =>
      (if i=l then deriv γ (s i) else 0) - (if j=l then deriv γ (s j) else 0)) := by
  intro l
  have Z (r : Fin 4) : HasDerivAt (fun u => γ (change s l u r))
        (if r=l then deriv γ (s r) else 0) 0 := by
    have k := (h (change s l 0 r)).hasDerivAt.scomp (0:ℝ) (axis s l r)
    simpa [Function.comp_def,change_zero,ite_smul] using k
  exact (Z i).sub (Z j)

lemma lineRule {F G : PathMap} {s : Params} {d e : D} (hd : jac F s d) (he : jac G s e) :
    jac (line F G) s (fun i => e i + (s 3 • d i + if 3=i then F s else 0)) := by
  intro i
  have h := (he i).add ((axis s i 3).smul (hd i))
  simp only [change_zero,ite_smul,one_smul,zero_smul] at h
  exact h

end OMA.S_mo_478013

namespace OMA.S_mo_478013
lemma table {γ : ℝ → V} (h : Differentiable ℝ γ) (i : Fin 4) (s : Params) :
    printed γ i s = scalar γ i s := by
  let u := deriv γ (s 0)
  let v := deriv γ (s 1)
  let w := deriv γ (s 2)
  let z := deriv γ (s 3)
  let t := s 3
  have h02 : jac (seg γ 0 2) s ![u,0,-w,0] := by
    convert pair h s 0 2 using 1
    funext j
    fin_cases j <;> simp [u,w]
  have h31 : jac (seg γ 3 1) s ![0,-v,0,z] := by
    convert pair h s 3 1 using 1
    funext j
    fin_cases j <;> simp [v,z]
  have h01 : jac (seg γ 0 1) s ![u,-v,0,0] := by
    convert pair h s 0 1 using 1
    funext j
    fin_cases j <;> simp [u,v]
  have h12 : jac (seg γ 1 2) s ![0,v,-w,0] := by
    convert pair h s 1 2 using 1
    funext j
    fin_cases j <;> simp [v,w]
  have h20 : jac (seg γ 2 0) s ![-u,0,w,0] := by
    convert pair h s 2 0 using 1
    funext j
    fin_cases j <;> simp [u,w]
  have e1 : jac (line (seg γ 0 1) (seg γ 1 2)) s
      ![t • u,(1-t) • v,-w,seg γ 0 1 s] := by
    convert lineRule h01 h12 using 1
    funext j
    fin_cases j <;> simp [t,add_smul,sub_smul,sub_eq_add_neg]
  have e2 : jac (line (seg γ 1 2) (seg γ 0 1)) s
      ![u,(t-1) • v,-t • w,seg γ 1 2 s] := by
    convert lineRule h12 h01 using 1
    funext j
    fin_cases j <;> simp [t,add_smul,sub_smul,sub_eq_add_neg,add_comm]
  have e3 : jac (line (seg γ 2 0) (seg γ 0 1)) s
      ![(1-t) • u,-v,t • w,seg γ 2 0 s] := by
    convert lineRule h20 h01 using 1
    funext j
    fin_cases j <;> simp [t,add_smul,sub_smul,sub_eq_add_neg]
  fin_cases i
  · exact (pull_eq h02 h31).trans (coords _ _ u v w z).1
  · exact (pull_eq h01 e1).trans ((coords (seg γ 0 1 s) (seg γ 1 2 s) u v w z).2 t).1
  · exact (pull_eq h12 e2).trans ((coords (seg γ 1 2 s) (seg γ 0 1 s) u v w z).2 t).2.1
  · exact (pull_eq h20 e3).trans ((coords (seg γ 2 0 s) (seg γ 0 1 s) u v w z).2 t).2.2
end OMA.S_mo_478013

open OMA.S_mo_478013 Real Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_478013.main := by
  constructor
  · intro γ h
    have h0 := table h
    exact ⟨h0, congrArg displayed (funext fun i => funext (h0 i))⟩
  intro A B h
  refine ⟨integral h _ _,?_⟩
  have neg : Tendsto (fun R : ℝ => prim A B (-R)) atTop (𝓝 (-len A / gram A B)) := by
    simpa using limit A B h (-1) (by norm_num)
  have posi : Tendsto (fun R : ℝ => prim A B R) atTop (𝓝 (len A / gram A B)) := by
    simpa using limit A B h 1 (by norm_num)
  simp only [integral h]
  convert ((tendsto_const_nhds (x := prim A B 0)).sub neg).add
    (posi.sub (tendsto_const_nhds (x := prim A B 1))) using 2
  ring
