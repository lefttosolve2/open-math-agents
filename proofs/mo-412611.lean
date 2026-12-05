import OMAStatements.S_mo_412611
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace TorusConstruction
open OMA.S_mo_412611 Real

set_option maxHeartbeats 1500000 in
private theorem localMove : ∃ h : ℝ, 1 < h ∧ h < 11/10 ∧ flipScaleCertificate h := by
  let t : ℝ := 99/100
  let x : ℝ := 19403/19800
  let u : ℝ := -199/9900
  let y := sqrt (2*t^2-x^2)
  let v := sqrt (t^2-u^2)
  have yy : y^2 = 2*t^2-x^2 := Real.sq_sqrt (by norm_num [t,x])
  have vv : v^2 = t^2-u^2 := Real.sq_sqrt (by norm_num [t,u])
  have yl : (999:ℝ)/1000 < y := Real.lt_sqrt_of_sq_lt (by norm_num [t,x])
  have yu : y < 1 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num [t,x])
  have vl : (989:ℝ)/1000 < v := Real.lt_sqrt_of_sq_lt (by norm_num [t,u])
  have vu : v < (99:ℝ)/100 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num [t,u])
  let k := (x-u)^2+(y+v)^2
  have k1 : 479/100 < k := by
    dsimp [k,x,u]; nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1988/1000)
      (show (1988:ℝ)/1000 < y+v by linarith)]
  have k2 : k < 5 := by
    dsimp [k,x,u]; nlinarith [mul_self_lt_mul_self (by linarith : (0:ℝ) ≤ y+v)
      (show y+v < (199:ℝ)/100 by linarith)]
  let h := sqrt (6-k)
  have hl : 1 < h := Real.lt_sqrt_of_sq_lt (by linarith)
  have hu : h < 11/10 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have hh : h^2=6-k := Real.sq_sqrt (by linarith)
  let X := (h^2+1)/(2*h)
  have hx : X*(2*h) = h^2+1 := div_mul_cancel₀ _ (by linarith)
  have x0 : 0 < X := by dsimp [X]; positivity
  have x1 : X < 6/5 := by
    apply (div_lt_iff₀ (by linarith : 0 < 2*h)).2
    nlinarith [mul_self_lt_mul_self (by linarith : 0 ≤ h) hu]
  let Y := sqrt (2-X^2)
  have yr : 0 < 2-X^2 := by nlinarith [mul_self_lt_mul_self x0.le x1]
  have yp : 0 < Y := Real.sqrt_pos.2 yr
  have ys : Y^2=2-X^2 := Real.sq_sqrt yr.le
  refine ⟨h,hl,hu,t,x,y,u,v,X,Y,h-X,Y,k,by norm_num [t],by norm_num [t],?_,?_,?_,?_⟩
  · dsimp [convexQuad,x,u,t]; refine ⟨by norm_num, by linarith, by linarith, ?_, ?_⟩ <;> linarith
  · dsimp only [quadData]; simp only [Prod.mk.injEq]
    refine ⟨by linarith, ?_, ?_, by linarith, rfl⟩
    · dsimp [t,x] at yy ⊢; nlinarith
    · dsimp [t,u] at vv ⊢; nlinarith
  · refine ⟨by linarith,yp,yp,?_,?_⟩ <;> nlinarith [mul_pos (by linarith : 0<h) yp]
  · dsimp only [quadData]; simp only [Prod.mk.injEq]
    refine ⟨by linarith, ?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem editGrid (h : ℝ) (hl : 1 < h) (hu : h < 11/10) (cert : flipScaleCertificate h) :
    Relation.ReflTransGen Move (fun _ => 1) (fun _ => h) := by
  let grid (k : ℕ) : Grid := fun i => if i.val < k then h else 1
  have fill (k : ℕ) (hk : k ≤ 100) : Relation.ReflTransGen Move (grid 0) (grid k) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      let i : Fin 100 := ⟨k,by omega⟩
      apply (ih (by omega)).tail
      refine ⟨i,h,by simp [grid,i],?_,hl,hu,cert,?_⟩
      · intro j; dsimp [grid]; split <;> constructor <;> linarith
      · funext j
        by_cases hj : j = i
        · subst j; simp [grid,i]
        · rw [Function.update_of_ne hj]
          have hne : j.val ≠ k := fun eq => hj (Fin.ext eq)
          have eq : j.val < k+1 ↔ j.val < k := by omega
          simp [grid,eq]
  convert fill 100 (by decide) using 1 <;> funext i <;> simp [grid,i.isLt]

private lemma shortList (h : ℝ) (hl : 1 ≤ h) (hu : h ≤ 11/10)
    (i j : ℤ) (hg : periodSq h (i,j) ≤ 1) :
    -1 ≤ i ∧ i ≤ 1 ∧ -1 ≤ j ∧ j ≤ 1 := by
  have hd : 0 ≤ h^2-1 := by nlinarith [sq_nonneg (h-1)]
  have he : h^2-1 ≤ 1/2 := by nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ h) hu]
  have hs : (i:ℝ)^2+(j:ℝ)^2 < 2 := by
    dsimp [periodSq] at hg
    nlinarith [mul_nonneg hd (sq_nonneg ((i:ℝ)-(j:ℝ))), mul_nonneg hd (sq_nonneg (i:ℝ)),
      mul_nonneg (sub_nonneg.mpr he) (add_nonneg (sq_nonneg (i:ℝ)) (sq_nonneg (j:ℝ)))]
  have hz : i^2+j^2 < 2 := by exact_mod_cast hs
  have hb : i^2+j^2 ≤ 1 := by omega
  constructor
  · nlinarith [sq_nonneg (i+1),sq_nonneg j]
  constructor
  · nlinarith [sq_nonneg (i-1),sq_nonneg j]
  constructor
  · nlinarith [sq_nonneg (j+1),sq_nonneg i]
  · nlinarith [sq_nonneg (j-1),sq_nonneg i]

private lemma describe (h : ℝ) (hl : 1 ≤ h) (hu : h ≤ 11/10) (i j : ℤ) :
    (i,j) ∈ shortVectors h ↔
    ((i=0 ∧ (j=1 ∨ j= -1)) ∨ (h=1 ∧ j=0 ∧ (i=1 ∨ i= -1))) := by
  have hh : 1 ≤ h^2 := by nlinarith [sq_nonneg (h-1)]
  constructor
  · rintro ⟨hn,hg⟩
    obtain ⟨il,iu,jl,ju⟩ := shortList h hl hu i j hg
    interval_cases i <;> interval_cases j <;> norm_num [periodSq] at *
    all_goals first
      | exact le_antisymm ((le_abs_self h).trans hg) hl
      | exfalso; nlinarith [sq_nonneg (h-1), mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ h+1 by linarith)]
      | tauto
  · rintro (⟨rfl, rfl|rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩) <;> norm_num [shortVectors,periodSq]

private lemma shortestData (h : ℝ) (hl : 1<h) (hu : h<11/10) :
    shortVectors 1 = {(1,0),(-1,0),(0,1),(0,-1)} ∧
      shortVectors h = {(0,1),(0,-1)} ∧
      (∀ z ∈ shortVectors 1, periodSq 1 z = 1) ∧
      (∀ z ∈ shortVectors h, periodSq h z = 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext ⟨i,j⟩
    rw [describe 1 le_rfl (by norm_num)]
    simp [Prod.mk.injEq]; tauto
  · ext ⟨i,j⟩
    rw [describe h hl.le hu.le]
    simp [Prod.mk.injEq,ne_of_gt hl]; tauto
  · rintro ⟨i,j⟩ hz
    rcases (describe 1 le_rfl (by norm_num) i j).mp hz with ⟨rfl,rfl|rfl⟩ | ⟨_,rfl,rfl|rfl⟩ <;> norm_num [periodSq]
  · rintro ⟨i,j⟩ hz
    rcases (describe h hl.le hu.le i j).mp hz with ⟨rfl,rfl|rfl⟩ | ⟨he,_⟩ <;> try norm_num [periodSq]
    exact (hl.ne' he).elim

private lemma squarePeriods {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b : ℂ}
    (h₁ : ∀ z, f (z+1)=f z+a) (h₂ : ∀ z, f (z+Complex.I)=f z+b) :
    b=Complex.I*a := by
  obtain ⟨F,hF⟩ := hf.isExactOn_univ
  have inc (v k z : ℂ) (h : ∀ y, f (y+v)=f y+k) :
      F (z+v)-F z-z*k=F v-F 0 := by
    let g (y : ℂ) := F (y+v)-F y-y*k
    have dg (y : ℂ) : HasDerivAt g 0 y := by
      have H := (((hF (y+v) trivial).comp y ((hasDerivAt_id y).add_const v)).sub
        (hF y trivial)).sub ((hasDerivAt_id y).mul_const k)
      convert! H using 1
      simp [h]
    have eq := is_const_of_deriv_eq_zero (fun y => (dg y).differentiableAt) (fun y => (dg y).deriv) z 0
    simpa [g] using eq
  have e₁ := inc 1 a Complex.I h₁
  have e₂ := inc Complex.I b 1 h₂
  rw [add_comm Complex.I 1] at e₁
  linear_combination e₁ - e₂
private lemma noSimilarity {h : ℝ} (short : shortVectors h = {(0,1),(0,-1)})
    (unitSq : ∀ z ∈ shortVectors h, periodSq h z=1)
    (squareSq : ∀ z ∈ shortVectors 1, periodSq 1 z=1)
    (A : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (c : ℝ)
    (hc : 0 < c) (scale : ∀ z, periodSq h (A z)=c*periodSq 1 z) : False := by
  let e : ℤ × ℤ := (1,0)
  let f : ℤ × ℤ := (0,1)
  have he : e ≠ 0 := by decide
  have hf : f ≠ 0 := by decide
  have eh : periodSq 1 e=1 := by norm_num [e,periodSq]
  have fh : periodSq 1 f=1 := by norm_num [f,periodSq]
  have ft : periodSq h f=1 := by norm_num [f,periodSq]
  have minimum {b : ℝ} (good : ∀ z ∈ shortVectors b, periodSq b z=1)
      {z : ℤ × ℤ} (hz : z ≠ 0) : 1 ≤ periodSq b z := by
    by_contra! bad
    exact bad.ne (good z ⟨hz,bad.le⟩)
  have ae : A e ≠ 0 := by simpa using he
  have af : A f ≠ 0 := by simpa using hf
  have pf : A.symm f ≠ 0 := by simpa using hf
  have cl := minimum unitSq ae
  rw [scale,eh,mul_one] at cl
  have inv := scale (A.symm f)
  rw [A.apply_symm_apply,ft] at inv
  have one : c=1 := by nlinarith [mul_le_mul_of_nonneg_left (minimum squareSq pf) hc.le]
  have image {z : ℤ × ℤ} (nz : A z ≠ 0) (hz : periodSq 1 z=1) : A z=f ∨ A z= -f := by
    have mem : A z ∈ shortVectors h := ⟨nz,by rw [scale,hz,one,mul_one]⟩
    rw [short] at mem
    simpa [f] using mem
  have ne : A e ≠ A f := fun eq => (by decide : e ≠ f) (A.injective eq)
  have neg : A e ≠ -A f := by
    rw [← A.map_neg]; exact fun eq => (by decide : e ≠ -f) (A.injective eq)
  rcases image ae eh with h₁|h₁ <;> rcases image af fh with h₂|h₂ <;> simp [h₁,h₂] at ne neg

private lemma periodSimilarity {h : ℝ} (U : (ℤ × ℤ) →+ ℂ) (A : (ℤ × ℤ) ≃+ (ℤ × ℤ))
    (realize : ∀ z, Complex.normSq (U z) = periodSq h z)
    (periods : U (A (0,1))=Complex.I*U (A (1,0))) :
    ∀ z, periodSq h (A z)=Complex.normSq (U (A (1,0)))*periodSq 1 z := by
  rintro ⟨m,n⟩
  have split : (m,n) = m • ((1,0):ℤ × ℤ)+n • ((0,1):ℤ × ℤ) := by simp
  have rep : U (A (m,n)) = ((m:ℂ)+(n:ℂ)*Complex.I)*U (A (1,0)) := by
    conv_lhs => rw [split,A.map_add,U.map_add,map_zsmul A,map_zsmul A,map_zsmul U,map_zsmul U,periods]
    simp only [zsmul_eq_mul]; ring
  rw [← realize,rep,Complex.normSq_mul,mul_comm]
  congr 1
  rw [Complex.normSq_apply]; simp [periodSq,pow_two]

private lemma realizeLattice {h : ℝ} (hl : 1 < h) (hu : h < 11/10) :
    ∃ U : (ℤ × ℤ) →+ ℂ, Function.Injective U ∧
      ∀ z, Complex.normSq (U z)=periodSq h z := by
  let a := (1-h^2)/2
  let b := Real.sqrt (h^2-a^2)
  have small : -1 < a := by
    dsimp [a]; nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ h) hu.le]
  have neg : a < 0 := by dsimp [a]; nlinarith [sq_nonneg (h-1)]
  have pos : 0 < h^2-a^2 := by nlinarith [mul_pos (by linarith : 0<h+a) (by linarith : 0<h-a)]
  have bs : b^2=h^2-a^2 := Real.sq_sqrt pos.le
  have bp : 0 < b := Real.sqrt_pos.mpr pos
  let U : (ℤ × ℤ) →+ ℂ :=
    { toFun := fun z => ⟨a*(z.1:ℝ)+(z.2:ℝ),b*(z.1:ℝ)⟩
      map_zero' := by apply Complex.ext <;> simp
      map_add' := by intro z w; apply Complex.ext <;> simp [mul_add] <;> ring }
  refine ⟨U,?_,?_⟩
  · rintro ⟨m,n⟩ ⟨r,s⟩ eq
    have hi := congrArg Complex.im eq
    change b*(m:ℝ)=b*(r:ℝ) at hi
    have ex : m=r := by exact_mod_cast mul_left_cancel₀ bp.ne' hi
    subst r
    have hr := congrArg Complex.re eq
    change a*(m:ℝ)+(n:ℝ)=a*(m:ℝ)+(s:ℝ) at hr
    have ey : n=s := by exact_mod_cast add_left_cancel hr
    subst s; rfl
  · rintro ⟨m,n⟩
    change (a*(m:ℝ)+(n:ℝ))*(a*(m:ℝ)+(n:ℝ))+(b*(m:ℝ))*(b*(m:ℝ))=_
    dsimp [periodSq]
    have cross : 2*a=1-h^2 := by dsimp [a]; ring
    linear_combination (m:ℝ)^2*bs + (m:ℝ)*(n:ℝ)*cross


theorem counterexample : type_of% @OMA.S_mo_412611.main := by
  obtain ⟨h,hl,hu,cert⟩ := localMove
  obtain ⟨s,t,ss,tt⟩ := shortestData h hl hu
  obtain ⟨U,inj,lattice⟩ := realizeLattice hl hu
  refine ⟨h,hl,hu,editGrid h hl hu cert,s,t,ss,tt,U,inj,lattice,?_⟩
  rintro A ⟨f,hf,ha,hb⟩
  have period := squarePeriods hf ha hb
  have nonzero : U (A (1,0)) ≠ 0 := by
    intro eq
    have hz : U (A (1,0)) = U 0 := by simpa using eq
    have hzero : A ((1,0):ℤ × ℤ) = A 0 := by simpa using inj hz
    exact (by decide : ((1,0):ℤ × ℤ) ≠ 0) (A.injective hzero)
  exact noSimilarity t tt ss A _ (Complex.normSq_pos.mpr nonzero)
    (periodSimilarity U A lattice period)
end TorusConstruction

theorem OMA.solution : type_of% @OMA.S_mo_412611.main := TorusConstruction.counterexample
