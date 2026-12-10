import OMAStatements.S_mo_292235
import Mathlib

-- Problem: mo-292235
-- Upstream: https://mathoverflow.net/questions/292235
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_292235
open FirstOrder Language
open OMA.S_mo_292235

theorem term_inj {n : ℕ} : Function.Injective (@encodeRingTerm n) := by
  intro a
  induction a with
  | var x =>
    intro b h
    rcases x with x | x
    · exact x.elim
    cases b with
    | var y =>
      rcases y with y | y
      · exact y.elim
      simp only [encodeRingTerm, Nat.add_right_cancel_iff, Nat.pair_eq_pair, true_and] at h
      congr
      exact Fin.ext h
    | func f ts =>
      cases f <;> simp [encodeRingTerm, Nat.pair_eq_pair] at h
  | func f ts ih =>
    intro b h
    cases b with
    | var y =>
      rcases y with y | y
      · exact y.elim
      cases f <;> simp [encodeRingTerm, Nat.pair_eq_pair] at h
    | func g us =>
      cases f <;> cases g <;> simp [encodeRingTerm, Nat.pair_eq_pair] at h
      all_goals congr 1
      all_goals funext i
      all_goals first | exact Fin.elim0 i | fin_cases i <;> first | exact ih _ h | exact ih _ h.1 | exact ih _ h.2

theorem formula_inj {n : ℕ} : Function.Injective (@encodeRingFormula n) := by
  intro a
  induction a with
  | falsum =>
    intro b h
    cases b <;> simp [encodeRingFormula] at h
    · rfl
    · rename_i r _
      exact r.elim
  | equal t u =>
    intro b h
    cases b <;> simp [encodeRingFormula, Nat.pair_eq_pair] at h
    · congr 1 <;> apply term_inj <;> tauto
    · rename_i r _
      exact r.elim
  | rel r _ => exact r.elim
  | imp a b iha ihb =>
    intro c h
    cases c <;> simp [encodeRingFormula, Nat.pair_eq_pair] at h
    · rename_i r _
      exact r.elim
    · congr 1
      · exact iha h.1
      · exact ihb h.2
  | all a ih =>
    intro b h
    cases b <;> simp [encodeRingFormula, Nat.pair_eq_pair] at h
    · rename_i r _
      exact r.elim
    · congr 1
      exact ih h

end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235

abbrev Dual (K : Type) := TrivSqZeroExt K K
abbrev Quad (K : Type) := TrivSqZeroExt (Dual K) (Dual K)

def fibre (K I : Type) [Field K] : Subring (I → Quad K) where
  carrier := {f | ∀ i j, (f i).fst.fst = (f j).fst.fst}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb i j
    change (a i).fst.fst + (b i).fst.fst = (a j).fst.fst + (b j).fst.fst
    rw [ha i j, hb i j]
  mul_mem' := by
    intro a b ha hb i j
    change (a i).fst.fst * (b i).fst.fst = (a j).fst.fst * (b j).fst.fst
    rw [ha i j, hb i j]
  neg_mem' := by
    intro a ha i j
    change -(a i).fst.fst = -(a j).fst.fst
    rw [ha i j]

abbrev Fib (K I : Type) [Field K] := ↥(fibre K I)

def fibMk {K I : Type} [Field K] (r : K) (a b d : I → K) : Fib K I :=
  ⟨fun i => ((r, a i), (b i, d i)), fun _ _ => rfl⟩

def fc {K I : Type} [Field K] (x : Fib K I) (i : I) : K := (x.val i).fst.fst
def fa {K I : Type} [Field K] (x : Fib K I) (i : I) : K := (x.val i).fst.snd
def fb {K I : Type} [Field K] (x : Fib K I) (i : I) : K := (x.val i).snd.fst
def fd {K I : Type} [Field K] (x : Fib K I) (i : I) : K := (x.val i).snd.snd

section Fib
variable {K I : Type} [Field K]

theorem fib_ext {x y : Fib K I} (hc : ∀ i, fc x i = fc y i)
    (ha : ∀ i, fa x i = fa y i) (hb : ∀ i, fb x i = fb y i)
    (hd : ∀ i, fd x i = fd y i) : x = y := by
  apply Subtype.ext
  funext i
  exact TrivSqZeroExt.ext (TrivSqZeroExt.ext (hc i) (ha i))
    (TrivSqZeroExt.ext (hb i) (hd i))

theorem fib_mul (x y : Fib K I) (i : I) :
    fc (x*y) i = fc x i * fc y i ∧
    fa (x*y) i = fc x i * fa y i + fa x i * fc y i ∧
    fb (x*y) i = fc x i * fb y i + fb x i * fc y i ∧
    fd (x*y) i = fc x i * fd y i + fa x i * fb y i +
      (fb x i * fa y i + fd x i * fc y i) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem fib_c_const (x : Fib K I) (i j : I) : fc x i = fc x j := x.prop i j

def fibT : Fib K I := fibMk 0 0 0 1
def fibE (a : I → K) : Fib K I := fibMk 0 a 0 0
def fibW (b : I → K) : Fib K I := fibMk 0 0 b 0
def fibScalar (a : K) : Fib K I := fibMk a 0 0 0

theorem fib_T_mul (x : Fib K I) (i : I) :
    (fibT * x).val i = ((0,0),(0,fc x i)) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := fib_mul (fibT : Fib K I) x i
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · change fc (fibT*x) i = 0
    rw [h₀]; change 0 * _ = _; simp
  · change fa (fibT*x) i = 0
    rw [h₁]; change 0 * _ + 0 * _ = _; simp
  · change fb (fibT*x) i = 0
    rw [h₂]; change 0 * _ + 0 * _ = _; simp
  · change fd (fibT*x) i = fc x i
    rw [h₃]; change 0 * _ + 0 * _ + (0 * _ + 1 * _) = _; simp

theorem fib_E_mul (a : I → K) (x : Fib K I) (i : I) :
    (fibE a * x).val i = ((0, a i * fc x i),(0, a i * fb x i)) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := fib_mul (fibE a) x i
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · change fc (fibE a*x) i = 0
    rw [h₀]; change 0 * _ = _; simp
  · change fa (fibE a*x) i = _
    rw [h₁]; change 0 * fa x i + a i * fc x i = a i * fc x i; simp
  · change fb (fibE a*x) i = 0
    rw [h₂]; change 0 * _ + 0 * _ = _; simp
  · change fd (fibE a*x) i = _
    rw [h₃]; change 0 * fd x i + a i * fb x i + (0 * fa x i + 0 * fc x i) = a i * fb x i; simp

end Fib
end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235
open FirstOrder Language
abbrev Ctx (R : Type) := Fin 5 → R
abbrev F (n : ℕ) := Language.ring.Formula (Fin 5 ⊕ Fin n)
abbrev T (n : ℕ) := Language.ring.Term (Fin 5 ⊕ Fin n)
def par {n : ℕ} (i : Fin 5) : T n := .var (.inl i)
def arg {n : ℕ} (i : Fin n) : T n := .var (.inr i)
def eqF {n} (a b : T n) : F n := a.equal b
def appF {n m} (f : F n) (xs : Fin n → T m) : F m :=
  f.subst (Sum.elim par xs)
def bindF {n} (f : F (n+1)) : Language.ring.BoundedFormula (Fin 5 ⊕ Fin n) 1 :=
  BoundedFormula.relabel (n := 1) (fun x => match x with
    | .inl i => .inl (.inl i)
    | .inr i => if h : i.val < n then .inl (.inr ⟨i.val,h⟩) else .inr 0) f
def allF {n} (f : F (n+1)) : F n := (bindF f).all
def exF {n} (f : F (n+1)) : F n := (bindF f).ex

section Syntax
variable {R : Type} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
def ev {n} (f : F n) (c : Ctx R) (v : Fin n → R) : Prop := f.Realize (Sum.elim c v)
def et {n} (t : T n) (c : Ctx R) (v : Fin n → R) : R := t.realize (Sum.elim c v)

theorem ev_eq {n} (a b : T n) (c : Ctx R) (v : Fin n → R) :
    ev (eqF a b) c v ↔ et a c v = et b c v := Formula.realize_equal
theorem ev_and {n} (f g : F n) (c : Ctx R) (v : Fin n → R) :
    ev (f ⊓ g) c v ↔ ev f c v ∧ ev g c v := Formula.realize_inf
theorem ev_or {n} (f g : F n) (c : Ctx R) (v : Fin n → R) :
    ev (f ⊔ g) c v ↔ ev f c v ∨ ev g c v := Formula.realize_sup
theorem ev_not {n} (f : F n) (c : Ctx R) (v : Fin n → R) :
    ev f.not c v ↔ ¬ ev f c v := Formula.realize_not
theorem ev_imp {n} (f g : F n) (c : Ctx R) (v : Fin n → R) :
    ev (f.imp g) c v ↔ (ev f c v → ev g c v) := Formula.realize_imp

theorem ev_app {n m} (f : F n) (xs : Fin n → T m) (c : Ctx R) (v : Fin m → R) :
    ev (appF f xs) c v ↔ ev f c (fun i => et (xs i) c v) := by
  unfold ev appF Formula.Realize
  rw [BoundedFormula.realize_subst]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

theorem ev_bind {n} (f : F (n+1)) (c : Ctx R) (v : Fin n → R) (a : R) :
    (bindF f).Realize (Sum.elim c v) (fun _ => a) ↔ ev f c (Fin.snoc v a) := by
  unfold bindF ev Formula.Realize
  rw [BoundedFormula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  · exact Subsingleton.elim _ _

theorem ev_ex {n} (f : F (n+1)) (c : Ctx R) (v : Fin n → R) :
    ev (exF f) c v ↔ ∃ a, ev f c (Fin.snoc v a) := by
  unfold exF ev Formula.Realize
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro a
  change (bindF f).Realize _ _ ↔ _
  have h : Fin.snoc (default : Fin 0 → R) a = fun _ => a := Fin.snoc_zero _ _
  rw [h]
  exact ev_bind f c v a

theorem ev_all {n} (f : F (n+1)) (c : Ctx R) (v : Fin n → R) :
    ev (allF f) c v ↔ ∀ a, ev f c (Fin.snoc v a) := by
  unfold allF ev Formula.Realize
  rw [BoundedFormula.realize_all]
  apply forall_congr'
  intro a
  change (bindF f).Realize _ _ ↔ _
  have h : Fin.snoc (default : Fin 0 → R) a = fun _ => a := Fin.snoc_zero _ _
  rw [h]
  exact ev_bind f c v a

theorem et_arg {n} (i : Fin n) (c : Ctx R) (v : Fin n → R) : et (arg i) c v = v i := rfl
theorem et_par {n} (i : Fin 5) (c : Ctx R) (v : Fin n → R) : et (par i) c v = c i := rfl
theorem et_zero {n} (c : Ctx R) (v : Fin n → R) : et 0 c v = 0 := FirstOrder.Ring.realize_zero _
theorem et_add {n} (a b : T n) (c : Ctx R) (v : Fin n → R) :
    et (a+b) c v = et a c v + et b c v := FirstOrder.Ring.realize_add _ _ _
theorem et_mul {n} (a b : T n) (c : Ctx R) (v : Fin n → R) :
    et (a*b) c v = et a c v * et b c v := FirstOrder.Ring.realize_mul _ _ _
theorem et_neg {n} (a : T n) (c : Ctx R) (v : Fin n → R) :
    et (-a) c v = -et a c v := FirstOrder.Ring.realize_neg _ _

end Syntax
end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235
open FirstOrder Language

def RelR {R : Type} [CommRing R] (c : Ctx R) (s x y : R) : Prop :=
  ∃ u v w : R, c 0 * u = x ∧ c 0 * v = y ∧ w*w = 0 ∧ s*w ≠ 0 ∧
    c 2*w = u*(c 1*w) ∧ c 3*w = v*(c 1*w)

def relF : F 3 := exF (exF (exF (
    (eqF (par 0 * arg 3) (arg 1)) ⊓
    (eqF (par 0 * arg 4) (arg 2)) ⊓
    (eqF (arg 5 * arg 5) 0) ⊓
    (eqF (arg 0 * arg 5) 0).not ⊓
    (eqF (par 2 * arg 5) (arg 3 * (par 1 * arg 5))) ⊓
    (eqF (par 3 * arg 5) (arg 4 * (par 1 * arg 5))))))

def rf {n} (s x y : T n) : F n := appF relF ![s,x,y]
def leF {n} (x y : T n) : F n := rf (par 4) x y
def dF {n} (x : T n) : F n := leF x x

section
variable {R : Type} [CommRing R] [FirstOrder.Ring.CompatibleRing R]

theorem ev_rel (c : Ctx R) (v : Fin 3 → R) :
    ev relF c v ↔ RelR c (v 0) (v 1) (v 2) := by
  simp only [relF, RelR, ev_ex, ev_and, ev_eq, ev_not, et_par, et_arg, et_zero, et_mul]
  change (∃ u v' w, ((((c 0 * u = v 1 ∧ c 0 * v' = v 2) ∧ w*w=0) ∧
    ¬ v 0*w=0) ∧ c 2*w=u*(c 1*w)) ∧ c 3*w=v'*(c 1*w)) ↔ _
  tauto

theorem ev_rf {n} (s x y : T n) (c : Ctx R) (v : Fin n → R) :
    ev (rf s x y) c v ↔ RelR c (et s c v) (et x c v) (et y c v) := by
  simp [rf, ev_app, ev_rel]

end

def valN {R : Type} [CommRing R] (c : Ctx R) (n : ℕ) : R := (n:R) * c 0

def LE {R : Type} [CommRing R] (c : Ctx R) (x y : R) := RelR c (c 4) x y
def D {R : Type} [CommRing R] (c : Ctx R) (x : R) := LE c x x

structure Good {R : Type} [CommRing R] (c : Ctx R) (m : ℕ) : Prop where
  pos : 0 < m
  inj : ∀ i j : ℕ, i < m → j < m → valN c i = valN c j → i = j
  le : ∀ x y, LE c x y ↔ ∃ i j : ℕ, i < m ∧ j < m ∧ x = valN c i ∧ y = valN c j ∧ i ≤ j

def Full {R : Type} [CommRing R] (c : Ctx R) (m : ℕ) : Prop :=
  ∀ P : ℕ → ℕ → Prop, ∃ s : R, ∀ x y, RelR c s x y ↔
    ∃ i j : ℕ, i < m ∧ j < m ∧ x = valN c i ∧ y = valN c j ∧ P i j

section
variable {R : Type} [CommRing R] {c : Ctx R} {m : ℕ}
theorem val_zero : valN c 0 = 0 := by simp [valN]
theorem val_succ (n : ℕ) : valN c (n+1) = valN c n + c 0 := by simp [valN, Nat.cast_add, add_mul]
theorem goodD (h : Good c m) (x : R) : D c x ↔ ∃ i : ℕ, i < m ∧ x = valN c i := by
  unfold D
  rw [h.le]
  constructor
  · rintro ⟨i,j,hi,hj,hx,hy,_⟩; exact ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩; exact ⟨i,i,hi,hi,hx,hx,le_rfl⟩

theorem goodLE (h : Good c m) {i j : ℕ} (hi : i < m) (hj : j < m) :
    LE c (valN c i) (valN c j) ↔ i ≤ j := by
  rw [h.le]
  constructor
  · rintro ⟨a,b,ha,hb,h1,h2,hab⟩
    rwa [← h.inj i a hi ha h1, ← h.inj j b hj hb h2] at hab
  · intro h; exact ⟨i,j,hi,hj,rfl,rfl,h⟩

end
end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235
section Algebra
variable {K I : Type} [Field K]

def fibD (a : I → K) : Fib K I := fibMk 0 0 0 a

theorem fibD_inj : Function.Injective (fibD : (I → K) → Fib K I) := by
  intro x y h
  funext i
  exact congrArg (fun v => fd v i) h

theorem fibD_zero : (fibD 0 : Fib K I) = 0 := rfl

theorem fibT_eq (x : Fib K I) : fibT * x = fibD (fc x) := by
  apply Subtype.ext
  funext i
  exact fib_T_mul x i

theorem fibE_eq (a : I → K) (x : Fib K I) (h : ∀ i, fc x i = 0) :
    fibE a * x = fibD (fun i => a i * fb x i) := by
  apply Subtype.ext
  funext i
  rw [fib_E_mul, h i, mul_zero]
  rfl

theorem fib_mulD (x : Fib K I) (a : I → K) : x * fibD a = fibD (fun i => fc x i * a i) := by
  apply fib_ext <;> intro i
  · rw [(fib_mul x (fibD a) i).1]; change _ * 0 = 0; simp
  · rw [(fib_mul x (fibD a) i).2.1]; change _ * 0 + _ * 0 = 0; simp
  · rw [(fib_mul x (fibD a) i).2.2.1]; change _ * 0 + _ * 0 = 0; simp
  · rw [(fib_mul x (fibD a) i).2.2.2]; change _ * a i + _ * 0 + (_ * 0 + _ * 0) = _ * a i; simp

theorem fibW_sq (b : I → K) : fibW b * fibW b = 0 := by
  apply fib_ext <;> intro i
  · rw [(fib_mul (fibW b) (fibW b) i).1]; change (0:K)*0=0; simp
  · rw [(fib_mul (fibW b) (fibW b) i).2.1]; change (0:K)*0+0*0=0; simp
  · rw [(fib_mul (fibW b) (fibW b) i).2.2.1]; change (0:K)*b i+b i*0=0; simp
  · rw [(fib_mul (fibW b) (fibW b) i).2.2.2]; change (0:K)*0+0*b i+(b i*0+0*0)=0; simp

def fcHom (i : I) : Fib K I →+* K where
  toFun x := fc x i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem fc_nat (n : ℕ) (i : I) : fc (n : Fib K I) i = (n : K) := map_natCast (fcHom i) n

theorem fibD_ne {a : I → K} (h : ∃ i, a i ≠ 0) : fibD a ≠ 0 := by
  intro e
  rw [← fibD_zero] at e
  obtain ⟨i,hi⟩ := h
  exact hi (congrFun (fibD_inj e) i)

end Algebra

noncomputable def selector {K : Type} [Field K] {m : ℕ} (P : ℕ → ℕ → Prop) :
    Fib K (Fin m × Fin m) := by
  classical
  exact fibE (fun i => if P i.1.val i.2.val then 1 else 0)

noncomputable def modelCtx {K : Type} [Field K] (m : ℕ) : Ctx (Fib K (Fin m × Fin m)) :=
  ![fibT, fibE 1, fibE (fun i => (i.1.val : K)), fibE (fun i => (i.2.val : K)),
    selector (· ≤ ·)]

theorem model_val {K : Type} [Field K] (m n : ℕ) :
    valN (modelCtx (K:=K) m) n = fibD (fun _ => (n : K)) := by
  change (n : Fib K (Fin m × Fin m)) * fibT = _
  rw [mul_comm (n : Fib K (Fin m × Fin m)) fibT, fibT_eq]
  congr 1

theorem model_rel {K : Type} [Field K] (m : ℕ) (P : ℕ → ℕ → Prop)
    (x y : Fib K (Fin m × Fin m)) :
    RelR (modelCtx m) (selector P) x y ↔
      ∃ i j : ℕ, i < m ∧ j < m ∧ x = valN (modelCtx m) i ∧
        y = valN (modelCtx m) j ∧ P i j := by
  classical
  let a : Fin m × Fin m → K := fun i => i.1.val
  let b : Fin m × Fin m → K := fun i => i.2.val
  let s : Fin m × Fin m → K := fun i => if P i.1.val i.2.val then 1 else 0
  change (∃ u v w : Fib K (Fin m × Fin m), fibT*u=x ∧ fibT*v=y ∧ w*w=0 ∧
    fibE s*w≠0 ∧ fibE a*w=u*(fibE 1*w) ∧ fibE b*w=v*(fibE 1*w)) ↔ _
  constructor
  · rintro ⟨u,v,w,hx,hy,hw,hs,ha,hb⟩
    have hz : ∀ i, fc w i = 0 := by
      intro i
      have h := congrArg (fun z => fc z i) hw
      rw [(fib_mul w w i).1] at h
      exact mul_self_eq_zero.mp h
    rw [fibE_eq s w hz] at hs
    have hn : ∃ i, s i * fb w i ≠ 0 := by
      by_contra h
      push Not at h
      have e : (fun i => s i * fb w i) = 0 := funext h
      exact hs (by rw [e, fibD_zero])
    obtain ⟨i,hi⟩ := hn
    have hp : P i.1.val i.2.val := by
      by_contra h; exact hi (by simp [s,h])
    have hwi : fb w i ≠ 0 := fun h => hi (by rw [h,mul_zero])
    rw [fibE_eq a w hz, fibE_eq 1 w hz, fib_mulD] at ha
    rw [fibE_eq b w hz, fibE_eq 1 w hz, fib_mulD] at hb
    have ha' := congrFun (fibD_inj ha) i
    have hb' := congrFun (fibD_inj hb) i
    simp only [Pi.one_apply, one_mul] at ha' hb'
    have hca : a i = fc u i := mul_right_cancel₀ hwi ha'
    have hcb : b i = fc v i := mul_right_cancel₀ hwi hb'
    refine ⟨i.1.val,i.2.val,i.1.isLt,i.2.isLt,?_,?_,hp⟩
    · rw [← hx, fibT_eq, model_val]
      congr 1; funext j; exact (fib_c_const u j i).trans hca.symm
    · rw [← hy, fibT_eq, model_val]
      congr 1; funext j; exact (fib_c_const v j i).trans hcb.symm
  · rintro ⟨i,j,hi,hj,rfl,rfl,hp⟩
    let k : Fin m × Fin m := (⟨i,hi⟩,⟨j,hj⟩)
    let d : Fin m × Fin m → K := fun z => if z=k then 1 else 0
    let w := fibW d
    have hz : ∀ z, fc w z = 0 := fun _ => rfl
    refine ⟨fibScalar (i : K),fibScalar (j : K),w,?_,?_,fibW_sq d,?_,?_,?_⟩
    · rw [fibT_eq, model_val]; rfl
    · rw [fibT_eq, model_val]; rfl
    · rw [fibE_eq s w hz]
      apply fibD_ne
      refine ⟨k,?_⟩
      change s k * d k ≠ 0
      simp [s,d,k,hp]
    · rw [fibE_eq a w hz, fibE_eq 1 w hz, fib_mulD]
      congr 1; funext z
      change a z * d z = (i : K) * (1 * d z)
      by_cases h : z=k <;> simp [d,h,a,k]
    · rw [fibE_eq b w hz, fibE_eq 1 w hz, fib_mulD]
      congr 1; funext z
      change b z * d z = (j : K) * (1 * d z)
      by_cases h : z=k <;> simp [d,h,b,k]

theorem model_full {K : Type} [Field K] (m : ℕ) : Full (modelCtx (K:=K) m) m :=
  fun P => ⟨selector P,model_rel m P⟩

theorem model_good {p m : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m) (hmp : m ≤ p) :
    Good (modelCtx (K:=ZMod p) m) m := by
  refine ⟨hm,?_,?_⟩
  · intro i j hi hj h
    rw [model_val, model_val] at h
    have e := congrFun (fibD_inj h) (⟨0,hm⟩,⟨0,hm⟩)
    have e' := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt (hi.trans_le hmp), ZMod.val_natCast_of_lt (hj.trans_le hmp)] at e'
  · intro x y
    exact model_rel m (· ≤ ·) x y

end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235
open FirstOrder Language

def holds {R : Type} [CommRing R] {n} (f : F n) (c : Ctx R) (a : Fin n → ℕ) : Prop :=
  letI := FirstOrder.Ring.compatibleRingOfRing R
  ev f c (valN c ∘ a)

structure Witness {n : ℕ} (P : (Fin n → ℕ) → Prop) (f : F n) : Prop where
  sound : ∀ (R : Type) [CommRing R] (c : Ctx R) (m : ℕ), Good c m →
    ∀ a : Fin n → ℕ, (∀ i, a i < m) → holds f c a → P a
  complete : ∀ a : Fin n → ℕ, P a → ∃ B : ℕ,
    ∀ (R : Type) [CommRing R] (c : Ctx R) (m : ℕ), Good c m → Full c m →
      B ≤ m → (∀ i, a i < m) → holds f c a

def Rep {n : ℕ} (P : (Fin n → ℕ) → Prop) : Prop := ∃ f : F n, Witness P f

theorem Rep.congr {n} {P Q : (Fin n → ℕ) → Prop} (h : Rep P)
    (e : ∀ a, P a ↔ Q a) : Rep Q := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,⟨?_,?_⟩⟩
  · intro R inst c m hg a ha hf
    exact (e a).mp (h.sound R c m hg a ha hf)
  · intro a ha
    exact h.complete a ((e a).mpr ha)

theorem holds_and {R : Type} [CommRing R] {n} (f g : F n) (c : Ctx R) (a : Fin n → ℕ) :
    holds (f ⊓ g) c a ↔ holds f c a ∧ holds g c a := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  unfold holds
  exact ev_and f g c _

theorem holds_or {R : Type} [CommRing R] {n} (f g : F n) (c : Ctx R) (a : Fin n → ℕ) :
    holds (f ⊔ g) c a ↔ holds f c a ∨ holds g c a := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  unfold holds
  exact ev_or f g c _

theorem Rep.and {n} {P Q : (Fin n→ℕ)→Prop} (hP : Rep P) (hQ : Rep Q) :
    Rep (fun a => P a ∧ Q a) := by
  obtain ⟨f,hf⟩ := hP; obtain ⟨g,hg⟩ := hQ
  refine ⟨f⊓g,⟨?_,?_⟩⟩
  · intro R inst c m h a ha hfg
    obtain ⟨h1,h2⟩ := (holds_and f g c a).mp hfg
    exact ⟨hf.sound R c m h a ha h1,hg.sound R c m h a ha h2⟩
  · intro a ha
    obtain ⟨B,hB⟩ := hf.complete a ha.1
    obtain ⟨C,hC⟩ := hg.complete a ha.2
    refine ⟨max B C,?_⟩
    intro R inst c m h hfull hm hn
    exact (holds_and f g c a).mpr ⟨hB R c m h hfull ((le_max_left _ _).trans hm) hn,
      hC R c m h hfull ((le_max_right _ _).trans hm) hn⟩

theorem Rep.or {n} {P Q : (Fin n→ℕ)→Prop} (hP : Rep P) (hQ : Rep Q) :
    Rep (fun a => P a ∨ Q a) := by
  obtain ⟨f,hf⟩ := hP; obtain ⟨g,hg⟩ := hQ
  refine ⟨f⊔g,⟨?_,?_⟩⟩
  · intro R inst c m h a ha hfg
    rcases (holds_or f g c a).mp hfg with h1 | h2
    · exact Or.inl (hf.sound R c m h a ha h1)
    · exact Or.inr (hg.sound R c m h a ha h2)
  · intro a ha
    rcases ha with ha|ha
    · obtain ⟨B,hB⟩ := hf.complete a ha
      exact ⟨B,fun R _ c m h hfull hm hn => (holds_or f g c a).2 (.inl (hB R c m h hfull hm hn))⟩
    · obtain ⟨B,hB⟩ := hg.complete a ha
      exact ⟨B,fun R _ c m h hfull hm hn => (holds_or f g c a).2 (.inr (hB R c m h hfull hm hn))⟩

theorem holds_app {R : Type} [CommRing R] {n k} (f : F n) (c : Ctx R)
    (a : Fin k → ℕ) (j : Fin n → Fin k) :
    holds (appF f (arg ∘ j)) c a ↔ holds f c (a ∘ j) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  unfold holds
  rw [ev_app]
  rfl

theorem Rep.pull {n k} {P : (Fin n→ℕ)→Prop} (hP : Rep P) (j : Fin n → Fin k) :
    Rep (fun a => P (a ∘ j)) := by
  obtain ⟨f,hf⟩ := hP
  refine ⟨appF f (arg ∘ j),⟨?_,?_⟩⟩
  · intro R inst c m h a ha he
    exact hf.sound R c m h _ (fun i => ha (j i)) ((holds_app f c a j).1 he)
  · intro a ha
    obtain ⟨B,hB⟩ := hf.complete (a ∘ j) ha
    exact ⟨B,fun R _ c m h hfull hm hn =>
      (holds_app f c a j).2 (hB R c m h hfull hm (fun i => hn (j i)))⟩

theorem holds_ex {R : Type} [CommRing R] {n} {m} {c : Ctx R} (h : Good c m)
    (f : F (n+1)) (a : Fin n → ℕ) :
    holds (exF (dF (arg (Fin.last n)) ⊓ f)) c a ↔
      ∃ i : ℕ, i < m ∧ holds f c (Fin.snoc a i) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  unfold holds
  rw [ev_ex]
  constructor
  · rintro ⟨x,hx⟩
    rw [ev_and] at hx
    have hd : D c x := by
      simpa only [dF, leF, ev_rf, et_par, et_arg, Fin.snoc_last, D, LE] using hx.1
    obtain ⟨i,hi,rfl⟩ := (goodD h x).1 hd
    refine ⟨i,hi,?_⟩
    convert hx.2 using 1
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [Function.comp_def]
  · rintro ⟨i,hi,hf⟩
    refine ⟨valN c i,(ev_and _ _ _ _).2 ⟨?_,?_⟩⟩
    · have hd := (goodD h (valN c i)).2 ⟨i,hi,rfl⟩
      simpa only [dF, leF, ev_rf, et_par, et_arg, Fin.snoc_last, D, LE] using hd
    · convert hf using 1
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [Function.comp_def]

theorem snoc_bound {n m} {a : Fin n → ℕ} (ha : ∀ i, a i < m) {i : ℕ} (hi : i < m) :
    ∀ j : Fin (n+1), Fin.snoc (α := fun _ => ℕ) a i j < m := by
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [ha,hi]

theorem Rep.ex {n} {P : (Fin (n+1)→ℕ)→Prop} (hP : Rep P) :
    Rep (fun a => ∃ i : ℕ, P (Fin.snoc a i)) := by
  obtain ⟨f,hf⟩ := hP
  refine ⟨exF (dF (arg (Fin.last n)) ⊓ f),⟨?_,?_⟩⟩
  · intro R inst c m h a ha he
    obtain ⟨i,hi,hi'⟩ := (holds_ex h f a).1 he
    exact ⟨i,hf.sound R c m h _ (snoc_bound ha hi) hi'⟩
  · rintro a ⟨i,hi⟩
    obtain ⟨B,hB⟩ := hf.complete (Fin.snoc a i) hi
    refine ⟨max B (i+1),?_⟩
    intro R inst c m h hfull hm ha
    have hi' : i < m := by omega
    exact (holds_ex h f a).2 ⟨i,hi',hB R c m h hfull (by omega) (snoc_bound ha hi')⟩

theorem Rep.eq {n} (i j : Fin n) : Rep (fun a => a i = a j) := by
  use eqF (arg i) (arg j)
  refine ⟨?_,?_⟩
  · intro R inst c m h a ha he
    have e : valN c (a i) = valN c (a j) := he
    exact h.inj _ _ (ha i) (ha j) e
  · intro a ha
    exact ⟨0,fun R _ c _ _ _ _ _ => by change valN c (a i) = valN c (a j); rw [ha]⟩

theorem Rep.ne {n} (i j : Fin n) : Rep (fun a => a i ≠ a j) := by
  use (eqF (arg i) (arg j)).not
  refine ⟨?_,?_⟩
  · intro R inst c m h a ha he
    change valN c (a i) ≠ valN c (a j) at he
    exact fun e => he (congrArg _ e)
  · intro a ha
    exact ⟨0,fun R _ c _ h _ _ hn => by
      change valN c (a i) ≠ valN c (a j)
      exact fun e => ha (h.inj _ _ (hn i) (hn j) e)⟩

theorem Rep.zero {n} (i : Fin n) : Rep (fun a => a i = 0) := by
  use eqF (arg i) 0
  refine ⟨?_,?_⟩
  · intro R inst c m h a ha he
    change valN c (a i) = 0 at he
    rw [← val_zero (c:=c)] at he
    exact h.inj _ _ (ha i) h.pos he
  · intro a ha
    exact ⟨0,fun R _ c _ _ _ _ _ => by change valN c (a i) = 0; rw [ha,val_zero]⟩

theorem holds_le {R : Type} [CommRing R] {n} {m} {c : Ctx R} (h : Good c m)
    (a : Fin n→ℕ) (ha : ∀ i, a i < m) (i j : Fin n) :
    holds (leF (arg i) (arg j)) c a ↔ a i ≤ a j := by
  unfold holds
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  simpa only [leF,ev_rf,et_arg,et_par,Function.comp_apply,LE] using goodLE h (ha i) (ha j)

theorem Rep.le {n} (i j : Fin n) : Rep (fun a => a i ≤ a j) :=
  ⟨leF (arg i) (arg j),⟨fun _R _ _c _m h a ha => (holds_le h a ha i j).mp,
    fun a ha => ⟨0,fun _R _ _c _m h _ _ hn => (holds_le h a hn i j).2 ha⟩⟩⟩

theorem Rep.lt {n} (i j : Fin n) : Rep (fun a => a i < a j) :=
  ((Rep.le i j).and (Rep.ne i j)).congr (fun _ => by omega)

theorem Rep.succ {n} (i j : Fin n) : Rep (fun a => a j = a i + 1) := by
  use (leF (arg i) (arg j) ⊓ (eqF (arg i) (arg j)).not) ⊓ eqF (arg i + par 0) (arg j)
  refine ⟨?_,?_⟩
  · intro R inst c m h a ha he
    obtain ⟨hle,hne⟩ := (holds_and _ _ c a).1 he
    obtain ⟨hl,hn⟩ := (holds_and _ _ c a).1 hle
    have h1 := (holds_le h a ha i j).1 hl
    change valN c (a i) ≠ valN c (a j) at hn
    have h2 : a i ≠ a j := fun e => hn (congrArg _ e)
    change valN c (a i) + c 0 = valN c (a j) at hne
    rw [← val_succ] at hne
    have hj := ha j
    exact (h.inj _ _ (by omega) hj hne).symm
  · intro a ha
    refine ⟨0,?_⟩
    intro R inst c m h hfull hm hn
    apply (holds_and _ _ c a).2
    refine ⟨(holds_and _ _ c a).2 ⟨(holds_le h a hn i j).2 (by omega),?_⟩,?_⟩
    · change valN c (a i) ≠ valN c (a j)
      intro e; have := h.inj _ _ (hn i) (hn j) e; omega
    · change valN c (a i) + c 0 = valN c (a j)
      rw [← val_succ,ha]

end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235
open FirstOrder Language

theorem vec2 {α : Type} (a : α) (b : α) (i : Fin 2) :
    (![a,b] : Fin 2 → α) i = if i=0 then a else b := by fin_cases i <;> rfl

def app2 {n} (f : F 2) (a b : T n) : F n := appF f ![a,b]
def app4 {n} (f : F 4) (a b d e : T n) : F n := appF f ![a,b,d,e]
section
variable {R : Type} [CommRing R] [FirstOrder.Ring.CompatibleRing R]

theorem ev_app2 {n} (f : F 2) (a b : T n) (c : Ctx R) (v : Fin n→R) :
    ev (app2 f a b) c v ↔ ev f c ![et a c v,et b c v] := by
  rw [app2,ev_app]
  have h : (fun i => et (![a,b] i) c v) = ![et a c v,et b c v] := by funext i; fin_cases i <;> rfl
  rw [h]

theorem ev_app4 {n} (f : F 4) (a b d e : T n) (c : Ctx R) (v : Fin n→R) :
    ev (app4 f a b d e) c v ↔ ev f c ![et a c v,et b c v,et d c v,et e c v] := by
  rw [app4,ev_app]
  have h : (fun i => et (![a,b,d,e] i) c v) = ![et a c v,et b c v,et d c v,et e c v] := by
    funext i; fin_cases i <;> rfl
  rw [h]

theorem ev_le {n} (a b : T n) (c : Ctx R) (v : Fin n→R) :
    ev (leF a b) c v ↔ LE c (et a c v) (et b c v) := by
  simp only [leF,ev_rf,et_par,LE]
theorem ev_d {n} (a : T n) (c : Ctx R) (v : Fin n→R) :
    ev (dF a) c v ↔ D c (et a c v) := ev_le a a c v

end

def StepR {R : Type} [CommRing R] (c : Ctx R) (x y : R) :=
  LE c x y ∧ x ≠ y ∧ x + c 0 = y

def stepF {n} (a b : T n) : F n :=
  leF a b ⊓ (eqF a b).not ⊓ eqF (a+par 0) b

theorem ev_step {R : Type} [CommRing R] [FirstOrder.Ring.CompatibleRing R] {n}
    (a b : T n) (c : Ctx R) (v : Fin n→R) :
    ev (stepF a b) c v ↔ StepR c (et a c v) (et b c v) := by
  simp only [stepF,StepR,ev_and,ev_le,ev_not,ev_eq,et_add,et_par]
  tauto

theorem goodStep {R : Type} [CommRing R] {c : Ctx R} {m} (h : Good c m)
    {i j} (hi : i < m) (hj : j < m) :
    StepR c (valN c i) (valN c j) ↔ j = i+1 := by
  rw [StepR,goodLE h hi hj,←val_succ]
  constructor
  · rintro ⟨hle,hne,he⟩
    have hn : i≠j := fun e => hne (congrArg _ e)
    exact (h.inj _ _ (by omega) hj he).symm
  · rintro rfl
    exact ⟨by omega,fun e => by have := h.inj _ _ hi hj e; omega,rfl⟩

def recF (f : F 2) (g : F 4) : F 3 :=
  exF ((rf (arg 3) (arg 1) (arg 2)) ⊓
    allF (allF ((dF (arg 4) ⊓ dF (arg 5) ⊓ rf (arg 3) (arg 4) (arg 5)).imp
      ((eqF (arg 4) 0 ⊓ app2 f (arg 0) (arg 5)) ⊔
        exF (exF (stepF (arg 6) (arg 4) ⊓ dF (arg 7) ⊓
          rf (arg 3) (arg 6) (arg 7) ⊓ app4 g (arg 0) (arg 6) (arg 7) (arg 5)))))))

theorem ev_recF {R : Type} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    (f : F 2) (g : F 4) (c : Ctx R) (a n y : R) :
    ev (recF f g) c ![a,n,y] ↔
      ∃ s : R, RelR c s n y ∧ ∀ k v : R, D c k → D c v → RelR c s k v →
        (k=0 ∧ ev f c ![a,v]) ∨ (∃ j z : R, StepR c j k ∧ D c z ∧
          RelR c s j z ∧ ev g c ![a,j,z,v]) := by
  simp only [recF,ev_ex,ev_all,ev_and,ev_rf,ev_imp,ev_d,ev_or,ev_eq,et_arg,
    et_zero,ev_app2,ev_app4,ev_step]
  change (∃ s, RelR c s n y ∧ ∀ k v, ((D c k ∧ D c v) ∧ RelR c s k v) →
    (k=0 ∧ ev f c ![a,v]) ∨ (∃ j z, (((StepR c j k ∧ D c z) ∧
      RelR c s j z) ∧ ev g c ![a,j,z,v]))) ↔ _
  constructor <;> rintro ⟨s,hs,h⟩ <;> refine ⟨s,hs,?_⟩
  · intro k v hk hv hr
    rcases h k v ⟨⟨hk,hv⟩,hr⟩ with h0|⟨j,z,hh⟩
    · exact Or.inl h0
    · exact Or.inr ⟨j,z,hh.1.1.1,hh.1.1.2,hh.1.2,hh.2⟩
  · intro k v hk
    rcases h k v hk.1.1 hk.1.2 hk.2 with h0|⟨j,z,hj,hz,hr,hg⟩
    · exact Or.inl h0
    · exact Or.inr ⟨j,z,⟨⟨⟨hj,hz⟩,hr⟩,hg⟩⟩

theorem vec_comp2 {α β : Type} (f : α → β) (a b : α) :
    f ∘ (![a,b] : Fin 2→α) = ![f a,f b] := by funext i; fin_cases i <;> rfl
theorem vec_comp3 {α β : Type} (f : α → β) (a b c : α) :
    f ∘ (![a,b,c] : Fin 3→α) = ![f a,f b,f c] := by funext i; fin_cases i <;> rfl
theorem vec_comp4 {α β : Type} (f : α → β) (a b c d : α) :
    f ∘ (![a,b,c,d] : Fin 4→α) = ![f a,f b,f c,f d] := by funext i; fin_cases i <;> rfl

theorem tuple2 {α : Type} (v : Fin 2 → α) : ![v 0,v 1] = v := by
  funext i; fin_cases i <;> rfl
theorem tuple3 {α : Type} (v : Fin 3 → α) : ![v 0,v 1,v 2] = v := by
  funext i; fin_cases i <;> rfl
theorem tuple4 {α : Type} (v : Fin 4 → α) : ![v 0,v 1,v 2,v 3] = v := by
  funext i; fin_cases i <;> rfl

theorem holds_recF {R : Type} [CommRing R] (f : F 2) (g : F 4) (c : Ctx R) (a n y : ℕ) :
    letI := FirstOrder.Ring.compatibleRingOfRing R
    holds (recF f g) c ![a,n,y] ↔
      ∃ s : R, RelR c s (valN c n) (valN c y) ∧ ∀ k v : R, D c k → D c v →
        RelR c s k v → (k=0 ∧ ev f c ![valN c a,v]) ∨
        (∃ j z : R, StepR c j k ∧ D c z ∧ RelR c s j z ∧ ev g c ![valN c a,j,z,v]) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  unfold holds
  rw [vec_comp3]
  exact ev_recF f g c _ _ _

end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235
open FirstOrder Language

def iterateP (f : ℕ → Part ℕ) (g : ℕ → ℕ → ℕ → Part ℕ) (a n : ℕ) : Part ℕ :=
  n.rec (f a) (fun k ih => ih.bind (g a k))

theorem iterate_succ (f : ℕ → Part ℕ) (g : ℕ → ℕ → ℕ → Part ℕ) (a n : ℕ) :
    iterateP f g a (n+1) = (iterateP f g a n).bind (g a n) := rfl

theorem trace_of_iter {f : ℕ → Part ℕ} {g : ℕ → ℕ → ℕ → Part ℕ} {a n y : ℕ}
    (h : y ∈ iterateP f g a n) :
    ∃ r : ℕ → ℕ, r n = y ∧ r 0 ∈ f a ∧ ∀ k < n, r (k+1) ∈ g a k (r k) := by
  induction n generalizing y with
  | zero => exact ⟨fun _=>y,rfl,h,by omega⟩
  | succ n ih =>
    rw [iterate_succ,Part.mem_bind_iff] at h
    obtain ⟨z,hz,hy⟩ := h
    obtain ⟨r,hr,h0,hstep⟩ := ih hz
    let r' := fun k => if k=n+1 then y else r k
    refine ⟨r',by simp [r'],by simpa [r'] using h0,?_⟩
    intro k hk
    by_cases hkn : k=n
    · subst k; simpa [r',hr] using hy
    · have hlt : k < n := by omega
      have hne : k+1 ≠ n+1 := by omega
      have hne' : k ≠ n+1 := by omega
      simpa [r',hne,hne',hkn] using hstep k hlt

theorem finBound (n : ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ k < n, ∃ B : ℕ, ∀ m ≥ B, P k m) :
    ∃ B : ℕ, ∀ m ≥ B, ∀ k < n, P k m := by
  induction n with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨C,hC⟩ := h n (by omega)
    refine ⟨max B C,?_⟩
    intro m hm k hk
    by_cases e : k=n
    · subst k; exact hC m (by omega)
    · exact hB m (by omega) k (by omega)

theorem Rep.rec {f : ℕ → Part ℕ} {g : ℕ → ℕ → ℕ → Part ℕ}
    (hF : Rep (fun a : Fin 2→ℕ => a 1 ∈ f (a 0)))
    (hG : Rep (fun a : Fin 4→ℕ => a 3 ∈ g (a 0) (a 1) (a 2))) :
    Rep (fun a : Fin 3→ℕ => a 2 ∈ iterateP f g (a 0) (a 1)) := by
  obtain ⟨F,hf⟩ := hF; obtain ⟨G,hg⟩ := hG
  refine ⟨recF F G,⟨?_,?_⟩⟩
  · intro R inst c m h a ha hsat
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    rw [← tuple3 a] at hsat
    obtain ⟨s,hs,hcl⟩ := (holds_recF F G c (a 0) (a 1) (a 2)).1 hsat
    have hsound : ∀ k : ℕ, k < m → ∀ v : ℕ, v < m → RelR c s (valN c k) (valN c v) →
        v ∈ iterateP f g (a 0) k := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk v hv hr
        have hdk := (goodD h _).2 ⟨k,hk,rfl⟩
        have hdv := (goodD h _).2 ⟨v,hv,rfl⟩
        rcases hcl _ _ hdk hdv hr with ⟨h0,hF'⟩ | ⟨j,z,hj,hz,hr',hG'⟩
        · have hk0 : k=0 := h.inj _ _ hk h.pos (h0.trans val_zero.symm)
          subst k
          have H : holds F c ![a 0,v] := by unfold holds; rw [vec_comp2]; exact hF'
          exact hf.sound R c m h _ (by intro i; fin_cases i <;> first | exact ha 0 | exact hv) H
        · obtain ⟨j',k',hj',hk',he,hke,_⟩ := (h.le _ _).1 hj.1
          obtain ⟨z',hz',rfl⟩ := (goodD h _).1 hz
          subst j
          have hkk := h.inj k k' hk hk' hke
          subst k'
          have hsucc := (goodStep h hj' hk).1 hj
          have H : holds G c ![a 0,j',z',v] := by unfold holds; rw [vec_comp4]; exact hG'
          have hGv := hg.sound R c m h _ (by intro i; fin_cases i <;> first | exact ha 0 | exact hj' | exact hz' | exact hv) H
          have hprev := ih j' (by omega) hj' z' hz' hr'
          rw [hsucc,iterate_succ,Part.mem_bind_iff]
          exact ⟨z',hprev,hGv⟩
    exact hsound _ (ha 1) _ (ha 2) hs
  · intro args harg
    obtain ⟨r,hr,h0,hstep⟩ := trace_of_iter harg
    obtain ⟨BF,hBF⟩ := hf.complete ![args 0,r 0] h0
    obtain ⟨BC,hBC⟩ := finBound (args 1+1) (fun k m => r k < m)
      (fun k _ => ⟨r k+1,by omega⟩)
    have hb : ∀ k < args 1, ∃ B : ℕ, ∀ m ≥ B,
        ∀ (R : Type) [CommRing R] (c : Ctx R), Good c m → Full c m →
          args 0 < m → (∀ j ≤ args 1, r j < m) → args 1 < m →
            holds G c ![args 0,k,r k,r (k+1)] := by
      intro k hk
      obtain ⟨B,hB⟩ := hg.complete ![args 0,k,r k,r (k+1)] (hstep k hk)
      refine ⟨B,?_⟩
      intro m hm R inst c h hfull ha hr' hn
      exact hB R c m h hfull hm (by
        intro i; fin_cases i <;> first | exact ha | exact (hk.trans hn) | exact hr' k (by omega) | exact hr' (k+1) (by omega))
    obtain ⟨BG,hBG⟩ := finBound (args 1) _ hb
    refine ⟨max BF (max BC BG),?_⟩
    intro R inst c m h hfull hm ha
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    have hr' : ∀ k ≤ args 1, r k < m := fun k hk => hBC m (by omega) k (by omega)
    obtain ⟨s,hs⟩ := hfull (fun k v => k ≤ args 1 ∧ v = r k)
    rw [← tuple3 args]
    apply (holds_recF F G c _ _ _).2
    refine ⟨s,?_,?_⟩
    · exact (hs _ _).2 ⟨args 1,args 2,ha 1,ha 2,rfl,rfl,le_rfl,hr.symm⟩
    · intro k v _ _ hrel
      obtain ⟨i,j,hi,hj,rfl,rfl,hin,rfl⟩ := (hs k v).1 hrel
      cases i with
      | zero =>
        left
        refine ⟨val_zero,?_⟩
        have H := hBF R c m h hfull (by omega) (by
          intro i; fin_cases i <;> first | exact ha 0 | exact hr' 0 (Nat.zero_le _))
        unfold holds at H; rwa [vec_comp2] at H
      | succ i =>
        right
        have hilt : i < args 1 := by omega
        have him : i < m := by omega
        have hri := hr' i (by omega)
        refine ⟨valN c i,valN c (r i),(goodStep h him hi).2 rfl,
          (goodD h _).2 ⟨r i,hri,rfl⟩,(hs _ _).2 ⟨i,r i,him,hri,rfl,rfl,by omega,rfl⟩,?_⟩
        have H := hBG m (by omega) i hilt R c h hfull (ha 0) hr' (ha 1)
        unfold holds at H; rwa [vec_comp4] at H

end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235
open FirstOrder Language

theorem Rep.on2 {n} {P : ℕ → ℕ → Prop}
    (h : Rep (fun a : Fin 2→ℕ => P (a 0) (a 1))) (i j : Fin n) :
    Rep (fun a => P (a i) (a j)) :=
  (h.pull ![i,j]).congr (fun _ => Iff.rfl)

theorem Rep.on3 {n} {P : ℕ → ℕ → ℕ → Prop}
    (h : Rep (fun a : Fin 3→ℕ => P (a 0) (a 1) (a 2))) (i j k : Fin n) :
    Rep (fun a => P (a i) (a j) (a k)) :=
  (h.pull ![i,j,k]).congr (fun _ => Iff.rfl)

theorem Rep.on4 {n} {P : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : Rep (fun a : Fin 4→ℕ => P (a 0) (a 1) (a 2) (a 3))) (i j k l : Fin n) :
    Rep (fun a => P (a i) (a j) (a k) (a l)) :=
  (h.pull ![i,j,k,l]).congr (fun _ => Iff.rfl)

theorem Rep.nonzero {n} (i : Fin n) : Rep (fun a => a i ≠ 0) := by
  use (eqF (arg i) 0).not
  refine ⟨?_,?_⟩
  · intro R inst c m h a ha he
    change valN c (a i) ≠ 0 at he
    intro e; exact he (by rw [e,val_zero])
  · intro a ha
    exact ⟨0,fun R _ c _ h _ _ hn => by
      change valN c (a i) ≠ 0
      rw [← val_zero (c:=c)]
      exact fun e => ha (h.inj _ _ (hn i) h.pos e)⟩

theorem Rep.addition : Rep (fun a : Fin 3→ℕ => a 2 = a 0 + a 1) := by
  have hF : Rep (fun a : Fin 2→ℕ => a 1 ∈ Part.some (a 0)) :=
    (Rep.eq 1 0).congr (fun _ => Part.mem_some_iff.symm)
  have hG : Rep (fun a : Fin 4→ℕ => a 3 ∈ Part.some (a 2+1)) :=
    (Rep.succ 2 3).congr (fun _ => Part.mem_some_iff.symm)
  have he (a n : ℕ) : iterateP (fun x=>Part.some x) (fun _ _ x=>Part.some (x+1)) a n =
      Part.some (a+n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ,ih]; simp [Nat.add_assoc]
  exact (Rep.rec hF hG).congr (fun a => by rw [he,Part.mem_some_iff])

theorem Rep.multiplication : Rep (fun a : Fin 3→ℕ => a 2 = a 0 * a 1) := by
  have hF : Rep (fun a : Fin 2→ℕ => a 1 ∈ Part.some 0) :=
    (Rep.zero 1).congr (fun _ => Part.mem_some_iff.symm)
  have hG : Rep (fun a : Fin 4→ℕ => a 3 ∈ Part.some (a 2 + a 0)) :=
    (Rep.addition.pull ![2,0,3]).congr (fun _ => Part.mem_some_iff.symm)
  have he (a n : ℕ) : iterateP (fun _=>Part.some 0) (fun a _ x=>Part.some (x+a)) a n =
      Part.some (a*n) := by
    induction n with
    | zero => simp [iterateP]
    | succ n ih => rw [iterate_succ,ih,Nat.mul_succ]; simp
  exact (Rep.rec hF hG).congr (fun a => by rw [he,Part.mem_some_iff])

theorem Rep.pairing : Rep (fun a : Fin 3→ℕ => a 2 = Nat.pair (a 0) (a 1)) := by
  have h1 : Rep (fun a : Fin 3→ℕ => a 0 < a 1 ∧ ∃ s, s=a 1*a 1 ∧ a 2=s+a 0) := by
    apply (Rep.lt 0 1).and
    exact ((Rep.multiplication.pull (k:=4) ![1,1,3]).and (Rep.addition.pull ![3,0,2])).ex.congr (by intro a; rfl)
  have h2 : Rep (fun a : Fin 3→ℕ => a 1 ≤ a 0 ∧
      ∃ s t : ℕ, s=a 0*a 0 ∧ t=s+a 0 ∧ a 2=t+a 1) := by
    apply (Rep.le 1 0).and
    exact (((Rep.multiplication.pull (k:=5) ![0,0,3]).and
      ((Rep.addition.pull ![3,0,4]).and (Rep.addition.pull ![4,1,2]))).ex.ex).congr (by intro a; rfl)
  apply (h1.or h2).congr
  intro a
  unfold Nat.pair
  by_cases h : a 0 < a 1 <;> simp [h,not_lt.mp]

theorem holds_ball {R : Type} [CommRing R] {n m} {c : Ctx R} (h : Good c m)
    (f : F (n+1)) (a : Fin n→ℕ) (ha : ∀ j, a j < m) (i : Fin n) :
    holds (allF ((leF (arg (Fin.last n)) (arg i.castSucc) ⊓
      (eqF (arg (Fin.last n)) (arg i.castSucc)).not).imp f)) c a ↔
      ∀ k < a i, holds f c (Fin.snoc a k) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  unfold holds
  simp only [ev_all,ev_imp,ev_and,ev_le,ev_eq,ev_not,et_arg,Fin.snoc_last,
    Fin.snoc_castSucc,Function.comp_apply]
  constructor
  · intro hf k hk
    have hkm := hk.trans (ha i)
    have hle := (goodLE h hkm (ha i)).2 hk.le
    have hne : valN c k ≠ valN c (a i) := fun e => hk.ne (h.inj _ _ hkm (ha i) e)
    have H := hf _ ⟨hle,hne⟩
    convert H using 1
    funext j; refine Fin.lastCases ?_ (fun u => ?_) j <;> simp [Function.comp_def]
  · intro hf x hx
    obtain ⟨k,l,hk,hl,rfl,he,hle⟩ := (h.le _ _).1 hx.1
    have hle' := h.inj _ _ (ha i) hl he
    subst l
    have hlt : k < a i := by
      refine lt_of_le_of_ne hle ?_
      exact fun e => hx.2 (congrArg _ e)
    have H := hf k hlt
    convert H using 1
    funext j; refine Fin.lastCases ?_ (fun u => ?_) j <;> simp [Function.comp_def]

theorem Rep.ball {n} {P : (Fin (n+1)→ℕ)→Prop} (hP : Rep P) (i : Fin n) :
    Rep (fun a => ∀ k < a i, P (Fin.snoc a k)) := by
  obtain ⟨f,hf⟩ := hP
  use allF ((leF (arg (Fin.last n)) (arg i.castSucc) ⊓
    (eqF (arg (Fin.last n)) (arg i.castSucc)).not).imp f)
  refine ⟨?_,?_⟩
  · intro R inst c m h a ha hsat k hk
    exact hf.sound R c m h _ (snoc_bound ha (hk.trans (ha i))) ((holds_ball h f a ha i).1 hsat k hk)
  · intro a he
    have H : ∀ k < a i, ∃ B : ℕ, ∀ m ≥ B, ∀ (R : Type) [CommRing R] (c : Ctx R),
        Good c m → Full c m → (∀ j, a j < m) → holds f c (Fin.snoc a k) := by
      intro k hk
      obtain ⟨B,hB⟩ := hf.complete _ (he k hk)
      exact ⟨B,fun m hm R _ c h hfull ha =>
        hB R c m h hfull hm (snoc_bound ha (hk.trans (ha i)))⟩
    obtain ⟨B,hB⟩ := finBound (a i) _ H
    refine ⟨B,?_⟩
    intro R inst c m h hfull hm ha
    exact (holds_ball h f a ha i).2 (fun k hk => hB m hm k hk R c h hfull ha)

theorem repPartrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Rep (fun a : Fin 2 → ℕ => a 1 ∈ f (a 0)) := by
  induction hf with
  | zero => exact (Rep.zero 1).congr (by intro a; exact Part.mem_some_iff.symm)
  | succ => exact (Rep.succ 0 1).congr (by intro a; exact Part.mem_some_iff.symm)
  | left =>
    apply (Rep.pairing.pull (k:=3) ![1,2,0]).ex.congr
    intro a
    change (∃ x, a 0=Nat.pair (a 1) x) ↔ a 1 ∈ Part.some (Nat.unpair (a 0)).1
    rw [Part.mem_some_iff]
    constructor
    · rintro ⟨x,hx⟩; rw [hx,Nat.unpair_pair]
    · intro h; exact ⟨(Nat.unpair (a 0)).2,by rw [h,Nat.pair_unpair]⟩
  | right =>
    apply (Rep.pairing.pull (k:=3) ![2,1,0]).ex.congr
    intro a
    change (∃ x, a 0=Nat.pair x (a 1)) ↔ a 1 ∈ Part.some (Nat.unpair (a 0)).2
    rw [Part.mem_some_iff]
    constructor
    · rintro ⟨x,hx⟩; rw [hx,Nat.unpair_pair]
    · intro h; exact ⟨(Nat.unpair (a 0)).1,by rw [h,Nat.pair_unpair]⟩
  | @pair f g _ _ hf hg =>
    apply (((hf.pull (k:=4) ![0,2]).and ((hg.pull ![0,3]).and
      (Rep.pairing.pull ![2,3,1]))).ex.ex).congr
    intro a
    change (∃ x y, x ∈ f (a 0) ∧ y ∈ g (a 0) ∧ a 1=Nat.pair x y) ↔ _
    simp only [Seq.seq,Part.mem_bind_iff,Part.mem_map_iff]
    aesop
  | @comp f g _ _ hf hg =>
    apply ((hg.pull (k:=3) ![0,2]).and (hf.pull ![2,1])).ex.congr
    intro a
    change (∃ x, x ∈ g (a 0) ∧ a 1 ∈ f x) ↔ _
    exact Part.mem_bind_iff.symm
  | @prec f g _ _ hf hg =>
    have hG : Rep (fun a : Fin 4→ℕ => a 3 ∈ g (Nat.pair (a 0) (Nat.pair (a 1) (a 2)))) := by
      apply (((Rep.pairing.pull (k:=6) ![1,2,4]).and ((Rep.pairing.pull ![0,4,5]).and
        (hg.pull ![5,3]))).ex.ex).congr
      intro a
      change (∃ j k, j=Nat.pair (a 1) (a 2) ∧ k=Nat.pair (a 0) j ∧ a 3 ∈ g k) ↔ _
      simp
    have hRec := Rep.rec (f:=f) (g:=fun a n x => g (Nat.pair a (Nat.pair n x))) hf hG
    apply (((Rep.pairing.pull (k:=4) ![2,3,0]).and (hRec.pull ![2,3,1])).ex.ex).congr
    intro a
    change (∃ j k, a 0=Nat.pair j k ∧ a 1 ∈ iterateP f (fun a n x => g (Nat.pair a (Nat.pair n x))) j k) ↔ _
    unfold Nat.unpaired
    constructor
    · rintro ⟨j,k,hjk,hv⟩
      rw [hjk,Nat.unpair_pair]
      exact hv
    · intro h
      exact ⟨(a 0).unpair.1,(a 0).unpair.2,(Nat.pair_unpair _).symm,h⟩
  | @rfind f _ hf =>
    have h0 : Rep (fun a : Fin 2→ℕ => ∃ j, j=Nat.pair (a 0) (a 1) ∧ 0 ∈ f j) := by
      apply (((Rep.pairing.pull (k:=4) ![0,1,2]).and ((Rep.zero 3).and (hf.pull ![2,3]))).ex.ex).congr
      intro a
      change (∃ j k, j=Nat.pair (a 0) (a 1) ∧ k=0 ∧ k ∈ f j) ↔ _
      simp
    have hnext : Rep (fun a : Fin 3→ℕ => ∃ j v, j=Nat.pair (a 0) (a 2) ∧ v≠0 ∧ v ∈ f j) := by
      apply (((Rep.pairing.pull (k:=5) ![0,2,3]).and ((Rep.nonzero 4).and (hf.pull ![3,4]))).ex.ex).congr
      intro a; rfl
    apply (h0.and (hnext.ball 1)).congr
    intro a
    change ((∃ j, j=Nat.pair (a 0) (a 1) ∧ 0 ∈ f j) ∧
      ∀ k < a 1, ∃ j v, j=Nat.pair (a 0) k ∧ v≠0 ∧ v ∈ f j) ↔ _
    refine Iff.trans ?_ (@Nat.mem_rfind
      (fun n => (f (Nat.pair (a 0) n)).map (fun m => decide (m=0))) (a 1)).symm
    constructor
    · rintro ⟨⟨j,rfl,hz⟩,hs⟩
      refine ⟨(Part.mem_map_iff _).2 ⟨0,hz,by simp⟩,?_⟩
      intro k hk
      obtain ⟨j,v,rfl,hv,hm⟩ := hs k hk
      exact (Part.mem_map_iff _).2 ⟨v,hm,by simp [hv]⟩
    · rintro ⟨hz,hs⟩
      obtain ⟨v,hv,h0⟩ := (Part.mem_map_iff _).1 hz
      have hv0 : v=0 := of_decide_eq_true h0
      subst v
      refine ⟨⟨_,rfl,hv⟩,?_⟩
      intro k hk
      obtain ⟨v,hv,hne⟩ := (Part.mem_map_iff _).1 (hs hk)
      exact ⟨_,v,rfl,of_decide_eq_false hne,hv⟩

end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235
open FirstOrder Language

structure Ax {R : Type} [CommRing R] (c : Ctx R) : Prop where
  zero : D c 0
  dom : ∀ x y, LE c x y → D c x ∧ D c y
  least : ∀ x, D c x → LE c 0 x
  antisymm : ∀ x y, LE c x y → LE c y x → x=y
  trans : ∀ x y z, LE c x y → LE c y z → LE c x z
  total : ∀ x y, D c x → D c y → LE c x y ∨ LE c y x
  cover : ∀ x y, LE c x y → x≠y → (∀ z, LE c x z → LE c z y → z=x ∨ z=y) →
    y=x+c 0

def axF : F 0 :=
  dF 0 ⊓
  allF (allF ((leF (arg 0) (arg 1)).imp (dF (arg 0) ⊓ dF (arg 1)))) ⊓
  allF ((dF (arg 0)).imp (leF 0 (arg 0))) ⊓
  allF (allF ((leF (arg 0) (arg 1)).imp ((leF (arg 1) (arg 0)).imp (eqF (arg 0) (arg 1))))) ⊓
  allF (allF (allF ((leF (arg 0) (arg 1)).imp ((leF (arg 1) (arg 2)).imp (leF (arg 0) (arg 2)))))) ⊓
  allF (allF ((dF (arg 0)).imp ((dF (arg 1)).imp (leF (arg 0) (arg 1) ⊔ leF (arg 1) (arg 0))))) ⊓
  allF (allF ((leF (arg 0) (arg 1)).imp (((eqF (arg 0) (arg 1)).not).imp
    ((allF ((leF (arg 0) (arg 2)).imp ((leF (arg 2) (arg 1)).imp
      (eqF (arg 2) (arg 0) ⊔ eqF (arg 2) (arg 1))))).imp (eqF (arg 1) (arg 0 + par 0))))))

theorem ev_axF {R : Type} [CommRing R] [FirstOrder.Ring.CompatibleRing R] (c : Ctx R) (v : Fin 0→R) :
    ev axF c v ↔ Ax c := by
  simp only [axF,ev_and,ev_all,ev_d,ev_le,ev_imp,ev_or,ev_eq,ev_not,et_arg,et_zero,et_add,et_par]
  change ((((((D c 0 ∧ (∀ x y, LE c x y → D c x ∧ D c y)) ∧
    (∀ x, D c x → LE c 0 x)) ∧
    (∀ x y, LE c x y → LE c y x → x=y)) ∧
    (∀ x y z, LE c x y → LE c y z → LE c x z)) ∧
    (∀ x y, D c x → D c y → LE c x y ∨ LE c y x)) ∧
    (∀ x y, LE c x y → x≠y → (∀ z, LE c x z → LE c z y → z=x ∨ z=y) → y=x+c 0)) ↔ _
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h6⟩
  · intro h; exact ⟨⟨⟨⟨⟨⟨h.zero,h.dom⟩,h.least⟩,h.antisymm⟩,h.trans⟩,h.total⟩,h.cover⟩

theorem good_ax {R : Type} [CommRing R] {c : Ctx R} {m} (h : Good c m) : Ax c := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (goodD h _).2 ⟨0,h.pos,val_zero.symm⟩
  · intro x y he
    obtain ⟨i,j,hi,hj,rfl,rfl,_⟩ := (h.le _ _).1 he
    exact ⟨(goodD h _).2 ⟨i,hi,rfl⟩,(goodD h _).2 ⟨j,hj,rfl⟩⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (goodD h _).1 hx
    rw [← val_zero (c:=c)]
    exact (goodLE h h.pos hi).2 (Nat.zero_le _)
  · intro x y hx hy
    obtain ⟨i,j,hi,hj,rfl,rfl,hij⟩ := (h.le _ _).1 hx
    have hji := (goodLE h hj hi).1 hy
    rw [le_antisymm hij hji]
  · intro x y z hxy hyz
    obtain ⟨i,j,hi,hj,rfl,rfl,hij⟩ := (h.le _ _).1 hxy
    obtain ⟨k,l,hk,hl,hjk,rfl,hkl⟩ := (h.le _ _).1 hyz
    have e := h.inj _ _ hj hk hjk
    subst k
    exact (goodLE h hi hl).2 (hij.trans hkl)
  · intro x y hx hy
    obtain ⟨i,hi,rfl⟩ := (goodD h _).1 hx
    obtain ⟨j,hj,rfl⟩ := (goodD h _).1 hy
    exact (le_total i j).imp (goodLE h hi hj).2 (goodLE h hj hi).2
  · intro x y hxy hne hc
    obtain ⟨i,j,hi,hj,rfl,rfl,hij⟩ := (h.le _ _).1 hxy
    have hne' : i≠j := fun he=>hne (congrArg _ he)
    have hlt : i+1≤j := by omega
    have hm : i+1 < m := lt_of_le_of_lt hlt hj
    rcases hc (valN c (i+1)) ((goodLE h hi hm).2 (by omega)) ((goodLE h hm hj).2 hlt) with e|e
    · have := h.inj _ _ hm hi e
      omega
    · have he := h.inj _ _ hm hj e
      rw [←he,val_succ]

theorem ax_good {R : Type} [CommRing R] [Finite R] {c : Ctx R} (h : Ax c) :
    ∃ m : ℕ, Good c m := by
  classical
  let X := {x : R // D c x}
  let x0 : X := ⟨0,h.zero⟩
  let _ : LinearOrder X :=
    { le := fun x y => LE c x.val y.val
      le_refl := fun x => x.property
      le_trans := fun x y z => h.trans x.val y.val z.val
      le_antisymm := fun x y hxy hyx => Subtype.ext (h.antisymm _ _ hxy hyx)
      le_total := fun x y => h.total _ _ x.property y.property
      toDecidableLE := Classical.decRel _ }
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Nonempty X := ⟨x0⟩
  let m := Fintype.card X
  have hm : 0 < m := Fintype.card_pos
  let e : Fin m ≃o X := monoEquivOfFin X rfl
  have he0 : e ⟨0,hm⟩ = x0 := by
    apply le_antisymm
    · apply e.symm.le_iff_le.mp
      rw [e.symm_apply_apply]
      exact Nat.zero_le _
    · exact h.least _ (e ⟨0,hm⟩).property
  have heS (i : ℕ) (hi : i < m) (hj : i+1 < m) :
      (e ⟨i+1,hj⟩).val = (e ⟨i,hi⟩).val + c 0 := by
    have hle : e ⟨i,hi⟩ ≤ e ⟨i+1,hj⟩ := e.monotone (by exact Nat.le_succ _)
    have hne : (e ⟨i,hi⟩).val ≠ (e ⟨i+1,hj⟩).val := by
      intro he
      have := congrArg Fin.val (e.injective (Subtype.ext he))
      simp at this
    apply h.cover _ _ hle hne
    intro z hz1 hz2
    let z' : X := ⟨z,(h.dom _ _ hz1).2⟩
    have h1 : (⟨i,hi⟩ : Fin m) ≤ e.symm z' := e.le_iff_le.mp (by simpa using (show e ⟨i,hi⟩ ≤ z' from hz1))
    have h2 : e.symm z' ≤ (⟨i+1,hj⟩ : Fin m) := e.le_iff_le.mp (by simpa using (show z' ≤ e ⟨i+1,hj⟩ from hz2))
    have hz : (e.symm z').val=i ∨ (e.symm z').val=i+1 := by
      change i ≤ (e.symm z').val at h1
      change (e.symm z').val ≤ i+1 at h2
      omega
    rcases hz with hz|hz
    · left
      have hh : e.symm z' = ⟨i,hi⟩ := Fin.ext hz
      have hh' := congrArg (fun u => (e u).val) hh
      simpa [z'] using hh'
    · right
      have hh : e.symm z' = ⟨i+1,hj⟩ := Fin.ext hz
      have hh' := congrArg (fun u => (e u).val) hh
      simpa [z'] using hh'
  have hev : ∀ (i : ℕ) (hi : i < m), (e ⟨i,hi⟩).val = valN c i := by
    intro i
    induction i with
    | zero => intro hi; rw [he0,val_zero]
    | succ i ih =>
      intro hi
      rw [heS i (by omega) hi,ih,val_succ]
  refine ⟨m,⟨hm,?_,?_⟩⟩
  · intro i j hi hj hij
    rw [← hev i hi,← hev j hj] at hij
    exact congrArg Fin.val (e.injective (Subtype.ext hij))
  · intro x y
    constructor
    · intro hxy
      let x' : X := ⟨x,(h.dom _ _ hxy).1⟩
      let y' : X := ⟨y,(h.dom _ _ hxy).2⟩
      let i := e.symm x'
      let j := e.symm y'
      have hi : (e i).val=x := by simp [i,x']
      have hj : (e j).val=y := by simp [j,y']
      have hij : i≤j := e.symm.monotone (show x' ≤ y' from hxy)
      exact ⟨i.val,j.val,i.isLt,j.isLt,hi.symm.trans (hev _ _),hj.symm.trans (hev _ _),hij⟩
    · rintro ⟨i,j,hi,hj,rfl,rfl,hij⟩
      rw [←hev i hi,←hev j hj]
      exact e.monotone (show (⟨i,hi⟩ : Fin m) ≤ ⟨j,hj⟩ from hij)

end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235
open FirstOrder Language OMA.S_mo_292235

def haltingF (n : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0

theorem haltingPartrec : Nat.Partrec haltingF :=
  Partrec.nat_iff.1 (Nat.Partrec.Code.eval_part.comp
    (Computable.ofNat Nat.Partrec.Code) (Computable.const 0))

theorem repHalting : Rep (fun a : Fin 1→ℕ => (haltingF (a 0)).Dom) := by
  apply (repPartrec haltingPartrec).ex.congr
  intro a
  change (∃ y : ℕ, y ∈ haltingF (a 0)) ↔ (haltingF (a 0)).Dom
  exact Part.dom_iff_mem.symm

abbrev BF (n : ℕ) := Language.ring.BoundedFormula Empty n
abbrev BT (n : ℕ) := Language.ring.Term (Empty ⊕ Fin n)

def bv {n : ℕ} (i : Fin n) : BT n := .var (.inr i)

def coreF (f : F 1) : F 1 := appF axF Fin.elim0 ⊓ dF (arg 0) ⊓ f

def baseF (f : F 1) : BF 6 :=
  BoundedFormula.relabel (n:=6) (fun x : Fin 5 ⊕ Fin 1 =>
    .inr (Sum.elim Fin.castSucc (fun _ => Fin.last 5) x)) (coreF f)

def ctxOf {R : Type} (v : Fin 6→R) : Ctx R := fun i=>v i.castSucc

theorem base_eval {R : Type} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    (f : F 1) (v : Fin 6→R) :
    (baseF f).Realize (Empty.elim : Empty→R) v ↔
      (Ax (ctxOf v) ∧ D (ctxOf v) (v 5)) ∧ ev f (ctxOf v) ![v 5] := by
  unfold baseF
  rw [BoundedFormula.realize_relabel]
  have he : (Sum.elim (Empty.elim : Empty→R) (v ∘ Fin.castAdd 0) ∘
      fun x : Fin 5 ⊕ Fin 1 => Sum.inr (Sum.elim Fin.castSucc (fun _ => Fin.last 5) x)) =
        Sum.elim (ctxOf v) (![v 5] : Fin 1→R) := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => fin_cases j; rfl
  rw [he]
  have hxs : v ∘ Fin.natAdd 6 = (default : Fin 0→R) := Subsingleton.elim _ _
  rw [hxs]
  change ev (coreF f) (ctxOf v) ![v 5] ↔ _
  simp only [coreF,ev_and,ev_app,ev_axF,ev_d,et_arg,Matrix.cons_val_zero]

def numT : ℕ → BT 6
  | 0 => 0
  | n+1 => numT n + bv 0

def nowrapF : ℕ → BF 6
  | 0 => ⊤
  | n+1 => nowrapF n ⊓ (Term.bdEqual (numT (n+1)) 0).not

def queryBody (f : F 1) (n : ℕ) : BF 6 :=
  baseF f ⊓ (Term.bdEqual (bv 5) (numT n) ⊓ nowrapF n)

def query (f : F 1) (n : ℕ) : Language.ring.Sentence := (queryBody f n).exs.not

theorem val_add {R : Type} [CommRing R] (c : Ctx R) (i j : ℕ) :
    valN c (i+j) = valN c i + valN c j := by simp [valN,Nat.cast_add,add_mul]

theorem num_eval {R : Type} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    (v : Fin 6→R) (n : ℕ) :
    (numT n).realize (Sum.elim (Empty.elim : Empty→R) v) = valN (ctxOf v) n := by
  induction n with
  | zero => simp [numT,val_zero]
  | succ n ih =>
    rw [numT,FirstOrder.Ring.realize_add,ih,val_succ]
    rfl

theorem nowrap_eval {R : Type} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    (v : Fin 6→R) (n : ℕ) :
    (nowrapF n).Realize (Empty.elim : Empty→R) v ↔
      ∀ i : ℕ, 0 < i → i ≤ n → valN (ctxOf v) i ≠ 0 := by
  induction n with
  | zero => simp [nowrapF]; omega
  | succ n ih =>
    simp only [nowrapF,BoundedFormula.realize_inf,BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual,num_eval,FirstOrder.Ring.realize_zero,ih]
    constructor
    · rintro ⟨h,hs⟩ i hi hn
      by_cases e : i=n+1
      · rwa [e]
      · exact h i hi (by omega)
    · intro h
      exact ⟨fun i hi hn => h i hi (by omega),h (n+1) (by omega) (by omega)⟩

theorem query_eval {R : Type} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    (f : F 1) (n : ℕ) :
    R ⊨ query f n ↔ ¬ ∃ v : Fin 6→R,
      ((Ax (ctxOf v) ∧ D (ctxOf v) (v 5)) ∧ ev f (ctxOf v) ![v 5]) ∧
      (v 5 = valN (ctxOf v) n ∧ ∀ i : ℕ, 0 < i → i ≤ n → valN (ctxOf v) i ≠ 0) := by
  rw [query,Sentence.realize_not]
  change ¬ (queryBody f n).exs.Realize (default : Empty→R) ↔ _
  rw [show (default : Empty→R)=Empty.elim from Subsingleton.elim _ _,BoundedFormula.realize_exs]
  apply not_congr
  apply exists_congr
  intro v
  simp only [queryBody,BoundedFormula.realize_inf,base_eval,BoundedFormula.realize_bdEqual,
    num_eval,nowrap_eval]
  rfl

theorem input_correct {R : Type} [CommRing R] {c : Ctx R} {m n : ℕ} (h : Good c m)
    (hd : D c (valN c n)) (hw : ∀ i : ℕ, 0 < i → i ≤ n → valN c i ≠ 0) :
    n < m := by
  obtain ⟨i,hi,he⟩ := (goodD h _).1 hd
  by_contra hn
  have hin : i < n := by omega
  have he' : valN c n = valN c i + valN c (n-i) := by
    rw [← val_add,Nat.add_sub_of_le hin.le]
  have hz : valN c (n-i) = 0 := by
    rw [he] at he'
    apply add_left_cancel (a:=valN c i)
    simpa using he'.symm
  exact hw (n-i) (by omega) (by omega) hz

theorem exists_model (m : ℕ) (hm : 0 < m) :
    ∃ (R : Type) (r : CommRing R) (_ : Finite R) (c : Ctx R), @Good R r c m ∧ @Full R r c m := by
  obtain ⟨p,hp',hpp⟩ := Nat.exists_infinite_primes m
  let _ : Fact (Nat.Prime p) := ⟨hpp⟩
  let _ : NeZero p := ⟨hpp.ne_zero⟩
  let R := Fib (ZMod p) (Fin m × Fin m)
  let _ : Finite (Quad (ZMod p)) := by
    change Finite ((ZMod p × ZMod p) × (ZMod p × ZMod p))
    infer_instance
  let _ : Finite R := by
    dsimp [R,Fib]
    infer_instance
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  let c : Ctx R := modelCtx m
  have hgood : Good c m := model_good hm hp'
  have hfull : Full c m := model_full m
  exact ⟨R,inferInstance,inferInstance,c,hgood,hfull⟩

theorem witness_valid {P : (Fin 1→ℕ)→Prop} {f : F 1} (hf : Witness P f)
    (n : ℕ) : query f n ∈ finCommRingTheory ↔ ¬ P ![n] := by
  constructor
  · intro hvalid hp
    obtain ⟨B,hB⟩ := hf.complete ![n] hp
    let m := max B (n+1)
    have hm : 0 < m := by dsimp [m]; omega
    obtain ⟨R,inst,hfin,c,hgood,hfull⟩ := exists_model m hm
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    have hn : n < m := by dsimp [m]; omega
    have hhold := hB R c m hgood hfull (le_max_left _ _) (by intro i; fin_cases i; exact hn)
    have he : ev f c ![valN c n] := by
      unfold holds at hhold
      convert hhold using 1
      funext i; fin_cases i; rfl
    have H : R ⊨ query f n := hvalid R
    apply (query_eval f n).1 H
    refine ⟨Fin.snoc c (valN c n),?_⟩
    have hc : ctxOf (Fin.snoc c (valN c n)) = c := by
      funext i; exact Fin.snoc_castSucc _ _ _
    have hv : Fin.snoc (α:=fun _=>R) c (valN c n) 5 = valN c n := by
      change Fin.snoc (α:=fun _=>R) c (valN c n) (Fin.last 5) = valN c n
      exact Fin.snoc_last (α:=fun _=>R) (n:=5) (valN c n) c
    rw [hc,hv]
    refine ⟨⟨⟨good_ax hgood,(goodD hgood _).2 ⟨n,hn,rfl⟩⟩,he⟩,rfl,?_⟩
    intro i hi hin hzero
    rw [← val_zero (c:=c)] at hzero
    have e := hgood.inj _ _ (hin.trans_lt hn) hm hzero
    omega
  · intro hn R inst hfin
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    apply (query_eval f n).2
    rintro ⟨v,⟨⟨hax,hd⟩,hf'⟩,hx,hw⟩
    obtain ⟨m,hgood⟩ := ax_good hax
    rw [hx] at hd hf'
    have hnm := input_correct hgood hd hw
    apply hn
    apply hf.sound R (ctxOf v) m hgood ![n] (by intro i; fin_cases i; exact hnm)
    unfold holds
    convert hf' using 1
    funext i; fin_cases i; rfl

end OMA.Aux_mo_292235

namespace OMA.Aux_mo_292235
open FirstOrder Language OMA.S_mo_292235

def ctag (k a : ℕ) := Nat.pair k a + 1
def cimp (a b : ℕ) := ctag 1 (Nat.pair a b)
def cnot (a : ℕ) := cimp a 0
def call (a : ℕ) := ctag 2 a
def cinf (a b : ℕ) := cnot (cimp a (cnot b))
def ceq (a b : ℕ) := ctag 0 (Nat.pair a b)
def cadd (a b : ℕ) := ctag 4 (Nat.pair a b)

theorem primPair {α : Type*} [Primcodable α] {f g : α→ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a=>Nat.pair (f a) (g a)) := Primrec₂.natPair.comp hf hg
theorem primTag {α : Type*} [Primcodable α] {f : α→ℕ} (k : ℕ) (hf : Primrec f) :
    Primrec (fun a=>ctag k (f a)) :=
  Primrec.succ.comp (primPair (Primrec.const k) hf)
theorem primImp {α : Type*} [Primcodable α] {f g : α→ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a=>cimp (f a) (g a)) := primTag 1 (primPair hf hg)
theorem primNot {α : Type*} [Primcodable α] {f : α→ℕ} (hf : Primrec f) :
    Primrec (fun a=>cnot (f a)) := primImp hf (Primrec.const 0)
theorem primAll {α : Type*} [Primcodable α] {f : α→ℕ} (hf : Primrec f) :
    Primrec (fun a=>call (f a)) := primTag 2 hf
theorem primInf {α : Type*} [Primcodable α] {f g : α→ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a=>cinf (f a) (g a)) := primNot (primImp hf (primNot hg))
theorem primEq {α : Type*} [Primcodable α] {f g : α→ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a=>ceq (f a) (g a)) := primTag 0 (primPair hf hg)
theorem primAdd {α : Type*} [Primcodable α] {f g : α→ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a=>cadd (f a) (g a)) := primTag 4 (primPair hf hg)

theorem enc_not {n} (f : BF n) : encodeRingFormula f.not = cnot (encodeRingFormula f) := rfl
theorem enc_all {n} (f : BF (n+1)) : encodeRingFormula f.all = call (encodeRingFormula f) := rfl
theorem enc_inf {n} (f g : BF n) : encodeRingFormula (f⊓g) =
    cinf (encodeRingFormula f) (encodeRingFormula g) := rfl
theorem enc_eq {n} (a b : BT n) : encodeRingFormula (a.bdEqual b) =
    ceq (encodeRingTerm a) (encodeRingTerm b) := rfl
theorem enc_add {n} (a b : BT n) : encodeRingTerm (a+b) =
    cadd (encodeRingTerm a) (encodeRingTerm b) := rfl

def numCode : ℕ→ℕ :=
  Nat.rec (encodeRingTerm (0 : BT 6)) (fun _ c => cadd c (encodeRingTerm (bv (n:=6) 0)))

theorem numCode_eq (n : ℕ) : numCode n = encodeRingTerm (numT n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cadd (numCode n) (encodeRingTerm (bv (n:=6) 0)) =
      encodeRingTerm (numT n + bv 0)
    rw [ih,enc_add]

theorem primNumCode : Primrec numCode := by
  unfold numCode
  apply Primrec.nat_rec₁
  exact primAdd Primrec.snd (Primrec.const _)

def nowrapCode : ℕ→ℕ :=
  Nat.rec (encodeRingFormula (⊤ : BF 6))
    (fun n c => cinf c (cnot (ceq (numCode (n+1)) (encodeRingTerm (0:BT 6)))))

theorem nowrapCode_eq (n : ℕ) : nowrapCode n = encodeRingFormula (nowrapF n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cinf (nowrapCode n) (cnot (ceq (numCode (n+1)) (encodeRingTerm (0:BT 6)))) =
      encodeRingFormula (nowrapF n ⊓ (Term.bdEqual (numT (n+1)) 0).not)
    rw [ih,numCode_eq,enc_inf,enc_not,enc_eq]

theorem primNowrapCode : Primrec nowrapCode := by
  unfold nowrapCode
  apply Primrec.nat_rec₁
  exact primInf Primrec.snd (primNot (primEq
    (primNumCode.comp (Primrec.succ.comp Primrec.fst)) (Primrec.const _)))

theorem primExs {n} (f : ℕ→BF n) (hf : Primrec (fun a=>encodeRingFormula (f a))) :
    Primrec (fun a=>encodeRingFormula (f a).exs) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    change Primrec (fun a=>encodeRingFormula (f a).ex.exs)
    apply ih (fun a=>(f a).ex)
    exact (primNot (primAll (primNot hf))).of_eq (by intro a; rfl)

theorem primQuery (f : F 1) : Primrec (fun n=>encodeRingFormula (query f n)) := by
  have hb : Primrec (fun n=>encodeRingFormula (queryBody f n)) := by
    apply (primInf (Primrec.const (encodeRingFormula (baseF f)))
      (primInf (primEq (Primrec.const (encodeRingTerm (bv (n:=6) 5))) primNumCode)
        primNowrapCode)).of_eq
    intro n
    rw [numCode_eq,nowrapCode_eq,queryBody,enc_inf,enc_inf,enc_eq]
  exact primNot (primExs _ hb)

theorem code_mem_iff (f : F 1) (n : ℕ) :
    (∃ φ ∈ finCommRingTheory, encodeRingFormula φ=encodeRingFormula (query f n)) ↔
      query f n ∈ finCommRingTheory :=
  ⟨fun ⟨_φ,hφ,h⟩ => formula_inj h ▸ hφ, fun h=>⟨_,h,rfl⟩⟩

end OMA.Aux_mo_292235

open OMA.Aux_mo_292235 OMA.S_mo_292235 in
theorem OMA.solution : type_of% @OMA.S_mo_292235.main := by
  intro h
  obtain ⟨f,hf⟩ := repHalting
  have hc : ComputablePred (fun c : Nat.Partrec.Code => ¬(Nat.Partrec.Code.eval c 0).Dom) := by
    apply ComputablePred.computable_of_manyOneReducible _ h
    refine ⟨fun c => encodeRingFormula (query f (Encodable.encode c)),
      (primQuery f).to_comp.comp Computable.encode,?_⟩
    intro c
    refine Iff.trans ?_ ((code_mem_iff f (Encodable.encode c)).trans (witness_valid hf _)).symm
    change (¬(Nat.Partrec.Code.eval c 0).Dom) ↔ ¬(haltingF (Encodable.encode c)).Dom
    rw [haltingF,Denumerable.ofNat_encode]
  exact ComputablePred.halting_problem 0 (hc.not.of_eq (fun _=>not_not))
