import OMAStatements.S_mo_229219
import Mathlib

open OMA.S_mo_229219
open scoped commutatorElement

namespace OMA.P_mo_229219

lemma mapcenter {G : Type*} [Group G] (f : MulAut G) {z : G}
    (hz : z ∈ Subgroup.center G) : f z ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff] at hz ⊢
  intro y
  simpa using congrArg f (hz (f.symm y))

lemma norm (G : Type*) [Group G] : (centralAut G).Normal := by
  constructor
  intro a ha b
  change ∀ x : G, (b * a * b⁻¹) x * x⁻¹ ∈ Subgroup.center G
  intro x
  have h := mapcenter b (ha (b⁻¹ x))
  simpa [MulAut.mul_apply] using h

lemma fixedcomm {G : Type*} [Group G] (a : MulAut G) (ha : a ∈ centralAut G) :
    commutator G ≤ a.toMonoidHom.eqLocus (MonoidHom.id G) := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x,y,rfl⟩
  change a ⁅x,y⁆ = ⁅x,y⁆
  let u := a x * x⁻¹
  let v := a y * y⁻¹
  have hu : u ∈ Subgroup.center G := ha x
  have hv : v ∈ Subgroup.center G := ha y
  have hx : a x = u * x := by simp [u]
  have hy : a y = v * y := by simp [v]
  rw [map_commutatorElement, hx, hy]
  simp only [commutatorElement_def, mul_inv_rev]
  have hU := Subgroup.mem_center_iff.mp hu
  have hV := Subgroup.mem_center_iff.mp hv
  calc
    u * x * (v * y) * (x⁻¹ * u⁻¹) * (y⁻¹ * v⁻¹) =
        u * (x * v) * y * x⁻¹ * u⁻¹ * y⁻¹ * v⁻¹ := by group
    _ = u * v * (x*y*x⁻¹) * u⁻¹ * y⁻¹ * v⁻¹ := by rw [hV x]; group
    _ = v * (x*y*x⁻¹*y⁻¹) * v⁻¹ := by
      rw [← hU v, mul_assoc v u (x*y*x⁻¹), ← hU (x*y*x⁻¹)]; group
    _ = x*y*x⁻¹*y⁻¹ := by rw [← hV (x*y*x⁻¹*y⁻¹)]; group

lemma general2 {G : Type*} [Group G] (h : Subgroup.center G ≤ commutator G) :
    (∀ a ∈ centralAut G, ∀ z ∈ Subgroup.center G, a z = z) ∧
    (∀ a ∈ centralAut G, ∀ b ∈ centralAut G, a * b = b * a) ∧
    (centralAut G = ⊤ → ∀ a b : MulAut G, a * b = b * a) := by
  have fix (a : MulAut G) (ha : a ∈ centralAut G) (z : G) (hz : z ∈ Subgroup.center G) :
      a z = z := fixedcomm a ha (h hz)
  have comm (a : MulAut G) (ha : a ∈ centralAut G) (b : MulAut G) (hb : b ∈ centralAut G) :
      a*b = b*a := by
    ext x
    change a (b x) = b (a x)
    let u := a x * x⁻¹
    let v := b x * x⁻¹
    have hu : u ∈ Subgroup.center G := ha x
    have hv : v ∈ Subgroup.center G := hb x
    have hx : a x = u*x := by simp [u]
    have hy : b x = v*x := by simp [v]
    calc
      a (b x) = v*(u*x) := by rw [hy, map_mul, fix a ha v hv, ← hx]
      _ = u*(v*x) := by rw [← mul_assoc, Subgroup.mem_center_iff.mp hu v, mul_assoc]
      _ = b (a x) := by rw [hx, map_mul, fix b hb u hu, ← hy]
  exact ⟨fix, comm, fun ht a b => comm a (ht ▸ Subgroup.mem_top a) b (ht ▸ Subgroup.mem_top b)⟩

lemma general3 {G : Type*} [Group G] (h : ∀ a b : MulAut G, a*b=b*a) :
    commutator G ≤ Subgroup.center G := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x,y,rfl⟩
  have he : MulAut.conj ⁅x,y⁆ = 1 := by
    simp only [commutatorElement_def, map_mul, map_inv]
    rw [h (MulAut.conj x) (MulAut.conj y)]
    group
  change ⁅x,y⁆ ∈ Subgroup.center G
  rw [Subgroup.mem_center_iff]
  intro z
  have hh := congrArg (fun f : MulAut G => f z) he
  change ⁅x,y⁆ * z * ⁅x,y⁆⁻¹ = z at hh
  calc
    z * ⁅x,y⁆ = (⁅x,y⁆ * z * ⁅x,y⁆⁻¹) * ⁅x,y⁆ := by rw [hh]
    _ = ⁅x,y⁆ * z := by group

def a : Witness64 := ⟨1,0,0,0,0⟩
def b : Witness64 := ⟨0,1,0,0,0⟩
def c : Witness64 := ⟨0,0,1,0,0⟩
def tup : Witness64 ≃ Fin 2 × Fin 2 × Fin 2 × Fin 4 × Fin 2 where
  toFun x := (x.x0,x.x1,x.x2,x.z0,x.z1)
  invFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl
instance : Fintype Witness64 := Fintype.ofEquiv _ tup.symm

def q (x : Witness64) := (x.x0,x.x1,x.x2)
def red (x : Witness64) : Witness64 := ⟨x.x0,x.x1,x.x2,⟨x.z0.val % 2, by omega⟩,0⟩
def mkred (s : Fin 2 × Fin 2 × Fin 2 × Fin 2) : Witness64 :=
  ⟨s.1,s.2.1,s.2.2.1,⟨s.2.2.2.val, by omega⟩,0⟩
def sig (x : Witness64) : Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
  (x.x0,x.x1,x.x2,⟨x.z0.val % 2, by omega⟩)

lemma red_eq (x : Witness64) : mkred (sig x) = red x := rfl
lemma red_pow : ∀ x : Witness64, (red x)^2 = x^2 ∧ (red x)^4 = x^4 := by decide +kernel
set_option maxHeartbeats 0 in
lemma red_comm : ∀ x y : Witness64, ⁅red x,red y⁆ = ⁅x,y⁆ := by decide +kernel

def ok (A B C : Witness64) : Prop :=
  A^4 ≠ 1 ∧ C^2 ≠ 1 ∧ C^2 ≠ A^4 ∧ B^2 = A^4 ∧
  ⁅A,B⁆ = A^4 ∧ ⁅A,C⁆ = C^2 ∧ ⁅B,C⁆ = A^4*C^2
def good (A B C : Witness64) : Prop :=
  q A = q a ∧ q B = q b ∧ q C = q c ∧ B.z0.val % 2 = 0 ∧ C.z0.val % 2 = 0
set_option maxHeartbeats 0 in
lemma finite_class : ∀ A B C : Fin 2 × Fin 2 × Fin 2 × Fin 2,
    ok (mkred A) (mkred B) (mkred C) → good (mkred A) (mkred B) (mkred C) := by
  unfold ok good
  decide +kernel

lemma classify (A B C : Witness64) (h : ok A B C) : good A B C := by
  have hh := finite_class (sig A) (sig B) (sig C)
  rw [red_eq, red_eq, red_eq] at hh
  unfold ok at hh h
  simp only [(red_pow _).1, (red_pow _).2, red_comm] at hh
  have hg := hh h
  simpa [good, red, q, Nat.mod_mod] using hg


lemma aut_good (f : MulAut Witness64) : good (f a) (f b) (f c) := by
  apply classify
  unfold ok
  have h1 : a^4 ≠ 1 := by decide
  have h2 : c^2 ≠ 1 := by decide
  have h3 : c^2 ≠ a^4 := by decide
  have h4 : b^2 = a^4 := by decide
  have h5 : ⁅a,b⁆ = a^4 := by decide
  have h6 : ⁅a,c⁆ = c^2 := by decide
  have h7 : ⁅b,c⁆ = a^4*c^2 := by decide
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using (fun h : f (a^4) = f 1 => h1 (f.injective h))
  · simpa using (fun h : f (c^2) = f 1 => h2 (f.injective h))
  · simpa using (fun h : f (c^2) = f (a^4) => h3 (f.injective h))
  · simpa [map_commutatorElement] using congrArg f h4
  · simpa [map_commutatorElement] using congrArg f h5
  · simpa [map_commutatorElement] using congrArg f h6
  · simpa [map_commutatorElement] using congrArg f h7

lemma repr : ∀ x : Witness64, x = c^x.x2.val * b^x.x1.val * a^x.x0.val *
    (a^2)^x.z0.val * (c^2)^x.z1.val := by decide +kernel
lemma maprep (f : MulAut Witness64) (x : Witness64) :
    f x = (f c)^x.x2.val * (f b)^x.x1.val * (f a)^x.x0.val *
      ((f a)^2)^x.z0.val * ((f c)^2)^x.z1.val := by
  simpa only [map_mul, map_pow] using congrArg f (repr x)

def quo : Witness64 →* Multiplicative (Fin 2 × Fin 2 × Fin 2) where
  toFun x := Multiplicative.ofAdd (q x)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma qmap (f : MulAut Witness64) (x : Witness64) : quo (f x) = quo x := by
  obtain ⟨ha,hb,hc,_,_⟩ := aut_good f
  change quo (f a) = quo a at ha
  change quo (f b) = quo b at hb
  change quo (f c) = quo c at hc
  have h1 := congrArg quo (maprep f x)
  have h2 := congrArg quo (repr x)
  simp only [map_mul,map_pow,ha,hb,hc] at h1 h2
  exact h1.trans h2.symm

lemma central_check : ∀ x y : Witness64, q x = q 1 → y*x=x*y := by decide +kernel
lemma center_q (x : Witness64) (h : quo x = 1) : x ∈ Subgroup.center Witness64 :=
  Subgroup.mem_center_iff.mpr (fun y => central_check x y h)

lemma central_all : centralAut Witness64 = ⊤ := by
  apply top_unique
  intro f _
  change ∀ x : Witness64, f x * x⁻¹ ∈ Subgroup.center Witness64
  intro x
  apply center_q
  simp [qmap]

lemma witness_class2 : commutator Witness64 ≤ Subgroup.center Witness64 := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x,y,rfl⟩
  change ⁅x,y⁆ ∈ Subgroup.center Witness64
  apply center_q
  simp [commutatorElement_def, mul_comm, mul_left_comm, mul_assoc]

lemma c_sq : ∀ x : Witness64, q x = q c → x.z0.val % 2 = 0 → x^2 = c^2 := by decide +kernel
lemma even_pow : ∀ x y : Witness64, q x = q a → y.z0.val % 2 = 0 →
    (x^2)^y.z0.val = (a^2)^y.z0.val := by decide +kernel
lemma swap_a : ∀ x y : Witness64, q x = q a → q y = q a →
    x * (x^2)^y.z0.val * (c^2)^y.z1.val =
    y * (y^2)^x.z0.val * (c^2)^x.z1.val := by decide +kernel
lemma swap_same : ∀ x y : Witness64, q x = q y →
    x * (a^2)^y.z0.val * (c^2)^y.z1.val =
    y * (a^2)^x.z0.val * (c^2)^x.z1.val := by decide +kernel

lemma evalA (f : MulAut Witness64) (x : Witness64) (hx : q x = q a) :
    f x = f a * ((f a)^2)^x.z0.val * (c^2)^x.z1.val := by
  obtain ⟨_,_,hc,_,he⟩ := aut_good f
  have hr := maprep f x
  rw [c_sq _ hc he] at hr
  simp [q,a] at hx
  simpa [hx.1,hx.2.1,hx.2.2] using hr

lemma evalB (f : MulAut Witness64) (x : Witness64) (hx : q x = q b) (hx' : x.z0.val % 2 = 0) :
    f x = f b * (a^2)^x.z0.val * (c^2)^x.z1.val := by
  obtain ⟨ha,_,hc,_,he⟩ := aut_good f
  have hr := maprep f x
  rw [c_sq _ hc he, even_pow _ x ha hx'] at hr
  simp [q,b] at hx
  simpa [hx.1,hx.2.1,hx.2.2] using hr

lemma evalC (f : MulAut Witness64) (x : Witness64) (hx : q x = q c) (hx' : x.z0.val % 2 = 0) :
    f x = f c * (a^2)^x.z0.val * (c^2)^x.z1.val := by
  obtain ⟨ha,_,hc,_,he⟩ := aut_good f
  have hr := maprep f x
  rw [c_sq _ hc he, even_pow _ x ha hx'] at hr
  simp [q,c] at hx
  simpa [hx.1,hx.2.1,hx.2.2] using hr

lemma witness_comm (f g : MulAut Witness64) : f*g = g*f := by
  obtain ⟨fa,fb,fc,fbe,fce⟩ := aut_good f
  obtain ⟨ga,gb,gc,gbe,gce⟩ := aut_good g
  have ha : f (g a) = g (f a) := by
    rw [evalA f _ ga, evalA g _ fa]
    exact swap_a _ _ fa ga
  have hb : f (g b) = g (f b) := by
    rw [evalB f _ gb gbe, evalB g _ fb fbe]
    exact swap_same _ _ (fb.trans gb.symm)
  have hc : f (g c) = g (f c) := by
    rw [evalC f _ gc gce, evalC g _ fc fce]
    exact swap_same _ _ (fc.trans gc.symm)
  ext x
  rw [maprep (f*g) x, maprep (g*f) x]
  simp only [MulAut.mul_apply,ha,hb,hc]

end OMA.P_mo_229219

open OMA.P_mo_229219

theorem OMA.solution : type_of% @OMA.S_mo_229219.main := by
  refine ⟨norm, fun G _ => general2, fun G _ => general3, ?_⟩
  refine ⟨⟨a,b,by decide⟩, witness_class2, ?_, central_all, witness_comm, ?_⟩
  · decide +kernel
  · refine ⟨MulAut.conj a, ?_⟩
    intro h
    have he := congrArg (fun f : MulAut Witness64 => f b) h
    change a*b*a⁻¹ = b at he
    exact (by decide : a*b*a⁻¹ ≠ b) he
