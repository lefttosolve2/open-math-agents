import OMAStatements.S_mo_478633
import Mathlib

-- Problem: mo-478633
-- Upstream: https://mathoverflow.net/questions/478633
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_478633
open OMA.S_mo_478633
noncomputable section

theorem ext_trivial (A X I : Type) [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup I] [Module A I] (P : ProjResolution A X)
    (hi : IsInjectiveMod A I) (n : ℕ) (c : ExtCohomology P I n) :
    c = extZero P I n := by
  let := P.instAdd n
  let := P.instMod n
  let := P.instAdd (n+1)
  let := P.instMod (n+1)
  induction c using Quot.inductionOn with
  | _ f =>
    have hk : LinearMap.ker (P.d n) ≤ LinearMap.ker f.val := by
      intro x hx
      obtain ⟨y, rfl⟩ := (P.exact_succ n x).mp (LinearMap.mem_ker.mp hx)
      exact LinearMap.mem_ker.mpr (f.property y)
    let g := ((LinearMap.ker (P.d n)).liftQ f.val hk).comp
      (P.d n).quotKerEquivRange.symm.toLinearMap
    obtain ⟨h, hh⟩ := hi (LinearMap.range (P.d n)) (P.obj n)
      (LinearMap.range (P.d n)).subtype Subtype.val_injective g
    apply Quot.sound
    refine ⟨h, fun x => ?_⟩
    change f.val x - 0 = h (P.d n x)
    rw [sub_zero]
    have he := LinearMap.congr_fun hh ⟨P.d n x, ⟨x, rfl⟩⟩
    change h (P.d n x) = g ⟨P.d n x, ⟨x, rfl⟩⟩ at he
    rw [he]
    change f.val x = ((LinearMap.ker (P.d n)).liftQ f.val hk) ((P.d n).quotKerEquivRange.symm ⟨P.d n x, ⟨x, rfl⟩⟩)
    have hq := (P.d n).quotKerEquivRange_symm_apply_image x (show P.d n x ∈ LinearMap.range (P.d n) from ⟨x, rfl⟩)
    exact (congrArg ((LinearMap.ker (P.d n)).liftQ f.val hk) hq).symm

theorem dual_ext {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    {f g : AlgDual k A} (h : ∀ x, f.toLinearMap x = g.toLinearMap x) : f = g := by
  cases f; cases g
  congr 1
  ext x
  exact h x

theorem dual_add {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (f g : AlgDual k A) (x : A) :
    (f + g).toLinearMap x = f.toLinearMap x + g.toLinearMap x := rfl
theorem dual_sub {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (f g : AlgDual k A) (x : A) :
    (f - g).toLinearMap x = f.toLinearMap x - g.toLinearMap x := by
  rw [sub_eq_add_neg, dual_add, sub_eq_add_neg]
  rfl
theorem dual_zero {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (x : A) : (0 : AlgDual k A).toLinearMap x = 0 := rfl
theorem dual_ksmul {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (c : k) (f : AlgDual k A) (x : A) :
    (c • f).toLinearMap x = c * f.toLinearMap x := rfl
theorem dual_asmul {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (a : A) (f : AlgDual k A) (x : A) :
    (a • f).toLinearMap x = f.toLinearMap (a*x) := rfl

theorem dual_injective (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    IsInjectiveMod A (AlgDual k A) := by
  intro N₁ N₂ _ _ _ _ i hi f
  let : Module k N₁ := Module.compHom N₁ (algebraMap k A)
  let : Module k N₂ := Module.compHom N₂ (algebraMap k A)
  let ik : N₁ →ₗ[k] N₂ := {
    toFun := i
    map_add' := i.map_add
    map_smul' := fun c n => i.map_smul (algebraMap k A c) n }
  obtain ⟨j, hj⟩ := ik.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L : N₁ →ₗ[k] k := {
    toFun := fun n => (f n).toLinearMap 1
    map_add' := by intro x y; rw [map_add, dual_add]
    map_smul' := by
      intro c x
      change (f ((algebraMap k A c) • x)).toLinearMap 1 = c * (f x).toLinearMap 1
      rw [map_smul, dual_asmul, mul_one]
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] }
  let l := L.comp j
  let g : N₂ →ₗ[A] AlgDual k A := {
    toFun := fun n => ⟨{
      toFun := fun a => l (a • n)
      map_add' := by intro a b; rw [add_smul, map_add]
      map_smul' := by
        intro c a
        change l ((c • a) • n) = c * l (a • n)
        rw [Algebra.smul_def, mul_smul]
        exact l.map_smul c (a • n) }⟩
    map_add' := by
      intro a b
      apply dual_ext
      intro x
      change l (x • (a+b)) = l (x • a) + l (x • b)
      rw [smul_add, map_add]
    map_smul' := by
      intro a b
      apply dual_ext
      intro x
      change l (x • (a • b)) = l ((a*x) • b)
      rw [← mul_smul, mul_comm] }
  refine ⟨g, ?_⟩
  ext n : 1
  apply dual_ext
  intro a
  change l (a • i n) = (f n).toLinearMap a
  rw [← i.map_smul]
  change L (j (ik (a • n))) = _
  have hjn : j (ik (a • n)) = a • n := LinearMap.congr_fun hj (a • n)
  rw [hjn]
  change (f (a • n)).toLinearMap 1 = _
  rw [map_smul, dual_asmul, mul_one]



theorem dn_add0 {k : Type} [CommRing k] (a b : DualNumbers k) : (a+b).c0 = a.c0+b.c0 := rfl

theorem dn_add1 {k : Type} [CommRing k] (a b : DualNumbers k) : (a+b).c1 = a.c1+b.c1 := rfl

theorem dn_mul0 {k : Type} [CommRing k] (a b : DualNumbers k) : (a*b).c0 = a.c0*b.c0 := rfl

theorem dn_mul1 {k : Type} [CommRing k] (a b : DualNumbers k) : (a*b).c1 = a.c0*b.c1+a.c1*b.c0 := rfl

theorem dn_smul0 {k : Type} [CommRing k] (a : k) (b : DualNumbers k) : (a • b).c0 = a*b.c0 := rfl

theorem dn_smul1 {k : Type} [CommRing k] (a : k) (b : DualNumbers k) : (a • b).c1 = a*b.c1 := rfl

theorem dn_zero0 {k : Type} [CommRing k]  : (0 : DualNumbers k).c0 = 0 := rfl

theorem dn_zero1 {k : Type} [CommRing k]  : (0 : DualNumbers k).c1 = 0 := rfl

theorem tv_add0 {k : Type} [CommRing k] (a b : TruncTwoVar k) : (a+b).c0 = a.c0+b.c0 := rfl

theorem tv_add1 {k : Type} [CommRing k] (a b : TruncTwoVar k) : (a+b).c1 = a.c1+b.c1 := rfl

theorem tv_add2 {k : Type} [CommRing k] (a b : TruncTwoVar k) : (a+b).c2 = a.c2+b.c2 := rfl

theorem tv_mul0 {k : Type} [CommRing k] (a b : TruncTwoVar k) : (a*b).c0 = a.c0*b.c0 := rfl

theorem tv_mul1 {k : Type} [CommRing k] (a b : TruncTwoVar k) : (a*b).c1 = a.c0*b.c1+a.c1*b.c0 := rfl

theorem tv_mul2 {k : Type} [CommRing k] (a b : TruncTwoVar k) : (a*b).c2 = a.c0*b.c2+a.c2*b.c0 := rfl

theorem tv_smul0 {k : Type} [CommRing k] (a : k) (b : TruncTwoVar k) : (a • b).c0 = a*b.c0 := rfl

theorem tv_smul1 {k : Type} [CommRing k] (a : k) (b : TruncTwoVar k) : (a • b).c1 = a*b.c1 := rfl

theorem tv_smul2 {k : Type} [CommRing k] (a : k) (b : TruncTwoVar k) : (a • b).c2 = a*b.c2 := rfl

theorem tv_zero0 {k : Type} [CommRing k]  : (0 : TruncTwoVar k).c0 = 0 := rfl

theorem tv_zero1 {k : Type} [CommRing k]  : (0 : TruncTwoVar k).c1 = 0 := rfl

theorem tv_zero2 {k : Type} [CommRing k]  : (0 : TruncTwoVar k).c2 = 0 := rfl

def dn_map (k : Type) [Field k] : (DualNumbers k) →ₗ[k] ((DualNumbers k) →ₗ[k] (AlgDual k (DualNumbers k))) := {
  toFun := fun a => {
    toFun := fun b => ⟨{
      toFun := fun t => a.c1*b.c1*t.c1
      map_add' := by
        intro y x
        change a.c1*b.c1*(y+x).c1 = (a.c1*b.c1*y.c1) + (a.c1*b.c1*x.c1)
        simp only [dn_add1]
        ring
      map_smul' := by
        intro r x
        change a.c1*b.c1*(r • x).c1 = r * (a.c1*b.c1*x.c1)
        simp only [dn_smul1]
        ring }⟩
    map_add' := by
      intro y x
      apply dual_ext; intro t
      change a.c1*(y+x).c1*t.c1 = (a.c1*y.c1*t.c1) + (a.c1*x.c1*t.c1)
      simp only [dn_add1]
      ring
    map_smul' := by
      intro r x
      apply dual_ext; intro t
      change a.c1*(r • x).c1*t.c1 = r * (a.c1*x.c1*t.c1)
      simp only [dn_smul1]
      ring
  }
  map_add' := by
    intro y x
    apply LinearMap.ext; intro b
    apply dual_ext; intro t
    change (y+x).c1*b.c1*t.c1 = (y.c1*b.c1*t.c1) + (x.c1*b.c1*t.c1)
    simp only [dn_add1]
    ring
  map_smul' := by
    intro r x
    apply LinearMap.ext; intro b
    apply dual_ext; intro t
    change (r • x).c1*b.c1*t.c1 = r * (x.c1*b.c1*t.c1)
    simp only [dn_smul1]
    ring
}

theorem dn_eval {k : Type} [Field k] (a b t : (DualNumbers k)) : (dn_map k a b).toLinearMap t = a.c1*b.c1*t.c1 := rfl

def tv_map (k : Type) [Field k] : (TruncTwoVar k) →ₗ[k] ((TruncTwoVar k) →ₗ[k] ((TruncTwoVar k) →ₗ[k] (AlgDual k (TruncTwoVar k)))) := {
  toFun := fun a => {
    toFun := fun b => {
      toFun := fun c => ⟨{
        toFun := fun t => (a.c1*c.c2-a.c2*c.c1)*(b.c1*t.c2-b.c2*t.c1)
        map_add' := by
          intro y x
          change (a.c1*c.c2-a.c2*c.c1)*(b.c1*(y+x).c2-b.c2*(y+x).c1) = ((a.c1*c.c2-a.c2*c.c1)*(b.c1*y.c2-b.c2*y.c1)) + ((a.c1*c.c2-a.c2*c.c1)*(b.c1*x.c2-b.c2*x.c1))
          simp only [tv_add1, tv_add2]
          ring
        map_smul' := by
          intro r x
          change (a.c1*c.c2-a.c2*c.c1)*(b.c1*(r • x).c2-b.c2*(r • x).c1) = r * ((a.c1*c.c2-a.c2*c.c1)*(b.c1*x.c2-b.c2*x.c1))
          simp only [tv_smul1, tv_smul2]
          ring }⟩
      map_add' := by
        intro y x
        apply dual_ext; intro t
        change (a.c1*(y+x).c2-a.c2*(y+x).c1)*(b.c1*t.c2-b.c2*t.c1) = ((a.c1*y.c2-a.c2*y.c1)*(b.c1*t.c2-b.c2*t.c1)) + ((a.c1*x.c2-a.c2*x.c1)*(b.c1*t.c2-b.c2*t.c1))
        simp only [tv_add1, tv_add2]
        ring
      map_smul' := by
        intro r x
        apply dual_ext; intro t
        change (a.c1*(r • x).c2-a.c2*(r • x).c1)*(b.c1*t.c2-b.c2*t.c1) = r * ((a.c1*x.c2-a.c2*x.c1)*(b.c1*t.c2-b.c2*t.c1))
        simp only [tv_smul1, tv_smul2]
        ring
    }
    map_add' := by
      intro y x
      apply LinearMap.ext; intro c
      apply dual_ext; intro t
      change (a.c1*c.c2-a.c2*c.c1)*((y+x).c1*t.c2-(y+x).c2*t.c1) = ((a.c1*c.c2-a.c2*c.c1)*(y.c1*t.c2-y.c2*t.c1)) + ((a.c1*c.c2-a.c2*c.c1)*(x.c1*t.c2-x.c2*t.c1))
      simp only [tv_add1, tv_add2]
      ring
    map_smul' := by
      intro r x
      apply LinearMap.ext; intro c
      apply dual_ext; intro t
      change (a.c1*c.c2-a.c2*c.c1)*((r • x).c1*t.c2-(r • x).c2*t.c1) = r * ((a.c1*c.c2-a.c2*c.c1)*(x.c1*t.c2-x.c2*t.c1))
      simp only [tv_smul1, tv_smul2]
      ring
  }
  map_add' := by
    intro y x
    apply LinearMap.ext; intro b
    apply LinearMap.ext; intro c
    apply dual_ext; intro t
    change ((y+x).c1*c.c2-(y+x).c2*c.c1)*(b.c1*t.c2-b.c2*t.c1) = ((y.c1*c.c2-y.c2*c.c1)*(b.c1*t.c2-b.c2*t.c1)) + ((x.c1*c.c2-x.c2*c.c1)*(b.c1*t.c2-b.c2*t.c1))
    simp only [tv_add1, tv_add2]
    ring
  map_smul' := by
    intro r x
    apply LinearMap.ext; intro b
    apply LinearMap.ext; intro c
    apply dual_ext; intro t
    change ((r • x).c1*c.c2-(r • x).c2*c.c1)*(b.c1*t.c2-b.c2*t.c1) = r * ((x.c1*c.c2-x.c2*c.c1)*(b.c1*t.c2-b.c2*t.c1))
    simp only [tv_smul1, tv_smul2]
    ring
}

theorem tv_eval {k : Type} [Field k] (a b c t : (TruncTwoVar k)) : (tv_map k a b c).toLinearMap t = (a.c1*c.c2-a.c2*c.c1)*(b.c1*t.c2-b.c2*t.c1) := rfl

def dn_cocycle (k : Type) [Field k] : Harr2Cocycle k (DualNumbers k) (AlgDual k (DualNumbers k)) :=
  ⟨⟨dn_map k, by
    intro a b
    apply dual_ext; intro t
    simp only [dual_sub, dual_zero, dn_eval]
    ring⟩, by
    intro a b c
    apply dual_ext; intro t
    simp only [harrD2, dual_sub, dual_add, dual_asmul, dual_zero, dn_eval, dn_mul1]
    ring⟩

def tv_cocycle (k : Type) [Field k] : Harr3Cocycle k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) :=
  ⟨⟨tv_map k, by
    intro a b c
    apply dual_ext; intro t
    simp only [dual_sub, dual_add, dual_zero, tv_eval]
    ring, by
    intro a b c
    apply dual_ext; intro t
    simp only [dual_sub, dual_add, dual_zero, tv_eval]
    ring⟩, by
    intro a b c e
    apply dual_ext; intro t
    simp only [harrD3, dual_sub, dual_add, dual_asmul, dual_zero, tv_eval, tv_mul1, tv_mul2]
    ring⟩

theorem dn_eps_sq (k : Type) [CommRing k] : DualNumbers.eps k * DualNumbers.eps k = 0 := by
  change DualNumbers.mk (0*0 : k) (0*1+1*0) = DualNumbers.mk 0 0
  simp

def tv_x (k : Type) [CommRing k] : TruncTwoVar k := ⟨0,1,0⟩
def tv_y (k : Type) [CommRing k] : TruncTwoVar k := ⟨0,0,1⟩
theorem tv_xx (k : Type) [CommRing k] : tv_x k * tv_x k = 0 := by
  change TruncTwoVar.mk (0*0 : k) (0*1+1*0) (0*0+0*0) = TruncTwoVar.mk 0 0 0
  simp
theorem tv_xy (k : Type) [CommRing k] : tv_x k * tv_y k = 0 := by
  change TruncTwoVar.mk (0*0 : k) (0*0+1*0) (0*1+0*0) = TruncTwoVar.mk 0 0 0
  simp
theorem tv_yy (k : Type) [CommRing k] : tv_y k * tv_y k = 0 := by
  change TruncTwoVar.mk (0*0 : k) (0*0+0*0) (0*1+1*0) = TruncTwoVar.mk 0 0 0
  simp

theorem dn_nonzero (k : Type) [Field k] :
    ∃ c : Harr2 k (DualNumbers k) (AlgDual k (DualNumbers k)),
      c ≠ harr2Zero k (DualNumbers k) (AlgDual k (DualNumbers k)) := by
  let e := DualNumbers.eps k
  let F : Harr2 k (DualNumbers k) (AlgDual k (DualNumbers k)) → k :=
    Quot.lift (fun f : Harr2Cocycle k (DualNumbers k) (AlgDual k (DualNumbers k)) =>
      (f.val.toFun e e).toLinearMap e) (by
        intro f g h
        obtain ⟨l, hl⟩ := h
        have hh := congrArg (fun x : AlgDual k (DualNumbers k) => x.toLinearMap e) (hl e e)
        change (f.val.toFun e e - g.val.toFun e e).toLinearMap e = (harrD1 l e e).toLinearMap e at hh
        simp [e, harrD1, dual_sub, dual_add, dual_asmul, dn_eps_sq] at hh
        exact sub_eq_zero.mp hh)
  refine ⟨Quot.mk _ (dn_cocycle k), ?_⟩
  intro h
  have hh := congrArg F h
  change (1 : k)*1*1 = 0 at hh
  simp at hh

theorem tv_nonzero (k : Type) [Field k] :
    ∃ c : Harr3 k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)),
      c ≠ harr3Zero k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) := by
  let x := tv_x k
  let y := tv_y k
  let F : Harr3 k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) → k :=
    Quot.lift (fun f : Harr3Cocycle k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) =>
      (f.val.toFun x x y).toLinearMap y) (by
        intro f g h
        obtain ⟨l, hl⟩ := h
        have hh := congrArg (fun z : AlgDual k (TruncTwoVar k) => z.toLinearMap y) (hl x x y)
        change (f.val.toFun x x y - g.val.toFun x x y).toLinearMap y = (harrD2 l x x y).toLinearMap y at hh
        simp [x, y, harrD2, dual_sub, dual_asmul, tv_xx, tv_xy, tv_yy] at hh
        exact sub_eq_zero.mp hh)
  refine ⟨Quot.mk _ (tv_cocycle k), ?_⟩
  intro h
  have hh := congrArg F h
  change ((1 : k)*1-0*0)*(1*1-0*0) = 0 at hh
  simp at hh

theorem dn_expand {k : Type} [Field k] (a : DualNumbers k) :
    a = a.c0 • (1 : DualNumbers k) + a.c1 • DualNumbers.eps k := by
  cases a with
  | mk a0 a1 =>
    change DualNumbers.mk a0 a1 = DualNumbers.mk (a0*1+a1*0) (a0*0+a1*1)
    simp

theorem deriv_one {k M : Type} [Field k] [AddCommGroup M] [Module k M]
    [Module (DualNumbers k) M] (f : Harr1 k (DualNumbers k) M) :
    f.val 1 = 0 := by
  have h := f.property 1 1
  simpa [harrD1] using h

theorem deriv_eval {k M : Type} [Field k] [AddCommGroup M] [Module k M]
    [Module (DualNumbers k) M] (f : Harr1 k (DualNumbers k) M) (a : DualNumbers k) :
    f.val a = a.c1 • f.val (DualNumbers.eps k) := by
  conv_lhs => rw [dn_expand a]
  simp [deriv_one f]

theorem dn_smul_eval {k M : Type} [Field k] [AddCommGroup M] [Module k M]
    [Module (DualNumbers k) M] [IsScalarTower k (DualNumbers k) M]
    (a : DualNumbers k) (m : M) :
    a • m = a.c0 • m + a.c1 • (DualNumbers.eps k • m) := by
  conv_lhs => rw [dn_expand a]
  rw [add_smul, smul_assoc, smul_assoc, one_smul]

theorem deriv_image (k M : Type) [Field k] [AddCommGroup M] [Module k M]
    [Module (DualNumbers k) M] [IsScalarTower k (DualNumbers k) M] :
    Function.Injective (harr1EvalEps k M) ∧
      ∀ m : M, (∃ f : Harr1 k (DualNumbers k) M, harr1EvalEps k M f = m) ↔
        DualNumbers.eps k • m + DualNumbers.eps k • m = 0 := by
  constructor
  · intro f g h
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    rw [deriv_eval f a, deriv_eval g a]
    exact congrArg (a.c1 • ·) h
  · intro m
    constructor
    · rintro ⟨f, hf⟩
      have h := f.property (DualNumbers.eps k) (DualNumbers.eps k)
      simp only [harrD1, dn_eps_sq, map_zero, sub_zero] at h
      change f.val (DualNumbers.eps k) = m at hf
      rwa [hf] at h
    · intro hm
      let f : DualNumbers k →ₗ[k] M := {
        toFun := fun a => a.c1 • m
        map_add' := by intro a b; change (a+b).c1 • m = a.c1 • m + b.c1 • m
                       rw [dn_add1, add_smul]
        map_smul' := by intro c a; change (c • a).c1 • m = c • (a.c1 • m)
                        rw [dn_smul1, mul_smul] }
      refine ⟨⟨f, ?_⟩, ?_⟩
      · intro a b
        change a • (b.c1 • m) - (a*b).c1 • m + b • (a.c1 • m) = 0
        rw [dn_smul_eval a, dn_smul_eval b, dn_mul1, add_smul]
        simp only [smul_comm (DualNumbers.eps k), ← mul_smul]
        rw [mul_comm b.c1 a.c1, mul_comm b.c0 a.c1]
        have hh : (a.c1*b.c1) • (DualNumbers.eps k • m) +
            (a.c1*b.c1) • (DualNumbers.eps k • m) = 0 := by rw [← smul_add, hm, smul_zero]
        abel_nf at hh ⊢
        exact hh
      · change (1 : k) • m = m
        exact one_smul k m

theorem etale_trivial (k M : Type) [Field k] [AddCommGroup M] [Module k M]
    [Module (k × k) M] [IsScalarTower k (k × k) M]
    (c : Harr2 k (k × k) M) : c = harr2Zero k (k × k) M := by
  induction c using Quot.inductionOn with
  | _ f =>
    let e₁ : k × k := (1, 0)
    let e₂ : k × k := (0, 1)
    have es : e₁ + e₂ = 1 := by ext <;> simp [e₁, e₂]
    have ee₁ : e₁ * e₁ = e₁ := by ext <;> simp [e₁]
    have ee₂ : e₂ * e₂ = e₂ := by ext <;> simp [e₂]
    let h : k × k →ₗ[k] M := {
      toFun := fun a => e₁ • f.val.toFun e₁ a + e₂ • f.val.toFun e₂ a
      map_add' := by intro a b; simp only [map_add, smul_add]; abel
      map_smul' := by intro r a; simp only [map_smul, RingHom.id_apply, smul_comm e₁ r, smul_comm e₂ r, smul_add] }
    have step (e : k × k) (he : e*e = e) (a b : k × k)
        (p : k) (hp : a*e = p • e) :
        e • f.val.toFun a b =
        a • (e • f.val.toFun e b) - e • f.val.toFun e (a*b) + b • (e • f.val.toFun e a) := by
      have hc := f.property e a b
      unfold harrD2 at hc
      have hc' := congrArg (e • ·) hc
      simp only [smul_sub, smul_add, smul_zero, ← mul_smul, he] at hc'
      rw [mul_comm e a, hp, map_smul, LinearMap.smul_apply] at hc'
      rw [← mul_smul, ← mul_smul, hp, smul_assoc, mul_comm b e]
      rw [smul_comm e p] at hc'
      apply sub_eq_zero.mp
      convert hc' using 1; abel
    apply Quot.sound
    refine ⟨h, fun a b => ?_⟩
    change f.val.toFun a b - 0 = harrD1 h a b
    rw [sub_zero]
    have hp₁ : a*e₁ = a.1 • e₁ := by ext <;> simp [e₁]
    have hp₂ : a*e₂ = a.2 • e₂ := by ext <;> simp [e₂]
    have h₁ := step e₁ ee₁ a b a.1 hp₁
    have h₂ := step e₂ ee₂ a b a.2 hp₂
    have hs : e₁ • f.val.toFun a b + e₂ • f.val.toFun a b = f.val.toFun a b := by
      rw [← add_smul, es, one_smul]
    rw [← hs]
    change _ = a • (e₁ • f.val.toFun e₁ b + e₂ • f.val.toFun e₂ b) -
      (e₁ • f.val.toFun e₁ (a*b) + e₂ • f.val.toFun e₂ (a*b)) +
      b • (e₁ • f.val.toFun e₁ a + e₂ • f.val.toFun e₂ a)
    rw [h₁, h₂, smul_add, smul_add]
    abel

end
end OMA.Aux_mo_478633

open OMA.S_mo_478633 OMA.Aux_mo_478633 in
theorem OMA.solution : type_of% @OMA.S_mo_478633.main := by
  refine ⟨ext_trivial, ?_, ?_, deriv_image, etale_trivial⟩
  · intro k _
    have hi := dual_injective k (DualNumbers k)
    obtain ⟨c, hc⟩ := dn_nonzero k
    refine ⟨hi, ⟨c, hc⟩, ?_⟩
    intro X _ _ P ⟨e⟩
    apply hc
    apply e.injective
    rw [ext_trivial _ _ _ P hi 1 (e c), ext_trivial _ _ _ P hi 1 (e _)]
  · intro k _
    have hi := dual_injective k (TruncTwoVar k)
    obtain ⟨c, hc⟩ := tv_nonzero k
    refine ⟨hi, ⟨c, hc⟩, ?_⟩
    intro X _ _ P ⟨e⟩
    apply hc
    apply e.injective
    rw [ext_trivial _ _ _ P hi 2 (e c), ext_trivial _ _ _ P hi 2 (e _)]
