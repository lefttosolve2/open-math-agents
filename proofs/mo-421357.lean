import OMAStatements.S_mo_421357
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Perm.Basic

/- The central factor-set identity

   ∀ (G : Grp) (A B C : GGroup G) (S : ShortExactGGroup A B C),
     IsCentralExt S →
     ∀ (l : G.G → B.M.G) (f : G.G → G.G → A.M.G),
       (∀ g h : G.G, B.M.mul (l g) (B.act g (l h)) =
         B.M.mul (S.ι.toFun (f g h)) (l (G.mul g h))) →
       ∀ g h k : G.G, A.M.mul (A.act g (f h k)) (f g (G.mul h k)) =
         A.M.mul (f (G.mul g h) k) (f g h).
-/

open OMA.S_mo_421357

namespace OMA

private abbrev asGroup (P : Grp) : Group P.G where
  mul := P.mul
  one := P.one
  inv := P.inv
  mul_assoc := P.mul_assoc
  one_mul := P.one_mul
  mul_one := P.mul_one
  inv_mul_cancel := P.inv_mul_cancel

private theorem mulDef (P : Grp) (a b : P.G) :
    @HMul.hMul P.G P.G P.G (letI := asGroup P; inferInstance) a b = P.mul a b := rfl

private theorem invDef (P : Grp) (a : P.G) :
    @Inv.inv P.G (letI := asGroup P; inferInstance) a = P.inv a := rfl

private theorem oneDef (P : Grp) :
    @OfNat.ofNat P.G 1 (letI := asGroup P; inferInstance) = P.one := rfl

private theorem rightCancel (P : Grp) {x y z : P.G}
    (h : P.mul x z = P.mul y z) : x = y := by
  letI := asGroup P
  exact mul_right_cancel (show x * z = y * z from h)

private theorem leftCancel (P : Grp) {x y z : P.G}
    (h : P.mul z x = P.mul z y) : x = y := by
  letI := asGroup P
  exact mul_left_cancel (show z * x = z * y from h)

private theorem invMulRev (P : Grp) (x y : P.G) :
    P.inv (P.mul x y) = P.mul (P.inv y) (P.inv x) := by
  letI := asGroup P
  exact mul_inv_rev x y

variable {G : Grp} {A B C : GGroup G}

private noncomputable def lift (S : ShortExactGGroup A B C) (c : C.M.G) : B.M.G :=
  Classical.choose (S.π_surj c)

private theorem lift_spec (S : ShortExactGGroup A B C) (c : C.M.G) :
    S.π.toFun (lift S c) = c :=
  Classical.choose_spec (S.π_surj c)

private theorem proj_incl (S : ShortExactGGroup A B C) (a : A.M.G) :
    S.π.toFun (S.ι.toFun a) = C.M.one :=
  (S.exact _).mpr ⟨a, rfl⟩

private theorem fibreExists (S : ShortExactGGroup A B C) {x y : B.M.G}
    (h : S.π.toFun x = S.π.toFun y) : ∃ a, x = B.M.mul (S.ι.toFun a) y := by
  have hk : S.π.toFun (B.M.mul x (B.M.inv y)) = C.M.one := by
    rw [S.π.map_mul, S.π.map_inv, h, C.M.mul_inv_cancel]
  obtain ⟨a, ha⟩ := (S.exact _).mp hk
  refine ⟨a, ?_⟩
  rw [ha]
  letI := asGroup B.M
  change x = x * y⁻¹ * y
  group

private noncomputable def fibre (S : ShortExactGGroup A B C) {x y : B.M.G}
    (h : S.π.toFun x = S.π.toFun y) : A.M.G :=
  Classical.choose (fibreExists S h)

private theorem fibre_spec (S : ShortExactGGroup A B C) {x y : B.M.G}
    (h : S.π.toFun x = S.π.toFun y) : x = B.M.mul (S.ι.toFun (fibre S h)) y :=
  Classical.choose_spec (fibreExists S h)

private theorem fibre_unique (S : ShortExactGGroup A B C) {x y : B.M.G} {a b : A.M.G}
    (ha : x = B.M.mul (S.ι.toFun a) y) (hb : x = B.M.mul (S.ι.toFun b) y) : a = b :=
  S.ι_inj _ _ (rightCancel B.M (ha.symm.trans hb))

private theorem incl_comm (S : ShortExactGGroup A B C) (hc : IsCentralExt S) :
    ∀ a b, A.M.mul a b = A.M.mul b a := by
  intro a b
  apply S.ι_inj
  rw [S.ι.map_mul, S.ι.map_mul, hc a (S.ι.toFun b)]

private theorem factor_cocycle (S : ShortExactGGroup A B C) (hc : IsCentralExt S)
    (l : G.G → B.M.G) (f : G.G → G.G → A.M.G)
    (hf : ∀ g h, B.M.mul (l g) (B.act g (l h)) =
      B.M.mul (S.ι.toFun (f g h)) (l (G.mul g h))) :
    ∀ g h k, A.M.mul (A.act g (f h k)) (f g (G.mul h k)) =
      A.M.mul (f (G.mul g h) k) (f g h) := by
  intro g h k
  apply S.ι_inj
  apply rightCancel B.M (z := l (G.mul g (G.mul h k)))
  calc
    _ = B.M.mul (l g) (B.act g (B.M.mul (l h) (B.act h (l k)))) := by
      rw [S.ι.map_mul, B.M.mul_assoc, ← hf g (G.mul h k),
        ← B.M.mul_assoc, hc (A.act g (f h k)), B.M.mul_assoc,
        S.ι.map_act, ← B.act_op, ← hf h k]
    _ = _ := by
      rw [B.act_op, ← B.M.mul_assoc, ← B.act_mul, hf g h, B.M.mul_assoc,
        hf (G.mul g h) k, ← B.M.mul_assoc, hc (f g h), ← S.ι.map_mul, G.mul_assoc]

private theorem lift_mul_proj (S : ShortExactGGroup A B C) (z : Z1 C)
    (l : G.G → B.M.G) (hl : ∀ g, S.π.toFun (l g) = z.1 g) (g h : G.G) :
    S.π.toFun (B.M.mul (l g) (B.act g (l h))) = S.π.toFun (l (G.mul g h)) := by
  rw [S.π.map_mul, S.π.map_act, hl, hl, hl, z.2]

private noncomputable def factor (S : ShortExactGGroup A B C) (hc : IsCentralExt S)
    (z : Z1 C) (l : G.G → B.M.G) (hl : ∀ g, S.π.toFun (l g) = z.1 g) : Z2 A :=
  ⟨fun g h => fibre S (lift_mul_proj S z l hl g h),
   factor_cocycle S hc l _ (fun g h => fibre_spec S (lift_mul_proj S z l hl g h))⟩

private theorem factor_spec (S : ShortExactGGroup A B C) (hc : IsCentralExt S)
    (z : Z1 C) (l : G.G → B.M.G) (hl : ∀ g, S.π.toFun (l g) = z.1 g)
    (g h : G.G) :
    B.M.mul (l g) (B.act g (l h)) =
      B.M.mul (S.ι.toFun ((factor S hc z l hl).1 g h)) (l (G.mul g h)) :=
  fibre_spec S (lift_mul_proj S z l hl g h)

private def gauge (M : GGroup G) (a : Z1 M) (m : M.M.G) : Z1 M :=
  ⟨fun g => M.M.mul (M.M.inv m) (M.M.mul (a.1 g) (M.act g m)), by
    intro g h
    dsimp
    rw [a.2, M.act_mul]
    simp only [M.act_op, M.act_inv]
    letI := asGroup M.M
    simp only [← mulDef M.M, ← invDef M.M]
    group⟩

private theorem gauge_one (M : GGroup G) (a : Z1 M) : gauge M a M.M.one = a := by
  apply Subtype.ext
  funext g
  change M.M.mul (M.M.inv M.M.one) (M.M.mul (a.1 g) (M.act g M.M.one)) = a.1 g
  rw [M.act_id]
  letI := asGroup M.M
  simp only [← mulDef M.M, ← invDef M.M, ← oneDef M.M]
  group

private theorem gauge_mul (M : GGroup G) (a : Z1 M) (m n : M.M.G) :
    gauge M (gauge M a m) n = gauge M a (M.M.mul m n) := by
  apply Subtype.ext
  funext g
  change M.M.mul (M.M.inv n)
      (M.M.mul (M.M.mul (M.M.inv m) (M.M.mul (a.1 g) (M.act g m))) (M.act g n)) =
    M.M.mul (M.M.inv (M.M.mul m n)) (M.M.mul (a.1 g) (M.act g (M.M.mul m n)))
  rw [M.act_op]
  letI := asGroup M.M
  simp only [← mulDef M.M, ← invDef M.M]
  group

private theorem gauge_eq (M : GGroup G) {a b : Z1 M} {m : M.M.G}
    (h : ∀ g, b.1 g = M.M.mul (M.M.inv m) (M.M.mul (a.1 g) (M.act g m))) :
    gauge M a m = b :=
  Subtype.ext (funext fun g => (h g).symm)

private theorem cohom1_exact (M : GGroup G) {a b : Z1 M}
    (h : Quot.mk (Cohom1 M) a = Quot.mk (Cohom1 M) b) : Cohom1 M a b := by
  let s : Setoid (Z1 M) := ⟨Cohom1 M, by
    constructor
    · intro x
      exact ⟨M.M.one, fun g => congrArg (fun u : Z1 M => u.1 g) (gauge_one M x).symm⟩
    · intro x y hxy
      obtain ⟨m, hm⟩ := hxy
      have he : gauge M y (M.M.inv m) = x := by
        rw [← gauge_eq M hm, gauge_mul, M.M.mul_inv_cancel, gauge_one]
      exact ⟨M.M.inv m, fun g => congrArg (fun u : Z1 M => u.1 g) he.symm⟩
    · intro x y z hxy hyz
      obtain ⟨m, hm⟩ := hxy
      obtain ⟨n, hn⟩ := hyz
      have he : gauge M x (M.M.mul m n) = z := by
        rw [← gauge_mul, gauge_eq M hm, gauge_eq M hn]
      exact ⟨M.M.mul m n, fun g => congrArg (fun u : Z1 M => u.1 g) he.symm⟩⟩
  exact @Quotient.exact _ s a b h

private theorem gauge_class (M : GGroup G) (a : Z1 M) (m : M.M.G) :
    Quot.mk (Cohom1 M) a = Quot.mk (Cohom1 M) (gauge M a m) :=
  Quot.sound ⟨m, fun _ => rfl⟩

private theorem map_gauge (f : GGroupHom A B) (a : Z1 A) (m : A.M.G) :
    mapZ1 f (gauge A a m) = gauge B (mapZ1 f a) (f.toFun m) := by
  apply Subtype.ext
  funext g
  change f.toFun (A.M.mul (A.M.inv m) (A.M.mul (a.1 g) (A.act g m))) =
    B.M.mul (B.M.inv (f.toFun m)) (B.M.mul (f.toFun (a.1 g)) (B.act g (f.toFun m)))
  rw [f.map_mul, f.map_inv, f.map_mul, f.map_act]

private theorem map_trivial (f : GGroupHom A B) : mapZ1 f (trivZ1 A) = trivZ1 B :=
  Subtype.ext (funext fun _ => f.map_one)

private def differential (A : GGroup G) (u : G.G → A.M.G) (g h : G.G) : A.M.G :=
  A.M.mul (u g) (A.M.mul (A.act g (u h)) (A.M.inv (u (G.mul g h))))

private theorem differential_mul (A : GGroup G) (hc : ∀ a b, A.M.mul a b = A.M.mul b a)
    (u v : G.G → A.M.G) (g h : G.G) :
    differential A (fun k => A.M.mul (u k) (v k)) g h =
      A.M.mul (differential A u g h) (differential A v g h) := by
  simp only [differential, A.act_op, invMulRev]
  letI : Std.Associative A.M.mul := ⟨A.M.mul_assoc⟩
  letI : Std.Commutative A.M.mul := ⟨hc⟩
  ac_rfl

private theorem differential_one (A : GGroup G) (g h : G.G) :
    differential A (fun _ => A.M.one) g h = A.M.one := by
  rw [differential, A.act_id, A.M.one_mul, A.M.one_mul]
  letI := asGroup A.M
  change (1 : A.M.G)⁻¹ = 1
  exact inv_one

private theorem cohom2_exact (A : GGroup G) (hc : ∀ a b, A.M.mul a b = A.M.mul b a)
    {f f' : Z2 A} (he : Quot.mk (Cohom2 A) f = Quot.mk (Cohom2 A) f') :
    Cohom2 A f f' := by
  let s : Setoid (Z2 A) := ⟨Cohom2 A, by
    constructor
    · intro x
      refine ⟨fun _ => A.M.one, fun g h => ?_⟩
      change x.1 g h = A.M.mul (differential A (fun _ => A.M.one) g h) (x.1 g h)
      rw [differential_one, A.M.one_mul]
    · intro x y hxy
      obtain ⟨u, hu⟩ := hxy
      refine ⟨fun g => A.M.inv (u g), fun g h => ?_⟩
      change ∀ g h, y.1 g h = A.M.mul (differential A u g h) (x.1 g h) at hu
      change x.1 g h = A.M.mul (differential A (fun g => A.M.inv (u g)) g h) (y.1 g h)
      rw [hu, ← A.M.mul_assoc, ← differential_mul A hc]
      simp only [A.M.inv_mul_cancel, differential_one, A.M.one_mul]
    · intro x y z hxy hyz
      obtain ⟨u, hu⟩ := hxy
      obtain ⟨v, hv⟩ := hyz
      refine ⟨fun g => A.M.mul (v g) (u g), fun g h => ?_⟩
      change ∀ g h, y.1 g h = A.M.mul (differential A u g h) (x.1 g h) at hu
      change ∀ g h, z.1 g h = A.M.mul (differential A v g h) (y.1 g h) at hv
      change z.1 g h = A.M.mul (differential A (fun g => A.M.mul (v g) (u g)) g h) (x.1 g h)
      rw [hv, hu, differential_mul A hc, A.M.mul_assoc]⟩
  exact @Quotient.exact _ s f f' he

private theorem factor_change (S : ShortExactGGroup A B C) (hc : IsCentralExt S)
    (z : Z1 C) (l l' : G.G → B.M.G)
    (hl : ∀ g, S.π.toFun (l g) = z.1 g) (hl' : ∀ g, S.π.toFun (l' g) = z.1 g)
    (u : G.G → A.M.G) (hu : ∀ g, l' g = B.M.mul (S.ι.toFun (u g)) (l g)) :
    ∀ g h, (factor S hc z l' hl').1 g h =
      A.M.mul (differential A u g h) ((factor S hc z l hl).1 g h) := by
  intro g h
  apply fibre_unique S (factor_spec S hc z l' hl' g h)
  let f := (factor S hc z l hl).1 g h
  calc
    _ = B.M.mul (B.M.mul (S.ι.toFun (u g)) (S.ι.toFun (A.act g (u h))))
          (B.M.mul (l g) (B.act g (l h))) := by
      rw [hu g, hu h, B.act_op, ← S.ι.map_act]
      simp only [B.M.mul_assoc]
      rw [← B.M.mul_assoc (l g), ← hc (A.act g (u h)), B.M.mul_assoc]
    _ = B.M.mul (B.M.mul (S.ι.toFun (u g)) (S.ι.toFun (A.act g (u h))))
          (B.M.mul (S.ι.toFun f) (l (G.mul g h))) := by
      rw [factor_spec S hc z l hl]
    _ = _ := by
      change _ = B.M.mul (S.ι.toFun (A.M.mul (differential A u g h) f)) (l' (G.mul g h))
      simp only [differential, hu (G.mul g h), S.ι.map_mul, S.ι.map_inv]
      simp only [B.M.mul_assoc]
      rw [← B.M.mul_assoc (S.ι.toFun f), hc f (S.ι.toFun (u (G.mul g h)))]
      letI := asGroup B.M
      simp only [← mulDef B.M, ← invDef B.M]
      group

private noncomputable def selectedFactor (S : ShortExactGGroup A B C) (hc : IsCentralExt S)
    (z : Z1 C) : Z2 A :=
  factor S hc z (fun g => lift S (z.1 g)) (fun g => lift_spec S (z.1 g))

private theorem factor_class (S : ShortExactGGroup A B C) (hc : IsCentralExt S)
    (z : Z1 C) (l l' : G.G → B.M.G)
    (hl : ∀ g, S.π.toFun (l g) = z.1 g) (hl' : ∀ g, S.π.toFun (l' g) = z.1 g) :
    Quot.mk (Cohom2 A) (factor S hc z l hl) =
      Quot.mk (Cohom2 A) (factor S hc z l' hl') := by
  let e (g : G.G) := (hl' g).trans (hl g).symm
  exact Quot.sound ⟨fun g => fibre S (e g),
    factor_change S hc z l l' hl hl' _ (fun g => fibre_spec S (e g))⟩

private theorem selectedFactor_congr (S : ShortExactGGroup A B C) (hc : IsCentralExt S)
    {z z' : Z1 C} (he : Cohom1 C z z') :
    Quot.mk (Cohom2 A) (selectedFactor S hc z) =
      Quot.mk (Cohom2 A) (selectedFactor S hc z') := by
  obtain ⟨m, hm⟩ := he
  let b := lift S m
  let l (g : G.G) := lift S (z.1 g)
  have hl (g : G.G) : S.π.toFun (l g) = z.1 g := lift_spec S _
  let l' (g : G.G) := B.M.mul (B.M.inv b) (B.M.mul (l g) (B.act g b))
  have hl' (g : G.G) : S.π.toFun (l' g) = z'.1 g := by
    change S.π.toFun (B.M.mul (B.M.inv b) (B.M.mul (l g) (B.act g b))) = _
    rw [S.π.map_mul, S.π.map_inv, S.π.map_mul, S.π.map_act, hl, lift_spec S m, hm]
  have heq : selectedFactor S hc z = factor S hc z' l' hl' := by
    apply Subtype.ext
    funext g h
    symm
    apply fibre_unique S (factor_spec S hc z' l' hl' g h)
    let f := (selectedFactor S hc z).1 g h
    have hf : B.M.mul (l g) (B.act g (l h)) = B.M.mul (S.ι.toFun f) (l (G.mul g h)) :=
      factor_spec S hc z l hl g h
    calc
      _ = B.M.mul (B.M.inv b)
            (B.M.mul (B.M.mul (l g) (B.act g (l h))) (B.act (G.mul g h) b)) := by
        dsimp only [l']
        simp only [B.act_op, B.act_inv, B.act_mul]
        letI := asGroup B.M
        simp only [← mulDef B.M, ← invDef B.M]
        group
      _ = _ := by
        rw [hf]
        dsimp only [l']
        rw [← B.M.mul_assoc (S.ι.toFun f), ← B.M.mul_assoc (B.M.inv b),
          ← B.M.mul_assoc (B.M.inv b), ← hc f (B.M.inv b)]
        simp only [B.M.mul_assoc]
  rw [heq]
  exact factor_class S hc z' l' _ hl' _

private noncomputable def deltaOne (S : ShortExactGGroup A B C) (hc : IsCentralExt S) :
    H1 C → H2 A :=
  Quot.lift (fun z => Quot.mk (Cohom2 A) (selectedFactor S hc z))
    (fun _ _ => selectedFactor_congr S hc)

private theorem deltaOne_exact (S : ShortExactGGroup A B C) (hc : IsCentralExt S)
    (z : H1 C) : deltaOne S hc z = baseH2 A ↔ ∃ y : H1 B, mapH1 S.π y = z := by
  constructor
  · induction z using Quot.inductionOn with
    | _ z =>
      intro hz
      let l (g : G.G) := lift S (z.1 g)
      have hl (g : G.G) : S.π.toFun (l g) = z.1 g := lift_spec S _
      change Quot.mk (Cohom2 A) (factor S hc z l hl) = Quot.mk (Cohom2 A) (trivZ2 A) at hz
      obtain ⟨u, hu⟩ := cohom2_exact A (incl_comm S hc) hz
      let l' (g : G.G) := B.M.mul (S.ι.toFun (u g)) (l g)
      have hl' (g : G.G) : S.π.toFun (l' g) = z.1 g := by
        change S.π.toFun (B.M.mul (S.ι.toFun (u g)) (l g)) = _
        rw [S.π.map_mul, proj_incl, C.M.one_mul, hl]
      have hZ (g h : G.G) : l' (G.mul g h) = B.M.mul (l' g) (B.act g (l' h)) := by
        have hf := factor_spec S hc z l' hl' g h
        have hzero : (factor S hc z l' hl').1 g h = A.M.one :=
          (factor_change S hc z l l' hl hl' u (fun _ => rfl) g h).trans (hu g h).symm
        rw [hzero, S.ι.map_one, B.M.one_mul] at hf
        exact hf.symm
      let y : Z1 B := ⟨l', hZ⟩
      exact ⟨Quot.mk (Cohom1 B) y, congrArg (Quot.mk (Cohom1 C)) (Subtype.ext (funext hl'))⟩
  · rintro ⟨y, rfl⟩
    induction y using Quot.inductionOn with
    | _ y =>
      let z := mapZ1 S.π y
      have hl (g : G.G) : S.π.toFun (y.1 g) = z.1 g := rfl
      change Quot.mk (Cohom2 A) (selectedFactor S hc z) = Quot.mk (Cohom2 A) (trivZ2 A)
      refine (factor_class S hc z _ y.1 _ hl).trans ?_
      apply congrArg (Quot.mk (Cohom2 A))
      apply Subtype.ext
      funext g h
      apply fibre_unique S (factor_spec S hc z y.1 hl g h)
      simp only [trivZ2, S.ι.map_one, B.M.one_mul]
      exact (y.2 g h).symm

private theorem cocycle_one (M : GGroup G) (a : Z1 M) : a.1 G.one = M.M.one := by
  apply leftCancel M.M (z := a.1 G.one)
  have ha := a.2 G.one G.one
  rw [G.one_mul, M.act_one] at ha
  rw [← ha, M.M.mul_one]

private def twisted (M : GGroup G) (a : Z1 M) : GGroup G where
  M := M.M
  act := fun g m => M.M.mul (a.1 g) (M.M.mul (M.act g m) (M.M.inv (a.1 g)))
  act_one := by
    intro m
    rw [cocycle_one, M.act_one]
    letI := asGroup M.M
    simp only [← mulDef M.M, ← invDef M.M, ← oneDef M.M]
    group
  act_mul := by
    intro g h m
    rw [a.2, M.act_mul]
    simp only [M.act_op, M.act_inv]
    letI := asGroup M.M
    simp only [← mulDef M.M, ← invDef M.M]
    group
  act_op := by
    intro g m n
    rw [M.act_op]
    letI := asGroup M.M
    simp only [← mulDef M.M, ← invDef M.M]
    group
  act_id := by
    intro g
    rw [M.act_id, M.M.one_mul, M.M.mul_inv_cancel]
  act_inv := by
    intro g m
    rw [M.act_inv]
    letI := asGroup M.M
    simp only [← mulDef M.M, ← invDef M.M]
    group

private def untwistZ (M : GGroup G) (a : Z1 M) (b : Z1 (twisted M a)) : Z1 M :=
  ⟨fun g => M.M.mul (b.1 g) (a.1 g), by
    intro g h
    change M.M.mul (b.1 (G.mul g h)) (a.1 (G.mul g h)) = _
    rw [b.2, a.2]
    simp only [twisted, M.act_op]
    letI := asGroup M.M
    simp only [← mulDef M.M, ← invDef M.M]
    group⟩

private def twistZ (M : GGroup G) (a b : Z1 M) : Z1 (twisted M a) :=
  ⟨fun g => M.M.mul (b.1 g) (M.M.inv (a.1 g)), by
    intro g h
    change M.M.mul (b.1 (G.mul g h)) (M.M.inv (a.1 (G.mul g h))) = _
    rw [b.2, a.2]
    simp only [twisted, M.act_op, M.act_inv]
    letI := asGroup M.M
    simp only [← mulDef M.M, ← invDef M.M]
    group⟩

private theorem untwist_congr (M : GGroup G) (a : Z1 M) {b c : Z1 (twisted M a)}
    (he : Cohom1 (twisted M a) b c) : Cohom1 M (untwistZ M a b) (untwistZ M a c) := by
  obtain ⟨m, hm⟩ := he
  refine ⟨m, fun g => ?_⟩
  simp only [untwistZ]
  rw [hm]
  simp only [twisted]
  letI := asGroup M.M
  simp only [← mulDef M.M, ← invDef M.M]
  group

private theorem twist_congr (M : GGroup G) (a : Z1 M) {b c : Z1 M}
    (he : Cohom1 M b c) : Cohom1 (twisted M a) (twistZ M a b) (twistZ M a c) := by
  obtain ⟨m, hm⟩ := he
  refine ⟨m, fun g => ?_⟩
  simp only [twistZ]
  rw [hm]
  simp only [twisted]
  letI := asGroup M.M
  simp only [← mulDef M.M, ← invDef M.M]
  group

private def twistBijection (M : GGroup G) (a : Z1 M) : Bijection (H1 (twisted M a)) (H1 M) where
  toFun := Quot.map (untwistZ M a) (fun ⦃b c⦄ h => @untwist_congr _ M a b c h)
  invFun := Quot.map (twistZ M a) (fun ⦃b c⦄ h => @twist_congr _ M a b c h)
  left_inv := by
    intro x
    induction x using Quot.inductionOn with
    | _ b =>
      apply congrArg (Quot.mk (Cohom1 (twisted M a)))
      apply Subtype.ext
      funext g
      simp only [twistZ, untwistZ, twisted]
      letI := asGroup M.M
      simp only [← mulDef M.M, ← invDef M.M]
      group
  right_inv := by
    intro x
    induction x using Quot.inductionOn with
    | _ b =>
      apply congrArg (Quot.mk (Cohom1 M))
      apply Subtype.ext
      funext g
      simp only [twistZ, untwistZ, twisted]
      letI := asGroup M.M
      simp only [← mulDef M.M, ← invDef M.M]
      group

private theorem twist_base (M : GGroup G) (a : Z1 M) :
    (twistBijection M a).toFun (baseH1 (twisted M a)) = Quot.mk (Cohom1 M) a := by
  apply congrArg (Quot.mk (Cohom1 M))
  apply Subtype.ext
  funext g
  exact M.M.one_mul (a.1 g)

private theorem rightFibreExists (S : ShortExactGGroup A B C) {x y : B.M.G}
    (h : S.π.toFun x = S.π.toFun y) : ∃ a, x = B.M.mul y (S.ι.toFun a) := by
  have hk : S.π.toFun (B.M.mul (B.M.inv y) x) = C.M.one := by
    rw [S.π.map_mul, S.π.map_inv, h, C.M.inv_mul_cancel]
  obtain ⟨a, ha⟩ := (S.exact _).mp hk
  refine ⟨a, ?_⟩
  rw [ha]
  letI := asGroup B.M
  change x = y * (y⁻¹ * x)
  group

private theorem action_proj (S : ShortExactGGroup A B C) {l : B.M.G}
    (hl : ∀ g, C.act g (S.π.toFun l) = S.π.toFun l) (g : G.G) :
    S.π.toFun (B.act g l) = S.π.toFun l :=
  (S.π.map_act g l).trans (hl g)

private noncomputable def boundaryValue (S : ShortExactGGroup A B C) (l : B.M.G)
    (hl : ∀ g, C.act g (S.π.toFun l) = S.π.toFun l) (g : G.G) : A.M.G :=
  Classical.choose (rightFibreExists S (action_proj S hl g))

private theorem boundaryValue_spec (S : ShortExactGGroup A B C) (l : B.M.G)
    (hl : ∀ g, C.act g (S.π.toFun l) = S.π.toFun l) (g : G.G) :
    B.act g l = B.M.mul l (S.ι.toFun (boundaryValue S l hl g)) :=
  Classical.choose_spec (rightFibreExists S (action_proj S hl g))

private noncomputable def boundaryZ (S : ShortExactGGroup A B C) (l : B.M.G)
    (hl : ∀ g, C.act g (S.π.toFun l) = S.π.toFun l) : Z1 A :=
  ⟨boundaryValue S l hl, by
    intro g h
    apply S.ι_inj
    apply leftCancel B.M (z := l)
    rw [← boundaryValue_spec, B.act_mul, boundaryValue_spec S l hl h,
      B.act_op, boundaryValue_spec S l hl g, ← S.ι.map_act, B.M.mul_assoc, ← S.ι.map_mul]⟩

private theorem boundary_spec (S : ShortExactGGroup A B C) (l : B.M.G)
    (hl : ∀ g, C.act g (S.π.toFun l) = S.π.toFun l) (g : G.G) :
    B.act g l = B.M.mul l (S.ι.toFun ((boundaryZ S l hl).1 g)) :=
  boundaryValue_spec S l hl g

private theorem boundary_unique (S : ShortExactGGroup A B C) (l : B.M.G)
    (hl : ∀ g, C.act g (S.π.toFun l) = S.π.toFun l) (a : Z1 A)
    (ha : ∀ g, B.act g l = B.M.mul l (S.ι.toFun (a.1 g))) :
    boundaryZ S l hl = a := by
  apply Subtype.ext
  funext g
  exact S.ι_inj _ _ (leftCancel B.M ((boundary_spec S l hl g).symm.trans (ha g)))

private theorem right_lift_proj (S : ShortExactGGroup A B C) (l : B.M.G) (m : A.M.G) :
    S.π.toFun (B.M.mul l (S.ι.toFun m)) = S.π.toFun l := by
  rw [S.π.map_mul, proj_incl, C.M.mul_one]

private theorem boundary_gauge_spec (S : ShortExactGGroup A B C) {l : B.M.G}
    (hl : ∀ g, C.act g (S.π.toFun l) = S.π.toFun l) (m : A.M.G) (g : G.G) :
    B.act g (B.M.mul l (S.ι.toFun m)) =
      B.M.mul (B.M.mul l (S.ι.toFun m))
        (S.ι.toFun ((gauge A (boundaryZ S l hl) m).1 g)) := by
  rw [B.act_op, boundary_spec S l hl g, ← S.ι.map_act]
  simp only [gauge, S.ι.map_mul, S.ι.map_inv]
  letI := asGroup B.M
  simp only [← mulDef B.M, ← invDef B.M]
  group

private theorem boundary_class (S : ShortExactGGroup A B C) {l l' : B.M.G}
    (hl : ∀ g, C.act g (S.π.toFun l) = S.π.toFun l)
    (hl' : ∀ g, C.act g (S.π.toFun l') = S.π.toFun l')
    (h : S.π.toFun l' = S.π.toFun l) :
    Quot.mk (Cohom1 A) (boundaryZ S l hl) = Quot.mk (Cohom1 A) (boundaryZ S l' hl') := by
  obtain ⟨m, hm⟩ := rightFibreExists S h
  refine (gauge_class A (boundaryZ S l hl) m).trans ?_
  apply congrArg (Quot.mk (Cohom1 A))
  symm
  apply boundary_unique S l' hl'
  intro g
  rw [hm]
  exact boundary_gauge_spec S hl m g

private theorem boundary_fixed (S : ShortExactGGroup A B C) {l : B.M.G}
    (hl : ∀ g, C.act g (S.π.toFun l) = S.π.toFun l) (hf : ∀ g, B.act g l = l) :
    boundaryZ S l hl = trivZ1 A := by
  apply boundary_unique S l hl
  intro g
  simp only [trivZ1, S.ι.map_one, B.M.mul_one, hf]

private theorem lift_fixed_proj (S : ShortExactGGroup A B C) (c : H0 C) (g : G.G) :
    C.act g (S.π.toFun (lift S c.1)) = S.π.toFun (lift S c.1) := by
  rw [lift_spec, c.2]

private noncomputable def deltaZero (S : ShortExactGGroup A B C) (c : H0 C) : H1 A :=
  Quot.mk (Cohom1 A) (boundaryZ S (lift S c.1) (lift_fixed_proj S c))

private theorem deltaZero_from_lift (S : ShortExactGGroup A B C) (c : H0 C)
    (l : B.M.G) (hl : ∀ g, C.act g (S.π.toFun l) = S.π.toFun l)
    (h : S.π.toFun l = c.1) : deltaZero S c = Quot.mk (Cohom1 A) (boundaryZ S l hl) :=
  boundary_class S _ hl (h.trans (lift_spec S c.1).symm)

private theorem fixed_exact (S : ShortExactGGroup A B C) (b : H0 B) :
    S.π.toFun b.1 = C.M.one ↔ ∃ a : H0 A, S.ι.toFun a.1 = b.1 := by
  constructor
  · intro hb
    obtain ⟨a, ha⟩ := (S.exact b.1).mp hb
    refine ⟨⟨a, fun g => S.ι_inj _ _ ?_⟩, ha⟩
    rw [S.ι.map_act, ha, b.2]
  · rintro ⟨a, ha⟩
    rw [← ha, proj_incl]

private theorem deltaZero_fibre (S : ShortExactGGroup A B C) (c₁ c₂ : H0 C) :
    deltaZero S c₁ = deltaZero S c₂ ↔
      ∃ b : H0 B, c₂.1 = C.M.mul (S.π.toFun b.1) c₁.1 := by
  let l₁ := lift S c₁.1
  let l₂ := lift S c₂.1
  have hl₁ := lift_fixed_proj S c₁
  have hl₂ := lift_fixed_proj S c₂
  constructor
  · intro he
    change Quot.mk (Cohom1 A) (boundaryZ S l₁ hl₁) =
      Quot.mk (Cohom1 A) (boundaryZ S l₂ hl₂) at he
    obtain ⟨m, hm⟩ := cohom1_exact A he
    have hd := gauge_eq A hm
    let q := B.M.mul l₁ (S.ι.toFun m)
    have hq (g : G.G) : B.act g q = B.M.mul q (S.ι.toFun ((boundaryZ S l₂ hl₂).1 g)) := by
      rw [← hd]
      exact boundary_gauge_spec S hl₁ m g
    let b := B.M.mul l₂ (B.M.inv q)
    have hb (g : G.G) : B.act g b = b := by
      change B.act g (B.M.mul l₂ (B.M.inv q)) = _
      rw [B.act_op, B.act_inv, boundary_spec S l₂ hl₂ g, hq]
      change _ = B.M.mul l₂ (B.M.inv q)
      letI := asGroup B.M
      simp only [← mulDef B.M, ← invDef B.M]
      group
    refine ⟨⟨b, hb⟩, ?_⟩
    change c₂.1 = C.M.mul (S.π.toFun (B.M.mul l₂ (B.M.inv q))) c₁.1
    rw [S.π.map_mul, S.π.map_inv]
    have hqp : S.π.toFun q = c₁.1 := (right_lift_proj S l₁ m).trans (lift_spec S c₁.1)
    rw [hqp, lift_spec S c₂.1]
    letI := asGroup C.M
    simp only [← mulDef C.M, ← invDef C.M]
    group
  · rintro ⟨b, hb⟩
    let l := B.M.mul b.1 l₁
    have hp : S.π.toFun l = c₂.1 := by
      change S.π.toFun (B.M.mul b.1 l₁) = c₂.1
      rw [S.π.map_mul, lift_spec S c₁.1, ← hb]
    have hl (g : G.G) : C.act g (S.π.toFun l) = S.π.toFun l := by rw [hp, c₂.2]
    have hd : boundaryZ S l hl = boundaryZ S l₁ hl₁ := by
      apply boundary_unique S l hl
      intro g
      change B.act g (B.M.mul b.1 l₁) = B.M.mul (B.M.mul b.1 l₁) _
      rw [B.act_op, b.2, boundary_spec S l₁ hl₁ g, B.M.mul_assoc]
    exact (congrArg (Quot.mk (Cohom1 A)) hd.symm).trans (deltaZero_from_lift S c₂ l hl hp).symm

private theorem deltaZero_base (S : ShortExactGGroup A B C) (c : H0 C) :
    deltaZero S c = baseH1 A ↔ ∃ b : H0 B, S.π.toFun b.1 = c.1 := by
  let o : H0 C := ⟨C.M.one, C.act_id⟩
  have hl (g : G.G) : C.act g (S.π.toFun B.M.one) = S.π.toFun B.M.one := by
    rw [S.π.map_one, C.act_id]
  have h₀ : deltaZero S o = baseH1 A :=
    (deltaZero_from_lift S o B.M.one hl S.π.map_one).trans
      (congrArg (Quot.mk (Cohom1 A)) (boundary_fixed S hl B.act_id))
  rw [← h₀, eq_comm, deltaZero_fibre]
  simp only [o, C.M.mul_one]
  exact exists_congr (fun _ => eq_comm)

private theorem deltaZero_exact (S : ShortExactGGroup A B C) (x : H1 A) :
    mapH1 S.ι x = baseH1 B ↔ ∃ c : H0 C, deltaZero S c = x := by
  constructor
  · induction x using Quot.inductionOn with
    | _ a =>
      intro h
      have h' : Quot.mk (Cohom1 B) (trivZ1 B) = Quot.mk (Cohom1 B) (mapZ1 S.ι a) := h.symm
      obtain ⟨l, hl⟩ := cohom1_exact B h'
      have hL (g : G.G) : B.act g l = B.M.mul l (S.ι.toFun (a.1 g)) := by
        have e := hl g
        change S.ι.toFun (a.1 g) = B.M.mul (B.M.inv l) (B.M.mul B.M.one (B.act g l)) at e
        rw [B.M.one_mul] at e
        rw [e]
        letI := asGroup B.M
        simp only [← mulDef B.M, ← invDef B.M]
        group
      have hP (g : G.G) : C.act g (S.π.toFun l) = S.π.toFun l := by
        rw [← S.π.map_act, hL, right_lift_proj]
      let c : H0 C := ⟨S.π.toFun l, hP⟩
      exact ⟨c, (deltaZero_from_lift S c l hP rfl).trans
        (congrArg (Quot.mk (Cohom1 A)) (boundary_unique S l hP a hL))⟩
  · rintro ⟨c, rfl⟩
    let l := lift S c.1
    have hl := lift_fixed_proj S c
    change Quot.mk (Cohom1 B) (mapZ1 S.ι (boundaryZ S l hl)) =
      Quot.mk (Cohom1 B) (trivZ1 B)
    symm
    apply Quot.sound
    refine ⟨l, fun g => ?_⟩
    change S.ι.toFun ((boundaryZ S l hl).1 g) =
      B.M.mul (B.M.inv l) (B.M.mul B.M.one (B.act g l))
    rw [B.M.one_mul, boundary_spec S l hl g]
    letI := asGroup B.M
    simp only [← mulDef B.M, ← invDef B.M]
    group

private theorem low_exact (S : ShortExactGGroup A B C) (y : H1 B) :
    mapH1 S.π y = baseH1 C ↔ ∃ x : H1 A, mapH1 S.ι x = y := by
  constructor
  · induction y using Quot.inductionOn with
    | _ y =>
      intro h
      change Quot.mk (Cohom1 C) (mapZ1 S.π y) = Quot.mk (Cohom1 C) (trivZ1 C) at h
      obtain ⟨m, hm⟩ := cohom1_exact C h
      let b := lift S m
      let y' := gauge B y b
      have hy' : mapZ1 S.π y' = trivZ1 C := by
        change mapZ1 S.π (gauge B y b) = _
        rw [map_gauge, lift_spec S m]
        exact gauge_eq C hm
      have hk (g : G.G) : S.π.toFun (y'.1 g) = C.M.one :=
        congrArg (fun z : Z1 C => z.1 g) hy'
      let x (g : G.G) := Classical.choose ((S.exact (y'.1 g)).mp (hk g))
      have hx (g : G.G) : S.ι.toFun (x g) = y'.1 g :=
        Classical.choose_spec ((S.exact (y'.1 g)).mp (hk g))
      let a : Z1 A := ⟨x, by
        intro g h
        apply S.ι_inj
        rw [hx, S.ι.map_mul, S.ι.map_act, hx, hx]
        exact y'.2 g h⟩
      have ha : mapZ1 S.ι a = y' := Subtype.ext (funext hx)
      refine ⟨Quot.mk (Cohom1 A) a, ?_⟩
      change Quot.mk (Cohom1 B) (mapZ1 S.ι a) = Quot.mk (Cohom1 B) y
      rw [ha]
      exact (gauge_class B y b).symm
  · rintro ⟨x, rfl⟩
    induction x using Quot.inductionOn with
    | _ a =>
      change Quot.mk (Cohom1 C) (mapZ1 S.π (mapZ1 S.ι a)) =
        Quot.mk (Cohom1 C) (trivZ1 C)
      apply congrArg (Quot.mk (Cohom1 C))
      exact Subtype.ext (funext fun g => proj_incl S (a.1 g))

private def ofGroup (P : Type) [Group P] : Grp where
  G := P
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul_cancel := inv_mul_cancel
  mul_inv_cancel := mul_inv_cancel

private def trivialAction (G M : Grp) : GGroup G where
  M := M
  act := fun _ m => m
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_op := fun _ _ _ => rfl
  act_id := fun _ => rfl
  act_inv := fun _ _ => rfl

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_421357.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G M a
    exact ⟨twisted M a, rfl, fun _ _ => rfl, twistBijection M a, twist_base M a⟩
  · intro G A B C S
    exact ⟨deltaZero S, fixed_exact S, deltaZero_fibre S, deltaZero_base S,
      deltaZero_exact S, low_exact S⟩
  · intro G A B C S hc
    exact ⟨deltaOne S hc, deltaOne_exact S hc⟩
  · let P := Equiv.Perm (Fin 3)
    let K := ofGroup P
    let M := trivialAction K K
    let a : Z1 M := ⟨fun g => g, fun _ _ => rfl⟩
    refine ⟨K, M, a, a, ?_⟩
    intro h
    let p : P := Equiv.swap 0 1
    let q : P := Equiv.swap 1 2
    have e : (p * q) * (p * q) = (p * p) * (q * q) := h p q
    have e₀ := congrArg (fun s : P => s (0 : Fin 3)) e
    change ((p * q) * (p * q)) (0 : Fin 3) = ((p * p) * (q * q)) (0 : Fin 3) at e₀
    revert e₀
    decide
