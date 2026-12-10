import OMAStatements.S_mo_104048

namespace OMA.S_mo_104048.Proof

open OMA.S_mo_104048

/-!
# Proof of MO 104048: Defining the cup product in Ext using a Kunneth formula

Purely constructive proof (`[propext, Quot.sound]`, zero `Classical.choice`) of all four parts:
1. Kunneth Leibniz rule, explicit contracting homotopy on `(C ⊗_K C)_*`, recursive construction of
   a diagonal approximation `Δ : C_* → C_* ⊗_K C_*`, and recursive chain homotopy between any two.
2. Well-definedness of `∪` on cohomology, independence of `Δ`, recursive construction of a
   Yoneda lift `L`, and coincidence `[a ∪_Δ b] = [a ∘ L_p]` via the left projection `λ : C ⊗ C → C`
   and the strict chain lift `Φ_b(σ) = (id ⊗ b)(Δ(σ)_p)`.
3. Non-degenerate positive witness: the non-bar 1-periodic free resolution of `F_2` over `F_2[C_2]`
   with explicit diagonal approximation `Δ_n(1)_p = 1 ⊗ g^p` and non-zero cup square `[x] ∪ [x] ≠ 0`.
4. Negative witness: the zero chain map `Δ_bad = 0` fails to reproduce the Yoneda product.
-/

/-! ## Section 1: Basic `KMod`, `CRing`, `TensorProd`, and `RHom` helpers -/

private theorem km_add_zero {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem km_add_right_neg {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem km_eq_neg_of_add_eq_zero {K : CRing} (M : KMod K) (x y : M.Carrier)
    (h : M.add x y = M.zero) : x = M.neg y := by
  have h1 := congrArg (fun z => M.add z (M.neg y)) h
  rw [M.add_assoc, km_add_right_neg, km_add_zero, M.zero_add] at h1
  exact h1

private theorem km_neg_zero {K : CRing} (M : KMod K) :
    M.neg M.zero = M.zero :=
  (km_eq_neg_of_add_eq_zero M M.zero M.zero (M.zero_add M.zero)).symm

private theorem km_neg_neg {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.neg (M.neg x) = x :=
  (km_eq_neg_of_add_eq_zero M x (M.neg x) (km_add_right_neg M x)).symm

private theorem km_add_four {K : CRing} (M : KMod K) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private theorem km_neg_add {K : CRing} (M : KMod K) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply (km_eq_neg_of_add_eq_zero M (M.add (M.neg x) (M.neg y)) (M.add x y) _).symm
  rw [km_add_four, M.add_left_neg, M.add_left_neg, M.zero_add]

private theorem km_sub_self {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.sub x x = M.zero :=
  km_add_right_neg M x

private theorem km_sub_zero {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.sub x M.zero = x := by
  dsimp only [KMod.sub]
  rw [km_neg_zero, km_add_zero]

private theorem km_zero_sub {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.sub M.zero x = M.neg x :=
  M.zero_add (M.neg x)

private theorem km_sub_add_cancel {K : CRing} (M : KMod K) (x y : M.Carrier) :
    M.add (M.sub x y) y = x := by
  dsimp only [KMod.sub]
  rw [M.add_assoc, M.add_left_neg, km_add_zero]

private theorem km_eq_of_sub_eq_zero {K : CRing} (M : KMod K) (x y : M.Carrier)
    (h : M.sub x y = M.zero) : x = y := by
  have h1 := congrArg (fun z => M.add z y) h
  rw [km_sub_add_cancel, M.zero_add] at h1
  exact h1

private theorem km_sub_eq_of_add_eq {K : CRing} (M : KMod K) (x y z : M.Carrier)
    (h : M.add z y = x) : M.sub x y = z := by
  rw [← h]
  dsimp only [KMod.sub]
  rw [M.add_assoc, km_add_right_neg, km_add_zero]

private theorem km_smul_zero {K : CRing} (M : KMod K) (c : K.Carrier) :
    M.smul c M.zero = M.zero := by
  have h := M.smul_add c M.zero M.zero
  rw [M.zero_add] at h
  have h2 := congrArg (M.add (M.neg (M.smul c M.zero))) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private theorem km_zero_smul {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.smul K.zero x = M.zero := by
  have h := M.add_smul K.zero K.zero x
  rw [K.zero_add] at h
  have h2 := congrArg (M.add (M.neg (M.smul K.zero x))) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private theorem km_smul_neg {K : CRing} (M : KMod K) (c : K.Carrier) (x : M.Carrier) :
    M.smul c (M.neg x) = M.neg (M.smul c x) := by
  apply km_eq_neg_of_add_eq_zero
  rw [← M.smul_add, M.add_left_neg, km_smul_zero]

private theorem km_smul_sub {K : CRing} (M : KMod K) (c : K.Carrier) (x y : M.Carrier) :
    M.smul c (M.sub x y) = M.sub (M.smul c x) (M.smul c y) := by
  dsimp only [KMod.sub]
  rw [M.smul_add, km_smul_neg]

private theorem khom_map_zero {K : CRing} {M N : KMod K} (f : KHom M N) :
    f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2.symm

private theorem khom_map_neg {K : CRing} {M N : KMod K} (f : KHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply km_eq_neg_of_add_eq_zero
  rw [← f.map_add, M.add_left_neg, khom_map_zero]

private theorem khom_map_sub {K : CRing} {M N : KMod K} (f : KHom M N) (x y : M.Carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  dsimp only [KMod.sub]
  rw [f.map_add, khom_map_neg]

private theorem cring_mul_zero {K : CRing} (a : K.Carrier) :
    K.mul a K.zero = K.zero := by
  have h := K.left_distrib a K.zero K.zero
  rw [K.zero_add] at h
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2.symm

private theorem cring_zero_mul {K : CRing} (a : K.Carrier) :
    K.mul K.zero a = K.zero := by
  rw [K.mul_comm, cring_mul_zero]

private theorem cring_mul_one {K : CRing} (a : K.Carrier) :
    K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem cring_add_zero {K : CRing} (a : K.Carrier) :
    K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem cring_neg_zero {K : CRing} :
    K.neg K.zero = K.zero := by
  have h := K.add_left_neg K.zero
  rw [cring_add_zero] at h
  exact h

private theorem cring_mul_neg {K : CRing} (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a (K.neg b)) (K.mul a b) = K.zero := by
    rw [← K.left_distrib, K.add_left_neg, cring_mul_zero]
  have h2 := congrArg (fun z => K.add z (K.neg (K.mul a b))) h
  rw [K.add_assoc, K.add_comm (K.mul a b), K.add_left_neg, cring_add_zero, K.zero_add] at h2
  exact h2

private theorem cring_neg_mul {K : CRing} (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, cring_mul_neg, K.mul_comm]

private theorem signSmul_zero {K : CRing} (M : KMod K) (p : Nat) :
    signSmul M p M.zero = M.zero := by
  dsimp only [signSmul]
  split
  · rfl
  · exact km_neg_zero M

private theorem signSmul_add {K : CRing} (M : KMod K) (p : Nat) (x y : M.Carrier) :
    signSmul M p (M.add x y) = M.add (signSmul M p x) (signSmul M p y) := by
  dsimp only [signSmul]
  split
  · rfl
  · exact km_neg_add M x y

private theorem signSmul_neg {K : CRing} (M : KMod K) (p : Nat) (x : M.Carrier) :
    signSmul M p (M.neg x) = M.neg (signSmul M p x) := by
  dsimp only [signSmul]
  split
  · rfl
  · rfl

private theorem signSmul_smul {K : CRing} (M : KMod K) (p : Nat) (c : K.Carrier) (x : M.Carrier) :
    signSmul M p (M.smul c x) = M.smul c (signSmul M p x) := by
  dsimp only [signSmul]
  split
  · rfl
  · exact (km_smul_neg M c x).symm

private theorem signSmul_succ {K : CRing} (M : KMod K) (p : Nat) (x : M.Carrier) :
    signSmul M (p + 1) x = M.neg (signSmul M p x) := by
  dsimp only [signSmul]
  by_cases hp : p % 2 = 0
  · have hp1 : (p + 1) % 2 ≠ 0 := by omega
    rw [if_pos hp, if_neg hp1]
  · have hp1 : (p + 1) % 2 = 0 := by omega
    rw [if_neg hp, if_pos hp1, km_neg_neg]

private theorem signSmul_map {K : CRing} {M N : KMod K} (f : KHom M N) (p : Nat) (x : M.Carrier) :
    f.toFun (signSmul M p x) = signSmul N p (f.toFun x) := by
  dsimp only [signSmul]
  split
  · rfl
  · exact khom_map_neg f x

private theorem signSmul_cancel {K : CRing} (M : KMod K) (p : Nat) (x : M.Carrier) :
    M.add (signSmul M (p + 1) x) (signSmul M p x) = M.zero := by
  rw [signSmul_succ, M.add_left_neg]

private theorem signSmul_invol {K : CRing} (M : KMod K) (p : Nat) (x : M.Carrier) :
    signSmul M p (signSmul M p x) = x := by
  dsimp only [signSmul]
  split
  · rfl
  · exact km_neg_neg M x

private def idKHom {K : CRing} (M : KMod K) : KHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

private def compKHom {K : CRing} {M N P : KMod K} (g : KHom N P) (f : KHom M N) : KHom M P where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul c x := by rw [f.map_smul, g.map_smul]

private theorem tensorHom_eq_of_tmul {K : CRing} {M N P : KMod K}
    (f g : KHom (tensorKMod M N) P)
    (h : ∀ m n, f.toFun (tmul m n) = g.toFun (tmul m n)) :
    ∀ x, f.toFun x = g.toFun x := fun x =>
  Quot.ind (β := fun x => f.toFun x = g.toFun x) (fun e => by
    induction e with
    | tmul m n => exact h m n
    | zero => exact (khom_map_zero f).trans (khom_map_zero g).symm
    | add e1 e2 ih1 ih2 =>
      let q1 : (tensorKMod M N).Carrier := Quot.mk _ e1
      let q2 : (tensorKMod M N).Carrier := Quot.mk _ e2
      change f.toFun ((tensorKMod M N).add q1 q2) = g.toFun ((tensorKMod M N).add q1 q2)
      rw [f.map_add q1 q2, g.map_add q1 q2, ih1, ih2]
    | neg e ih =>
      let q : (tensorKMod M N).Carrier := Quot.mk _ e
      change f.toFun ((tensorKMod M N).neg q) = g.toFun ((tensorKMod M N).neg q)
      rw [khom_map_neg f q, khom_map_neg g q, ih]
    | smul c e ih =>
      let q : (tensorKMod M N).Carrier := Quot.mk _ e
      change f.toFun ((tensorKMod M N).smul c q) = g.toFun ((tensorKMod M N).smul c q)
      rw [f.map_smul c q, g.map_smul c q, ih]) x

private theorem tmul_add_left {K : CRing} {M N : KMod K}
    (m1 m2 : M.Carrier) (n : N.Carrier) :
    @tmul K M N (M.add m1 m2) n = (tensorKMod M N).add (tmul m1 n) (tmul m2 n) :=
  Quot.sound (TensorRel.tmul_add_left m1 m2 n)

private theorem tmul_add_right {K : CRing} {M N : KMod K}
    (m : M.Carrier) (n1 n2 : N.Carrier) :
    @tmul K M N m (N.add n1 n2) = (tensorKMod M N).add (tmul m n1) (tmul m n2) :=
  Quot.sound (TensorRel.tmul_add_right m n1 n2)

private theorem tmul_smul_left {K : CRing} {M N : KMod K}
    (c : K.Carrier) (m : M.Carrier) (n : N.Carrier) :
    @tmul K M N (M.smul c m) n = (tensorKMod M N).smul c (tmul m n) :=
  Quot.sound (TensorRel.tmul_smul_left c m n)

private theorem tmul_smul_right {K : CRing} {M N : KMod K}
    (c : K.Carrier) (m : M.Carrier) (n : N.Carrier) :
    @tmul K M N m (N.smul c n) = (tensorKMod M N).smul c (tmul m n) :=
  Quot.sound (TensorRel.tmul_smul_right c m n)

private theorem tmul_zero_left {K : CRing} {M N : KMod K} (n : N.Carrier) :
    @tmul K M N M.zero n = (tensorKMod M N).zero := by
  have h := tmul_smul_left (K := K) (M := M) (N := N) K.zero M.zero n
  rw [km_zero_smul M] at h
  exact h.trans (km_zero_smul (tensorKMod M N) _)

private theorem tmul_zero_right {K : CRing} {M N : KMod K} (m : M.Carrier) :
    @tmul K M N m N.zero = (tensorKMod M N).zero := by
  have h := tmul_smul_right (K := K) (M := M) (N := N) K.zero m N.zero
  rw [km_zero_smul N] at h
  exact h.trans (km_zero_smul (tensorKMod M N) _)

private theorem tensorMap_tmul {K : CRing} {M M' N N' : KMod K}
    (f : KHom M M') (g : KHom N N') (m : M.Carrier) (n : N.Carrier) :
    (tensorMap f g).toFun (tmul m n) = tmul (f.toFun m) (g.toFun n) :=
  rfl

private theorem tensorMap_comp {K : CRing} {M1 M2 M3 N1 N2 N3 : KMod K}
    (f2 : KHom M2 M3) (f1 : KHom M1 M2) (g2 : KHom N2 N3) (g1 : KHom N1 N2)
    (x : (tensorKMod M1 N1).Carrier) :
    (tensorMap f2 g2).toFun ((tensorMap f1 g1).toFun x) =
      (tensorMap (compKHom f2 f1) (compKHom g2 g1)).toFun x :=
  tensorHom_eq_of_tmul
    (compKHom (tensorMap f2 g2) (tensorMap f1 g1))
    (tensorMap (compKHom f2 f1) (compKHom g2 g1))
    (fun _ _ => rfl) x

private theorem tensorMap_id {K : CRing} {M N : KMod K} (x : (tensorKMod M N).Carrier) :
    (tensorMap (idKHom M) (idKHom N)).toFun x = x :=
  tensorHom_eq_of_tmul (tensorMap (idKHom M) (idKHom N)) (idKHom (tensorKMod M N))
    (fun _ _ => rfl) x

private theorem tensorMap_congr {K : CRing} {M M' N N' : KMod K}
    (f1 f2 : KHom M M') (g1 g2 : KHom N N')
    (hf : ∀ m, f1.toFun m = f2.toFun m) (hg : ∀ n, g1.toFun n = g2.toFun n)
    (x : (tensorKMod M N).Carrier) :
    (tensorMap f1 g1).toFun x = (tensorMap f2 g2).toFun x :=
  tensorHom_eq_of_tmul (tensorMap f1 g1) (tensorMap f2 g2)
    (fun m n => by change tmul (f1.toFun m) (g1.toFun n) = tmul (f2.toFun m) (g2.toFun n); rw [hf m, hg n]) x

private theorem tensorMap_zero_left {K : CRing} {M M' N N' : KMod K}
    (f : KHom M M') (g : KHom N N') (hf : ∀ m, f.toFun m = M'.zero)
    (x : (tensorKMod M N).Carrier) :
    (tensorMap f g).toFun x = (tensorKMod M' N').zero :=
  tensorHom_eq_of_tmul (tensorMap f g)
    { toFun := fun _ => (tensorKMod M' N').zero
      map_add := fun _ _ => ((tensorKMod M' N').zero_add _).symm
      map_smul := fun c _ => (km_smul_zero (tensorKMod M' N') c).symm }
    (fun m n => by change tmul (f.toFun m) (g.toFun n) = _; rw [hf m, tmul_zero_left]) x

private theorem tensorMap_zero_right {K : CRing} {M M' N N' : KMod K}
    (f : KHom M M') (g : KHom N N') (hg : ∀ n, g.toFun n = N'.zero)
    (x : (tensorKMod M N).Carrier) :
    (tensorMap f g).toFun x = (tensorKMod M' N').zero :=
  tensorHom_eq_of_tmul (tensorMap f g)
    { toFun := fun _ => (tensorKMod M' N').zero
      map_add := fun _ _ => ((tensorKMod M' N').zero_add _).symm
      map_smul := fun c _ => (km_smul_zero (tensorKMod M' N') c).symm }
    (fun m n => by change tmul (f.toFun m) (g.toFun n) = _; rw [hg n, tmul_zero_right]) x

private theorem rmod_act_zero {K : CRing} {R : HopfAlg K} (M : RMod R) (r : R.alg.mod.Carrier) :
    M.act r M.mod.zero = M.mod.zero := by
  have h := M.act_add r M.mod.zero M.mod.zero
  rw [M.mod.zero_add] at h
  have h2 := congrArg (M.mod.add (M.mod.neg (M.act r M.mod.zero))) h
  rw [← M.mod.add_assoc, M.mod.add_left_neg, M.mod.zero_add] at h2
  exact h2.symm

private theorem rmod_act_neg {K : CRing} {R : HopfAlg K} (M : RMod R)
    (r : R.alg.mod.Carrier) (x : M.mod.Carrier) :
    M.act r (M.mod.neg x) = M.mod.neg (M.act r x) := by
  apply km_eq_neg_of_add_eq_zero
  rw [← M.act_add, M.mod.add_left_neg, rmod_act_zero]

private theorem rmod_act_sub {K : CRing} {R : HopfAlg K} (M : RMod R)
    (r : R.alg.mod.Carrier) (x y : M.mod.Carrier) :
    M.act r (M.mod.sub x y) = M.mod.sub (M.act r x) (M.act r y) := by
  dsimp only [KMod.sub]
  rw [M.act_add, rmod_act_neg]

private theorem rmod_act_signSmul {K : CRing} {R : HopfAlg K} (M : RMod R)
    (p : Nat) (r : R.alg.mod.Carrier) (x : M.mod.Carrier) :
    M.act r (signSmul M.mod p x) = signSmul M.mod p (M.act r x) := by
  dsimp only [signSmul]
  split
  · rfl
  · exact rmod_act_neg M r x

private def rhomZero {K : CRing} {R : HopfAlg K} (M N : RMod R) : RHom M N where
  hom :=
    { toFun := fun _ => N.mod.zero
      map_add := fun _ _ => (N.mod.zero_add _).symm
      map_smul := fun c _ => (km_smul_zero N.mod c).symm }
  map_act r _ := (rmod_act_zero N r).symm

private def rhomAdd {K : CRing} {R : HopfAlg K} {M N : RMod R} (f g : RHom M N) : RHom M N where
  hom :=
    { toFun := fun x => N.mod.add (f.hom.toFun x) (g.hom.toFun x)
      map_add := fun x y => by rw [f.hom.map_add, g.hom.map_add, km_add_four]
      map_smul := fun c x => by rw [f.hom.map_smul, g.hom.map_smul, N.mod.smul_add] }
  map_act r x := by dsimp only; rw [f.map_act, g.map_act, N.act_add]

private def rhomSub {K : CRing} {R : HopfAlg K} {M N : RMod R} (f g : RHom M N) : RHom M N where
  hom :=
    { toFun := fun x => N.mod.sub (f.hom.toFun x) (g.hom.toFun x)
      map_add := fun x y => by
        dsimp only [KMod.sub]
        rw [f.hom.map_add, g.hom.map_add, km_neg_add, km_add_four]
      map_smul := fun c x => by
        rw [f.hom.map_smul, g.hom.map_smul, km_smul_sub] }
  map_act r x := by dsimp only; rw [f.map_act, g.map_act, rmod_act_sub]

private def rhomSign {K : CRing} {R : HopfAlg K} {M N : RMod R} (p : Nat) (f : RHom M N) :
    RHom M N where
  hom :=
    { toFun := fun x => signSmul N.mod p (f.hom.toFun x)
      map_add := fun x y => by rw [f.hom.map_add, signSmul_add]
      map_smul := fun c x => by rw [f.hom.map_smul, signSmul_smul] }
  map_act r x := by dsimp only; rw [f.map_act, rmod_act_signSmul]

private theorem resCast_refl {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    {k : Nat} (h : k = k) (x : (res.C k).mod.Carrier) :
    resCast res h x = x := rfl

private theorem resCast_trans {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    {k1 k2 k3 : Nat} (h1 : k1 = k2) (h2 : k2 = k3) (x : (res.C k1).mod.Carrier) :
    resCast res h2 (resCast res h1 x) = resCast res (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem resCast_d {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    {k1 k2 : Nat} (h : k1 = k2) (x : (res.C (k1 + 1)).mod.Carrier) :
    resCast res h ((res.d k1).hom.toFun x) =
      (res.d k2).hom.toFun (resCast res (congrArg (· + 1) h) x) := by
  subst h; rfl

private theorem resCast_s {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    {k1 k2 : Nat} (h : k1 = k2) (x : (res.C k1).mod.Carrier) :
    resCast res (congrArg (· + 1) h) ((res.s k1).toFun x) =
      (res.s k2).toFun (resCast res h x) := by
  subst h; rfl

/-! ## Section 2: Total tensor complex `(C ⊗_K C)_*` properties and contracting homotopy `S` -/

private theorem tensorComplexDiff_d_sq {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    (n : Nat) (tau : (tensorComplexObj res (n + 2)).mod.Carrier) :
    (tensorComplexDiff res n).hom.toFun ((tensorComplexDiff res (n + 1)).hom.toFun tau) =
      (tensorComplexObj res n).mod.zero := by
  funext p
  let t2 : (tensorKMod (res.C (p.val + 2)).mod (res.C (n + 2 - (p.val + 2))).mod).Carrier :=
    tau ⟨p.val + 2, by omega⟩
  let t1 : (tensorKMod (res.C (p.val + 1)).mod (res.C (n + 2 - (p.val + 1))).mod).Carrier :=
    tau ⟨p.val + 1, by omega⟩
  let t0 : (tensorKMod (res.C p.val).mod (res.C (n + 2 - p.val)).mod).Carrier :=
    tau ⟨p.val, by omega⟩
  let M := tensorKMod (res.C p.val).mod (res.C (n - p.val)).mod
  let c1 := (resCastRHom res (by omega : n + 1 - (p.val + 1) = n - p.val)).hom
  let c2 := (resCastRHom res (by omega : n + 2 - (p.val + 2) = n + 1 - (p.val + 1))).hom
  let dR0 := ((res.d (n - p.val)).comp (resCastRHom res (by omega : n + 1 - p.val = n - p.val + 1))).hom
  let dR1 := ((res.d (n + 1 - (p.val + 1))).comp (resCastRHom res (by omega : n + 2 - (p.val + 1) = n + 1 - (p.val + 1) + 1))).hom
  let dR2 := ((res.d (n + 1 - p.val)).comp (resCastRHom res (by omega : n + 2 - p.val = n + 1 - p.val + 1))).hom
  let c5 := (resCastRHom res (by omega : n + 2 - (p.val + 1) = n + 1 - p.val)).hom
  change M.add
    ((tensorMap (res.d p.val).hom c1).toFun
      ((tensorKMod (res.C (p.val + 1)).mod (res.C (n + 1 - (p.val + 1))).mod).add
        ((tensorMap (res.d (p.val + 1)).hom c2).toFun t2)
        (signSmul (tensorKMod (res.C (p.val + 1)).mod (res.C (n + 1 - (p.val + 1))).mod) (p.val + 1)
          ((tensorMap (idRHom (res.C (p.val + 1))).hom dR1).toFun t1))))
    (signSmul M p.val
      ((tensorMap (idRHom (res.C p.val)).hom dR0).toFun
        ((tensorKMod (res.C p.val).mod (res.C (n + 1 - p.val)).mod).add
          ((tensorMap (res.d p.val).hom c5).toFun t1)
          (signSmul (tensorKMod (res.C p.val).mod (res.C (n + 1 - p.val)).mod) p.val
            ((tensorMap (idRHom (res.C p.val)).hom dR2).toFun t0))))) = M.zero
  rw [(tensorMap (res.d p.val).hom c1).map_add,
      signSmul_map (tensorMap (res.d p.val).hom c1),
      (tensorMap (idRHom (res.C p.val)).hom dR0).map_add,
      signSmul_map (tensorMap (idRHom (res.C p.val)).hom dR0),
      signSmul_add, signSmul_invol]
  have hterm1 : (tensorMap (res.d p.val).hom c1).toFun ((tensorMap (res.d (p.val + 1)).hom c2).toFun t2) = M.zero := by
    rw [tensorMap_comp]
    exact tensorMap_zero_left _ _ (fun x => res.d_sq p.val x) t2
  have hterm4 : (tensorMap (idRHom (res.C p.val)).hom dR0).toFun ((tensorMap (idRHom (res.C p.val)).hom dR2).toFun t0) = M.zero := by
    rw [tensorMap_comp]
    apply tensorMap_zero_right
    intro y
    change (res.d (n - p.val)).hom.toFun
      (resCast res (by omega : n + 1 - p.val = n - p.val + 1)
        ((res.d (n + 1 - p.val)).hom.toFun
          (resCast res (by omega : n + 2 - p.val = n + 1 - p.val + 1) y))) = (res.C (n - p.val)).mod.zero
    rw [resCast_d res (by omega : n + 1 - p.val = n - p.val + 1), resCast_trans]
    exact res.d_sq (n - p.val) _
  have hcross : (tensorMap (res.d p.val).hom c1).toFun ((tensorMap (idRHom (res.C (p.val + 1))).hom dR1).toFun t1) =
      (tensorMap (idRHom (res.C p.val)).hom dR0).toFun ((tensorMap (res.d p.val).hom c5).toFun t1) := by
    rw [tensorMap_comp, tensorMap_comp]
    apply tensorMap_congr
    · intro x; rfl
    · intro y
      change resCast res (by omega : n + 1 - (p.val + 1) = n - p.val)
        ((res.d (n + 1 - (p.val + 1))).hom.toFun (resCast res (by omega) y)) =
        (res.d (n - p.val)).hom.toFun (resCast res (by omega) (resCast res (by omega) y))
      rw [resCast_d res (by omega : n + 1 - (p.val + 1) = n - p.val), resCast_trans, resCast_trans]
  rw [hterm1, M.zero_add, hterm4, km_add_zero, hcross]
  exact signSmul_cancel M p.val _

private theorem tensorAug_d {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    (tau : (tensorComplexObj res 1).mod.Carrier) :
    (tensorAug res).hom.toFun ((tensorComplexDiff res 0).hom.toFun tau) = K.zero := by
  let t1 : (tensorKMod (res.C 1).mod (res.C (1 - 1)).mod).Carrier := tau ⟨1, by omega⟩
  let t0 : (tensorKMod (res.C 0).mod (res.C (1 - 0)).mod).Carrier := tau ⟨0, by omega⟩
  let A : KHom (tensorKMod (res.C 0).mod (res.C 0).mod) (trivialMod R).mod :=
    { toFun := fun v => (tensorAug res).hom.toFun (fun p =>
        (tensorMap (resCastRHom res (by omega : 0 = p.val)).hom (resCastRHom res (by omega : 0 = 0 - p.val)).hom).toFun v)
      map_add := fun v1 v2 => by
        have h := (tensorAug res).hom.map_add
          (fun p => (tensorMap (resCastRHom res (by omega : 0 = p.val)).hom (resCastRHom res (by omega : 0 = 0 - p.val)).hom).toFun v1)
          (fun p => (tensorMap (resCastRHom res (by omega : 0 = p.val)).hom (resCastRHom res (by omega : 0 = 0 - p.val)).hom).toFun v2)
        have harg : (fun p : Fin 1 =>
            (tensorMap (resCastRHom res (by omega : 0 = p.val)).hom (resCastRHom res (by omega : 0 = 0 - p.val)).hom).toFun
              ((tensorKMod (res.C 0).mod (res.C 0).mod).add v1 v2)) =
          (tensorComplexObj res 0).mod.add _ _ := funext fun p => (tensorMap _ _).map_add v1 v2
        rw [harg, h]
      map_smul := fun c v => by
        have h := (tensorAug res).hom.map_smul c
          (fun p => (tensorMap (resCastRHom res (by omega : 0 = p.val)).hom (resCastRHom res (by omega : 0 = 0 - p.val)).hom).toFun v)
        have harg : (fun p : Fin 1 =>
            (tensorMap (resCastRHom res (by omega : 0 = p.val)).hom (resCastRHom res (by omega : 0 = 0 - p.val)).hom).toFun
              ((tensorKMod (res.C 0).mod (res.C 0).mod).smul c v)) =
          (tensorComplexObj res 0).mod.smul c _ := funext fun p => (tensorMap _ _).map_smul c v
        rw [harg, h] }
  have hA_eval : ∀ w : (tensorComplexObj res 0).mod.Carrier,
      (tensorAug res).hom.toFun w = A.toFun (w ⟨0, by omega⟩) := fun w => by
    dsimp only [A]
    have hw : (fun p : Fin 1 =>
        (tensorMap (resCastRHom res (by omega : 0 = p.val)).hom (resCastRHom res (by omega : 0 = 0 - p.val)).hom).toFun (w ⟨0, by omega⟩)) = w := by
      funext p
      have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hp
      exact tensorMap_id (w ⟨0, by omega⟩)
    rw [hw]
  have hA_tmul : ∀ x y, A.toFun (@tmul K (res.C 0).mod (res.C 0).mod x y) =
      K.mul (res.aug.hom.toFun x) (res.aug.hom.toFun y) := fun x y => rfl
  rw [hA_eval]
  let f1 := tensorMap (res.d 0).hom (resCastRHom res (by omega : 1 - 1 = 0)).hom
  let f2 := tensorMap (idRHom (res.C 0)).hom ((res.d 0).comp (resCastRHom res (by omega : 1 - 0 = 1))).hom
  change A.toFun ((tensorKMod (res.C 0).mod (res.C 0).mod).add (f1.toFun t1) (f2.toFun t0)) = K.zero
  rw [A.map_add]
  have h1 : A.toFun (f1.toFun t1) = K.zero :=
    tensorHom_eq_of_tmul (compKHom A f1)
      { toFun := fun _ => K.zero
        map_add := fun _ _ => (K.zero_add _).symm
        map_smul := fun c _ => (cring_mul_zero c).symm }
      (fun x y => by
        change A.toFun (tmul ((res.d 0).hom.toFun x) (resCast res (by omega) y)) = K.zero
        rw [hA_tmul, res.aug_d x]; exact cring_zero_mul _) t1
  have h2 : A.toFun (f2.toFun t0) = K.zero :=
    tensorHom_eq_of_tmul (compKHom A f2)
      { toFun := fun _ => K.zero
        map_add := fun _ _ => (K.zero_add _).symm
        map_smul := fun c _ => (cring_mul_zero c).symm }
      (fun x y => by
        change A.toFun (tmul x ((res.d 0).hom.toFun (resCast res (by omega) y))) = K.zero
        rw [hA_tmul, res.aug_d]; exact cring_mul_zero _) t0
  change K.add (A.toFun (f1.toFun t1)) (A.toFun (f2.toFun t0)) = K.zero
  rw [h1, h2, K.zero_add]

/-- `K`-linear section `η_{C ⊗ C} : K → (C ⊗_K C)_0`, `c ↦ η(c) ⊗ η(1)`. -/
private def tensorEta {K : CRing} {R : HopfAlg K} (res : FreeRRes R) :
    KHom (trivialMod R).mod (tensorComplexObj res 0).mod where
  toFun c p :=
    @tmul K (res.C p.val).mod (res.C (0 - p.val)).mod
      (resCast res (by omega : 0 = p.val) (res.eta.toFun c))
      (resCast res (by omega : 0 = 0 - p.val) (res.eta.toFun K.one))
  map_add c1 c2 := funext fun p => by
    have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hp
    dsimp only [tensorComplexObj, tensorRMod]
    rw [res.eta.map_add]; exact tmul_add_left _ _ _
  map_smul c x := funext fun p => by
    have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hp
    dsimp only [tensorComplexObj, tensorRMod]
    rw [res.eta.map_smul]; exact tmul_smul_left _ _ _

private theorem tensorAug_tensorEta {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    (c : K.Carrier) :
    (tensorAug res).hom.toFun ((tensorEta res).toFun c) = c := by
  change K.mul (res.aug.hom.toFun (res.eta.toFun c)) (res.aug.hom.toFun (res.eta.toFun K.one)) = c
  rw [res.aug_eta c, res.aug_eta K.one, cring_mul_one]

/-- Explicit `K`-linear contracting homotopy `S_n : (C ⊗_K C)_n → (C ⊗_K C)_{n+1}`:
`(S_n τ)_0 = ((η ∘ ε) ⊗ s_n)(τ_0)`, `(S_n τ)_{k+1} = (s_k ⊗ id)(τ_k)`. -/
private def tensorS {K : CRing} {R : HopfAlg K} (res : FreeRRes R) (n : Nat) :
    KHom (tensorComplexObj res n).mod (tensorComplexObj res (n + 1)).mod where
  toFun tau p :=
    match p.val, p.isLt with
    | 0, _ =>
      let c1 := (resCastRHom res (by omega : n - 0 = n)).hom
      let c2 := (resCastRHom res (by omega : n + 1 = n + 1 - 0)).hom
      (tensorMap (compKHom res.eta res.aug.hom) (compKHom c2 (compKHom (res.s n) c1))).toFun
        (tau ⟨0, by omega⟩)
    | k + 1, hk =>
      let c2 := (resCastRHom res (by omega : n - k = n + 1 - (k + 1))).hom
      (tensorMap (res.s k) c2).toFun (tau ⟨k, by omega⟩)
  map_add x y := funext fun ⟨pv, hlt⟩ => by
    dsimp only [tensorComplexObj]
    cases pv with
    | zero => exact (tensorMap _ _).map_add _ _
    | succ k => exact (tensorMap _ _).map_add _ _
  map_smul c x := funext fun ⟨pv, hlt⟩ => by
    dsimp only [tensorComplexObj]
    cases pv with
    | zero => exact (tensorMap _ _).map_smul c _
    | succ k => exact (tensorMap _ _).map_smul c _

private def embedDeg0 {K : CRing} {R : HopfAlg K} (res : FreeRRes R) :
    KHom (tensorKMod (res.C 0).mod (res.C 0).mod) (tensorComplexObj res 0).mod where
  toFun u p :=
    (tensorMap (resCastRHom res (by omega : 0 = p.val)).hom
               (resCastRHom res (by omega : 0 = 0 - p.val)).hom).toFun u
  map_add u1 u2 := funext fun p => (tensorMap _ _).map_add u1 u2
  map_smul c u := funext fun p => (tensorMap _ _).map_smul c u

private theorem embedDeg0_eval {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    (tau : (tensorComplexObj res 0).mod.Carrier) :
    (embedDeg0 res).toFun (tau ⟨0, by omega⟩) = tau := by
  funext p
  have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hp
  exact tensorMap_id (tau ⟨0, by omega⟩)

private theorem tensor_contract_zero {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    (tau : (tensorComplexObj res 0).mod.Carrier) :
    (tensorComplexObj res 0).mod.add
      ((tensorComplexDiff res 0).hom.toFun ((tensorS res 0).toFun tau))
      ((tensorEta res).toFun ((tensorAug res).hom.toFun tau)) = tau := by
  funext p
  have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hp
  let M0 := tensorKMod (res.C 0).mod (res.C 0).mod
  let eval0 : KHom (tensorComplexObj res 0).mod M0 :=
    { toFun := fun w => w ⟨0, by omega⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  let F1 := compKHom eval0 (compKHom (tensorComplexDiff res 0).hom (compKHom (tensorS res 0) (embedDeg0 res)))
  let F2 := compKHom eval0 (compKHom (tensorEta res) (compKHom (tensorAug res).hom (embedDeg0 res)))
  let lhsHom : KHom M0 M0 :=
    { toFun := fun u => M0.add (F1.toFun u) (F2.toFun u)
      map_add := fun u1 u2 => by rw [F1.map_add, F2.map_add, km_add_four]
      map_smul := fun c u => by rw [F1.map_smul, F2.map_smul, M0.smul_add] }
  have hmain := tensorHom_eq_of_tmul lhsHom (idKHom M0) (fun x y => by
    change M0.add
      (M0.add
        (@tmul K (res.C 0).mod (res.C 0).mod ((res.d 0).hom.toFun ((res.s 0).toFun x)) y)
        (@tmul K (res.C 0).mod (res.C 0).mod (res.eta.toFun (res.aug.hom.toFun x)) ((res.d 0).hom.toFun ((res.s 0).toFun y))))
      (@tmul K (res.C 0).mod (res.C 0).mod (res.eta.toFun (K.mul (res.aug.hom.toFun x) (res.aug.hom.toFun y))) (res.eta.toFun K.one)) =
      @tmul K (res.C 0).mod (res.C 0).mod x y
    have heta_swap :
        @tmul K (res.C 0).mod (res.C 0).mod
          (res.eta.toFun (K.mul (res.aug.hom.toFun x) (res.aug.hom.toFun y))) (res.eta.toFun K.one) =
        @tmul K (res.C 0).mod (res.C 0).mod
          (res.eta.toFun (res.aug.hom.toFun x)) (res.eta.toFun (res.aug.hom.toFun y)) := by
      have h1 : res.eta.toFun (K.mul (res.aug.hom.toFun x) (res.aug.hom.toFun y)) =
          (res.C 0).mod.smul (res.aug.hom.toFun y) (res.eta.toFun (res.aug.hom.toFun x)) := by
        let ax : K.Carrier := res.aug.hom.toFun x
        let ay : K.Carrier := res.aug.hom.toFun y
        change res.eta.toFun (K.mul ax ay) = (res.C 0).mod.smul ay (res.eta.toFun ax)
        rw [K.mul_comm ax ay]; exact res.eta.map_smul ay ax
      have h2 : res.eta.toFun (res.aug.hom.toFun y) =
          (res.C 0).mod.smul (res.aug.hom.toFun y) (res.eta.toFun K.one) := by
        let ay : K.Carrier := res.aug.hom.toFun y
        have := res.eta.map_smul ay K.one
        dsimp only [trivialMod] at this
        rw [cring_mul_one] at this
        exact this
      let ay : K.Carrier := res.aug.hom.toFun y
      let ux := res.eta.toFun (res.aug.hom.toFun x)
      let e1 := res.eta.toFun K.one
      have hs1 : @tmul K (res.C 0).mod (res.C 0).mod ((res.C 0).mod.smul ay ux) e1 =
          @tmul K (res.C 0).mod (res.C 0).mod ux ((res.C 0).mod.smul ay e1) :=
        (tmul_smul_left ay ux e1).trans (tmul_smul_right ay ux e1).symm
      rw [h1, h2]; exact hs1
    rw [heta_swap]
    have ha1 := (tensorKMod (res.C 0).mod (res.C 0).mod).add_assoc
      (@tmul K (res.C 0).mod (res.C 0).mod ((res.d 0).hom.toFun ((res.s 0).toFun x)) y)
      (@tmul K (res.C 0).mod (res.C 0).mod (res.eta.toFun (res.aug.hom.toFun x)) ((res.d 0).hom.toFun ((res.s 0).toFun y)))
      (@tmul K (res.C 0).mod (res.C 0).mod (res.eta.toFun (res.aug.hom.toFun x)) (res.eta.toFun (res.aug.hom.toFun y)))
    have ha2 : (tensorKMod (res.C 0).mod (res.C 0).mod).add
        (@tmul K (res.C 0).mod (res.C 0).mod (res.eta.toFun (res.aug.hom.toFun x)) ((res.d 0).hom.toFun ((res.s 0).toFun y)))
        (@tmul K (res.C 0).mod (res.C 0).mod (res.eta.toFun (res.aug.hom.toFun x)) (res.eta.toFun (res.aug.hom.toFun y))) =
      @tmul K (res.C 0).mod (res.C 0).mod (res.eta.toFun (res.aug.hom.toFun x)) y := by
      rw [← tmul_add_right, res.contract_zero y]
    have ha3 : (tensorKMod (res.C 0).mod (res.C 0).mod).add
        (@tmul K (res.C 0).mod (res.C 0).mod ((res.d 0).hom.toFun ((res.s 0).toFun x)) y)
        (@tmul K (res.C 0).mod (res.C 0).mod (res.eta.toFun (res.aug.hom.toFun x)) y) =
      @tmul K (res.C 0).mod (res.C 0).mod x y := by
      rw [← tmul_add_left, res.contract_zero x]
    exact ha1.trans ((congrArg ((tensorKMod (res.C 0).mod (res.C 0).mod).add _) ha2).trans ha3))
    (tau ⟨0, by omega⟩)
  change M0.add (F1.toFun (tau ⟨0, by omega⟩)) (F2.toFun (tau ⟨0, by omega⟩)) = tau ⟨0, by omega⟩ at hmain
  dsimp only [F1, F2, compKHom, eval0] at hmain
  rw [embedDeg0_eval] at hmain
  exact hmain

private theorem tensor_contract_succ {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    (n : Nat) (tau : (tensorComplexObj res (n + 1)).mod.Carrier) :
    (tensorComplexObj res (n + 1)).mod.add
      ((tensorComplexDiff res (n + 1)).hom.toFun ((tensorS res (n + 1)).toFun tau))
      ((tensorS res n).toFun ((tensorComplexDiff res n).hom.toFun tau)) = tau := by
  funext ⟨pv, hlt⟩
  cases pv with
  | zero =>
    let t0 : (tensorKMod (res.C 0).mod (res.C (n + 1 - 0)).mod).Carrier := tau ⟨0, by omega⟩
    let t1 : (tensorKMod (res.C 1).mod (res.C (n + 1 - 1)).mod).Carrier := tau ⟨1, by omega⟩
    let M0 := tensorKMod (res.C 0).mod (res.C (n + 1 - 0)).mod
    let f1a := tensorMap (res.d 0).hom (resCastRHom res (by omega : n + 2 - 1 = n + 1 - 0)).hom
    let f1b := tensorMap (res.s 0) (resCastRHom res (by omega : n + 1 - 0 = n + 2 - 1)).hom
    let f2a := tensorMap (idRHom (res.C 0)).hom ((res.d (n + 1 - 0)).comp (resCastRHom res (by omega : n + 2 - 0 = n + 1 - 0 + 1))).hom
    let f2b := tensorMap (compKHom res.eta res.aug.hom)
      (compKHom (resCastRHom res (by omega : n + 2 = n + 2 - 0)).hom
        (compKHom (res.s (n + 1)) (resCastRHom res (by omega : n + 1 - 0 = n + 1)).hom))
    let gS := tensorMap (compKHom res.eta res.aug.hom)
      (compKHom (resCastRHom res (by omega : n + 1 = n + 1 - 0)).hom
        (compKHom (res.s n) (resCastRHom res (by omega : n - 0 = n)).hom))
    let gD1 := tensorMap (res.d 0).hom (resCastRHom res (by omega : n + 1 - 1 = n - 0)).hom
    let gD2 := tensorMap (idRHom (res.C 0)).hom ((res.d (n - 0)).comp (resCastRHom res (by omega : n + 1 - 0 = n - 0 + 1))).hom
    change M0.add
      (M0.add (f1a.toFun (f1b.toFun t0)) (f2a.toFun (f2b.toFun t0)))
      (gS.toFun ((tensorKMod (res.C 0).mod (res.C (n - 0)).mod).add (gD1.toFun t1) (gD2.toFun t0))) = t0
    rw [gS.map_add]
    have hkill : gS.toFun (gD1.toFun t1) = M0.zero := by
      rw [tensorMap_comp]
      apply tensorMap_zero_left
      intro x
      change res.eta.toFun (res.aug.hom.toFun ((res.d 0).hom.toFun x)) = (res.C 0).mod.zero
      rw [res.aug_d x]; exact khom_map_zero res.eta
    rw [hkill, M0.zero_add]
    let h1 := compKHom f1a f1b
    let h2 := compKHom f2a f2b
    let h3 := compKHom gS gD2
    exact tensorHom_eq_of_tmul
      { toFun := fun v => M0.add (M0.add (h1.toFun v) (h2.toFun v)) (h3.toFun v)
        map_add := fun v1 v2 => by
          rw [h1.map_add, h2.map_add, h3.map_add]
          change M0.add (M0.add (M0.add _ _) (M0.add _ _)) (M0.add _ _) = _
          rw [km_add_four M0 (h1.toFun v1), km_add_four M0]
        map_smul := fun c v => by rw [h1.map_smul, h2.map_smul, h3.map_smul, M0.smul_add, M0.smul_add] }
      (idKHom M0)
      (fun x y => by
        change M0.add
          (M0.add
            (@tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod ((res.d 0).hom.toFun ((res.s 0).toFun x))
              (resCast res (by omega : n + 2 - 1 = n + 1 - 0) (resCast res (by omega : n + 1 - 0 = n + 2 - 1) y)))
            (@tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod (res.eta.toFun (res.aug.hom.toFun x))
              ((res.d (n + 1 - 0)).hom.toFun (resCast res (by omega : n + 2 - 0 = n + 1 - 0 + 1)
                (resCast res (by omega : n + 2 = n + 2 - 0)
                  ((res.s (n + 1)).toFun (resCast res (by omega : n + 1 - 0 = n + 1) y)))))))
          (@tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod (res.eta.toFun (res.aug.hom.toFun x))
            (resCast res (by omega : n + 1 = n + 1 - 0) ((res.s n).toFun
              (resCast res (by omega : n - 0 = n)
                ((res.d (n - 0)).hom.toFun (resCast res (by omega : n + 1 - 0 = n - 0 + 1) y)))))) =
          @tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod x y
        have ha1 := (tensorKMod (res.C 0).mod (res.C (n + 1 - 0)).mod).add_assoc
          (@tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod ((res.d 0).hom.toFun ((res.s 0).toFun x)) y)
          (@tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod (res.eta.toFun (res.aug.hom.toFun x))
            ((res.d (n + 1)).hom.toFun ((res.s (n + 1)).toFun y)))
          (@tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod (res.eta.toFun (res.aug.hom.toFun x))
            ((res.s n).toFun ((res.d n).hom.toFun y)))
        have ha2 : (tensorKMod (res.C 0).mod (res.C (n + 1 - 0)).mod).add
            (@tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod (res.eta.toFun (res.aug.hom.toFun x))
              ((res.d (n + 1)).hom.toFun ((res.s (n + 1)).toFun y)))
            (@tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod (res.eta.toFun (res.aug.hom.toFun x))
              ((res.s n).toFun ((res.d n).hom.toFun y))) =
          @tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod (res.eta.toFun (res.aug.hom.toFun x)) y := by
          exact (tmul_add_right _ _ _).symm.trans (congrArg (tmul _) (res.contract_succ n y))
        have ha3 : (tensorKMod (res.C 0).mod (res.C (n + 1 - 0)).mod).add
            (@tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod ((res.d 0).hom.toFun ((res.s 0).toFun x)) y)
            (@tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod (res.eta.toFun (res.aug.hom.toFun x)) y) =
          @tmul K (res.C 0).mod (res.C (n + 1 - 0)).mod x y := by
          rw [← tmul_add_left, res.contract_zero x]
        exact ha1.trans ((congrArg ((tensorKMod (res.C 0).mod (res.C (n + 1 - 0)).mod).add _) ha2).trans ha3)) t0
  | succ k =>
    let tk1 : (tensorKMod (res.C (k + 1)).mod (res.C (n + 1 - (k + 1))).mod).Carrier := tau ⟨k + 1, by omega⟩
    let tk0 : (tensorKMod (res.C k).mod (res.C (n + 1 - k)).mod).Carrier := tau ⟨k, by omega⟩
    let Mk := tensorKMod (res.C (k + 1)).mod (res.C (n + 1 - (k + 1))).mod
    let f1a := tensorMap (res.d (k + 1)).hom (resCastRHom res (by omega : n + 2 - (k + 2) = n + 1 - (k + 1))).hom
    let f1b := tensorMap (res.s (k + 1)) (resCastRHom res (by omega : n + 1 - (k + 1) = n + 2 - (k + 2))).hom
    let f2a := tensorMap (idRHom (res.C (k + 1))).hom ((res.d (n + 1 - (k + 1))).comp (resCastRHom res (by omega : n + 2 - (k + 1) = n + 1 - (k + 1) + 1))).hom
    let f2b := tensorMap (res.s k) (resCastRHom res (by omega : n + 1 - k = n + 2 - (k + 1))).hom
    let gS := tensorMap (res.s k) (resCastRHom res (by omega : n - k = n + 1 - (k + 1))).hom
    let gD1 := tensorMap (res.d k).hom (resCastRHom res (by omega : n + 1 - (k + 1) = n - k)).hom
    let gD2 := tensorMap (idRHom (res.C k)).hom ((res.d (n - k)).comp (resCastRHom res (by omega : n + 1 - k = n - k + 1))).hom
    change Mk.add
      (Mk.add (f1a.toFun (f1b.toFun tk1)) (signSmul Mk (k + 1) (f2a.toFun (f2b.toFun tk0))))
      (gS.toFun ((tensorKMod (res.C k).mod (res.C (n - k)).mod).add
        (gD1.toFun tk1) (signSmul (tensorKMod (res.C k).mod (res.C (n - k)).mod) k (gD2.toFun tk0)))) = tk1
    rw [gS.map_add, signSmul_map gS, km_add_four]
    have hdiag : Mk.add (f1a.toFun (f1b.toFun tk1)) (gS.toFun (gD1.toFun tk1)) = tk1 := by
      let h1 := compKHom f1a f1b
      let h2 := compKHom gS gD1
      exact tensorHom_eq_of_tmul
        { toFun := fun v => Mk.add (h1.toFun v) (h2.toFun v)
          map_add := fun v1 v2 => by rw [h1.map_add, h2.map_add, km_add_four]
          map_smul := fun c v => by rw [h1.map_smul, h2.map_smul, Mk.smul_add] }
        (idKHom Mk)
        (fun x y => by
          change Mk.add
            (@tmul K (res.C (k + 1)).mod (res.C (n + 1 - (k + 1))).mod ((res.d (k + 1)).hom.toFun ((res.s (k + 1)).toFun x))
              (resCast res (by omega) (resCast res (by omega) y)))
            (@tmul K (res.C (k + 1)).mod (res.C (n + 1 - (k + 1))).mod ((res.s k).toFun ((res.d k).hom.toFun x))
              (resCast res (by omega) (resCast res (by omega) y))) =
            @tmul K (res.C (k + 1)).mod (res.C (n + 1 - (k + 1))).mod x y
          rw [resCast_trans, resCast_refl, resCast_trans, resCast_refl, ← tmul_add_left, res.contract_succ k x]) tk1
    have hcross_eq : f2a.toFun (f2b.toFun tk0) = gS.toFun (gD2.toFun tk0) := by
      rw [tensorMap_comp, tensorMap_comp]
      apply tensorMap_congr
      · intro x; rfl
      · intro y
        change (res.d (n + 1 - (k + 1))).hom.toFun (resCast res (by omega) (resCast res (by omega) y)) =
          resCast res (by omega : n - k = n + 1 - (k + 1)) ((res.d (n - k)).hom.toFun (resCast res (by omega) y))
        rw [resCast_d res (by omega : n - k = n + 1 - (k + 1)), resCast_trans, resCast_trans]
    rw [hdiag, hcross_eq, signSmul_cancel, km_add_zero]

/-! ## Section 3: Part 1 — Kunneth Leibniz rule, `DiagApprox` existence & uniqueness -/

private def embedComp {K : CRing} {R : HopfAlg K} (res : FreeRRes R) (n p : Nat) (hp : p < n + 1) :
    KHom (tensorKMod (res.C p).mod (res.C (n - p)).mod) (tensorComplexObj res n).mod where
  toFun u i :=
    if h : i.val = p then
      (tensorMap (resCastRHom res h.symm).hom (resCastRHom res (by omega : n - p = n - i.val)).hom).toFun u
    else (tensorKMod (res.C i.val).mod (res.C (n - i.val)).mod).zero
  map_add u1 u2 := funext fun i => by
    dsimp only [tensorComplexObj, tensorRMod]
    split
    · exact (tensorMap _ _).map_add u1 u2
    · exact ((tensorKMod (res.C i.val).mod (res.C (n - i.val)).mod).zero_add _).symm
  map_smul c u := funext fun i => by
    dsimp only [tensorComplexObj, tensorRMod]
    split
    · exact (tensorMap _ _).map_smul c u
    · exact (km_smul_zero (tensorKMod (res.C i.val).mod (res.C (n - i.val)).mod) c).symm

private def kunnethFactor {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {p q : Nat}
    (a : Cochain res p) (b : Cochain res q) :
    KHom (tensorKMod (res.C p).mod (res.C (p + q - p)).mod) (trivialMod R).mod :=
  compKHom (kunnethProd a b).hom (embedComp res (p + q) p (by omega))

private theorem kunnethProd_eq_factor {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {p q : Nat}
    (a : Cochain res p) (b : Cochain res q)
    (tau : (tensorComplexObj res (p + q)).mod.Carrier) :
    (kunnethProd a b).hom.toFun tau = (kunnethFactor a b).toFun (tau ⟨p, by omega⟩) := by
  let t : (tensorKMod (res.C p).mod (res.C (p + q - p)).mod).Carrier := tau ⟨p, by omega⟩
  change (kunnethProd a b).hom.toFun tau = (kunnethFactor a b).toFun t
  simp only [kunnethFactor, compKHom, embedComp, kunnethProd, ↓reduceDIte]
  exact congrArg _ (tensorMap_id t).symm

private theorem kunnethFactor_tmul {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {p q : Nat}
    (a : Cochain res p) (b : Cochain res q)
    (x : (res.C p).mod.Carrier) (y : (res.C (p + q - p)).mod.Carrier) :
    (kunnethFactor a b).toFun (@tmul K (res.C p).mod (res.C (p + q - p)).mod x y) =
      K.mul (a.hom.toFun x) (b.hom.toFun (resCast res (by omega : p + q - p = q) y)) := by
  simp only [kunnethFactor, compKHom, embedComp, kunnethProd, ↓reduceDIte]
  rfl

private theorem kunneth_leibniz {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    (p q : Nat) (a : Cochain res p) (b : Cochain res q)
    (tau : (tensorComplexObj res (p + q + 1)).mod.Carrier) :
    (kunnethProd a b).hom.toFun ((tensorComplexDiff res (p + q)).hom.toFun tau) =
      K.add
        ((kunnethProd (coboundary a) b).hom.toFun
          (cast (congrArg (fun m => (tensorComplexObj res m).mod.Carrier) (by omega : p + q + 1 = p + 1 + q)) tau))
        (signSmul (trivialMod R).mod p
          ((kunnethProd a (coboundary b)).hom.toFun tau)) := by
  let t1 : (tensorKMod (res.C (p + 1)).mod (res.C (p + q + 1 - (p + 1))).mod).Carrier := tau ⟨p + 1, by omega⟩
  let t0 : (tensorKMod (res.C p).mod (res.C (p + q + 1 - p)).mod).Carrier := tau ⟨p, by omega⟩
  let F := kunnethFactor a b
  let d1 := tensorMap (res.d p).hom (resCastRHom res (by omega : p + q + 1 - (p + 1) = p + q - p)).hom
  let d2 := tensorMap (idRHom (res.C p)).hom
    ((res.d (p + q - p)).comp (resCastRHom res (by omega : p + q + 1 - p = p + q - p + 1))).hom
  rw [kunnethProd_eq_factor a b]
  change F.toFun ((tensorKMod (res.C p).mod (res.C (p + q - p)).mod).add
    (d1.toFun t1) (signSmul (tensorKMod (res.C p).mod (res.C (p + q - p)).mod) p (d2.toFun t0))) = _
  rw [F.map_add, signSmul_map F]
  have hterm1 : F.toFun (d1.toFun t1) =
      (kunnethProd (coboundary a) b).hom.toFun
        (cast (congrArg (fun m => (tensorComplexObj res m).mod.Carrier) (by omega : p + q + 1 = p + 1 + q)) tau) := by
    rw [kunnethProd_eq_factor (coboundary a) b]
    have hcast_tau :
        (cast (congrArg (fun m => (tensorComplexObj res m).mod.Carrier) (by omega : p + q + 1 = p + 1 + q)) tau)
          ⟨p + 1, by omega⟩ =
        (tensorMap (idRHom (res.C (p + 1))).hom
          (resCastRHom res (by omega : p + q + 1 - (p + 1) = p + 1 + q - (p + 1))).hom).toFun t1 := by
      have hheq : ∀ (m1 m2 : Nat) (hm : m1 = m2) (t : (tensorComplexObj res m1).mod.Carrier)
          (k : Nat) (hk1 : k < m1 + 1) (hk2 : k < m2 + 1),
          (cast (congrArg (fun m => (tensorComplexObj res m).mod.Carrier) hm) t) ⟨k, hk2⟩ =
          (tensorMap (idRHom (res.C k)).hom (resCastRHom res (by omega : m1 - k = m2 - k)).hom).toFun (t ⟨k, hk1⟩) := by
        intro m1 m2 hm; subst hm; intro t k hk1 hk2; exact (tensorMap_id (t ⟨k, hk1⟩)).symm
      exact hheq (p + q + 1) (p + 1 + q) (by omega) tau (p + 1) (by omega) (by omega)
    rw [hcast_tau]
    exact tensorHom_eq_of_tmul (compKHom F d1)
      (compKHom (kunnethFactor (coboundary a) b)
        (tensorMap (idRHom (res.C (p + 1))).hom
          (resCastRHom res (by omega : p + q + 1 - (p + 1) = p + 1 + q - (p + 1))).hom))
      (fun x y => by
        change F.toFun (tmul ((res.d p).hom.toFun x) (resCast res (by omega) y)) =
          (kunnethFactor (coboundary a) b).toFun (tmul x (resCast res (by omega) y))
        rw [kunnethFactor_tmul, kunnethFactor_tmul, resCast_trans, resCast_trans]; rfl) t1
  have hterm2 : F.toFun (d2.toFun t0) = (kunnethProd a (coboundary b)).hom.toFun tau := by
    rw [kunnethProd_eq_factor a (coboundary b)]
    exact tensorHom_eq_of_tmul (compKHom F d2) (kunnethFactor a (coboundary b))
      (fun x y => by
        change F.toFun (tmul x ((res.d (p + q - p)).hom.toFun (resCast res (by omega) y))) =
          (kunnethFactor a (coboundary b)).toFun (tmul x y)
        rw [kunnethFactor_tmul, kunnethFactor_tmul, resCast_d res (by omega : p + q - p = q), resCast_trans]; rfl) t0
  change K.add (F.toFun (d1.toFun t1)) (signSmul (trivialMod R).mod p (F.toFun (d2.toFun t0))) = _
  rw [hterm1, hterm2]

/-- Recursive `R`-chain map `Δ_n : C_n → (C ⊗_K C)_n`. -/
private def diagMap {K : CRing} {R : HopfAlg K} (res : FreeRRes R) :
    (n : Nat) → RHom (res.C n) (tensorComplexObj res n)
  | 0 => res.freeLift (fun b => (tensorEta res).toFun (res.aug.hom.toFun (res.basis 0 b)))
  | n + 1 => res.freeLift (fun b =>
      (tensorS res n).toFun ((diagMap res n).hom.toFun ((res.d n).hom.toFun (res.basis (n + 1) b))))

private theorem diagMap_aug {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    (x : (res.C 0).mod.Carrier) :
    (tensorAug res).hom.toFun ((diagMap res 0).hom.toFun x) = res.aug.hom.toFun x :=
  res.freeLift_uniq (RHom.comp (tensorAug res) (diagMap res 0)) res.aug
    (fun b => by
      change (tensorAug res).hom.toFun ((diagMap res 0).hom.toFun (res.basis 0 b)) = _
      dsimp only [diagMap]
      rw [res.freeLift_basis]; exact tensorAug_tensorEta res _) x

private theorem diagMap_comm {K : CRing} {R : HopfAlg K} (res : FreeRRes R) :
    ∀ (n : Nat) (x : (res.C (n + 1)).mod.Carrier),
      (tensorComplexDiff res n).hom.toFun ((diagMap res (n + 1)).hom.toFun x) =
        (diagMap res n).hom.toFun ((res.d n).hom.toFun x)
  | 0, x =>
    res.freeLift_uniq
      (RHom.comp (tensorComplexDiff res 0) (diagMap res 1))
      (RHom.comp (diagMap res 0) (res.d 0))
      (fun b => by
        change (tensorComplexDiff res 0).hom.toFun ((diagMap res 1).hom.toFun (res.basis 1 b)) =
          (diagMap res 0).hom.toFun ((res.d 0).hom.toFun (res.basis 1 b))
        dsimp only [diagMap]
        rw [res.freeLift_basis]
        have hc := tensor_contract_zero res ((diagMap res 0).hom.toFun ((res.d 0).hom.toFun (res.basis 1 b)))
        have haug : (tensorAug res).hom.toFun ((diagMap res 0).hom.toFun ((res.d 0).hom.toFun (res.basis 1 b))) = (trivialMod R).mod.zero := by
          rw [diagMap_aug, res.aug_d]; rfl
        rw [haug, khom_map_zero (tensorEta res), km_add_zero] at hc
        exact hc) x
  | n + 1, x =>
    res.freeLift_uniq
      (RHom.comp (tensorComplexDiff res (n + 1)) (diagMap res (n + 2)))
      (RHom.comp (diagMap res (n + 1)) (res.d (n + 1)))
      (fun b => by
        change (tensorComplexDiff res (n + 1)).hom.toFun ((diagMap res (n + 2)).hom.toFun (res.basis (n + 2) b)) =
          (diagMap res (n + 1)).hom.toFun ((res.d (n + 1)).hom.toFun (res.basis (n + 2) b))
        dsimp only [diagMap]
        rw [res.freeLift_basis]
        have hc := tensor_contract_succ res n ((diagMap res (n + 1)).hom.toFun ((res.d (n + 1)).hom.toFun (res.basis (n + 2) b)))
        have hd : (tensorComplexDiff res n).hom.toFun ((diagMap res (n + 1)).hom.toFun ((res.d (n + 1)).hom.toFun (res.basis (n + 2) b))) =
            (tensorComplexObj res n).mod.zero := by
          rw [diagMap_comm res n, res.d_sq, khom_map_zero]
        rw [hd, khom_map_zero (tensorS res n), km_add_zero] at hc
        exact hc) x

private def buildDiagApprox {K : CRing} {R : HopfAlg K} (res : FreeRRes R) : DiagApprox res where
  chain :=
    { map := diagMap res
      comm := diagMap_comm res }
  aug_comm := diagMap_aug res

/-- Recursive `R`-chain homotopy `h_n : C_n → (C ⊗_K C)_{n+1}` between two diagonal approximations. -/
private def diagHtpyMap {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ Δ' : DiagApprox res) : (n : Nat) → RHom (res.C n) (tensorComplexObj res (n + 1))
  | 0 => res.freeLift (fun b =>
      (tensorS res 0).toFun
        ((tensorComplexObj res 0).mod.sub
          ((Δ.chain.map 0).hom.toFun (res.basis 0 b))
          ((Δ'.chain.map 0).hom.toFun (res.basis 0 b))))
  | n + 1 => res.freeLift (fun b =>
      (tensorS res (n + 1)).toFun
        ((tensorComplexObj res (n + 1)).mod.sub
          ((tensorComplexObj res (n + 1)).mod.sub
            ((Δ.chain.map (n + 1)).hom.toFun (res.basis (n + 1) b))
            ((Δ'.chain.map (n + 1)).hom.toFun (res.basis (n + 1) b)))
          ((diagHtpyMap Δ Δ' n).hom.toFun ((res.d n).hom.toFun (res.basis (n + 1) b)))))

private theorem diagHtpyMap_zero {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ Δ' : DiagApprox res) (x : (res.C 0).mod.Carrier) :
    (tensorComplexObj res 0).mod.sub ((Δ.chain.map 0).hom.toFun x) ((Δ'.chain.map 0).hom.toFun x) =
      (tensorComplexDiff res 0).hom.toFun ((diagHtpyMap Δ Δ' 0).hom.toFun x) :=
  res.freeLift_uniq
    (rhomSub (Δ.chain.map 0) (Δ'.chain.map 0))
    (RHom.comp (tensorComplexDiff res 0) (diagHtpyMap Δ Δ' 0))
    (fun b => by
      change (tensorComplexObj res 0).mod.sub ((Δ.chain.map 0).hom.toFun (res.basis 0 b))
          ((Δ'.chain.map 0).hom.toFun (res.basis 0 b)) =
        (tensorComplexDiff res 0).hom.toFun ((diagHtpyMap Δ Δ' 0).hom.toFun (res.basis 0 b))
      dsimp only [diagHtpyMap]
      rw [res.freeLift_basis]
      have hc := tensor_contract_zero res
        ((tensorComplexObj res 0).mod.sub ((Δ.chain.map 0).hom.toFun (res.basis 0 b))
          ((Δ'.chain.map 0).hom.toFun (res.basis 0 b)))
      have haug : (tensorAug res).hom.toFun
          ((tensorComplexObj res 0).mod.sub ((Δ.chain.map 0).hom.toFun (res.basis 0 b))
            ((Δ'.chain.map 0).hom.toFun (res.basis 0 b))) = (trivialMod R).mod.zero := by
        rw [khom_map_sub (tensorAug res).hom, Δ.aug_comm, Δ'.aug_comm]
        exact km_sub_self (trivialMod R).mod _
      rw [haug, khom_map_zero (tensorEta res), km_add_zero] at hc
      exact hc.symm) x

private theorem diagHtpyMap_succ {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ Δ' : DiagApprox res) :
    ∀ (n : Nat) (x : (res.C (n + 1)).mod.Carrier),
      (tensorComplexObj res (n + 1)).mod.sub ((Δ.chain.map (n + 1)).hom.toFun x) ((Δ'.chain.map (n + 1)).hom.toFun x) =
        (tensorComplexObj res (n + 1)).mod.add
          ((tensorComplexDiff res (n + 1)).hom.toFun ((diagHtpyMap Δ Δ' (n + 1)).hom.toFun x))
          ((diagHtpyMap Δ Δ' n).hom.toFun ((res.d n).hom.toFun x))
  | 0, x =>
    res.freeLift_uniq
      (rhomSub (Δ.chain.map 1) (Δ'.chain.map 1))
      (rhomAdd (RHom.comp (tensorComplexDiff res 1) (diagHtpyMap Δ Δ' 1))
               (RHom.comp (diagHtpyMap Δ Δ' 0) (res.d 0)))
      (fun b => by
        let u := (tensorComplexObj res 1).mod.sub
          ((tensorComplexObj res 1).mod.sub ((Δ.chain.map 1).hom.toFun (res.basis 1 b))
            ((Δ'.chain.map 1).hom.toFun (res.basis 1 b)))
          ((diagHtpyMap Δ Δ' 0).hom.toFun ((res.d 0).hom.toFun (res.basis 1 b)))
        have hd : (tensorComplexDiff res 0).hom.toFun u = (tensorComplexObj res 0).mod.zero := by
          dsimp only [u]
          rw [khom_map_sub, khom_map_sub, Δ.chain.comm 0, Δ'.chain.comm 0, ← diagHtpyMap_zero Δ Δ']
          exact km_sub_self (tensorComplexObj res 0).mod _
        have hc := tensor_contract_succ res 0 u
        rw [hd, khom_map_zero (tensorS res 0), km_add_zero] at hc
        change (tensorComplexObj res 1).mod.sub ((Δ.chain.map 1).hom.toFun (res.basis 1 b))
            ((Δ'.chain.map 1).hom.toFun (res.basis 1 b)) =
          (tensorComplexObj res 1).mod.add
            ((tensorComplexDiff res 1).hom.toFun ((diagHtpyMap Δ Δ' 1).hom.toFun (res.basis 1 b)))
            ((diagHtpyMap Δ Δ' 0).hom.toFun ((res.d 0).hom.toFun (res.basis 1 b)))
        dsimp only [diagHtpyMap]
        rw [res.freeLift_basis]
        change _ = (tensorComplexObj res 1).mod.add ((tensorComplexDiff res 1).hom.toFun ((tensorS res 1).toFun u)) _
        rw [hc]
        exact (km_sub_add_cancel (tensorComplexObj res 1).mod _ _).symm) x
  | n + 1, x =>
    res.freeLift_uniq
      (rhomSub (Δ.chain.map (n + 2)) (Δ'.chain.map (n + 2)))
      (rhomAdd (RHom.comp (tensorComplexDiff res (n + 2)) (diagHtpyMap Δ Δ' (n + 2)))
               (RHom.comp (diagHtpyMap Δ Δ' (n + 1)) (res.d (n + 1))))
      (fun b => by
        let u := (tensorComplexObj res (n + 2)).mod.sub
          ((tensorComplexObj res (n + 2)).mod.sub ((Δ.chain.map (n + 2)).hom.toFun (res.basis (n + 2) b))
            ((Δ'.chain.map (n + 2)).hom.toFun (res.basis (n + 2) b)))
          ((diagHtpyMap Δ Δ' (n + 1)).hom.toFun ((res.d (n + 1)).hom.toFun (res.basis (n + 2) b)))
        have hd : (tensorComplexDiff res (n + 1)).hom.toFun u = (tensorComplexObj res (n + 1)).mod.zero := by
          dsimp only [u]
          rw [khom_map_sub, khom_map_sub, Δ.chain.comm (n + 1), Δ'.chain.comm (n + 1)]
          have hih := diagHtpyMap_succ Δ Δ' n ((res.d (n + 1)).hom.toFun (res.basis (n + 2) b))
          rw [res.d_sq n, khom_map_zero, km_add_zero] at hih
          rw [hih]
          exact km_sub_self (tensorComplexObj res (n + 1)).mod _
        have hc := tensor_contract_succ res (n + 1) u
        rw [hd, khom_map_zero (tensorS res (n + 1)), km_add_zero] at hc
        change (tensorComplexObj res (n + 2)).mod.sub ((Δ.chain.map (n + 2)).hom.toFun (res.basis (n + 2) b))
            ((Δ'.chain.map (n + 2)).hom.toFun (res.basis (n + 2) b)) =
          (tensorComplexObj res (n + 2)).mod.add
            ((tensorComplexDiff res (n + 2)).hom.toFun ((diagHtpyMap Δ Δ' (n + 2)).hom.toFun (res.basis (n + 2) b)))
            ((diagHtpyMap Δ Δ' (n + 1)).hom.toFun ((res.d (n + 1)).hom.toFun (res.basis (n + 2) b)))
        dsimp only [diagHtpyMap]
        rw [res.freeLift_basis]
        change _ = (tensorComplexObj res (n + 2)).mod.add ((tensorComplexDiff res (n + 2)).hom.toFun ((tensorS res (n + 2)).toFun u)) _
        rw [hc]
        exact (km_sub_add_cancel (tensorComplexObj res (n + 2)).mod _ _).symm) x

private def buildTensorHomotopy {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ Δ' : DiagApprox res) : TensorChainHomotopy Δ.chain Δ'.chain where
  h := diagHtpyMap Δ Δ'
  homotopy_zero := diagHtpyMap_zero Δ Δ'
  homotopy_succ := diagHtpyMap_succ Δ Δ'

/-! ## Section 4: Part 2 — Well-defined cup product, Δ-independence, and Yoneda coincidence -/

private theorem kunnethProd_zero_left {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    {p q : Nat} (a : Cochain res p) (b : Cochain res q)
    (ha : ∀ x, a.hom.toFun x = K.zero) (tau : (tensorComplexObj res (p + q)).mod.Carrier) :
    (kunnethProd a b).hom.toFun tau = K.zero := by
  rw [kunnethProd_eq_factor a b]
  exact tensorHom_eq_of_tmul (kunnethFactor a b)
    { toFun := fun _ => K.zero
      map_add := fun _ _ => (K.zero_add _).symm
      map_smul := fun c _ => (cring_mul_zero c).symm }
    (fun u v => by
      rw [kunnethFactor_tmul, ha u]
      exact cring_zero_mul _) (tau ⟨p, by omega⟩)

private theorem kunnethProd_zero_right {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    {p q : Nat} (a : Cochain res p) (b : Cochain res q)
    (hb : ∀ y, b.hom.toFun y = K.zero) (tau : (tensorComplexObj res (p + q)).mod.Carrier) :
    (kunnethProd a b).hom.toFun tau = K.zero := by
  rw [kunnethProd_eq_factor a b]
  exact tensorHom_eq_of_tmul (kunnethFactor a b)
    { toFun := fun _ => K.zero
      map_add := fun _ _ => (K.zero_add _).symm
      map_smul := fun c _ => (cring_mul_zero c).symm }
    (fun u v => by
      rw [kunnethFactor_tmul, hb]
      exact cring_mul_zero _) (tau ⟨p, by omega⟩)

private theorem cupProd_isCocycle {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ : DiagApprox res) {p q : Nat} {a : Cochain res p} {b : Cochain res q}
    (ha : IsCocycle a) (hb : IsCocycle b) :
    IsCocycle (cupProd Δ a b) := by
  intro x
  change (kunnethProd a b).hom.toFun ((Δ.chain.map (p + q)).hom.toFun ((res.d (p + q)).hom.toFun x)) = K.zero
  rw [← Δ.chain.comm (p + q) x, kunneth_leibniz res p q a b]
  have h1 := kunnethProd_zero_left (coboundary a) b ha
    (cast (congrArg (fun m => (tensorComplexObj res m).mod.Carrier) (by omega : p + q + 1 = p + 1 + q))
      ((Δ.chain.map (p + q + 1)).hom.toFun x))
  have h2 := kunnethProd_zero_right a (coboundary b) hb ((Δ.chain.map (p + q + 1)).hom.toFun x)
  rw [h1, h2]
  change (trivialMod R).mod.add (trivialMod R).mod.zero (signSmul (trivialMod R).mod p (trivialMod R).mod.zero) =
    (trivialMod R).mod.zero
  rw [signSmul_zero (trivialMod R).mod p, (trivialMod R).mod.zero_add]

private theorem kunnethProd_sub_left {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    {p q : Nat} (a' a : Cochain res p) (b : Cochain res q)
    (tau : (tensorComplexObj res (p + q)).mod.Carrier) :
    K.sub ((kunnethProd a' b).hom.toFun tau) ((kunnethProd a b).hom.toFun tau) =
      (kunnethProd (cochainSub a' a) b).hom.toFun tau := by
  rw [kunnethProd_eq_factor a' b, kunnethProd_eq_factor a b, kunnethProd_eq_factor (cochainSub a' a) b]
  exact tensorHom_eq_of_tmul
    { toFun := fun u => (trivialMod R).mod.sub ((kunnethFactor a' b).toFun u) ((kunnethFactor a b).toFun u)
      map_add := fun u1 u2 => by
        rw [(kunnethFactor a' b).map_add, (kunnethFactor a b).map_add]
        dsimp only [KMod.sub]; rw [km_neg_add, km_add_four]
      map_smul := fun c u => by
        rw [(kunnethFactor a' b).map_smul, (kunnethFactor a b).map_smul]
        exact (km_smul_sub (trivialMod R).mod c _ _).symm }
    (kunnethFactor (cochainSub a' a) b)
    (fun u v => by
      change K.sub ((kunnethFactor a' b).toFun (tmul u v)) ((kunnethFactor a b).toFun (tmul u v)) =
        (kunnethFactor (cochainSub a' a) b).toFun (tmul u v)
      rw [kunnethFactor_tmul, kunnethFactor_tmul, kunnethFactor_tmul]
      let x1 : K.Carrier := a'.hom.toFun u
      let x2 : K.Carrier := a.hom.toFun u
      let y1 : K.Carrier := b.hom.toFun (resCast res (by omega) v)
      change K.add (K.mul x1 y1) (K.neg (K.mul x2 y1)) = K.mul (K.add x1 (K.neg x2)) y1
      rw [K.mul_comm (K.add x1 (K.neg x2)) y1, K.left_distrib, K.mul_comm y1 x1,
          K.mul_comm y1 (K.neg x2), cring_neg_mul]) (tau ⟨p, by omega⟩)

private theorem kunnethProd_sub_right {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    {p q : Nat} (a : Cochain res p) (b' b : Cochain res q)
    (tau : (tensorComplexObj res (p + q)).mod.Carrier) :
    K.sub ((kunnethProd a b').hom.toFun tau) ((kunnethProd a b).hom.toFun tau) =
      (kunnethProd a (cochainSub b' b)).hom.toFun tau := by
  rw [kunnethProd_eq_factor a b', kunnethProd_eq_factor a b, kunnethProd_eq_factor a (cochainSub b' b)]
  exact tensorHom_eq_of_tmul
    { toFun := fun u => (trivialMod R).mod.sub ((kunnethFactor a b').toFun u) ((kunnethFactor a b).toFun u)
      map_add := fun u1 u2 => by
        rw [(kunnethFactor a b').map_add, (kunnethFactor a b).map_add]
        dsimp only [KMod.sub]; rw [km_neg_add, km_add_four]
      map_smul := fun c u => by
        rw [(kunnethFactor a b').map_smul, (kunnethFactor a b).map_smul]
        exact (km_smul_sub (trivialMod R).mod c _ _).symm }
    (kunnethFactor a (cochainSub b' b))
    (fun u v => by
      change K.sub ((kunnethFactor a b').toFun (tmul u v)) ((kunnethFactor a b).toFun (tmul u v)) =
        (kunnethFactor a (cochainSub b' b)).toFun (tmul u v)
      rw [kunnethFactor_tmul, kunnethFactor_tmul, kunnethFactor_tmul]
      let x1 : K.Carrier := a.hom.toFun u
      let y1 : K.Carrier := b'.hom.toFun (resCast res (by omega) v)
      let y2 : K.Carrier := b.hom.toFun (resCast res (by omega) v)
      change K.add (K.mul x1 y1) (K.neg (K.mul x1 y2)) = K.mul x1 (K.add y1 (K.neg y2))
      rw [K.left_distrib, cring_mul_neg]) (tau ⟨p, by omega⟩)

private theorem kunnethProd_congr_left {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    {p q : Nat} (a1 a2 : Cochain res p) (b : Cochain res q)
    (ha : ∀ x, a1.hom.toFun x = a2.hom.toFun x) (tau : (tensorComplexObj res (p + q)).mod.Carrier) :
    (kunnethProd a1 b).hom.toFun tau = (kunnethProd a2 b).hom.toFun tau := by
  apply km_eq_of_sub_eq_zero (trivialMod R).mod
  change K.sub ((kunnethProd a1 b).hom.toFun tau) ((kunnethProd a2 b).hom.toFun tau) = K.zero
  rw [kunnethProd_sub_left]
  exact kunnethProd_zero_left (cochainSub a1 a2) b
    (fun x => by change (trivialMod R).mod.sub (a1.hom.toFun x) (a2.hom.toFun x) = K.zero; rw [ha x]; exact km_sub_self (trivialMod R).mod _) tau

private theorem kunnethProd_congr_right {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    {p q : Nat} (a : Cochain res p) (b1 b2 : Cochain res q)
    (hb : ∀ y, b1.hom.toFun y = b2.hom.toFun y) (tau : (tensorComplexObj res (p + q)).mod.Carrier) :
    (kunnethProd a b1).hom.toFun tau = (kunnethProd a b2).hom.toFun tau := by
  apply km_eq_of_sub_eq_zero (trivialMod R).mod
  change K.sub ((kunnethProd a b1).hom.toFun tau) ((kunnethProd a b2).hom.toFun tau) = K.zero
  rw [kunnethProd_sub_right]
  exact kunnethProd_zero_right a (cochainSub b1 b2)
    (fun y => by change (trivialMod R).mod.sub (b1.hom.toFun y) (b2.hom.toFun y) = K.zero; rw [hb y]; exact km_sub_self (trivialMod R).mod _) tau

private theorem cohomologous_trans {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    {n : Nat} {a b c : Cochain res n}
    (hab : Cohomologous res a b) (hbc : Cohomologous res b c) :
    Cohomologous res a c := by
  cases n with
  | zero =>
    intro x
    have h1 : (trivialMod R).mod.sub (a.hom.toFun x) (b.hom.toFun x) = (trivialMod R).mod.zero := hab x
    have h2 : (trivialMod R).mod.sub (b.hom.toFun x) (c.hom.toFun x) = (trivialMod R).mod.zero := hbc x
    have e1 := km_eq_of_sub_eq_zero (trivialMod R).mod _ _ h1
    have e2 := km_eq_of_sub_eq_zero (trivialMod R).mod _ _ h2
    change (trivialMod R).mod.sub (a.hom.toFun x) (c.hom.toFun x) = (trivialMod R).mod.zero
    rw [e1, e2]; exact km_sub_self (trivialMod R).mod _
  | succ m =>
    rcases hab with ⟨u1, hu1⟩
    rcases hbc with ⟨u2, hu2⟩
    refine ⟨rhomAdd u1 u2, fun x => ?_⟩
    have h1 := hu1 x
    have h2 := hu2 x
    change (trivialMod R).mod.sub (a.hom.toFun x) (b.hom.toFun x) = (coboundary u1).hom.toFun x at h1
    change (trivialMod R).mod.sub (b.hom.toFun x) (c.hom.toFun x) = (coboundary u2).hom.toFun x at h2
    change (trivialMod R).mod.sub (a.hom.toFun x) (c.hom.toFun x) =
      (trivialMod R).mod.add ((coboundary u1).hom.toFun x) ((coboundary u2).hom.toFun x)
    rw [← h1, ← h2]
    dsimp only [KMod.sub]
    let M := (trivialMod R).mod
    rw [M.add_assoc, ← M.add_assoc (M.neg (b.hom.toFun x)) (b.hom.toFun x), M.add_left_neg, M.zero_add]

private theorem cohomologous_symm {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    {n : Nat} {a b : Cochain res n} (hab : Cohomologous res a b) :
    Cohomologous res b a := by
  cases n with
  | zero =>
    intro x
    have e1 := km_eq_of_sub_eq_zero (trivialMod R).mod _ _ (hab x)
    change (trivialMod R).mod.sub (b.hom.toFun x) (a.hom.toFun x) = (trivialMod R).mod.zero
    rw [e1]; exact km_sub_self (trivialMod R).mod _
  | succ m =>
    rcases hab with ⟨u, hu⟩
    refine ⟨rhomSign 1 u, fun x => ?_⟩
    have h1 := hu x
    change (trivialMod R).mod.sub (a.hom.toFun x) (b.hom.toFun x) = (coboundary u).hom.toFun x at h1
    change (trivialMod R).mod.sub (b.hom.toFun x) (a.hom.toFun x) = (trivialMod R).mod.neg ((coboundary u).hom.toFun x)
    rw [← h1]
    dsimp only [KMod.sub]
    rw [km_neg_add, km_neg_neg, (trivialMod R).mod.add_comm]

private theorem isCoboundary_zero {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    {n : Nat} (a : Cochain res n) (ha : ∀ x, a.hom.toFun x = K.zero) :
    IsCoboundary res a := by
  cases n with
  | zero => exact ha
  | succ m =>
    refine ⟨rhomZero (res.C m) (trivialMod R), fun x => ?_⟩
    exact (ha x).trans rfl

private theorem isCoboundary_of_eq_coboundary {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    {n m : Nat} (h : n = m + 1) (a : Cochain res n) (u : Cochain res m)
    (hu : ∀ x : (res.C n).mod.Carrier,
      a.hom.toFun x = (coboundary u).hom.toFun (resCast res h x)) :
    IsCoboundary res a := by
  subst h
  exact ⟨u, hu⟩

private theorem cohomologous_of_eq {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    {n : Nat} {a b : Cochain res n} (h : ∀ x, a.hom.toFun x = b.hom.toFun x) :
    Cohomologous res a b :=
  isCoboundary_zero res (cochainSub a b) (fun x => by
    change (trivialMod R).mod.sub (a.hom.toFun x) (b.hom.toFun x) = K.zero
    rw [h x]; exact km_sub_self (trivialMod R).mod _)

private def tensorComplexCastRHom {K : CRing} {R : HopfAlg K} (res : FreeRRes R)
    {m1 m2 : Nat} (h : m1 = m2) :
    RHom (tensorComplexObj res m1) (tensorComplexObj res m2) := by
  subst h; exact idRHom (tensorComplexObj res m1)

private theorem diag_map_cast {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ : DiagApprox res) {m1 m2 : Nat} (h : m1 = m2) (x : (res.C m1).mod.Carrier) :
    cast (congrArg (fun m => (tensorComplexObj res m).mod.Carrier) h)
      ((Δ.chain.map m1).hom.toFun x) =
      (Δ.chain.map m2).hom.toFun (resCast res h x) := by
  subst h; rfl

private theorem cupProd_cohom_left {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ : DiagApprox res) {p q : Nat} {a' a : Cochain res p} {b : Cochain res q}
    (hb : IsCocycle b) (ha : Cohomologous res a' a) :
    Cohomologous res (cupProd Δ a' b) (cupProd Δ a b) := by
  cases p with
  | zero =>
    have heq : ∀ x, a'.hom.toFun x = a.hom.toFun x := fun x =>
      km_eq_of_sub_eq_zero (trivialMod R).mod _ _ (ha x)
    exact cohomologous_of_eq res (fun x =>
      kunnethProd_congr_left a' a b heq ((Δ.chain.map (0 + q)).hom.toFun x))
  | succ p' =>
    rcases ha with ⟨u, hu⟩
    have hdeg : p' + 1 + q = p' + q + 1 := by omega
    apply isCoboundary_of_eq_coboundary res hdeg (cochainSub (cupProd Δ a' b) (cupProd Δ a b)) (cupProd Δ u b)
    intro x
    change K.sub ((kunnethProd a' b).hom.toFun ((Δ.chain.map (p' + 1 + q)).hom.toFun x))
                 ((kunnethProd a b).hom.toFun ((Δ.chain.map (p' + 1 + q)).hom.toFun x)) =
      (kunnethProd u b).hom.toFun ((Δ.chain.map (p' + q)).hom.toFun ((res.d (p' + q)).hom.toFun (resCast res hdeg x)))
    rw [kunnethProd_sub_left, ← Δ.chain.comm (p' + q), kunneth_leibniz res p' q u b]
    have h2 : (kunnethProd u (coboundary b)).hom.toFun
        ((Δ.chain.map (p' + q + 1)).hom.toFun (resCast res hdeg x)) = K.zero :=
      kunnethProd_zero_right u (coboundary b) hb _
    have hz : signSmul (trivialMod R).mod p' K.zero = K.zero := signSmul_zero (trivialMod R).mod p'
    rw [h2, hz]
    change _ = (trivialMod R).mod.add _ (trivialMod R).mod.zero
    rw [km_add_zero]
    rw [diag_map_cast Δ (by omega : p' + q + 1 = p' + 1 + q), resCast_trans, resCast_refl]
    exact kunnethProd_congr_left (cochainSub a' a) (coboundary u) b hu _

private theorem cupProd_cohom_right {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ : DiagApprox res) {p q : Nat} {a : Cochain res p} {b' b : Cochain res q}
    (ha : IsCocycle a) (hb : Cohomologous res b' b) :
    Cohomologous res (cupProd Δ a b') (cupProd Δ a b) := by
  cases q with
  | zero =>
    have heq : ∀ y, b'.hom.toFun y = b.hom.toFun y := fun y =>
      km_eq_of_sub_eq_zero (trivialMod R).mod _ _ (hb y)
    exact cohomologous_of_eq res (fun x =>
      kunnethProd_congr_right a b' b heq ((Δ.chain.map (p + 0)).hom.toFun x))
  | succ q' =>
    rcases hb with ⟨v, hv⟩
    refine ⟨rhomSign p (cupProd Δ a v), fun x => ?_⟩
    change K.sub ((kunnethProd a b').hom.toFun ((Δ.chain.map (p + q' + 1)).hom.toFun x))
                 ((kunnethProd a b).hom.toFun ((Δ.chain.map (p + q' + 1)).hom.toFun x)) =
      signSmul (trivialMod R).mod p
        ((kunnethProd a v).hom.toFun ((Δ.chain.map (p + q')).hom.toFun ((res.d (p + q')).hom.toFun x)))
    rw [kunnethProd_sub_right, ← Δ.chain.comm (p + q'), kunneth_leibniz res p q' a v]
    have h1 : (kunnethProd (coboundary a) v).hom.toFun
        (cast (congrArg (fun m => (tensorComplexObj res m).mod.Carrier) (by omega : p + q' + 1 = p + 1 + q'))
          ((Δ.chain.map (p + q' + 1)).hom.toFun x)) = K.zero :=
      kunnethProd_zero_left (coboundary a) v ha _
    rw [h1]
    change _ = signSmul (trivialMod R).mod p ((trivialMod R).mod.add (trivialMod R).mod.zero (signSmul (trivialMod R).mod p _))
    rw [(trivialMod R).mod.zero_add, signSmul_invol]
    exact kunnethProd_congr_right a (cochainSub b' b) (coboundary v) hv _

private theorem cupProd_diag_indep {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ Δ' : DiagApprox res) {p q : Nat} {a : Cochain res p} {b : Cochain res q}
    (ha : IsCocycle a) (hb : IsCocycle b) :
    Cohomologous res (cupProd Δ a b) (cupProd Δ' a b) := by
  let H := buildTensorHomotopy Δ Δ'
  have hkill : ∀ tau : (tensorComplexObj res (p + q + 1)).mod.Carrier,
      (kunnethProd a b).hom.toFun ((tensorComplexDiff res (p + q)).hom.toFun tau) = K.zero := fun tau => by
    rw [kunneth_leibniz res p q a b tau]
    have h1 := kunnethProd_zero_left (coboundary a) b ha
      (cast (congrArg (fun m => (tensorComplexObj res m).mod.Carrier) (by omega : p + q + 1 = p + 1 + q)) tau)
    have h2 := kunnethProd_zero_right a (coboundary b) hb tau
    rw [h1, h2]
    change (trivialMod R).mod.add (trivialMod R).mod.zero (signSmul (trivialMod R).mod p (trivialMod R).mod.zero) =
      (trivialMod R).mod.zero
    rw [signSmul_zero (trivialMod R).mod p, (trivialMod R).mod.zero_add]
  have hsplit : (p + q = 0) ∨ ∃ m, p + q = m + 1 := by
    cases h : p + q with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨m, rfl⟩
  rcases hsplit with hpq0 | ⟨m, hpq⟩
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    apply isCoboundary_zero res (cochainSub (cupProd Δ a b) (cupProd Δ' a b))
    intro x
    change (trivialMod R).mod.sub ((kunnethProd a b).hom.toFun ((Δ.chain.map 0).hom.toFun x))
      ((kunnethProd a b).hom.toFun ((Δ'.chain.map 0).hom.toFun x)) = K.zero
    rw [← khom_map_sub (kunnethProd a b).hom, H.homotopy_zero x]
    exact hkill ((H.h 0).hom.toFun x)
  · let u : Cochain res m :=
      RHom.comp (kunnethProd a b)
        (RHom.comp (tensorComplexCastRHom res hpq.symm) (H.h m))
    apply isCoboundary_of_eq_coboundary res hpq (cochainSub (cupProd Δ a b) (cupProd Δ' a b)) u
    intro x
    have haux : ∀ (k : Nat) (hk : k = m + 1) (F : RHom (tensorComplexObj res k) (trivialMod R))
        (hF : ∀ tau, F.hom.toFun ((tensorComplexDiff res k).hom.toFun tau) = K.zero)
        (y : (res.C k).mod.Carrier),
        (trivialMod R).mod.sub (F.hom.toFun ((Δ.chain.map k).hom.toFun y))
          (F.hom.toFun ((Δ'.chain.map k).hom.toFun y)) =
          F.hom.toFun ((tensorComplexCastRHom res hk.symm).hom.toFun
            ((H.h m).hom.toFun ((res.d m).hom.toFun (resCast res hk y)))) := by
      intro k hk
      subst hk
      intro F hF y
      rw [← khom_map_sub F.hom, H.homotopy_succ m y, F.hom.map_add]
      have h0 : F.hom.toFun ((tensorComplexDiff res (m + 1)).hom.toFun ((H.h (m + 1)).hom.toFun y)) = (trivialMod R).mod.zero :=
        hF ((H.h (m + 1)).hom.toFun y)
      rw [h0, (trivialMod R).mod.zero_add]; rfl
    exact haux (p + q) hpq (kunnethProd a b) hkill x

/-- Recursive construction of a Yoneda lift `L : C_{*+q} → C_*` of a `q`-cocycle `b`. -/
private def yonedaMap {K : CRing} {R : HopfAlg K} (res : FreeRRes R) {q : Nat}
    (b : Cochain res q) : (p : Nat) → RHom (res.C (p + q)) (res.C p)
  | 0 => res.freeLift (fun k => res.eta.toFun (b.hom.toFun (resCast res (by omega : 0 + q = q) (res.basis (0 + q) k))))
  | p + 1 => res.freeLift (fun k =>
      (res.s p).toFun ((yonedaMap res b p).hom.toFun
        ((res.d (p + q)).hom.toFun (resCast res (by omega : p + 1 + q = p + q + 1) (res.basis (p + 1 + q) k)))))

private theorem yonedaMap_aug {K : CRing} {R : HopfAlg K} (res : FreeRRes R) {q : Nat}
    (b : Cochain res q) (x : (res.C (0 + q)).mod.Carrier) :
    res.aug.hom.toFun ((yonedaMap res b 0).hom.toFun x) =
      b.hom.toFun (resCast res (by omega : 0 + q = q) x) :=
  res.freeLift_uniq
    (RHom.comp res.aug (yonedaMap res b 0))
    (RHom.comp b (resCastRHom res (by omega : 0 + q = q)))
    (fun k => by
      change res.aug.hom.toFun ((yonedaMap res b 0).hom.toFun (res.basis (0 + q) k)) = _
      dsimp only [yonedaMap]
      rw [res.freeLift_basis]; exact res.aug_eta _) x

private theorem yonedaMap_comm {K : CRing} {R : HopfAlg K} (res : FreeRRes R) {q : Nat}
    (b : Cochain res q) (hb : IsCocycle b) :
    ∀ (p : Nat) (x : (res.C (p + 1 + q)).mod.Carrier),
      (res.d p).hom.toFun ((yonedaMap res b (p + 1)).hom.toFun x) =
        (yonedaMap res b p).hom.toFun ((res.d (p + q)).hom.toFun (resCast res (by omega : p + 1 + q = p + q + 1) x))
  | 0, x =>
    res.freeLift_uniq
      (RHom.comp (res.d 0) (yonedaMap res b 1))
      (RHom.comp (yonedaMap res b 0) (RHom.comp (res.d (0 + q)) (resCastRHom res (by omega : 0 + 1 + q = 0 + q + 1))))
      (fun k => by
        change (res.d 0).hom.toFun ((yonedaMap res b 1).hom.toFun (res.basis (0 + 1 + q) k)) =
          (yonedaMap res b 0).hom.toFun ((res.d (0 + q)).hom.toFun (resCast res (by omega) (res.basis (0 + 1 + q) k)))
        dsimp only [yonedaMap]
        rw [res.freeLift_basis]
        have hc := res.contract_zero ((yonedaMap res b 0).hom.toFun ((res.d (0 + q)).hom.toFun (resCast res (by omega) (res.basis (0 + 1 + q) k))))
        have haug : res.aug.hom.toFun ((yonedaMap res b 0).hom.toFun ((res.d (0 + q)).hom.toFun (resCast res (by omega) (res.basis (0 + 1 + q) k)))) = (trivialMod R).mod.zero := by
          rw [yonedaMap_aug, resCast_d res (by omega : 0 + q = q)]
          exact hb _
        rw [haug, khom_map_zero res.eta, km_add_zero] at hc
        exact hc) x
  | p + 1, x =>
    res.freeLift_uniq
      (RHom.comp (res.d (p + 1)) (yonedaMap res b (p + 2)))
      (RHom.comp (yonedaMap res b (p + 1)) (RHom.comp (res.d (p + 1 + q)) (resCastRHom res (by omega : p + 2 + q = p + 1 + q + 1))))
      (fun k => by
        change (res.d (p + 1)).hom.toFun ((yonedaMap res b (p + 2)).hom.toFun (res.basis (p + 2 + q) k)) =
          (yonedaMap res b (p + 1)).hom.toFun ((res.d (p + 1 + q)).hom.toFun (resCast res (by omega) (res.basis (p + 2 + q) k)))
        dsimp only [yonedaMap]
        rw [res.freeLift_basis]
        have hc := res.contract_succ p
          ((yonedaMap res b (p + 1)).hom.toFun ((res.d (p + 1 + q)).hom.toFun (resCast res (by omega) (res.basis (p + 2 + q) k))))
        have hd : (res.d p).hom.toFun ((yonedaMap res b (p + 1)).hom.toFun ((res.d (p + 1 + q)).hom.toFun (resCast res (by omega) (res.basis (p + 2 + q) k)))) =
            (res.C p).mod.zero := by
          rw [yonedaMap_comm res b hb p, resCast_d res (by omega : p + 1 + q = p + q + 1),
              res.d_sq (p + q), khom_map_zero]
        rw [hd, khom_map_zero (res.s p), km_add_zero] at hc
        exact hc) x

private def buildYonedaLift {K : CRing} {R : HopfAlg K} (res : FreeRRes R) {q : Nat}
    (b : Cochain res q) (hb : IsCocycle b) : YonedaLift res b where
  map := yonedaMap res b
  aug_lift := yonedaMap_aug res b
  comm := yonedaMap_comm res b hb

/-- Degree-`-q` `R`-chain map `C_{*+q} → C_*`. -/
private structure RChainMapShift {K : CRing} {R : HopfAlg K} (res : FreeRRes R) (q : Nat) where
  map : ∀ p : Nat, RHom (res.C (p + q)) (res.C p)
  comm : ∀ (p : Nat) (x : (res.C (p + 1 + q)).mod.Carrier),
    (res.d p).hom.toFun ((map (p + 1)).hom.toFun x) =
      (map p).hom.toFun ((res.d (p + q)).hom.toFun (resCast res (by omega : p + 1 + q = p + q + 1) x))

/-- `R`-chain homotopy between two degree-`-q` chain maps `f, g : C_{*+q} → C_*`. -/
private structure RChainHomotopyShift {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {q : Nat}
    (f g : RChainMapShift res q) where
  h : ∀ p : Nat, RHom (res.C (p + q)) (res.C (p + 1))
  htpy_zero : ∀ x : (res.C (0 + q)).mod.Carrier,
    (res.C 0).mod.sub ((f.map 0).hom.toFun x) ((g.map 0).hom.toFun x) =
      (res.d 0).hom.toFun ((h 0).hom.toFun x)
  htpy_succ : ∀ (p : Nat) (x : (res.C (p + 1 + q)).mod.Carrier),
    (res.C (p + 1)).mod.sub ((f.map (p + 1)).hom.toFun x) ((g.map (p + 1)).hom.toFun x) =
      (res.C (p + 1)).mod.add
        ((res.d (p + 1)).hom.toFun ((h (p + 1)).hom.toFun x))
        ((h p).hom.toFun ((res.d (p + q)).hom.toFun (resCast res (by omega : p + 1 + q = p + q + 1) x)))

private def rHtpyMap {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {q : Nat}
    (f g : RChainMapShift res q) : (p : Nat) → RHom (res.C (p + q)) (res.C (p + 1))
  | 0 => res.freeLift (fun k =>
      (res.s 0).toFun ((res.C 0).mod.sub
        ((f.map 0).hom.toFun (res.basis (0 + q) k))
        ((g.map 0).hom.toFun (res.basis (0 + q) k))))
  | p + 1 => res.freeLift (fun k =>
      (res.s (p + 1)).toFun ((res.C (p + 1)).mod.sub
        ((res.C (p + 1)).mod.sub
          ((f.map (p + 1)).hom.toFun (res.basis (p + 1 + q) k))
          ((g.map (p + 1)).hom.toFun (res.basis (p + 1 + q) k)))
        ((rHtpyMap f g p).hom.toFun ((res.d (p + q)).hom.toFun
          (resCast res (by omega : p + 1 + q = p + q + 1) (res.basis (p + 1 + q) k))))))

private theorem rHtpyMap_zero {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {q : Nat}
    (f g : RChainMapShift res q)
    (haug : ∀ x, res.aug.hom.toFun ((f.map 0).hom.toFun x) = res.aug.hom.toFun ((g.map 0).hom.toFun x))
    (x : (res.C (0 + q)).mod.Carrier) :
    (res.C 0).mod.sub ((f.map 0).hom.toFun x) ((g.map 0).hom.toFun x) =
      (res.d 0).hom.toFun ((rHtpyMap f g 0).hom.toFun x) :=
  res.freeLift_uniq
    (rhomSub (f.map 0) (g.map 0))
    (RHom.comp (res.d 0) (rHtpyMap f g 0))
    (fun k => by
      change (res.C 0).mod.sub ((f.map 0).hom.toFun (res.basis (0 + q) k))
          ((g.map 0).hom.toFun (res.basis (0 + q) k)) =
        (res.d 0).hom.toFun ((rHtpyMap f g 0).hom.toFun (res.basis (0 + q) k))
      dsimp only [rHtpyMap]
      rw [res.freeLift_basis]
      have hc := res.contract_zero ((res.C 0).mod.sub ((f.map 0).hom.toFun (res.basis (0 + q) k))
        ((g.map 0).hom.toFun (res.basis (0 + q) k)))
      have ha : res.aug.hom.toFun ((res.C 0).mod.sub ((f.map 0).hom.toFun (res.basis (0 + q) k))
          ((g.map 0).hom.toFun (res.basis (0 + q) k))) = (trivialMod R).mod.zero := by
        rw [khom_map_sub res.aug.hom, haug]
        exact km_sub_self (trivialMod R).mod _
      rw [ha, khom_map_zero res.eta, km_add_zero] at hc
      exact hc.symm) x

private theorem rHtpyMap_succ {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {q : Nat}
    (f g : RChainMapShift res q)
    (haug : ∀ x, res.aug.hom.toFun ((f.map 0).hom.toFun x) = res.aug.hom.toFun ((g.map 0).hom.toFun x)) :
    ∀ (p : Nat) (x : (res.C (p + 1 + q)).mod.Carrier),
      (res.C (p + 1)).mod.sub ((f.map (p + 1)).hom.toFun x) ((g.map (p + 1)).hom.toFun x) =
        (res.C (p + 1)).mod.add
          ((res.d (p + 1)).hom.toFun ((rHtpyMap f g (p + 1)).hom.toFun x))
          ((rHtpyMap f g p).hom.toFun ((res.d (p + q)).hom.toFun (resCast res (by omega : p + 1 + q = p + q + 1) x)))
  | 0, x =>
    res.freeLift_uniq
      (rhomSub (f.map 1) (g.map 1))
      (rhomAdd (RHom.comp (res.d 1) (rHtpyMap f g 1))
               (RHom.comp (rHtpyMap f g 0) (RHom.comp (res.d (0 + q)) (resCastRHom res (by omega : 0 + 1 + q = 0 + q + 1)))))
      (fun k => by
        let u := (res.C 1).mod.sub
          ((res.C 1).mod.sub ((f.map 1).hom.toFun (res.basis (0 + 1 + q) k))
            ((g.map 1).hom.toFun (res.basis (0 + 1 + q) k)))
          ((rHtpyMap f g 0).hom.toFun ((res.d (0 + q)).hom.toFun (resCast res (by omega) (res.basis (0 + 1 + q) k))))
        have hd : (res.d 0).hom.toFun u = (res.C 0).mod.zero := by
          dsimp only [u]
          rw [khom_map_sub, khom_map_sub, f.comm 0, g.comm 0, ← rHtpyMap_zero f g haug]
          exact km_sub_self (res.C 0).mod _
        have hc := res.contract_succ 0 u
        rw [hd, khom_map_zero (res.s 0), km_add_zero] at hc
        change (res.C 1).mod.sub ((f.map 1).hom.toFun (res.basis (0 + 1 + q) k))
            ((g.map 1).hom.toFun (res.basis (0 + 1 + q) k)) =
          (res.C 1).mod.add
            ((res.d 1).hom.toFun ((rHtpyMap f g 1).hom.toFun (res.basis (0 + 1 + q) k)))
            ((rHtpyMap f g 0).hom.toFun ((res.d (0 + q)).hom.toFun (resCast res (by omega) (res.basis (0 + 1 + q) k))))
        dsimp only [rHtpyMap]
        rw [res.freeLift_basis]
        change _ = (res.C 1).mod.add ((res.d 1).hom.toFun ((res.s 1).toFun u)) _
        rw [hc]
        exact (km_sub_add_cancel (res.C 1).mod _ _).symm) x
  | p + 1, x =>
    res.freeLift_uniq
      (rhomSub (f.map (p + 2)) (g.map (p + 2)))
      (rhomAdd (RHom.comp (res.d (p + 2)) (rHtpyMap f g (p + 2)))
               (RHom.comp (rHtpyMap f g (p + 1)) (RHom.comp (res.d (p + 1 + q)) (resCastRHom res (by omega : p + 2 + q = p + 1 + q + 1)))))
      (fun k => by
        let u := (res.C (p + 2)).mod.sub
          ((res.C (p + 2)).mod.sub ((f.map (p + 2)).hom.toFun (res.basis (p + 2 + q) k))
            ((g.map (p + 2)).hom.toFun (res.basis (p + 2 + q) k)))
          ((rHtpyMap f g (p + 1)).hom.toFun ((res.d (p + 1 + q)).hom.toFun (resCast res (by omega) (res.basis (p + 2 + q) k))))
        have hd : (res.d (p + 1)).hom.toFun u = (res.C (p + 1)).mod.zero := by
          dsimp only [u]
          rw [khom_map_sub, khom_map_sub, f.comm (p + 1), g.comm (p + 1)]
          have hih := rHtpyMap_succ f g haug p ((res.d (p + 1 + q)).hom.toFun (resCast res (by omega) (res.basis (p + 2 + q) k)))
          rw [resCast_d res (by omega : p + 1 + q = p + q + 1), res.d_sq (p + q), khom_map_zero, km_add_zero] at hih
          rw [hih]
          exact km_sub_self (res.C (p + 1)).mod _
        have hc := res.contract_succ (p + 1) u
        rw [hd, khom_map_zero (res.s (p + 1)), km_add_zero] at hc
        change (res.C (p + 2)).mod.sub ((f.map (p + 2)).hom.toFun (res.basis (p + 2 + q) k))
            ((g.map (p + 2)).hom.toFun (res.basis (p + 2 + q) k)) =
          (res.C (p + 2)).mod.add
            ((res.d (p + 2)).hom.toFun ((rHtpyMap f g (p + 2)).hom.toFun (res.basis (p + 2 + q) k)))
            ((rHtpyMap f g (p + 1)).hom.toFun ((res.d (p + 1 + q)).hom.toFun (resCast res (by omega) (res.basis (p + 2 + q) k))))
        dsimp only [rHtpyMap]
        rw [res.freeLift_basis]
        change _ = (res.C (p + 2)).mod.add ((res.d (p + 2)).hom.toFun ((res.s (p + 2)).toFun u)) _
        rw [hc]
        exact (km_sub_add_cancel (res.C (p + 2)).mod _ _).symm) x

private def buildRChainHomotopyShift {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {q : Nat}
    (f g : RChainMapShift res q)
    (haug : ∀ x, res.aug.hom.toFun ((f.map 0).hom.toFun x) = res.aug.hom.toFun ((g.map 0).hom.toFun x)) :
    RChainHomotopyShift f g where
  h := rHtpyMap f g
  htpy_zero := rHtpyMap_zero f g haug
  htpy_succ := rHtpyMap_succ f g haug

private theorem cohomologous_of_rChainHomotopy {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    {p q : Nat} {f g : RChainMapShift res q} (H : RChainHomotopyShift f g)
    (a : Cochain res p) (ha : IsCocycle a) :
    Cohomologous res (RHom.comp a (f.map p)) (RHom.comp a (g.map p)) := by
  cases p with
  | zero =>
    apply isCoboundary_zero res (cochainSub (RHom.comp a (f.map 0)) (RHom.comp a (g.map 0)))
    intro x
    change (trivialMod R).mod.sub (a.hom.toFun ((f.map 0).hom.toFun x))
      (a.hom.toFun ((g.map 0).hom.toFun x)) = K.zero
    rw [← khom_map_sub a.hom, H.htpy_zero x]
    exact ha ((H.h 0).hom.toFun x)
  | succ p' =>
    have hdeg : p' + 1 + q = p' + q + 1 := by omega
    apply isCoboundary_of_eq_coboundary res hdeg
      (cochainSub (RHom.comp a (f.map (p' + 1))) (RHom.comp a (g.map (p' + 1))))
      (RHom.comp a (H.h p'))
    intro x
    change (trivialMod R).mod.sub (a.hom.toFun ((f.map (p' + 1)).hom.toFun x))
      (a.hom.toFun ((g.map (p' + 1)).hom.toFun x)) =
      a.hom.toFun ((H.h p').hom.toFun ((res.d (p' + q)).hom.toFun (resCast res hdeg x)))
    rw [← khom_map_sub a.hom, H.htpy_succ p' x, a.hom.map_add]
    have h0 : a.hom.toFun ((res.d (p' + 1)).hom.toFun ((H.h (p' + 1)).hom.toFun x)) = (trivialMod R).mod.zero :=
      ha ((H.h (p' + 1)).hom.toFun x)
    rw [h0, (trivialMod R).mod.zero_add]

private def rightEvalBil {K : CRing} {R : HopfAlg K} (M : RMod R) {N : RMod R}
    (b : RHom N (trivialMod R)) : KBilin M.mod N.mod M.mod where
  toFun m n := M.mod.smul (b.hom.toFun n) m
  map_add_left m1 m2 n := M.mod.smul_add (b.hom.toFun n) m1 m2
  map_add_right m n1 n2 := by
    have hb := b.hom.map_add n1 n2
    dsimp only [trivialMod] at hb
    rw [hb, M.mod.add_smul]
  map_smul_left c m n := by
    let bn : K.Carrier := b.hom.toFun n
    change M.mod.smul bn (M.mod.smul c m) = M.mod.smul c (M.mod.smul bn m)
    rw [← M.mod.mul_smul, K.mul_comm bn c, M.mod.mul_smul]
  map_smul_right c m n := by
    have hb := b.hom.map_smul c n
    dsimp only [trivialMod] at hb
    rw [hb, M.mod.mul_smul]

/-- `R`-linear evaluation `M ⊗_K N → M`, `m ⊗ n ↦ b(n) • m` for `b : N → K`. -/
private def rightEval {K : CRing} {R : HopfAlg K} (M : RMod R) {N : RMod R}
    (b : RHom N (trivialMod R)) : RHom (tensorRMod M N) M where
  hom := tensorLift (rightEvalBil M b)
  map_act r x := by
    let F : KHom (tensorKMod M.mod N.mod) M.mod := tensorLift (rightEvalBil M b)
    let cR : KHom (tensorKMod R.alg.mod R.alg.mod) R.alg.mod := tensorLift
      { toFun := fun r1 r2 => R.alg.mod.smul (R.counit r2) r1
        map_add_left := fun x1 x2 y => R.alg.mod.smul_add (R.counit y) x1 x2
        map_add_right := fun x y1 y2 => by rw [R.counit_add, R.alg.mod.add_smul]
        map_smul_left := fun c x y => by rw [← R.alg.mod.mul_smul, K.mul_comm, R.alg.mod.mul_smul]
        map_smul_right := fun c x y => by rw [R.counit_smul, R.alg.mod.mul_smul] }
    exact tensorHom_eq_of_tmul
      { toFun := fun u => F.toFun ((tensorRMod M N).act r u)
        map_add := fun u1 u2 => by dsimp only [tensorRMod]; rw [(tensorLift (diagActPure M N r)).map_add, F.map_add]
        map_smul := fun c u => by dsimp only [tensorRMod]; rw [(tensorLift (diagActPure M N r)).map_smul, F.map_smul] }
      { toFun := fun u => M.act r (F.toFun u)
        map_add := fun u1 u2 => by rw [F.map_add, M.act_add]
        map_smul := fun c u => by rw [F.map_smul, M.act_smul] }
      (fun m n => by
        let bn : K.Carrier := b.hom.toFun n
        have hstep : F.toFun ((tensorRMod M N).act r (@tmul K M.mod N.mod m n)) =
            M.mod.smul bn (M.act (cR.toFun (R.comul r)) m) :=
          tensorHom_eq_of_tmul
            { toFun := fun w => F.toFun ((pairActHom M N m n).toFun w)
              map_add := fun w1 w2 => by rw [(pairActHom M N m n).map_add, F.map_add]
              map_smul := fun c w => by rw [(pairActHom M N m n).map_smul, F.map_smul] }
            { toFun := fun w => M.mod.smul bn (M.act (cR.toFun w) m)
              map_add := fun w1 w2 => by rw [cR.map_add, M.add_act, M.mod.smul_add]
              map_smul := fun c w => by
                rw [cR.map_smul, M.smul_act, ← M.mod.mul_smul, K.mul_comm bn c, M.mod.mul_smul] }
            (fun r1 r2 => by
              change M.mod.smul (b.hom.toFun (N.act r2 n)) (M.act r1 m) =
                M.mod.smul bn (M.act (R.alg.mod.smul (R.counit r2) r1) m)
              rw [b.map_act, M.smul_act]
              change M.mod.smul (K.mul (R.counit r2) bn) (M.act r1 m) =
                M.mod.smul bn (M.mod.smul (R.counit r2) (M.act r1 m))
              rw [K.mul_comm, M.mod.mul_smul]) (R.comul r)
        have hcr : cR.toFun (R.comul r) = r := R.counit_comul_right r
        rw [hstep, hcr]; exact (M.act_smul r bn m).symm) x

private def leftEvalBil {K : CRing} {R : HopfAlg K} {M : RMod R} (N : RMod R)
    (a : RHom M (trivialMod R)) : KBilin M.mod N.mod N.mod where
  toFun m n := N.mod.smul (a.hom.toFun m) n
  map_add_left m1 m2 n := by
    have ha := a.hom.map_add m1 m2
    dsimp only [trivialMod] at ha
    rw [ha, N.mod.add_smul]
  map_add_right m n1 n2 := N.mod.smul_add (a.hom.toFun m) n1 n2
  map_smul_left c m n := by
    have ha := a.hom.map_smul c m
    dsimp only [trivialMod] at ha
    rw [ha, N.mod.mul_smul]
  map_smul_right c m n := by
    let am : K.Carrier := a.hom.toFun m
    change N.mod.smul am (N.mod.smul c n) = N.mod.smul c (N.mod.smul am n)
    rw [← N.mod.mul_smul, K.mul_comm am c, N.mod.mul_smul]

/-- `R`-linear evaluation `M ⊗_K N → N`, `m ⊗ n ↦ a(m) • n` for `a : M → K`. -/
private def leftEval {K : CRing} {R : HopfAlg K} {M : RMod R} (N : RMod R)
    (a : RHom M (trivialMod R)) : RHom (tensorRMod M N) N where
  hom := tensorLift (leftEvalBil N a)
  map_act r x := by
    let F : KHom (tensorKMod M.mod N.mod) N.mod := tensorLift (leftEvalBil N a)
    let cL : KHom (tensorKMod R.alg.mod R.alg.mod) R.alg.mod := tensorLift
      { toFun := fun r1 r2 => R.alg.mod.smul (R.counit r1) r2
        map_add_left := fun x1 x2 y => by rw [R.counit_add, R.alg.mod.add_smul]
        map_add_right := fun x y1 y2 => R.alg.mod.smul_add (R.counit x) y1 y2
        map_smul_left := fun c x y => by rw [R.counit_smul, R.alg.mod.mul_smul]
        map_smul_right := fun c x y => by rw [← R.alg.mod.mul_smul, K.mul_comm, R.alg.mod.mul_smul] }
    exact tensorHom_eq_of_tmul
      { toFun := fun u => F.toFun ((tensorRMod M N).act r u)
        map_add := fun u1 u2 => by dsimp only [tensorRMod]; rw [(tensorLift (diagActPure M N r)).map_add, F.map_add]
        map_smul := fun c u => by dsimp only [tensorRMod]; rw [(tensorLift (diagActPure M N r)).map_smul, F.map_smul] }
      { toFun := fun u => N.act r (F.toFun u)
        map_add := fun u1 u2 => by rw [F.map_add, N.act_add]
        map_smul := fun c u => by rw [F.map_smul, N.act_smul] }
      (fun m n => by
        let am : K.Carrier := a.hom.toFun m
        have hstep : F.toFun ((tensorRMod M N).act r (@tmul K M.mod N.mod m n)) =
            N.mod.smul am (N.act (cL.toFun (R.comul r)) n) :=
          tensorHom_eq_of_tmul
            { toFun := fun w => F.toFun ((pairActHom M N m n).toFun w)
              map_add := fun w1 w2 => by rw [(pairActHom M N m n).map_add, F.map_add]
              map_smul := fun c w => by rw [(pairActHom M N m n).map_smul, F.map_smul] }
            { toFun := fun w => N.mod.smul am (N.act (cL.toFun w) n)
              map_add := fun w1 w2 => by rw [cL.map_add, N.add_act, N.mod.smul_add]
              map_smul := fun c w => by
                rw [cL.map_smul, N.smul_act, ← N.mod.mul_smul, K.mul_comm am c, N.mod.mul_smul] }
            (fun r1 r2 => by
              change N.mod.smul (a.hom.toFun (M.act r1 m)) (N.act r2 n) =
                N.mod.smul am (N.act (R.alg.mod.smul (R.counit r1) r2) n)
              rw [a.map_act, N.smul_act]
              change N.mod.smul (K.mul (R.counit r1) am) (N.act r2 n) =
                N.mod.smul am (N.mod.smul (R.counit r1) (N.act r2 n))
              rw [K.mul_comm, N.mod.mul_smul]) (R.comul r)
        have hcl : cL.toFun (R.comul r) = r := R.counit_comul_left r
        rw [hstep, hcl]; exact (N.act_smul r am n).symm) x

private def projComp {K : CRing} {R : HopfAlg K} (res : FreeRRes R) (n p : Nat) (hp : p < n + 1) :
    RHom (tensorComplexObj res n) (tensorRMod (res.C p) (res.C (n - p))) where
  hom :=
    { toFun := fun tau => tau ⟨p, hp⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  map_act _ _ := rfl

/-- Left projection chain map `λ : (C ⊗_K C)_* → C_*` composed with `Δ`. -/
private def leftProjDelta {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ : DiagApprox res) : RChainMapShift res 0 where
  map n :=
    RHom.comp (resCastRHom res (by omega : n + 0 - 0 = n))
      (RHom.comp (leftEval (res.C (n + 0 - 0)) res.aug)
        (RHom.comp (projComp res (n + 0) 0 (by omega)) (Δ.chain.map (n + 0))))
  comm n x := by
    let t1 : (tensorKMod (res.C 1).mod (res.C (n + 0 + 1 - 1)).mod).Carrier :=
      ((Δ.chain.map (n + 0 + 1)).hom.toFun (resCast res (by omega : n + 1 + 0 = n + 0 + 1) x)) ⟨1, by omega⟩
    let t0 : (tensorKMod (res.C 0).mod (res.C (n + 0 + 1 - 0)).mod).Carrier :=
      ((Δ.chain.map (n + 0 + 1)).hom.toFun (resCast res (by omega : n + 1 + 0 = n + 0 + 1) x)) ⟨0, by omega⟩
    let d1 := tensorMap (res.d 0).hom (resCastRHom res (by omega : n + 0 + 1 - 1 = n + 0 - 0)).hom
    let d2 := tensorMap (idRHom (res.C 0)).hom ((res.d (n + 0 - 0)).comp (resCastRHom res (by omega : n + 0 + 1 - 0 = n + 0 - 0 + 1))).hom
    let ev : KHom (tensorKMod (res.C 0).mod (res.C (n + 0 - 0)).mod) (res.C (n + 0 - 0)).mod := (leftEval (res.C (n + 0 - 0)) res.aug).hom
    let ev1 : KHom (tensorKMod (res.C 0).mod (res.C (n + 1 + 0 - 0)).mod) (res.C (n + 1 + 0 - 0)).mod := (leftEval (res.C (n + 1 + 0 - 0)) res.aug).hom
    let rc := (resCastRHom res (by omega : n + 0 - 0 = n)).hom
    have hstep : ((Δ.chain.map (n + 0)).hom.toFun ((res.d (n + 0)).hom.toFun (resCast res (by omega : n + 1 + 0 = n + 0 + 1) x))) ⟨0, by omega⟩ =
        (tensorKMod (res.C 0).mod (res.C (n + 0 - 0)).mod).add (d1.toFun t1) (d2.toFun t0) := by
      rw [← Δ.chain.comm (n + 0)]; rfl
    change (res.d n).hom.toFun
      (resCast res (by omega : n + 1 + 0 - 0 = n + 1)
        (ev1.toFun t0)) =
      rc.toFun (ev.toFun (((Δ.chain.map (n + 0)).hom.toFun ((res.d (n + 0)).hom.toFun (resCast res (by omega) x))) ⟨0, by omega⟩))
    rw [hstep, ev.map_add, rc.map_add]
    have hkill : ev.toFun (d1.toFun t1) = (res.C (n + 0 - 0)).mod.zero :=
      tensorHom_eq_of_tmul (compKHom ev d1)
        { toFun := fun _ => (res.C (n + 0 - 0)).mod.zero
          map_add := fun _ _ => ((res.C (n + 0 - 0)).mod.zero_add _).symm
          map_smul := fun c _ => (km_smul_zero (res.C (n + 0 - 0)).mod c).symm }
        (fun u v => by
          change (res.C (n + 0 - 0)).mod.smul (res.aug.hom.toFun ((res.d 0).hom.toFun u)) _ = _
          rw [res.aug_d u]; exact km_zero_smul _ _) t1
    rw [hkill, khom_map_zero rc, (res.C n).mod.zero_add]
    exact tensorHom_eq_of_tmul
      (compKHom (res.d n).hom (compKHom (resCastRHom res (by omega : n + 1 + 0 - 0 = n + 1)).hom
        (leftEval (res.C (n + 1 + 0 - 0)) res.aug).hom))
      (compKHom rc (compKHom ev d2))
      (fun u v => by
        let c : K.Carrier := res.aug.hom.toFun u
        exact (res.d n).hom.map_smul c v) t0

private def idChainShift {K : CRing} {R : HopfAlg K} (res : FreeRRes R) : RChainMapShift res 0 where
  map n := resCastRHom res (by omega : n + 0 = n)
  comm n x := by
    change (res.d n).hom.toFun (resCast res (by omega : n + 1 + 0 = n + 1) x) =
      resCast res (by omega : n + 0 = n) ((res.d (n + 0)).hom.toFun (resCast res (by omega : n + 1 + 0 = n + 0 + 1) x))
    rw [resCast_d res (by omega : n + 0 = n), resCast_trans]

/-- Strict chain lift `Φ_b : C_{*+q} → C_*` defined by `Φ_{b,p}(σ) = (id ⊗ b)(Δ(σ)_p)`. -/
private def phiChain {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ : DiagApprox res) {q : Nat} (b : Cochain res q) (hb : IsCocycle b) :
    RChainMapShift res q where
  map p :=
    let b' := RHom.comp b (resCastRHom res (by omega : p + q - p = q))
    RHom.comp (rightEval (res.C p) b')
      (RHom.comp (projComp res (p + q) p (by omega)) (Δ.chain.map (p + q)))
  comm p x := by
    let b' := RHom.comp b (resCastRHom res (by omega : p + q - p = q))
    let b1' := RHom.comp b (resCastRHom res (by omega : p + 1 + q - (p + 1) = q))
    let t1 : (tensorKMod (res.C (p + 1)).mod (res.C (p + q + 1 - (p + 1))).mod).Carrier :=
      ((Δ.chain.map (p + q + 1)).hom.toFun (resCast res (by omega : p + 1 + q = p + q + 1) x)) ⟨p + 1, by omega⟩
    let t0 : (tensorKMod (res.C p).mod (res.C (p + q + 1 - p)).mod).Carrier :=
      ((Δ.chain.map (p + q + 1)).hom.toFun (resCast res (by omega : p + 1 + q = p + q + 1) x)) ⟨p, by omega⟩
    let d1 := tensorMap (res.d p).hom (resCastRHom res (by omega : p + q + 1 - (p + 1) = p + q - p)).hom
    let d2 := tensorMap (idRHom (res.C p)).hom
      ((res.d (p + q - p)).comp (resCastRHom res (by omega : p + q + 1 - p = p + q - p + 1))).hom
    let ev : KHom (tensorKMod (res.C p).mod (res.C (p + q - p)).mod) (res.C p).mod := (rightEval (res.C p) b').hom
    let tx : (tensorKMod (res.C (p + 1)).mod (res.C (p + 1 + q - (p + 1))).mod).Carrier :=
      ((Δ.chain.map (p + 1 + q)).hom.toFun x) ⟨p + 1, by omega⟩
    have hstep : ((Δ.chain.map (p + q)).hom.toFun ((res.d (p + q)).hom.toFun (resCast res (by omega : p + 1 + q = p + q + 1) x))) ⟨p, by omega⟩ =
        (tensorKMod (res.C p).mod (res.C (p + q - p)).mod).add
          (d1.toFun t1) (signSmul (tensorKMod (res.C p).mod (res.C (p + q - p)).mod) p (d2.toFun t0)) := by
      rw [← Δ.chain.comm (p + q)]; rfl
    change (res.d p).hom.toFun ((rightEval (res.C (p + 1)) b1').hom.toFun tx) =
      ev.toFun (((Δ.chain.map (p + q)).hom.toFun ((res.d (p + q)).hom.toFun (resCast res (by omega) x))) ⟨p, by omega⟩)
    rw [hstep, ev.map_add, signSmul_map ev]
    have hkill : ev.toFun (d2.toFun t0) = (res.C p).mod.zero :=
      tensorHom_eq_of_tmul (compKHom ev d2)
        { toFun := fun _ => (res.C p).mod.zero
          map_add := fun _ _ => ((res.C p).mod.zero_add _).symm
          map_smul := fun c _ => (km_smul_zero (res.C p).mod c).symm }
        (fun u v => by
          change (res.C p).mod.smul (b.hom.toFun (resCast res (by omega : p + q - p = q)
            ((res.d (p + q - p)).hom.toFun (resCast res (by omega) v)))) u = (res.C p).mod.zero
          rw [resCast_d res (by omega : p + q - p = q)]
          have h0 : b.hom.toFun ((res.d q).hom.toFun (resCast res (by omega : p + q - p + 1 = q + 1) (resCast res (by omega : p + q + 1 - p = p + q - p + 1) v))) = K.zero := hb _
          exact (congrArg (fun c => (res.C p).mod.smul c u) h0).trans (km_zero_smul (res.C p).mod u)) t0
    rw [hkill, signSmul_zero (res.C p).mod p, km_add_zero]
    let cCast := tensorMap (idRHom (res.C (p + 1))).hom
      (resCastRHom res (by omega : p + 1 + q - (p + 1) = p + q + 1 - (p + 1))).hom
    have hcast_tau : t1 = cCast.toFun tx := by
      have hheq : ∀ (m1 m2 : Nat) (hm : m1 = m2) (y : (res.C m1).mod.Carrier)
          (k : Nat) (hk1 : k < m1 + 1) (hk2 : k < m2 + 1),
          ((Δ.chain.map m2).hom.toFun (resCast res hm y)) ⟨k, hk2⟩ =
          (tensorMap (idRHom (res.C k)).hom (resCastRHom res (by omega : m1 - k = m2 - k)).hom).toFun
            (((Δ.chain.map m1).hom.toFun y) ⟨k, hk1⟩) := by
        intro m1 m2 hm; subst hm; intro y k hk1 hk2
        exact (tensorMap_id (((Δ.chain.map m1).hom.toFun y) ⟨k, hk1⟩)).symm
      exact hheq (p + 1 + q) (p + q + 1) (by omega) x (p + 1) (by omega) (by omega)
    change (res.d p).hom.toFun ((rightEval (res.C (p + 1)) b1').hom.toFun tx) = ev.toFun (d1.toFun t1)
    rw [hcast_tau]
    exact tensorHom_eq_of_tmul
      (compKHom (res.d p).hom (rightEval (res.C (p + 1)) b1').hom)
      (compKHom ev (compKHom d1 cCast))
      (fun u v => by
        change (res.d p).hom.toFun ((res.C (p + 1)).mod.smul (b.hom.toFun (resCast res (by omega) v)) u) =
          (res.C p).mod.smul (b.hom.toFun (resCast res (by omega) (resCast res (by omega) (resCast res (by omega) v)))) ((res.d p).hom.toFun u)
        rw [resCast_trans, resCast_trans]
        let c : K.Carrier := b.hom.toFun (resCast res (by omega : p + 1 + q - (p + 1) = q) v)
        exact (res.d p).hom.map_smul c u) tx

private theorem cupProd_cohom_yoneda {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (Δ : DiagApprox res) {p q : Nat} (a : Cochain res p) (b : Cochain res q)
    (ha : IsCocycle a) (hb : IsCocycle b) (L : YonedaLift res b) :
    Cohomologous res (cupProd Δ a b) (yonedaProd a L) := by
  let lam := leftProjDelta Δ
  let idC := idChainShift res
  have hlam_aug : ∀ x, res.aug.hom.toFun ((lam.map 0).hom.toFun x) = res.aug.hom.toFun ((idC.map 0).hom.toFun x) := fun x => by
    have h1 : ∀ u : (tensorKMod (res.C 0).mod (res.C 0).mod).Carrier,
        res.aug.hom.toFun ((leftEval (res.C 0) res.aug).hom.toFun u) =
        (tensorAug res).hom.toFun ((embedDeg0 res).toFun u) := fun u =>
      tensorHom_eq_of_tmul
        (compKHom res.aug.hom (leftEval (res.C 0) res.aug).hom)
        (compKHom (tensorAug res).hom (embedDeg0 res))
        (fun u1 u2 => by
          change res.aug.hom.toFun ((res.C 0).mod.smul (res.aug.hom.toFun u1) u2) =
            K.mul (res.aug.hom.toFun u1) (res.aug.hom.toFun u2)
          exact res.aug.hom.map_smul (res.aug.hom.toFun u1) u2) u
    let t0 : (tensorKMod (res.C 0).mod (res.C 0).mod).Carrier := ((Δ.chain.map 0).hom.toFun x) ⟨0, by omega⟩
    change res.aug.hom.toFun ((leftEval (res.C 0) res.aug).hom.toFun t0) = res.aug.hom.toFun x
    rw [h1 t0, embedDeg0_eval res ((Δ.chain.map 0).hom.toFun x), Δ.aug_comm x]
  let Hlam := buildRChainHomotopyShift lam idC hlam_aug
  -- Chain map `L ∘ lam : C_{*+q} → C_*`
  let L_lam : RChainMapShift res q :=
    { map := fun k => RHom.comp (L.map k) (RHom.comp (lam.map (k + q)) (resCastRHom res (by omega : k + q = k + q + 0)))
      comm := fun k x => by
        change (res.d k).hom.toFun ((L.map (k + 1)).hom.toFun ((lam.map (k + 1 + q)).hom.toFun (resCast res (by omega) x))) =
          (L.map k).hom.toFun ((lam.map (k + q)).hom.toFun (resCast res (by omega) ((res.d (k + q)).hom.toFun (resCast res (by omega) x))))
        rw [L.comm k]
        have hstep : resCast res (by omega : k + 1 + q = k + q + 1) ((lam.map (k + 1 + q)).hom.toFun (resCast res (by omega : k + 1 + q = k + 1 + q + 0) x)) =
            (lam.map (k + q + 1)).hom.toFun (resCast res (by omega : k + 1 + q = k + q + 1 + 0) x) := by
          have hheq : ∀ (m1 m2 : Nat) (hm : m1 = m2) (y : (res.C m1).mod.Carrier),
              resCast res hm ((lam.map m1).hom.toFun (resCast res (by omega : m1 = m1 + 0) y)) =
              (lam.map m2).hom.toFun (resCast res (by omega : m1 = m2 + 0) y) := by
            intro m1 m2 hm; subst hm; intro y; rfl
          exact hheq (k + 1 + q) (k + q + 1) (by omega) x
        rw [hstep, lam.comm (k + q)]
        rfl }
  -- Chain map `L` as `RChainMapShift res q`
  let L_chain : RChainMapShift res q :=
    { map := L.map
      comm := L.comm }
  -- `phiChain Δ b hb` and `L_lam` have the same augmentation in degree 0
  let phi := phiChain Δ b hb
  have hphi_aug : ∀ x, res.aug.hom.toFun ((phi.map 0).hom.toFun x) = res.aug.hom.toFun ((L_lam.map 0).hom.toFun x) := fun x => by
    change res.aug.hom.toFun
      ((rightEval (res.C 0) (RHom.comp b (resCastRHom res (by omega : 0 + q - 0 = q)))).hom.toFun
        (((Δ.chain.map (0 + q)).hom.toFun x) ⟨0, by omega⟩)) =
      res.aug.hom.toFun ((L.map 0).hom.toFun ((lam.map (0 + q)).hom.toFun (resCast res (by omega) x)))
    rw [L.aug_lift]
    change _ = b.hom.toFun (resCast res (by omega : 0 + q = q)
      (resCast res (by omega : 0 + q + 0 - 0 = 0 + q)
        ((leftEval (res.C (0 + q + 0 - 0)) res.aug).hom.toFun
          (((Δ.chain.map (0 + q + 0)).hom.toFun (resCast res (by omega : 0 + q = 0 + q + 0) x)) ⟨0, by omega⟩))))
    exact tensorHom_eq_of_tmul
      (compKHom res.aug.hom (rightEval (res.C 0) (RHom.comp b (resCastRHom res (by omega : 0 + q - 0 = q)))).hom)
      (compKHom b.hom (compKHom (resCastRHom res (by omega : 0 + q = q)).hom
        (compKHom (resCastRHom res (by omega : 0 + q + 0 - 0 = 0 + q)).hom
          (leftEval (res.C (0 + q + 0 - 0)) res.aug).hom)))
      (fun u v => by
        let au : K.Carrier := res.aug.hom.toFun u
        let bv : K.Carrier := b.hom.toFun (resCast res (by omega : 0 + q - 0 = q) v)
        have h1 : res.aug.hom.toFun ((res.C 0).mod.smul bv u) = K.mul bv au := res.aug.hom.map_smul bv u
        have h2 : b.hom.toFun (resCast res (by omega : 0 + q = q) (resCast res (by omega : 0 + q + 0 - 0 = 0 + q)
            ((res.C (0 + q + 0 - 0)).mod.smul au v))) = K.mul au bv := by
          have hc1 : resCast res (by omega : 0 + q + 0 - 0 = 0 + q) ((res.C (0 + q + 0 - 0)).mod.smul au v) =
              (res.C (0 + q)).mod.smul au (resCast res (by omega : 0 + q + 0 - 0 = 0 + q) v) :=
            (resCastRHom res (by omega : 0 + q + 0 - 0 = 0 + q)).hom.map_smul au v
          have hc2 : resCast res (by omega : 0 + q = q) ((res.C (0 + q)).mod.smul au (resCast res (by omega : 0 + q + 0 - 0 = 0 + q) v)) =
              (res.C q).mod.smul au (resCast res (by omega : 0 + q = q) (resCast res (by omega : 0 + q + 0 - 0 = 0 + q) v)) :=
            (resCastRHom res (by omega : 0 + q = q)).hom.map_smul au _
          rw [hc1, hc2, resCast_trans]
          exact b.hom.map_smul au (resCast res (by omega : 0 + q - 0 = q) v)
        exact h1.trans ((K.mul_comm bv au).trans h2.symm))
      (((Δ.chain.map (0 + q)).hom.toFun x) ⟨0, by omega⟩)
  let Hphi := buildRChainHomotopyShift phi L_lam hphi_aug
  -- Step 1: `cupProd Δ a b` is pointwise equal to `a ∘ phi.map p`
  have hcup_eq_phi : Cohomologous res (cupProd Δ a b) (RHom.comp a (phi.map p)) :=
    cohomologous_of_eq res (fun x => by
      let b' := RHom.comp b (resCastRHom res (by omega : p + q - p = q))
      change (kunnethProd a b).hom.toFun ((Δ.chain.map (p + q)).hom.toFun x) =
        a.hom.toFun ((rightEval (res.C p) b').hom.toFun (((Δ.chain.map (p + q)).hom.toFun x) ⟨p, by omega⟩))
      rw [kunnethProd_eq_factor a b]
      exact tensorHom_eq_of_tmul (kunnethFactor a b) (compKHom a.hom (rightEval (res.C p) b').hom)
        (fun u v => by
          rw [kunnethFactor_tmul]
          let au : K.Carrier := a.hom.toFun u
          let bv : K.Carrier := b.hom.toFun (resCast res (by omega : p + q - p = q) v)
          have h1 : a.hom.toFun ((res.C p).mod.smul bv u) = K.mul bv au := a.hom.map_smul bv u
          exact (K.mul_comm au bv).trans h1.symm)
        (((Δ.chain.map (p + q)).hom.toFun x) ⟨p, by omega⟩))
  -- Step 2: `a ∘ phi.map p ~ a ∘ L_lam.map p`
  have hphi_Llam : Cohomologous res (RHom.comp a (phi.map p)) (RHom.comp a (L_lam.map p)) :=
    cohomologous_of_rChainHomotopy Hphi a ha
  -- Step 3: `a ∘ L_lam.map p ~ a ∘ L.map p` (from `Hlam : lam ~ idC` composed with `a ∘ L.map p`)
  have hLlam_L : Cohomologous res (RHom.comp a (L_lam.map p)) (yonedaProd a L) := by
    have hcoc_aL : IsCocycle (yonedaProd a L) := fun x => by
      change a.hom.toFun ((L.map p).hom.toFun ((res.d (p + q)).hom.toFun x)) = K.zero
      have hc := L.comm p (resCast res (by omega : p + q + 1 = p + 1 + q) x)
      rw [resCast_trans, resCast_refl] at hc
      rw [← hc]
      exact ha _
    have hcomp := cohomologous_of_rChainHomotopy Hlam (yonedaProd a L) hcoc_aL
    -- `hcomp` is `Cohomologous res (RHom.comp (yonedaProd a L) (lam.map (p+q))) (RHom.comp (yonedaProd a L) (idC.map (p+q)))`
    -- Since `(p + q) + 0 = p + q` definitionally, both sides match `RHom.comp a (L_lam.map p)` and `yonedaProd a L`!
    exact cohomologous_trans res
      (cohomologous_of_eq res (fun _ => rfl))
      (cohomologous_trans res hcomp (cohomologous_of_eq res (fun _ => rfl)))
  exact cohomologous_trans res hcup_eq_phi (cohomologous_trans res hphi_Llam hLlam_L)

/-! ## Section 5: Parts 3 & 4 — Non-bar `F_2[C_2]` periodic resolution witness -/

private def F2 : CRing where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

private def f2c2KMod : KMod F2 where
  Carrier := Bool × Bool
  zero := (false, false)
  add x y := (xor x.1 y.1, xor x.2 y.2)
  neg x := x
  smul c x := (and c x.1, and c x.2)
  add_assoc := by intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  add_comm := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  zero_add := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  add_left_neg := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  one_smul := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_smul := by intro c1 c2 ⟨a1,a2⟩; cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> rfl
  smul_add := by intro c ⟨a1,a2⟩ ⟨b1,b2⟩; cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  add_smul := by intro c1 c2 ⟨a1,a2⟩; cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> rfl

private def f2c2Alg : KAlg F2 where
  mod := f2c2KMod
  one := (true, false)
  mul x y := (xor (and x.1 y.1) (and x.2 y.2), xor (and x.1 y.2) (and x.2 y.1))
  mul_assoc := by
    intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_one := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  left_distrib := by
    intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  right_distrib := by
    intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  smul_mul_assoc := by
    intro c ⟨a1,a2⟩ ⟨b1,b2⟩
    cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  mul_smul_comm := by
    intro c ⟨a1,a2⟩ ⟨b1,b2⟩
    cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private def f2z : f2c2KMod.Carrier := (false, false)
private def f2e : f2c2KMod.Carrier := (true, false)
private def f2g : f2c2KMod.Carrier := (false, true)
private def f2eg : f2c2KMod.Carrier := (true, true)

private def f2tmul (u v : f2c2KMod.Carrier) : (tensorKMod f2c2KMod f2c2KMod).Carrier :=
  @tmul F2 f2c2KMod f2c2KMod u v

private def f2c2Comul (x : Bool × Bool) : (tensorKMod f2c2KMod f2c2KMod).Carrier :=
  (tensorKMod f2c2KMod f2c2KMod).add
    ((tensorKMod f2c2KMod f2c2KMod).smul x.1 (f2tmul f2e f2e))
    ((tensorKMod f2c2KMod f2c2KMod).smul x.2 (f2tmul f2g f2g))

private theorem f2_add_self (M : KMod F2) (x : M.Carrier) : M.add x x = M.zero := by
  have h : M.smul F2.zero x = M.add (M.smul F2.one x) (M.smul F2.one x) := M.add_smul F2.one F2.one x
  rw [km_zero_smul M, M.one_smul] at h
  exact h.symm

private theorem f2_neg_eq (M : KMod F2) (x : M.Carrier) : M.neg x = x :=
  (km_eq_neg_of_add_eq_zero M x x (f2_add_self M x)).symm

private theorem f2c2_comul_cases :
    let M := tensorKMod f2c2KMod f2c2KMod
    let e : M.Carrier := f2tmul f2e f2e
    let g : M.Carrier := f2tmul f2g f2g
    (f2c2Comul (false, false) = M.zero) ∧
    (f2c2Comul (true, false) = e) ∧
    (f2c2Comul (false, true) = g) ∧
    (f2c2Comul (true, true) = M.add e g) := by
  let M := tensorKMod f2c2KMod f2c2KMod
  let e : M.Carrier := f2tmul f2e f2e
  let g : M.Carrier := f2tmul f2g f2g
  have h0e : M.smul F2.zero e = M.zero := km_zero_smul M e
  have h1e : M.smul F2.one e = e := M.one_smul e
  have h0g : M.smul F2.zero g = M.zero := km_zero_smul M g
  have h1g : M.smul F2.one g = g := M.one_smul g
  refine ⟨?_, ?_, ?_, ?_⟩
  · change M.add (M.smul F2.zero e) (M.smul F2.zero g) = M.zero
    rw [h0e, h0g, M.zero_add]
  · change M.add (M.smul F2.one e) (M.smul F2.zero g) = e
    rw [h1e, h0g, km_add_zero]
  · change M.add (M.smul F2.zero e) (M.smul F2.one g) = g
    rw [h0e, h1g, M.zero_add]
  · change M.add (M.smul F2.one e) (M.smul F2.one g) = M.add e g
    rw [h1e, h1g]

private def F2C2 : HopfAlg F2 where
  alg := f2c2Alg
  comul := f2c2Comul
  comul_add := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩
    let M := tensorKMod f2c2KMod f2c2KMod
    let e : M.Carrier := f2tmul f2e f2e
    let g : M.Carrier := f2tmul f2g f2g
    let c1 : F2.Carrier := a1
    let c2 : F2.Carrier := a2
    let d1 : F2.Carrier := b1
    let d2 : F2.Carrier := b2
    change M.add (M.smul (F2.add c1 d1) e) (M.smul (F2.add c2 d2) g) =
      M.add (M.add (M.smul c1 e) (M.smul c2 g)) (M.add (M.smul d1 e) (M.smul d2 g))
    rw [M.add_smul, M.add_smul, km_add_four M]
  comul_smul := by
    intro c ⟨a, b⟩
    let M := tensorKMod f2c2KMod f2c2KMod
    let e : M.Carrier := f2tmul f2e f2e
    let g : M.Carrier := f2tmul f2g f2g
    let c0 : F2.Carrier := c
    let a0 : F2.Carrier := a
    let b0 : F2.Carrier := b
    change M.add (M.smul (F2.mul c0 a0) e) (M.smul (F2.mul c0 b0) g) =
      M.smul c0 (M.add (M.smul a0 e) (M.smul b0 g))
    rw [M.smul_add, ← M.mul_smul, ← M.mul_smul]
  comul_one := f2c2_comul_cases.2.1
  comul_mul := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩
    let M := tensorKMod f2c2KMod f2c2KMod
    let e : M.Carrier := f2tmul f2e f2e
    let g : M.Carrier := f2tmul f2g f2g
    have h0 : f2c2Comul (false, false) = M.zero := f2c2_comul_cases.1
    have h1 : f2c2Comul (true, false) = e := f2c2_comul_cases.2.1
    have h2 : f2c2Comul (false, true) = g := f2c2_comul_cases.2.2.1
    have h3 : f2c2Comul (true, true) = M.add e g := f2c2_comul_cases.2.2.2
    let mulT : M.Carrier → M.Carrier → M.Carrier := tensorAlgMul f2c2Alg
    let mulRight : f2c2KMod.Carrier → f2c2KMod.Carrier → KHom M M := fun u1 v1 =>
      tensorLift { toFun := fun u2 v2 => f2tmul (f2c2Alg.mul u1 u2) (f2c2Alg.mul v1 v2)
                   map_add_left := fun x1 x2 y =>
                     (congrArg (fun z => f2tmul z (f2c2Alg.mul v1 y)) (f2c2Alg.left_distrib u1 x1 x2)).trans
                       (tmul_add_left _ _ _)
                   map_add_right := fun x y1 y2 =>
                     (congrArg (fun z => f2tmul (f2c2Alg.mul u1 x) z) (f2c2Alg.left_distrib v1 y1 y2)).trans
                       (tmul_add_right _ _ _)
                   map_smul_left := fun c x y =>
                     (congrArg (fun z => f2tmul z (f2c2Alg.mul v1 y)) (f2c2Alg.mul_smul_comm c u1 x)).trans
                       (tmul_smul_left _ _ _)
                   map_smul_right := fun c x y =>
                     (congrArg (fun z => f2tmul (f2c2Alg.mul u1 x) z) (f2c2Alg.mul_smul_comm c v1 y)).trans
                       (tmul_smul_right _ _ _) }
    have hmul_zero_l : ∀ y : M.Carrier, mulT M.zero y = M.zero := fun y =>
      khom_map_zero (tensorLift (M := f2c2Alg.mod) (N := f2c2Alg.mod) (P := M) _)
    have hmul_add_l : ∀ x1 x2 y : M.Carrier,
        mulT (M.add x1 x2) y = M.add (mulT x1 y) (mulT x2 y) :=
      fun x1 x2 y => (tensorLift (M := f2c2Alg.mod) (N := f2c2Alg.mod) (P := M) _).map_add x1 x2
    have hmul_smul_l : ∀ (c : F2.Carrier) (x y : M.Carrier),
        mulT (M.smul c x) y = M.smul c (mulT x y) :=
      fun c x y => (tensorLift (M := f2c2Alg.mod) (N := f2c2Alg.mod) (P := M) _).map_smul c x
    have hmul_tmul_l : ∀ (u1 v1 : f2c2KMod.Carrier) (y : M.Carrier),
        mulT (f2tmul u1 v1) y = (mulRight u1 v1).toFun y := fun _ _ _ => rfl
    have hmul_zero_r : ∀ x : M.Carrier, mulT x M.zero = M.zero := fun x =>
      tensorHom_eq_of_tmul
        { toFun := fun u => mulT u M.zero
          map_add := fun u1 u2 => hmul_add_l u1 u2 M.zero
          map_smul := fun c u => hmul_smul_l c u M.zero }
        { toFun := fun _ => M.zero
          map_add := fun _ _ => (M.zero_add _).symm
          map_smul := fun c _ => (km_smul_zero M c).symm }
        (fun u1 v1 => (hmul_tmul_l u1 v1 M.zero).trans (khom_map_zero (mulRight u1 v1))) x
    have hmul_add_r : ∀ x y1 y2 : M.Carrier,
        mulT x (M.add y1 y2) = M.add (mulT x y1) (mulT x y2) :=
      fun x y1 y2 =>
        tensorHom_eq_of_tmul
          { toFun := fun u => mulT u (M.add y1 y2)
            map_add := fun u1 u2 => hmul_add_l u1 u2 (M.add y1 y2)
            map_smul := fun c u => hmul_smul_l c u (M.add y1 y2) }
          { toFun := fun u => M.add (mulT u y1) (mulT u y2)
            map_add := fun u1 u2 => by
              change M.add (mulT (M.add u1 u2) y1) (mulT (M.add u1 u2) y2) = _
              rw [hmul_add_l, hmul_add_l, km_add_four]
            map_smul := fun c u => by
              change M.add (mulT (M.smul c u) y1) (mulT (M.smul c u) y2) = _
              rw [hmul_smul_l, hmul_smul_l, M.smul_add] }
          (fun u1 v1 => (hmul_tmul_l u1 v1 (M.add y1 y2)).trans ((mulRight u1 v1).map_add y1 y2)) x
    have hmul_ee : mulT e e = e := rfl
    have hmul_eg : mulT e g = g := rfl
    have hmul_ge : mulT g e = g := rfl
    have hmul_gg : mulT g g = e := rfl
    change f2c2Comul (xor (and a1 b1) (and a2 b2), xor (and a1 b2) (and a2 b1)) =
      mulT (f2c2Comul (a1, a2)) (f2c2Comul (b1, b2))
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
                 h0, h1, h2, h3,
                 hmul_zero_l, hmul_zero_r, hmul_add_l, hmul_add_r,
                 hmul_ee, hmul_eg, hmul_ge, hmul_gg] <;>
      first
      | rfl
      | exact M.add_comm e g
      | exact (f2_add_self M e).symm
      | exact (f2_add_self M g).symm
      | (rw [M.add_comm g e]; exact (f2_add_self M (M.add e g)).symm)
  counit x := xor x.1 x.2
  counit_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  counit_smul := by intro c ⟨a1,a2⟩; cases c <;> cases a1 <;> cases a2 <;> rfl
  counit_one := rfl
  counit_mul := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  counit_comul_left := by
    intro ⟨a, b⟩
    let hcc := f2c2_comul_cases
    let L : KHom (tensorKMod f2c2KMod f2c2KMod) f2c2KMod :=
      tensorLift { toFun := fun x y => f2c2KMod.smul (xor x.1 x.2) y
                   map_add_left := by
                     intro ⟨x1,x2⟩ ⟨y1,y2⟩ ⟨z1,z2⟩
                     cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
                   map_add_right := by
                     intro ⟨x1,x2⟩ ⟨y1,y2⟩ ⟨z1,z2⟩
                     cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
                   map_smul_left := by
                     intro c ⟨x1,x2⟩ ⟨y1,y2⟩
                     cases c <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
                   map_smul_right := by
                     intro c ⟨x1,x2⟩ ⟨y1,y2⟩
                     cases c <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl }
    change L.toFun (f2c2Comul (a, b)) = (a, b)
    cases a <;> cases b
    · rw [hcc.1]; exact khom_map_zero L
    · rw [hcc.2.2.1]; rfl
    · rw [hcc.2.1]; rfl
    · rw [hcc.2.2.2, L.map_add]; rfl
  counit_comul_right := by
    intro ⟨a, b⟩
    let hcc := f2c2_comul_cases
    let L : KHom (tensorKMod f2c2KMod f2c2KMod) f2c2KMod :=
      tensorLift { toFun := fun x y => f2c2KMod.smul (xor y.1 y.2) x
                   map_add_left := by
                     intro ⟨x1,x2⟩ ⟨y1,y2⟩ ⟨z1,z2⟩
                     cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
                   map_add_right := by
                     intro ⟨x1,x2⟩ ⟨y1,y2⟩ ⟨z1,z2⟩
                     cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
                   map_smul_left := by
                     intro c ⟨x1,x2⟩ ⟨y1,y2⟩
                     cases c <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
                   map_smul_right := by
                     intro c ⟨x1,x2⟩ ⟨y1,y2⟩
                     cases c <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl }
    change L.toFun (f2c2Comul (a, b)) = (a, b)
    cases a <;> cases b
    · rw [hcc.1]; exact khom_map_zero L
    · rw [hcc.2.2.1]; rfl
    · rw [hcc.2.1]; rfl
    · rw [hcc.2.2.2, L.map_add]; rfl
  antipode x := x
  antipode_add := fun _ _ => rfl
  antipode_smul := fun _ _ => rfl
  antipode_left := by
    intro ⟨a, b⟩
    let hcc := f2c2_comul_cases
    let L : KHom (tensorKMod f2c2KMod f2c2KMod) f2c2KMod :=
      tensorLift { toFun := fun x y => f2c2Alg.mul x y
                   map_add_left := f2c2Alg.right_distrib
                   map_add_right := f2c2Alg.left_distrib
                   map_smul_left := f2c2Alg.smul_mul_assoc
                   map_smul_right := f2c2Alg.mul_smul_comm }
    change L.toFun (f2c2Comul (a, b)) = f2c2KMod.smul (xor a b) f2e
    cases a <;> cases b
    · rw [hcc.1]; exact khom_map_zero L
    · rw [hcc.2.2.1]; rfl
    · rw [hcc.2.1]; rfl
    · rw [hcc.2.2.2, L.map_add]; rfl
  antipode_right := by
    intro ⟨a, b⟩
    let hcc := f2c2_comul_cases
    let L : KHom (tensorKMod f2c2KMod f2c2KMod) f2c2KMod :=
      tensorLift { toFun := fun x y => f2c2Alg.mul x y
                   map_add_left := f2c2Alg.right_distrib
                   map_add_right := f2c2Alg.left_distrib
                   map_smul_left := f2c2Alg.smul_mul_assoc
                   map_smul_right := f2c2Alg.mul_smul_comm }
    change L.toFun (f2c2Comul (a, b)) = f2c2KMod.smul (xor a b) f2e
    cases a <;> cases b
    · rw [hcc.1]; exact khom_map_zero L
    · rw [hcc.2.2.1]; rfl
    · rw [hcc.2.1]; rfl
    · rw [hcc.2.2.2, L.map_add]; rfl

private def regRModF2C2 : RMod F2C2 where
  mod := f2c2KMod
  act r x := f2c2Alg.mul r x
  one_act := f2c2Alg.one_mul
  mul_act := f2c2Alg.mul_assoc
  act_add := f2c2Alg.left_distrib
  add_act := f2c2Alg.right_distrib
  act_smul := fun r c x => f2c2Alg.mul_smul_comm c r x
  smul_act := f2c2Alg.smul_mul_assoc

private def f2c2Res : FreeRRes F2C2 where
  C _ := regRModF2C2
  d _ :=
    { hom :=
        { toFun := fun x => (xor x.1 x.2, xor x.1 x.2)
          map_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
          map_smul := by intro c ⟨a1,a2⟩; cases c <;> cases a1 <;> cases a2 <;> rfl }
      map_act := by intro ⟨r1,r2⟩ ⟨x1,x2⟩; cases r1 <;> cases r2 <;> cases x1 <;> cases x2 <;> rfl }
  d_sq := by intro _ ⟨a,b⟩; cases a <;> cases b <;> rfl
  aug :=
    { hom :=
        { toFun := fun x => xor x.1 x.2
          map_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
          map_smul := by intro c ⟨a1,a2⟩; cases c <;> cases a1 <;> cases a2 <;> rfl }
      map_act := by intro ⟨r1,r2⟩ ⟨x1,x2⟩; cases r1 <;> cases r2 <;> cases x1 <;> cases x2 <;> rfl }
  aug_d := by intro ⟨a,b⟩; cases a <;> cases b <;> rfl
  Basis _ := Unit
  basis _ _ := f2e
  freeLift := fun {n} {M} f =>
    { hom :=
        { toFun := fun r => M.act r (f ())
          map_add := fun r1 r2 => M.add_act r1 r2 (f ())
          map_smul := fun c r => M.smul_act c r (f ()) }
      map_act := fun r1 r2 => M.mul_act r1 r2 (f ()) }
  freeLift_basis := fun {n} {M} f _ => M.one_act (f ())
  freeLift_uniq := fun {n} {M} g h hEq x => by
    have hx : x = regRModF2C2.act x f2e := (f2c2Alg.mul_one x).symm
    exact (congrArg g.hom.toFun hx).trans
      ((g.map_act x f2e).trans
        ((congrArg (M.act x) (hEq ())).trans
          ((h.map_act x f2e).symm.trans (congrArg h.hom.toFun hx.symm))))
  eta :=
    { toFun := fun c => (c, false)
      map_add := by intro a b; cases a <;> cases b <;> rfl
      map_smul := by intro c a; cases c <;> cases a <;> rfl }
  aug_eta := by intro c; cases c <;> rfl
  s _ :=
    { toFun := fun x => (x.2, false)
      map_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
      map_smul := by intro c ⟨a1,a2⟩; cases c <;> cases a1 <;> cases a2 <;> rfl }
  contract_zero := by intro ⟨a,b⟩; cases a <;> cases b <;> rfl
  contract_succ := by intro _ ⟨a,b⟩; cases a <;> cases b <;> rfl

private def f2b (n : Nat) : f2c2Res.Basis n := ()

private def f2c2Cocycle : Cochain f2c2Res 1 := f2c2Res.aug

private theorem f2c2Cocycle_isCocycle : IsCocycle f2c2Cocycle := f2c2Res.aug_d

/-- Explicit diagonal approximation on the non-bar periodic resolution `f2c2Res`:
`Δ_n(1)_p = 1 ⊗ g^p` (where `g = (false, true)`). -/
private def f2c2DiagGen (n : Nat) : (tensorComplexObj f2c2Res n).mod.Carrier :=
  fun p => f2tmul f2e (if p.val % 2 = 0 then f2e else f2g)

private def f2c2Diag : DiagApprox f2c2Res where
  chain :=
    { map := fun n => f2c2Res.freeLift (fun _ => f2c2DiagGen n)
      comm := fun n x =>
        f2c2Res.freeLift_uniq
          (RHom.comp (tensorComplexDiff f2c2Res n) (f2c2Res.freeLift (fun _ => f2c2DiagGen (n + 1))))
          (RHom.comp (f2c2Res.freeLift (fun _ => f2c2DiagGen n)) (f2c2Res.d n))
          (fun b => funext fun p => by
            let M := tensorKMod f2c2KMod f2c2KMod
            let T := tensorRMod regRModF2C2 regRModF2C2
            have hact : ∀ u : M.Carrier,
                T.act f2eg u = M.add u (T.act f2g u) := fun u => by
              have h1 : T.act (f2c2KMod.add f2e f2g) u =
                  M.add (T.act f2e u) (T.act f2g u) := T.add_act f2e f2g u
              have h2 : T.act f2e u = u := T.one_act u
              exact h1.trans (congrArg (fun z => M.add z _) h2)
            have hg_act : ∀ u v : f2c2KMod.Carrier,
                T.act f2g (f2tmul u v) =
                f2tmul (f2c2Alg.mul f2g u) (f2c2Alg.mul f2g v) := fun u v => by
              change (pairActHom regRModF2C2 regRModF2C2 u v).toFun (f2c2Comul (false, true)) = _
              rw [f2c2_comul_cases.2.2.1]; rfl
            have hstep :
                M.add
                  (f2tmul f2eg (if (p.val + 1) % 2 = 0 then f2e else f2g))
                  (signSmul M p.val (f2tmul f2e f2eg)) =
                T.act f2eg
                  (f2tmul f2e (if p.val % 2 = 0 then f2e else f2g)) := by
              rw [hact, hg_act]
              have hL : ∀ w : f2c2KMod.Carrier,
                  f2tmul f2eg w =
                  M.add (f2tmul f2e w) (f2tmul f2g w) := fun w =>
                tmul_add_left (K := F2) (M := f2c2KMod) (N := f2c2KMod) f2e f2g w
              have hR :
                  f2tmul f2e f2eg =
                  M.add (f2tmul f2e f2e) (f2tmul f2e f2g) :=
                tmul_add_right (K := F2) (M := f2c2KMod) (N := f2c2KMod) f2e f2e f2g
              rw [hL, hR]
              by_cases hp : p.val % 2 = 0
              · have hp1 : (p.val + 1) % 2 ≠ 0 := by omega
                dsimp only [signSmul]
                rw [if_pos hp, if_neg hp1, if_pos hp]
                change M.add
                  (M.add (f2tmul f2e f2g) (f2tmul f2g f2g))
                  (M.add (f2tmul f2e f2e) (f2tmul f2e f2g)) =
                  M.add (f2tmul f2e f2e) (f2tmul f2g f2g)
                rw [M.add_comm (f2tmul f2e f2e),
                    km_add_four M, f2_add_self M, M.zero_add, M.add_comm]
              · have hp1 : (p.val + 1) % 2 = 0 := by omega
                dsimp only [signSmul]
                rw [if_neg hp, if_pos hp1, if_neg hp, f2_neg_eq M]
                change M.add
                  (M.add (f2tmul f2e f2e) (f2tmul f2g f2e))
                  (M.add (f2tmul f2e f2e) (f2tmul f2e f2g)) =
                  M.add (f2tmul f2e f2g) (f2tmul f2g f2e)
                rw [km_add_four M, f2_add_self M, M.zero_add, M.add_comm]
            have hdt1 : ((tensorComplexDiff f2c2Res n).comp
                (f2c2Res.freeLift (fun _ => f2c2DiagGen (n + 1)))).hom.toFun (f2c2Res.basis (n + 1) b) p =
                M.add
                  (f2tmul f2eg (if (p.val + 1) % 2 = 0 then f2e else f2g))
                  (signSmul M p.val (f2tmul f2e f2eg)) := by
              change (tensorComplexDiff f2c2Res n).hom.toFun
                ((f2c2Res.freeLift (fun _ => f2c2DiagGen (n + 1))).hom.toFun (f2c2Res.basis (n + 1) b)) p = _
              rw [f2c2Res.freeLift_basis]
              by_cases hp : p.val % 2 = 0 <;>
                simp only [tensorComplexDiff, f2c2DiagGen, hp, ↓reduceIte] <;>
                rfl
            exact hdt1.trans hstep) x }
  aug_comm := fun x =>
    f2c2Res.freeLift_uniq
      (RHom.comp (tensorAug f2c2Res) (f2c2Res.freeLift (fun _ => f2c2DiagGen 0)))
      f2c2Res.aug
      (fun b => by
        change (tensorAug f2c2Res).hom.toFun
          ((f2c2Res.freeLift (fun _ => f2c2DiagGen 0)).hom.toFun (f2c2Res.basis 0 b)) = true
        rw [f2c2Res.freeLift_basis]; rfl) x

private theorem f2c2_cup_not_coboundary :
    ¬ IsCoboundary f2c2Res (cupProd f2c2Diag f2c2Cocycle f2c2Cocycle) := by
  rintro ⟨u, hu⟩
  have h1 := hu f2e
  have hlhs : (cupProd f2c2Diag f2c2Cocycle f2c2Cocycle).hom.toFun f2e = true := by
    change (kunnethProd f2c2Cocycle f2c2Cocycle).hom.toFun
      ((f2c2Res.freeLift (fun _ => f2c2DiagGen 2)).hom.toFun (f2c2Res.basis 2 (f2b 2))) = true
    rw [f2c2Res.freeLift_basis]; rfl
  have hrhs : (coboundary u).hom.toFun f2e = false := by
    change u.hom.toFun f2eg = false
    have hact : u.hom.toFun (regRModF2C2.act f2eg f2e) =
        (trivialMod F2C2).act f2eg (u.hom.toFun f2e) :=
      u.map_act f2eg f2e
    exact hact
  rw [hlhs, hrhs] at h1
  exact Bool.noConfusion h1

private def f2c2ZeroDiag : TensorChainMap f2c2Res where
  map n := rhomZero (f2c2Res.C n) (tensorComplexObj f2c2Res n)
  comm n _ := khom_map_zero (tensorComplexDiff f2c2Res n).hom

private theorem f2c2_zero_diag_fails (L : YonedaLift f2c2Res f2c2Cocycle) :
    ¬ Cohomologous f2c2Res
        (RHom.comp (kunnethProd f2c2Cocycle f2c2Cocycle) (f2c2ZeroDiag.map (1 + 1)))
        (yonedaProd f2c2Cocycle L) := by
  intro hcoh
  have hcup_yon := cupProd_cohom_yoneda f2c2Diag f2c2Cocycle f2c2Cocycle
    f2c2Cocycle_isCocycle f2c2Cocycle_isCocycle L
  have hcup_zero := cohomologous_trans f2c2Res hcup_yon (cohomologous_symm f2c2Res hcoh)
  rcases hcup_zero with ⟨u, hu⟩
  apply f2c2_cup_not_coboundary
  refine ⟨u, fun x => ?_⟩
  have hx := hu x
  have hz : (RHom.comp (kunnethProd f2c2Cocycle f2c2Cocycle) (f2c2ZeroDiag.map (1 + 1))).hom.toFun x = false :=
    khom_map_zero (kunnethProd f2c2Cocycle f2c2Cocycle).hom
  have hsub : (cochainSub (cupProd f2c2Diag f2c2Cocycle f2c2Cocycle)
      (RHom.comp (kunnethProd f2c2Cocycle f2c2Cocycle) (f2c2ZeroDiag.map (1 + 1)))).hom.toFun x =
      (cupProd f2c2Diag f2c2Cocycle f2c2Cocycle).hom.toFun x := by
    change xor ((cupProd f2c2Diag f2c2Cocycle f2c2Cocycle).hom.toFun x)
      ((RHom.comp (kunnethProd f2c2Cocycle f2c2Cocycle) (f2c2ZeroDiag.map (1 + 1))).hom.toFun x) = _
    rw [hz]; exact Bool.xor_false _
  exact hsub.symm.trans hx

end OMA.S_mo_104048.Proof

theorem OMA.solution : type_of% @OMA.S_mo_104048.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K R res
    exact ⟨OMA.S_mo_104048.Proof.kunneth_leibniz res,
           ⟨OMA.S_mo_104048.Proof.buildDiagApprox res⟩,
           fun Δ Δ' => ⟨OMA.S_mo_104048.Proof.buildTensorHomotopy Δ Δ'⟩⟩
  · intro K R res Δ Δ' p q a a' b b' ha _ha' hb hb' hcohA hcohB
    refine ⟨OMA.S_mo_104048.Proof.cupProd_isCocycle Δ ha hb, ?_, ?_, ?_, ?_⟩
    · exact OMA.S_mo_104048.Proof.cohomologous_trans res
        (OMA.S_mo_104048.Proof.cupProd_cohom_left Δ hb' hcohA)
        (OMA.S_mo_104048.Proof.cupProd_cohom_right Δ ha hcohB)
    · exact OMA.S_mo_104048.Proof.cupProd_diag_indep Δ Δ' ha hb
    · exact ⟨OMA.S_mo_104048.Proof.buildYonedaLift res b hb⟩
    · intro L
      exact OMA.S_mo_104048.Proof.cupProd_cohom_yoneda Δ a b ha hb L
  · exact ⟨OMA.S_mo_104048.Proof.F2, OMA.S_mo_104048.Proof.F2C2,
           OMA.S_mo_104048.Proof.f2c2Res, OMA.S_mo_104048.Proof.f2c2Diag,
           OMA.S_mo_104048.Proof.f2c2Cocycle,
           OMA.S_mo_104048.Proof.f2c2Cocycle_isCocycle,
           OMA.S_mo_104048.Proof.f2c2_cup_not_coboundary⟩
  · exact ⟨OMA.S_mo_104048.Proof.F2, OMA.S_mo_104048.Proof.F2C2,
           OMA.S_mo_104048.Proof.f2c2Res, OMA.S_mo_104048.Proof.f2c2Cocycle,
           OMA.S_mo_104048.Proof.f2c2ZeroDiag,
           OMA.S_mo_104048.Proof.f2c2Cocycle_isCocycle,
           OMA.S_mo_104048.Proof.f2c2_zero_diag_fails⟩
