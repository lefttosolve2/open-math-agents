import OMAStatements.S_mo_177430

namespace OMA.P_mo_177430

open OMA.S_mo_177430

universe u

/-! ## Section 1: Basic Module, Quotient, and Tensor Product Lemmas -/

private theorem add_zero_m {R : CommRing.{u}} (M : RModule R) (x : M.carrier) :
    M.add x M.zero = x :=
  (M.add_comm x M.zero).trans (M.zero_add x)

private theorem add_neg_m {R : CommRing.{u}} (M : RModule R) (x : M.carrier) :
    M.add x (M.neg x) = M.zero :=
  (M.add_comm x (M.neg x)).trans (M.neg_add_cancel x)

private theorem neg_zero_m {R : CommRing.{u}} (M : RModule R) :
    M.neg M.zero = M.zero := by
  calc M.neg M.zero
      = M.add (M.neg M.zero) M.zero := (add_zero_m M _).symm
    _ = M.zero := M.neg_add_cancel M.zero

private theorem neg_neg_m {R : CommRing.{u}} (M : RModule R) (x : M.carrier) :
    M.neg (M.neg x) = x := by
  calc M.neg (M.neg x)
      = M.add (M.neg (M.neg x)) M.zero := (add_zero_m M _).symm
    _ = M.add (M.neg (M.neg x)) (M.add (M.neg x) x) := by rw [M.neg_add_cancel]
    _ = M.add (M.add (M.neg (M.neg x)) (M.neg x)) x := (M.add_assoc _ _ _).symm
    _ = M.add M.zero x := by rw [M.neg_add_cancel]
    _ = x := M.zero_add x

private theorem neg_add_m {R : CommRing.{u}} (M : RModule R) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h1 : M.add (M.neg (M.add x y)) (M.add x y) = M.zero := M.neg_add_cancel (M.add x y)
  have h2 : M.add (M.add x y) (M.add (M.neg x) (M.neg y)) = M.zero := by
    calc M.add (M.add x y) (M.add (M.neg x) (M.neg y))
        = M.add x (M.add y (M.add (M.neg x) (M.neg y))) := M.add_assoc _ _ _
      _ = M.add x (M.add (M.neg x) (M.add y (M.neg y))) := by
            rw [← M.add_assoc y (M.neg x), M.add_comm y (M.neg x), M.add_assoc]
      _ = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := (M.add_assoc _ _ _).symm
      _ = M.add M.zero M.zero := by rw [add_neg_m, add_neg_m]
      _ = M.zero := M.zero_add _
  calc M.neg (M.add x y)
      = M.add (M.neg (M.add x y)) M.zero := (add_zero_m M _).symm
    _ = M.add (M.neg (M.add x y)) (M.add (M.add x y) (M.add (M.neg x) (M.neg y))) := by rw [h2]
    _ = M.add (M.add (M.neg (M.add x y)) (M.add x y)) (M.add (M.neg x) (M.neg y)) :=
          (M.add_assoc _ _ _).symm
    _ = M.add M.zero (M.add (M.neg x) (M.neg y)) := by rw [h1]
    _ = M.add (M.neg x) (M.neg y) := M.zero_add _

private theorem sub_eq_zero_iff {R : CommRing.{u}} (M : RModule R) (x y : M.carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    calc x = M.add x M.zero := (add_zero_m M x).symm
      _ = M.add x (M.add (M.neg y) y) := by rw [M.neg_add_cancel]
      _ = M.add (M.add x (M.neg y)) y := (M.add_assoc _ _ _).symm
      _ = M.add M.zero y := by rw [h]
      _ = y := M.zero_add y
  · intro h
    rw [h, add_neg_m]

private theorem smul_zero_m {R : CommRing.{u}} (M : RModule R) (r : R.carrier) :
    M.smul r M.zero = M.zero := by
  have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
    rw [← M.smul_add, M.zero_add]
  calc M.smul r M.zero
      = M.add (M.neg (M.smul r M.zero)) (M.add (M.smul r M.zero) (M.smul r M.zero)) := by
          rw [← M.add_assoc, M.neg_add_cancel, M.zero_add]
    _ = M.add (M.neg (M.smul r M.zero)) (M.smul r M.zero) := by rw [h1]
    _ = M.zero := M.neg_add_cancel _

private theorem zero_smul_m {R : CommRing.{u}} (M : RModule R) (x : M.carrier) :
    M.smul R.zero x = M.zero := by
  have h1 : M.add (M.smul R.zero x) (M.smul R.zero x) = M.smul R.zero x := by
    rw [← M.add_smul, R.zero_add]
  calc M.smul R.zero x
      = M.add (M.neg (M.smul R.zero x)) (M.add (M.smul R.zero x) (M.smul R.zero x)) := by
          rw [← M.add_assoc, M.neg_add_cancel, M.zero_add]
    _ = M.add (M.neg (M.smul R.zero x)) (M.smul R.zero x) := by rw [h1]
    _ = M.zero := M.neg_add_cancel _

private theorem lin_map_zero {R : CommRing.{u}} {M N : RModule R} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  have h1 : N.add (f.toFun M.zero) (f.toFun M.zero) = f.toFun M.zero := by
    rw [← f.map_add, M.zero_add]
  calc f.toFun M.zero
      = N.add (N.neg (f.toFun M.zero)) (N.add (f.toFun M.zero) (f.toFun M.zero)) := by
          rw [← N.add_assoc, N.neg_add_cancel, N.zero_add]
    _ = N.add (N.neg (f.toFun M.zero)) (f.toFun M.zero) := by rw [h1]
    _ = N.zero := N.neg_add_cancel _

private theorem lin_map_neg {R : CommRing.{u}} {M N : RModule R} (f : LinMap M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have hsum : N.add (f.toFun x) (f.toFun (M.neg x)) = N.zero := by
    rw [← f.map_add, add_neg_m, lin_map_zero]
  calc f.toFun (M.neg x)
      = N.add N.zero (f.toFun (M.neg x)) := (N.zero_add _).symm
    _ = N.add (N.add (N.neg (f.toFun x)) (f.toFun x)) (f.toFun (M.neg x)) := by
          rw [N.neg_add_cancel]
    _ = N.add (N.neg (f.toFun x)) (N.add (f.toFun x) (f.toFun (M.neg x))) := N.add_assoc _ _ _
    _ = N.add (N.neg (f.toFun x)) N.zero := by rw [hsum]
    _ = N.neg (f.toFun x) := add_zero_m N _

private theorem lin_map_sub {R : CommRing.{u}} {M N : RModule R} (f : LinMap M N)
    (x y : M.carrier) :
    f.toFun (M.add x (M.neg y)) = N.add (f.toFun x) (N.neg (f.toFun y)) := by
  rw [f.map_add, lin_map_neg]

private theorem quotRel_refl {R : CommRing.{u}} (M : RModule R) (S : Submodule M) (x : M.carrier) :
    QuotRel M S x x := by
  show S.mem (M.add x (M.neg x))
  rw [add_neg_m]
  exact S.zero_mem

private theorem quotRel_symm {R : CommRing.{u}} (M : RModule R) (S : Submodule M)
    {x y : M.carrier} (h : QuotRel M S x y) : QuotRel M S y x := by
  show S.mem (M.add y (M.neg x))
  have heq : M.add y (M.neg x) = M.neg (M.add x (M.neg y)) := by
    rw [neg_add_m, neg_neg_m, M.add_comm]
  rw [heq]
  exact S.neg_mem h

private theorem quotRel_trans {R : CommRing.{u}} (M : RModule R) (S : Submodule M)
    {x y z : M.carrier} (h1 : QuotRel M S x y) (h2 : QuotRel M S y z) : QuotRel M S x z := by
  show S.mem (M.add x (M.neg z))
  have heq : M.add x (M.neg z) = M.add (M.add x (M.neg y)) (M.add y (M.neg z)) := by
    calc M.add x (M.neg z)
        = M.add x (M.add M.zero (M.neg z)) := by rw [M.zero_add]
      _ = M.add x (M.add (M.add (M.neg y) y) (M.neg z)) := by rw [M.neg_add_cancel]
      _ = M.add x (M.add (M.neg y) (M.add y (M.neg z))) := by rw [M.add_assoc]
      _ = M.add (M.add x (M.neg y)) (M.add y (M.neg z)) := (M.add_assoc _ _ _).symm
  rw [heq]
  exact S.add_mem h1 h2

private theorem quotMk_eq_iff {R : CommRing.{u}} (M : RModule R) (S : Submodule M)
    (x y : M.carrier) :
    quotMk M S x = quotMk M S y ↔ QuotRel M S x y := by
  constructor
  · intro h
    have hpred : Quot.lift (fun z => QuotRel M S x z)
        (fun a b hab => propext ⟨fun hxa => quotRel_trans M S hxa hab,
          fun hxb => quotRel_trans M S hxb (quotRel_symm M S hab)⟩)
        (quotMk M S x) =
      Quot.lift (fun z => QuotRel M S x z)
        (fun a b hab => propext ⟨fun hxa => quotRel_trans M S hxa hab,
          fun hxb => quotRel_trans M S hxb (quotRel_symm M S hab)⟩)
        (quotMk M S y) := congrArg _ h
    exact Eq.mp hpred (quotRel_refl M S x)
  · exact Quot.sound

private theorem quotMk_eq_zero_iff {R : CommRing.{u}} (M : RModule R) (S : Submodule M)
    (x : M.carrier) :
    quotMk M S x = (quotMod M S).zero ↔ S.mem x := by
  rw [show (quotMod M S).zero = quotMk M S M.zero from rfl, quotMk_eq_iff]
  show S.mem (M.add x (M.neg M.zero)) ↔ S.mem x
  rw [neg_zero_m, add_zero_m]

private theorem tmul_zero_right {R : CommRing.{u}} {M N : RModule R} (m : M.carrier) :
    tmul m N.zero = (tensorMod M N).zero := by
  have h1 : tmul m N.zero = tmul m (N.smul R.zero N.zero) := by rw [zero_smul_m]
  have h2 : tmul m (N.smul R.zero N.zero) = tmul (M.smul R.zero m) N.zero :=
    (Quot.sound (TensorRel.smul_mid R.zero m N.zero)).symm
  have h3 : tmul (M.smul R.zero m) N.zero = tmul M.zero N.zero := by rw [zero_smul_m]
  have h4 : tmul M.zero N.zero = (tensorMod M N).zero := Quot.sound (TensorRel.zero_left N.zero)
  exact h1.trans (h2.trans (h3.trans h4))

private def tensorFold {R : CommRing.{u}} {M N P : RModule R}
    (B : M.carrier → N.carrier → P.carrier) :
    List (M.carrier × N.carrier) → P.carrier
  | [] => P.zero
  | p :: t => P.add (B p.1 p.2) (tensorFold B t)

private theorem tensorFold_append {R : CommRing.{u}} {M N P : RModule R}
    (B : M.carrier → N.carrier → P.carrier)
    (l1 l2 : List (M.carrier × N.carrier)) :
    tensorFold B (l1 ++ l2) = P.add (tensorFold B l1) (tensorFold B l2) := by
  induction l1 with
  | nil => exact (P.zero_add _).symm
  | cons p t ih =>
      show P.add (B p.1 p.2) (tensorFold B (t ++ l2)) =
        P.add (P.add (B p.1 p.2) (tensorFold B t)) (tensorFold B l2)
      rw [ih, P.add_assoc]

private def tensorLift {R : CommRing.{u}} {M N P : RModule R}
    (B : M.carrier → N.carrier → P.carrier)
    (h_zero_l : ∀ n, B M.zero n = P.zero)
    (h_add_l : ∀ m1 m2 n, B (M.add m1 m2) n = P.add (B m1 n) (B m2 n))
    (h_add_r : ∀ m n1 n2, B m (N.add n1 n2) = P.add (B m n1) (B m n2))
    (h_smul_l : ∀ r m n, B (M.smul r m) n = P.smul r (B m n))
    (h_smul_r : ∀ r m n, B m (N.smul r n) = P.smul r (B m n)) :
    LinMap (tensorMod M N) P where
  toFun :=
    Quot.lift (tensorFold B) (fun _ _ h => by
      induction h with
      | add_comm l1 l2 =>
          rw [tensorFold_append, tensorFold_append, P.add_comm]
      | zero_left n =>
          show P.add (B M.zero n) P.zero = P.zero
          rw [h_zero_l n, P.zero_add]
      | add_left m1 m2 n =>
          show P.add (B (M.add m1 m2) n) P.zero = P.add (B m1 n) (P.add (B m2 n) P.zero)
          rw [h_add_l, add_zero_m, add_zero_m]
      | add_right m n1 n2 =>
          show P.add (B m (N.add n1 n2)) P.zero = P.add (B m n1) (P.add (B m n2) P.zero)
          rw [h_add_r, add_zero_m, add_zero_m]
      | smul_mid r m n =>
          show P.add (B (M.smul r m) n) P.zero = P.add (B m (N.smul r n)) P.zero
          rw [h_smul_l, h_smul_r]
      | append_left l _ ih =>
          rw [tensorFold_append, tensorFold_append, ih]
      | append_right l _ ih =>
          rw [tensorFold_append, tensorFold_append, ih])
  map_add a b := by
    induction a using Quot.ind with | _ l1 =>
    induction b using Quot.ind with | _ l2 =>
    exact tensorFold_append B l1 l2
  map_smul r a := by
    induction a using Quot.ind with | _ l =>
    induction l with
    | nil => exact (smul_zero_m P r).symm
    | cons p t ih =>
        show P.add (B (M.smul r p.1) p.2) (tensorFold B (t.map (fun q => (M.smul r q.1, q.2)))) =
          P.smul r (P.add (B p.1 p.2) (tensorFold B t))
        have ih' : tensorFold B (t.map (fun q => (M.smul r q.1, q.2))) =
            P.smul r (tensorFold B t) := ih
        rw [h_smul_l, ih', P.smul_add]

private theorem tensorLift_tmul {R : CommRing.{u}} {M N P : RModule R}
    (B : M.carrier → N.carrier → P.carrier)
    (h_zero_l : ∀ n, B M.zero n = P.zero)
    (h_add_l : ∀ m1 m2 n, B (M.add m1 m2) n = P.add (B m1 n) (B m2 n))
    (h_add_r : ∀ m n1 n2, B m (N.add n1 n2) = P.add (B m n1) (B m n2))
    (h_smul_l : ∀ r m n, B (M.smul r m) n = P.smul r (B m n))
    (h_smul_r : ∀ r m n, B m (N.smul r n) = P.smul r (B m n))
    (m : M.carrier) (n : N.carrier) :
    (tensorLift B h_zero_l h_add_l h_add_r h_smul_l h_smul_r).toFun (tmul m n) = B m n :=
  add_zero_m P (B m n)

private theorem tensor_linMap_ext {R : CommRing.{u}} {M N P : RModule R}
    (f g : LinMap (tensorMod M N) P)
    (h : ∀ m n, f.toFun (tmul m n) = g.toFun (tmul m n)) :
    ∀ x, f.toFun x = g.toFun x := by
  intro x
  induction x using Quot.ind with | _ l =>
  induction l with
  | nil =>
      exact (lin_map_zero f).trans (lin_map_zero g).symm
  | cons p t ih =>
      have hcons : Quot.mk (TensorRel M N) (p :: t) =
          (tensorMod M N).add (tmul p.1 p.2) (Quot.mk (TensorRel M N) t) := rfl
      have h1 : f.toFun ((tensorMod M N).add (tmul p.1 p.2) (Quot.mk (TensorRel M N) t)) =
          P.add (f.toFun (tmul p.1 p.2)) (f.toFun (Quot.mk (TensorRel M N) t)) := f.map_add _ _
      have h2 : g.toFun ((tensorMod M N).add (tmul p.1 p.2) (Quot.mk (TensorRel M N) t)) =
          P.add (g.toFun (tmul p.1 p.2)) (g.toFun (Quot.mk (TensorRel M N) t)) := g.map_add _ _
      have hmid : P.add (f.toFun (tmul p.1 p.2)) (f.toFun (Quot.mk (TensorRel M N) t)) =
          P.add (g.toFun (tmul p.1 p.2)) (g.toFun (Quot.mk (TensorRel M N) t)) := by
        rw [h p.1 p.2, ih]
      exact (congrArg f.toFun hcons).trans (h1.trans (hmid.trans
        (h2.symm.trans (congrArg g.toFun hcons.symm))))

/-! ## Section 2: Snake Lemma Connecting Homomorphism and Long Exact Sequence -/

private theorem connecting_exists {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (hses : IsShortExact u v)
    (n : Nat) (z'' : Cocycle C'' n) :
    ∃ (c' : Cocycle C' (n + 1)) (c : (C.obj n).carrier),
      (v.f n).toFun c = z''.1 ∧ (u.f (n + 1)).toFun c'.1 = (C.d n).toFun c := by
  rcases hses.v_surj n z''.1 with ⟨c, hc⟩
  have hvd : (v.f (n + 1)).toFun ((C.d n).toFun c) = (C''.obj (n + 1)).zero := by
    rw [← v.comm n c, hc, z''.2]
  rcases (hses.exact (n + 1) ((C.d n).toFun c)).mp hvd with ⟨c', hc'⟩
  have hc'_cocycle : (C'.d (n + 1)).toFun c' = (C'.obj (n + 2)).zero := by
    apply hses.u_inj (n + 2)
    rw [← u.comm (n + 1) c', hc', C.d_comp_d n c, lin_map_zero]
  exact ⟨⟨c', hc'_cocycle⟩, c, hc, hc'⟩

private theorem connecting_unique {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (hses : IsShortExact u v)
    (n : Nat) {z1 z2 : Cocycle C'' n}
    (hz : QuotRel (cocycleMod C'' n) (coboundarySub C'' n) z1 z2)
    {c1 c2 : (C.obj n).carrier} {c1' c2' : Cocycle C' (n + 1)}
    (hv1 : (v.f n).toFun c1 = z1.1) (hu1 : (u.f (n + 1)).toFun c1'.1 = (C.d n).toFun c1)
    (hv2 : (v.f n).toFun c2 = z2.1) (hu2 : (u.f (n + 1)).toFun c2'.1 = (C.d n).toFun c2) :
    cohomologyClass C' (n + 1) c1' = cohomologyClass C' (n + 1) c2' := by
  apply Quot.sound
  cases n with
  | zero =>
      have hdiff0 : (C''.obj 0).add z1.1 ((C''.obj 0).neg z2.1) = (C''.obj 0).zero := hz
      have hvc : (v.f 0).toFun ((C.obj 0).add c1 ((C.obj 0).neg c2)) = (C''.obj 0).zero := by
        rw [lin_map_sub, hv1, hv2, hdiff0]
      rcases (hses.exact 0 _).mp hvc with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply hses.u_inj 1
      show (u.f 1).toFun ((C'.d 0).toFun a) =
        (u.f 1).toFun ((C'.obj 1).add c1'.1 ((C'.obj 1).neg c2'.1))
      have hu1' : (u.f 1).toFun c1'.1 = (C.d 0).toFun c1 := hu1
      have hu2' : (u.f 1).toFun c2'.1 = (C.d 0).toFun c2 := hu2
      rw [← u.comm 0 a, ha, lin_map_sub, lin_map_sub, hu1', hu2']
  | succ k =>
      rcases hz with ⟨w'', hw''⟩
      have hw''_eq : (C''.d k).toFun w'' =
          (C''.obj (k + 1)).add z1.1 ((C''.obj (k + 1)).neg z2.1) := hw''
      rcases hses.v_surj k w'' with ⟨w, hw⟩
      let diffC := (C.obj (k + 1)).add ((C.obj (k + 1)).add c1 ((C.obj (k + 1)).neg c2))
        ((C.obj (k + 1)).neg ((C.d k).toFun w))
      have hvdiff : (v.f (k + 1)).toFun diffC = (C''.obj (k + 1)).zero := by
        show (v.f (k + 1)).toFun ((C.obj (k + 1)).add ((C.obj (k + 1)).add c1 ((C.obj (k + 1)).neg c2))
          ((C.obj (k + 1)).neg ((C.d k).toFun w))) = (C''.obj (k + 1)).zero
        rw [lin_map_sub, lin_map_sub, hv1, hv2, ← v.comm k w, hw, hw''_eq, add_neg_m]
      rcases (hses.exact (k + 1) diffC).mp hvdiff with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply hses.u_inj (k + 2)
      show (u.f (k + 2)).toFun ((C'.d (k + 1)).toFun a) =
        (u.f (k + 2)).toFun ((C'.obj (k + 2)).add c1'.1 ((C'.obj (k + 2)).neg c2'.1))
      rw [← u.comm (k + 1) a, ha]
      show (C.d (k + 1)).toFun ((C.obj (k + 1)).add ((C.obj (k + 1)).add c1 ((C.obj (k + 1)).neg c2))
        ((C.obj (k + 1)).neg ((C.d k).toFun w))) =
        (u.f (k + 2)).toFun ((C'.obj (k + 2)).add c1'.1 ((C'.obj (k + 2)).neg c2'.1))
      rw [lin_map_sub, C.d_comp_d k w, neg_zero_m, add_zero_m, lin_map_sub,
        lin_map_sub, hu1, hu2]

noncomputable def connectingHom {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (hses : IsShortExact u v) (n : Nat) :
    LinMap (cohomologyMod C'' n) (cohomologyMod C' (n + 1)) where
  toFun :=
    Quot.lift
      (fun z'' : Cocycle C'' n =>
        cohomologyClass C' (n + 1) (Classical.choose (connecting_exists hses n z'')))
      (fun z1 z2 hz => by
        let h1 := Classical.choose_spec (connecting_exists hses n z1)
        let h2 := Classical.choose_spec (connecting_exists hses n z2)
        exact connecting_unique hses n hz
          (Classical.choose_spec h1).1 (Classical.choose_spec h1).2
          (Classical.choose_spec h2).1 (Classical.choose_spec h2).2)
  map_add a b := by
    induction a using Quot.ind with | _ z1 =>
    induction b using Quot.ind with | _ z2 =>
    let h1 := Classical.choose_spec (connecting_exists hses n z1)
    let h2 := Classical.choose_spec (connecting_exists hses n z2)
    let h12 := Classical.choose_spec (connecting_exists hses n ((cocycleMod C'' n).add z1 z2))
    let c1 := Classical.choose h1
    let c2 := Classical.choose h2
    let c1' := Classical.choose (connecting_exists hses n z1)
    let c2' := Classical.choose (connecting_exists hses n z2)
    have hv12 : (v.f n).toFun ((C.obj n).add c1 c2) = ((cocycleMod C'' n).add z1 z2).1 := by
      rw [(v.f n).map_add, (Classical.choose_spec h1).1, (Classical.choose_spec h2).1]; rfl
    have hu12 : (u.f (n + 1)).toFun ((cocycleMod C' (n + 1)).add c1' c2').1 =
        (C.d n).toFun ((C.obj n).add c1 c2) := by
      show (u.f (n + 1)).toFun ((C'.obj (n + 1)).add c1'.1 c2'.1) =
        (C.d n).toFun ((C.obj n).add c1 c2)
      rw [(u.f (n + 1)).map_add, (Classical.choose_spec h1).2, (Classical.choose_spec h2).2,
        (C.d n).map_add]
    exact connecting_unique hses n (quotRel_refl _ _ _)
      (Classical.choose_spec h12).1 (Classical.choose_spec h12).2 hv12 hu12
  map_smul r a := by
    induction a using Quot.ind with | _ z =>
    let h1 := Classical.choose_spec (connecting_exists hses n z)
    let hr := Classical.choose_spec (connecting_exists hses n ((cocycleMod C'' n).smul r z))
    let c1 := Classical.choose h1
    let c1' := Classical.choose (connecting_exists hses n z)
    have hvr : (v.f n).toFun ((C.obj n).smul r c1) = ((cocycleMod C'' n).smul r z).1 := by
      rw [(v.f n).map_smul, (Classical.choose_spec h1).1]; rfl
    have hur : (u.f (n + 1)).toFun ((cocycleMod C' (n + 1)).smul r c1').1 =
        (C.d n).toFun ((C.obj n).smul r c1) := by
      show (u.f (n + 1)).toFun ((C'.obj (n + 1)).smul r c1'.1) =
        (C.d n).toFun ((C.obj n).smul r c1)
      rw [(u.f (n + 1)).map_smul, (Classical.choose_spec h1).2, (C.d n).map_smul]
    exact connecting_unique hses n (quotRel_refl _ _ _)
      (Classical.choose_spec hr).1 (Classical.choose_spec hr).2 hvr hur

theorem connectingHom_isConnectingHom {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (hses : IsShortExact u v) (n : Nat) :
    IsConnectingHom u v n (connectingHom hses n) := by
  intro z'' c c' hv hu
  let h1 := Classical.choose_spec (connecting_exists hses n z'')
  exact connecting_unique hses n (quotRel_refl _ _ _)
    (Classical.choose_spec h1).1 (Classical.choose_spec h1).2 hv hu

theorem cohomology_u0_inj {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (hses : IsShortExact u v) :
    ∀ x y, (cohomologyMap u 0).toFun x = (cohomologyMap u 0).toFun y → x = y := by
  intro x y hxy
  induction x using Quot.ind with | _ z1 =>
  induction y using Quot.ind with | _ z2 =>
  have hrel := (quotMk_eq_iff (cocycleMod C 0) (coboundarySub C 0) _ _).mp hxy
  have hsub : (C.obj 0).add ((u.f 0).toFun z1.1) ((C.obj 0).neg ((u.f 0).toFun z2.1)) =
      (C.obj 0).zero := hrel
  have heq : (u.f 0).toFun z1.1 = (u.f 0).toFun z2.1 := (sub_eq_zero_iff (C.obj 0) _ _).mp hsub
  exact congrArg (cohomologyClass C' 0) (Subtype.ext (hses.u_inj 0 z1.1 z2.1 heq))

private theorem exact_at_C {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (hses : IsShortExact u v) (n : Nat) :
    ∀ y, (cohomologyMap v n).toFun y = (cohomologyMod C'' n).zero ↔
      ∃ x, (cohomologyMap u n).toFun x = y := by
  intro y
  induction y using Quot.ind with | _ z =>
  constructor
  · intro hv0
    have hmem := (quotMk_eq_zero_iff (cocycleMod C'' n) (coboundarySub C'' n) _).mp hv0
    cases n with
    | zero =>
        have hzv : (v.f 0).toFun z.1 = (C''.obj 0).zero := hmem
        rcases (hses.exact 0 z.1).mp hzv with ⟨x, hx⟩
        have hx_coc : (C'.d 0).toFun x = (C'.obj 1).zero := by
          apply hses.u_inj 1
          rw [← u.comm 0 x, hx, z.2, lin_map_zero]
        exact ⟨cohomologyClass C' 0 ⟨x, hx_coc⟩,
          congrArg (cohomologyClass C 0) (Subtype.ext hx)⟩
    | succ k =>
        rcases hmem with ⟨w'', hw''⟩
        rcases hses.v_surj k w'' with ⟨w, hw⟩
        let z0 := (C.obj (k + 1)).add z.1 ((C.obj (k + 1)).neg ((C.d k).toFun w))
        have hvz0 : (v.f (k + 1)).toFun z0 = (C''.obj (k + 1)).zero := by
          show (v.f (k + 1)).toFun ((C.obj (k + 1)).add z.1 ((C.obj (k + 1)).neg ((C.d k).toFun w))) =
            (C''.obj (k + 1)).zero
          rw [lin_map_sub, ← v.comm k w, hw, hw'', add_neg_m]
        rcases (hses.exact (k + 1) z0).mp hvz0 with ⟨x, hx⟩
        have hx_coc : (C'.d (k + 1)).toFun x = (C'.obj (k + 2)).zero := by
          apply hses.u_inj (k + 2)
          rw [← u.comm (k + 1) x, hx]
          show (C.d (k + 1)).toFun ((C.obj (k + 1)).add z.1 ((C.obj (k + 1)).neg ((C.d k).toFun w))) =
            (u.f (k + 2)).toFun (C'.obj (k + 2)).zero
          rw [lin_map_sub, z.2, C.d_comp_d k w, neg_zero_m, (C.obj (k + 2)).zero_add, lin_map_zero]
        refine ⟨cohomologyClass C' (k + 1) ⟨x, hx_coc⟩, Quot.sound ?_⟩
        refine ⟨(C.obj k).neg w, ?_⟩
        show (C.d k).toFun ((C.obj k).neg w) =
          (C.obj (k + 1)).add ((u.f (k + 1)).toFun x) ((C.obj (k + 1)).neg z.1)
        rw [lin_map_neg, hx]
        show (C.obj (k + 1)).neg ((C.d k).toFun w) =
          (C.obj (k + 1)).add ((C.obj (k + 1)).add z.1 ((C.obj (k + 1)).neg ((C.d k).toFun w)))
            ((C.obj (k + 1)).neg z.1)
        rw [(C.obj (k + 1)).add_comm z.1, (C.obj (k + 1)).add_assoc, add_neg_m, add_zero_m]
  · rintro ⟨x, hx⟩
    rw [← hx]
    induction x using Quot.ind with | _ z' =>
    change cohomologyClass C'' n
        ⟨(v.f n).toFun ((u.f n).toFun z'.1), by
          rw [v.comm n, u.comm n, z'.2, lin_map_zero, lin_map_zero]⟩ =
      (cohomologyMod C'' n).zero
    apply (quotMk_eq_zero_iff (cocycleMod C'' n) (coboundarySub C'' n) _).mpr
    have hvu : (v.f n).toFun ((u.f n).toFun z'.1) = (C''.obj n).zero :=
      (hses.exact n _).mpr ⟨z'.1, rfl⟩
    cases n with
    | zero => exact hvu
    | succ k => exact ⟨(C''.obj k).zero, (lin_map_zero (C''.d k)).trans hvu.symm⟩

private theorem exact_at_C'' {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (hses : IsShortExact u v) (n : Nat) :
    ∀ y, (connectingHom hses n).toFun y = (cohomologyMod C' (n + 1)).zero ↔
      ∃ x, (cohomologyMap v n).toFun x = y := by
  intro y
  induction y using Quot.ind with | _ z'' =>
  constructor
  · intro hδ0
    let h1 := Classical.choose_spec (connecting_exists hses n z'')
    let c := Classical.choose h1
    let c' := Classical.choose (connecting_exists hses n z'')
    have hc_v : (v.f n).toFun c = z''.1 := (Classical.choose_spec h1).1
    have hc_u : (u.f (n + 1)).toFun c'.1 = (C.d n).toFun c := (Classical.choose_spec h1).2
    have hmem := (quotMk_eq_zero_iff (cocycleMod C' (n + 1)) (coboundarySub C' (n + 1)) c').mp hδ0
    rcases hmem with ⟨a, ha⟩
    let c0 := (C.obj n).add c ((C.obj n).neg ((u.f n).toFun a))
    have hc0_coc : (C.d n).toFun c0 = (C.obj (n + 1)).zero := by
      show (C.d n).toFun ((C.obj n).add c ((C.obj n).neg ((u.f n).toFun a))) = (C.obj (n + 1)).zero
      rw [lin_map_sub, u.comm n a, ha, hc_u, add_neg_m]
    have hvc0 : (v.f n).toFun c0 = z''.1 := by
      show (v.f n).toFun ((C.obj n).add c ((C.obj n).neg ((u.f n).toFun a))) = z''.1
      have hvu : (v.f n).toFun ((u.f n).toFun a) = (C''.obj n).zero :=
        (hses.exact n _).mpr ⟨a, rfl⟩
      rw [lin_map_sub, hc_v, hvu, neg_zero_m, add_zero_m]
    exact ⟨cohomologyClass C n ⟨c0, hc0_coc⟩,
      congrArg (cohomologyClass C'' n) (Subtype.ext hvc0)⟩
  · rintro ⟨x, hx⟩
    rw [← hx]
    induction x using Quot.ind with | _ z =>
    have hδ := connectingHom_isConnectingHom hses n
      ⟨(v.f n).toFun z.1, by rw [v.comm n z.1, z.2, lin_map_zero]⟩
      z.1 (cocycleMod C' (n + 1)).zero rfl (by
        show (u.f (n + 1)).toFun (C'.obj (n + 1)).zero = (C.d n).toFun z.1
        rw [lin_map_zero, z.2])
    exact hδ

private theorem exact_at_C' {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (hses : IsShortExact u v) (n : Nat) :
    ∀ y, (cohomologyMap u (n + 1)).toFun y = (cohomologyMod C (n + 1)).zero ↔
      ∃ x, (connectingHom hses n).toFun x = y := by
  intro y
  induction y using Quot.ind with | _ z' =>
  constructor
  · intro hu0
    have hmem := (quotMk_eq_zero_iff (cocycleMod C (n + 1)) (coboundarySub C (n + 1)) _).mp hu0
    rcases hmem with ⟨c, hc⟩
    have hvc_coc : (C''.d n).toFun ((v.f n).toFun c) = (C''.obj (n + 1)).zero := by
      rw [v.comm n c, hc]
      exact (hses.exact (n + 1) _).mpr ⟨z'.1, rfl⟩
    let z'' : Cocycle C'' n := ⟨(v.f n).toFun c, hvc_coc⟩
    refine ⟨cohomologyClass C'' n z'', ?_⟩
    exact connectingHom_isConnectingHom hses n z'' c z' rfl hc.symm
  · rintro ⟨x, hx⟩
    rw [← hx]
    induction x using Quot.ind with | _ z'' =>
    let h1 := Classical.choose_spec (connecting_exists hses n z'')
    let c := Classical.choose h1
    let c' := Classical.choose (connecting_exists hses n z'')
    change cohomologyClass C (n + 1)
        ⟨(u.f (n + 1)).toFun c'.1, by rw [u.comm (n + 1), c'.2, lin_map_zero]⟩ =
      (cohomologyMod C (n + 1)).zero
    apply (quotMk_eq_zero_iff (cocycleMod C (n + 1)) (coboundarySub C (n + 1)) _).mpr
    exact ⟨c, (Classical.choose_spec h1).2.symm⟩

theorem longSeq_exact_aux_clean {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (hses : IsShortExact u v) :
    ∀ m n y,
      (longSeqDiffAux u v (connectingHom hses) n (m + 1)).toFun y =
        (longSeqObjAux C' C C'' n (m + 2)).zero ↔
      ∃ x, (longSeqDiffAux u v (connectingHom hses) n m).toFun x = y := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro n y
      match m with
      | 0 => exact exact_at_C hses n y
      | 1 => exact exact_at_C'' hses n y
      | 2 => exact exact_at_C' hses n y
      | k + 3 => exact ih k (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) (n + 1) y

theorem longSeq_d_comp_d {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (hses : IsShortExact u v) :
    ∀ m x,
      (longSeqDiffAux u v (connectingHom hses) 0 (m + 1)).toFun
        ((longSeqDiffAux u v (connectingHom hses) 0 m).toFun x) =
      (longSeqObjAux C' C C'' 0 (m + 2)).zero := by
  intro m x
  exact (longSeq_exact_aux_clean hses m 0 _).mpr ⟨x, rfl⟩

/-! ## Section 3: Canonical Base-Change Map and Morphism of Cochain Complexes -/

private def baseChangeBilin {R : CommRing.{u}} (C : CochainComplex R) (M : RModule R) (n : Nat) :
    (cohomologyMod C n).carrier → M.carrier → (cohomologyMod (tensorComplex C M) n).carrier :=
  fun q m =>
    Quot.lift
      (fun z : Cocycle C n => cohomologyClass (tensorComplex C M) n (cocycleTensor C M n z m))
      (fun z1 z2 hz => Quot.sound (by
        cases n with
        | zero =>
            have hz0 : (C.obj 0).add z1.1 ((C.obj 0).neg z2.1) = (C.obj 0).zero := hz
            show (tensorMod (C.obj 0) M).add (tmul z1.1 m)
                ((tensorMod (C.obj 0) M).neg (tmul z2.1 m)) =
              (tensorMod (C.obj 0) M).zero
            have hadd : (tensorMod (C.obj 0) M).add (tmul z1.1 m)
                ((tensorMod (C.obj 0) M).neg (tmul z2.1 m)) =
                tmul ((C.obj 0).add z1.1 ((C.obj 0).neg z2.1)) m :=
              (Quot.sound (TensorRel.add_left z1.1 ((C.obj 0).neg z2.1) m)).symm
            rw [hadd, hz0]
            exact Quot.sound (TensorRel.zero_left m)
        | succ k =>
            rcases hz with ⟨a, ha⟩
            have ha' : (C.d k).toFun a = (C.obj (k + 1)).add z1.1 ((C.obj (k + 1)).neg z2.1) := ha
            refine ⟨tmul a m, ?_⟩
            show (tensorMapLeft (C.d k) M).toFun (tmul a m) =
              (tensorMod (C.obj (k + 1)) M).add (tmul z1.1 m)
                ((tensorMod (C.obj (k + 1)) M).neg (tmul z2.1 m))
            have h1 : (tensorMapLeft (C.d k) M).toFun (tmul a m) = tmul ((C.d k).toFun a) m := rfl
            have h2 : tmul ((C.d k).toFun a) m =
                tmul ((C.obj (k + 1)).add z1.1 ((C.obj (k + 1)).neg z2.1)) m := by rw [ha']
            have h3 : tmul ((C.obj (k + 1)).add z1.1 ((C.obj (k + 1)).neg z2.1)) m =
                (tensorMod (C.obj (k + 1)) M).add (tmul z1.1 m)
                  ((tensorMod (C.obj (k + 1)) M).neg (tmul z2.1 m)) :=
              Quot.sound (TensorRel.add_left z1.1 ((C.obj (k + 1)).neg z2.1) m)
            exact h1.trans (h2.trans h3)))
      q

private def baseChangeMap {R : CommRing.{u}} (C : CochainComplex R) (M : RModule R) (n : Nat) :
    LinMap (tensorMod (cohomologyMod C n) M) (cohomologyMod (tensorComplex C M) n) :=
  tensorLift (baseChangeBilin C M n)
    (fun m => by
      show cohomologyClass (tensorComplex C M) n (cocycleTensor C M n (cocycleMod C n).zero m) =
        (cohomologyMod (tensorComplex C M) n).zero
      exact congrArg (cohomologyClass (tensorComplex C M) n)
        (Subtype.ext (Quot.sound (TensorRel.zero_left m))))
    (fun q1 q2 m => by
      induction q1 using Quot.ind with | _ z1 =>
      induction q2 using Quot.ind with | _ z2 =>
      exact congrArg (cohomologyClass (tensorComplex C M) n)
        (Subtype.ext (Quot.sound (TensorRel.add_left z1.1 z2.1 m))))
    (fun q m1 m2 => by
      induction q using Quot.ind with | _ z =>
      exact congrArg (cohomologyClass (tensorComplex C M) n)
        (Subtype.ext (Quot.sound (TensorRel.add_right z.1 m1 m2))))
    (fun r q m => by
      induction q using Quot.ind with | _ z =>
      rfl)
    (fun r q m => by
      induction q using Quot.ind with | _ z =>
      exact congrArg (cohomologyClass (tensorComplex C M) n)
        (Subtype.ext (Quot.sound (TensorRel.smul_mid r z.1 m)).symm))

private theorem baseChangeMap_spec {R : CommRing.{u}} (C : CochainComplex R) (M : RModule R)
    (n : Nat) : IsBaseChangeMap C M n (baseChangeMap C M n) := by
  intro z m
  exact tensorLift_tmul _ _ _ _ _ _ (cohomologyClass C n z) m

private theorem baseChange_comm_map {R : CommRing.{u}} {C D : CochainComplex R}
    (φ : CochainMap C D) (M : RModule R) (n : Nat) :
    ∀ x,
      (cohomologyMap (tensorCochainMap φ M) n).toFun ((baseChangeMap C M n).toFun x) =
      (baseChangeMap D M n).toFun ((tensorMapLeft (cohomologyMap φ n) M).toFun x) := by
  let lhs : LinMap (tensorMod (cohomologyMod C n) M) (cohomologyMod (tensorComplex D M) n) :=
    { toFun := fun x => (cohomologyMap (tensorCochainMap φ M) n).toFun ((baseChangeMap C M n).toFun x)
      map_add := fun a b => by rw [(baseChangeMap C M n).map_add, (cohomologyMap _ n).map_add]
      map_smul := fun r a => by rw [(baseChangeMap C M n).map_smul, (cohomologyMap _ n).map_smul] }
  let rhs : LinMap (tensorMod (cohomologyMod C n) M) (cohomologyMod (tensorComplex D M) n) :=
    { toFun := fun x => (baseChangeMap D M n).toFun ((tensorMapLeft (cohomologyMap φ n) M).toFun x)
      map_add := fun a b => by rw [(tensorMapLeft _ M).map_add, (baseChangeMap D M n).map_add]
      map_smul := fun r a => by rw [(tensorMapLeft _ M).map_smul, (baseChangeMap D M n).map_smul] }
  exact tensor_linMap_ext lhs rhs (fun q m => by
    induction q using Quot.ind with | _ z =>
    show (cohomologyMap (tensorCochainMap φ M) n).toFun
        ((baseChangeMap C M n).toFun (tmul (cohomologyClass C n z) m)) =
      (baseChangeMap D M n).toFun
        ((tensorMapLeft (cohomologyMap φ n) M).toFun (tmul (cohomologyClass C n z) m))
    rw [baseChangeMap_spec C M n z m]
    show cohomologyClass (tensorComplex D M) n
        ⟨(tensorMapLeft (φ.f n) M).toFun (tmul z.1 m), _⟩ =
      (baseChangeMap D M n).toFun (tmul (cohomologyClass D n ⟨(φ.f n).toFun z.1, _⟩) m)
    rw [baseChangeMap_spec D M n ⟨(φ.f n).toFun z.1, _⟩ m]
    rfl)

private theorem baseChange_comm_delta {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (M : RModule R)
    (hses : IsShortExact u v)
    (hsesM : IsShortExact (tensorCochainMap u M) (tensorCochainMap v M)) (n : Nat) :
    ∀ x,
      (connectingHom hsesM n).toFun ((baseChangeMap C'' M n).toFun x) =
      (baseChangeMap C' M (n + 1)).toFun ((tensorMapLeft (connectingHom hses n) M).toFun x) := by
  let lhs : LinMap (tensorMod (cohomologyMod C'' n) M)
      (cohomologyMod (tensorComplex C' M) (n + 1)) :=
    { toFun := fun x => (connectingHom hsesM n).toFun ((baseChangeMap C'' M n).toFun x)
      map_add := fun a b => by rw [(baseChangeMap C'' M n).map_add, (connectingHom hsesM n).map_add]
      map_smul := fun r a => by rw [(baseChangeMap C'' M n).map_smul, (connectingHom hsesM n).map_smul] }
  let rhs : LinMap (tensorMod (cohomologyMod C'' n) M)
      (cohomologyMod (tensorComplex C' M) (n + 1)) :=
    { toFun := fun x => (baseChangeMap C' M (n + 1)).toFun
        ((tensorMapLeft (connectingHom hses n) M).toFun x)
      map_add := fun a b => by rw [(tensorMapLeft _ M).map_add, (baseChangeMap C' M (n + 1)).map_add]
      map_smul := fun r a => by
        rw [(tensorMapLeft _ M).map_smul, (baseChangeMap C' M (n + 1)).map_smul] }
  exact tensor_linMap_ext lhs rhs (fun q m => by
    induction q using Quot.ind with | _ z'' =>
    rcases connecting_exists hses n z'' with ⟨c', c, hvc, huc'⟩
    have hδ : (connectingHom hses n).toFun (cohomologyClass C'' n z'') =
        cohomologyClass C' (n + 1) c' :=
      connectingHom_isConnectingHom hses n z'' c c' hvc huc'
    have hδM : (connectingHom hsesM n).toFun
        (cohomologyClass (tensorComplex C'' M) n (cocycleTensor C'' M n z'' m)) =
        cohomologyClass (tensorComplex C' M) (n + 1) (cocycleTensor C' M (n + 1) c' m) :=
      connectingHom_isConnectingHom hsesM n
        (cocycleTensor C'' M n z'' m) (tmul c m) (cocycleTensor C' M (n + 1) c' m)
        (by show tmul ((v.f n).toFun c) m = tmul z''.1 m; rw [hvc])
        (by show tmul ((u.f (n + 1)).toFun c'.1) m = tmul ((C.d n).toFun c) m; rw [huc'])
    show (connectingHom hsesM n).toFun
        ((baseChangeMap C'' M n).toFun (tmul (cohomologyClass C'' n z'') m)) =
      (baseChangeMap C' M (n + 1)).toFun
        ((tensorMapLeft (connectingHom hses n) M).toFun (tmul (cohomologyClass C'' n z'') m))
    rw [baseChangeMap_spec C'' M n z'' m, hδM]
    show cohomologyClass (tensorComplex C' M) (n + 1) (cocycleTensor C' M (n + 1) c' m) =
      (baseChangeMap C' M (n + 1)).toFun
        (tmul ((connectingHom hses n).toFun (cohomologyClass C'' n z'')) m)
    rw [hδ, baseChangeMap_spec C' M (n + 1) c' m])

def baseChangeSeqAux {R : CommRing.{u}} (C' C C'' : CochainComplex R) (M : RModule R) :
    (n m : Nat) →
    LinMap (tensorMod (longSeqObjAux C' C C'' n m) M)
           (longSeqObjAux (tensorComplex C' M) (tensorComplex C M) (tensorComplex C'' M) n m)
  | n, 0 => baseChangeMap C' M n
  | n, 1 => baseChangeMap C M n
  | n, 2 => baseChangeMap C'' M n
  | n, m + 3 => baseChangeSeqAux C' C C'' M (n + 1) m

theorem baseChangeSeqAux_spec {R : CommRing.{u}} (C' C C'' : CochainComplex R)
    (M : RModule R) :
    ∀ m n, IsBaseChangeSeqAux M n m (baseChangeSeqAux C' C C'' M n m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro n
      match m with
      | 0 => exact baseChangeMap_spec C' M n
      | 1 => exact baseChangeMap_spec C M n
      | 2 => exact baseChangeMap_spec C'' M n
      | k + 3 => exact ih k (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) (n + 1)

theorem baseChangeSeqAux_comm {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    {u : CochainMap C' C} {v : CochainMap C C''} (M : RModule R)
    (hses : IsShortExact u v)
    (hsesM : IsShortExact (tensorCochainMap u M) (tensorCochainMap v M)) :
    ∀ m n x,
      (longSeqDiffAux (tensorCochainMap u M) (tensorCochainMap v M) (connectingHom hsesM) n m).toFun
        ((baseChangeSeqAux C' C C'' M n m).toFun x) =
      (baseChangeSeqAux C' C C'' M n (m + 1)).toFun
        ((tensorMapLeft (longSeqDiffAux u v (connectingHom hses) n m) M).toFun x) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro n x
      match m with
      | 0 => exact baseChange_comm_map u M n x
      | 1 => exact baseChange_comm_map v M n x
      | 2 => exact baseChange_comm_delta M hses hsesM n x
      | k + 3 => exact ih k (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) (n + 1) x

/-! ## Section 4: Concrete Witness Where Complex (1) Fails to Be Exact -/

def intRing : CommRing.{u} where
  carrier := ULift.{u} Int
  zero := ULift.up 0
  one := ULift.up 1
  add a b := ULift.up (a.down + b.down)
  neg a := ULift.up (-a.down)
  mul a b := ULift.up (a.down * b.down)
  add_assoc a b c := congrArg ULift.up (Int.add_assoc a.down b.down c.down)
  zero_add a := congrArg ULift.up (Int.zero_add a.down)
  add_comm a b := congrArg ULift.up (Int.add_comm a.down b.down)
  neg_add_cancel a := congrArg ULift.up (Int.add_left_neg a.down)
  mul_assoc a b c := congrArg ULift.up (Int.mul_assoc a.down b.down c.down)
  one_mul a := congrArg ULift.up (Int.one_mul a.down)
  mul_comm a b := congrArg ULift.up (Int.mul_comm a.down b.down)
  left_distrib a b c := congrArg ULift.up (Int.mul_add a.down b.down c.down)

private def zeroMod : RModule intRing.{u} where
  carrier := ULift.{u} Unit
  zero := ULift.up ()
  add _ _ := ULift.up ()
  neg _ := ULift.up ()
  smul _ _ := ULift.up ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

private def intMod : RModule intRing.{u} where
  carrier := ULift.{u} Int
  zero := ULift.up 0
  add a b := ULift.up (a.down + b.down)
  neg a := ULift.up (-a.down)
  smul r a := ULift.up (r.down * a.down)
  add_assoc a b c := congrArg ULift.up (Int.add_assoc a.down b.down c.down)
  zero_add a := congrArg ULift.up (Int.zero_add a.down)
  add_comm a b := congrArg ULift.up (Int.add_comm a.down b.down)
  neg_add_cancel a := congrArg ULift.up (Int.add_left_neg a.down)
  one_smul a := congrArg ULift.up (Int.one_mul a.down)
  mul_smul r s a := congrArg ULift.up (Int.mul_assoc r.down s.down a.down)
  smul_add r a b := congrArg ULift.up (Int.mul_add r.down a.down b.down)
  add_smul r s a := congrArg ULift.up (Int.add_mul r.down s.down a.down)

private def intIsOdd (k : Int) : Bool := (k % 2) != 0

private theorem intIsOdd_mul (r s : Int) :
    intIsOdd (r * s) = (intIsOdd r && intIsOdd s) := by
  unfold intIsOdd
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have hs : s % 2 = 0 ∨ s % 2 = 1 := by omega
  have hrs : (r * s) % 2 = ((r % 2) * (s % 2)) % 2 := Int.mul_emod r s 2
  rw [hrs]
  rcases hr with h1 | h1 <;> rcases hs with h2 | h2 <;> rw [h1, h2] <;> decide

private theorem intIsOdd_add (r s : Int) :
    intIsOdd (r + s) = xor (intIsOdd r) (intIsOdd s) := by
  unfold intIsOdd
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have hs : s % 2 = 0 ∨ s % 2 = 1 := by omega
  have hrs : (r + s) % 2 = ((r % 2) + (s % 2)) % 2 := Int.add_emod r s 2
  rw [hrs]
  rcases hr with h1 | h1 <;> rcases hs with h2 | h2 <;> rw [h1, h2] <;> decide

def z2Mod : RModule intRing.{u} where
  carrier := ULift.{u} Bool
  zero := ULift.up false
  add a b := ULift.up (xor a.down b.down)
  neg a := a
  smul r a := ULift.up (intIsOdd r.down && a.down)
  add_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by rcases a with ⟨a⟩; cases a <;> rfl
  add_comm a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; cases a <;> cases b <;> rfl
  neg_add_cancel a := by rcases a with ⟨a⟩; cases a <;> rfl
  one_smul a := by rcases a with ⟨a⟩; cases a <;> rfl
  mul_smul r s a := by
    rcases r with ⟨r⟩; rcases s with ⟨s⟩; rcases a with ⟨a⟩
    apply congrArg ULift.up
    show (intIsOdd (r * s) && a) = (intIsOdd r && (intIsOdd s && a))
    rw [intIsOdd_mul]
    cases intIsOdd r <;> cases intIsOdd s <;> cases a <;> rfl
  smul_add r a b := by
    rcases r with ⟨r⟩; rcases a with ⟨a⟩; rcases b with ⟨b⟩
    apply congrArg ULift.up
    cases intIsOdd r <;> cases a <;> cases b <;> rfl
  add_smul r s a := by
    rcases r with ⟨r⟩; rcases s with ⟨s⟩; rcases a with ⟨a⟩
    apply congrArg ULift.up
    show (intIsOdd (r + s) && a) = xor (intIsOdd r && a) (intIsOdd s && a)
    rw [intIsOdd_add]
    cases intIsOdd r <;> cases intIsOdd s <;> cases a <;> rfl

private def linZero {R : CommRing.{u}} (M N : RModule R) : LinMap M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul r _ := (smul_zero_m N r).symm

private def linId {R : CommRing.{u}} (M : RModule R) : LinMap M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

private def linMul2 : LinMap intMod.{u} intMod.{u} where
  toFun x := ULift.up (2 * x.down)
  map_add a b := congrArg ULift.up (Int.mul_add 2 a.down b.down)
  map_smul r a := by
    rcases r with ⟨r⟩; rcases a with ⟨a⟩
    apply congrArg ULift.up
    show 2 * (r * a) = r * (2 * a)
    rw [← Int.mul_assoc, Int.mul_comm 2 r, Int.mul_assoc]

/-- `C'`: `0 → ℤ → 0 → ...` concentrated in degree 1. -/
def witnessC' : CochainComplex intRing.{u} where
  obj
    | 1 => intMod
    | _ => zeroMod
  d
    | 0 => linZero zeroMod intMod
    | 1 => linZero intMod zeroMod
    | _ + 2 => linZero zeroMod zeroMod
  d_comp_d n _ := by
    cases n with
    | zero => rfl
    | succ k =>
        cases k with
        | zero => rfl
        | succ _ => rfl

/-- `C`: `ℤ --(·2)--> ℤ → 0 → ...` concentrated in degrees 0 and 1. -/
def witnessC : CochainComplex intRing.{u} where
  obj
    | 0 => intMod
    | 1 => intMod
    | _ => zeroMod
  d
    | 0 => linMul2
    | 1 => linZero intMod zeroMod
    | _ + 2 => linZero zeroMod zeroMod
  d_comp_d n _ := by
    cases n with
    | zero => rfl
    | succ k =>
        cases k with
        | zero => rfl
        | succ _ => rfl

/-- `C''`: `ℤ → 0 → ...` concentrated in degree 0. -/
def witnessC'' : CochainComplex intRing.{u} where
  obj
    | 0 => intMod
    | _ => zeroMod
  d
    | 0 => linZero intMod zeroMod
    | _ + 1 => linZero zeroMod zeroMod
  d_comp_d n _ := by
    cases n with
    | zero => rfl
    | succ _ => rfl

def witnessU : CochainMap witnessC'.{u} witnessC.{u} where
  f
    | 0 => linZero zeroMod intMod
    | 1 => linId intMod
    | _ + 2 => linZero zeroMod zeroMod
  comm n x := by
    cases n with
    | zero => rfl
    | succ k =>
        cases k with
        | zero => rfl
        | succ _ => rfl

def witnessV : CochainMap witnessC.{u} witnessC''.{u} where
  f
    | 0 => linId intMod
    | 1 => linZero intMod zeroMod
    | _ + 2 => linZero zeroMod zeroMod
  comm n x := by
    cases n with
    | zero => rfl
    | succ k =>
        cases k with
        | zero => rfl
        | succ _ => rfl

theorem witness_shortExact : IsShortExact witnessU.{u} witnessV.{u} where
  u_inj n x y h := by
    cases n with
    | zero => rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rfl
    | succ k =>
        cases k with
        | zero => exact h
        | succ _ => rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rfl
  v_surj n z := by
    cases n with
    | zero => exact ⟨z, rfl⟩
    | succ k =>
        cases k with
        | zero => rcases z with ⟨⟨⟩⟩; exact ⟨ULift.up 0, rfl⟩
        | succ _ => rcases z with ⟨⟨⟩⟩; exact ⟨ULift.up (), rfl⟩
  exact n y := by
    cases n with
    | zero =>
        constructor
        · intro hy; exact ⟨ULift.up (), hy.symm⟩
        · rintro ⟨_, rfl⟩; rfl
    | succ k =>
        cases k with
        | zero =>
            constructor
            · intro _; exact ⟨y, rfl⟩
            · intro _; rfl
        | succ _ =>
            constructor
            · intro _; rcases y with ⟨⟨⟩⟩; exact ⟨ULift.up (), rfl⟩
            · intro _; rfl

private theorem tensor_zeroMod_eq_zero (N : RModule intRing.{u})
    (x : (tensorMod zeroMod.{u} N).carrier) :
    x = (tensorMod zeroMod.{u} N).zero := by
  induction x using Quot.ind with | _ l =>
  induction l with
  | nil => rfl
  | cons p t ih =>
      rcases p with ⟨⟨⟨⟩⟩, n⟩
      have hcons : Quot.mk (TensorRel zeroMod N) ((ULift.up (), n) :: t) =
          (tensorMod zeroMod N).add (tmul zeroMod.zero n) (Quot.mk (TensorRel zeroMod N) t) := rfl
      have h0 : tmul zeroMod.zero n = (tensorMod zeroMod N).zero :=
        Quot.sound (TensorRel.zero_left n)
      exact hcons.trans ((congrArg (fun a => (tensorMod zeroMod N).add a _) h0).trans
        (((tensorMod zeroMod N).zero_add _).trans ih))

private theorem tensorMapLeft_id {R : CommRing.{u}} (M N : RModule R)
    (x : (tensorMod M N).carrier) :
    (tensorMapLeft (linId M) N).toFun x = x := by
  induction x using Quot.ind with | _ l =>
  have hmap : l.map (fun p => (p.1, p.2)) = l := by
    induction l with
    | nil => rfl
    | cons p t ih => rcases p with ⟨a, b⟩; exact congrArg ((a, b) :: ·) ih
  exact congrArg (Quot.mk (TensorRel M N)) hmap

theorem witness_tensor_shortExact :
    IsShortExact (tensorCochainMap witnessU.{u} z2Mod.{u})
      (tensorCochainMap witnessV.{u} z2Mod.{u}) where
  u_inj n x y h := by
    cases n with
    | zero => exact (tensor_zeroMod_eq_zero z2Mod x).trans (tensor_zeroMod_eq_zero z2Mod y).symm
    | succ k =>
        cases k with
        | zero =>
            have hx := tensorMapLeft_id intMod z2Mod x
            have hy := tensorMapLeft_id intMod z2Mod y
            exact hx.symm.trans (h.trans hy)
        | succ _ => exact (tensor_zeroMod_eq_zero z2Mod x).trans (tensor_zeroMod_eq_zero z2Mod y).symm
  v_surj n z := by
    cases n with
    | zero => exact ⟨z, tensorMapLeft_id intMod z2Mod z⟩
    | succ k =>
        cases k with
        | zero =>
            refine ⟨(tensorMod intMod z2Mod).zero, ?_⟩
            exact (tensor_zeroMod_eq_zero z2Mod _).trans (tensor_zeroMod_eq_zero z2Mod z).symm
        | succ _ =>
            refine ⟨(tensorMod zeroMod z2Mod).zero, ?_⟩
            exact (tensor_zeroMod_eq_zero z2Mod _).trans (tensor_zeroMod_eq_zero z2Mod z).symm
  exact n y := by
    cases n with
    | zero =>
        constructor
        · intro hy
          have hy0 : y = (tensorMod intMod z2Mod).zero := (tensorMapLeft_id intMod z2Mod y).symm.trans hy
          refine ⟨(tensorMod zeroMod z2Mod).zero, ?_⟩
          exact (lin_map_zero _).trans hy0.symm
        · rintro ⟨x, rfl⟩
          have hx0 := tensor_zeroMod_eq_zero z2Mod x
          have hu0 : ((tensorCochainMap witnessU z2Mod).f 0).toFun x =
              ((tensorComplex witnessC z2Mod).obj 0).zero :=
            (congrArg ((tensorCochainMap witnessU z2Mod).f 0).toFun hx0).trans
              (lin_map_zero ((tensorCochainMap witnessU z2Mod).f 0))
          exact (congrArg ((tensorCochainMap witnessV z2Mod).f 0).toFun hu0).trans
            (lin_map_zero ((tensorCochainMap witnessV z2Mod).f 0))
    | succ k =>
        cases k with
        | zero =>
            constructor
            · intro _; exact ⟨y, tensorMapLeft_id intMod z2Mod y⟩
            · intro _; exact tensor_zeroMod_eq_zero z2Mod _
        | succ _ =>
            constructor
            · intro _
              refine ⟨(tensorMod zeroMod z2Mod).zero, ?_⟩
              exact (tensor_zeroMod_eq_zero z2Mod _).trans (tensor_zeroMod_eq_zero z2Mod y).symm
            · intro _; exact tensor_zeroMod_eq_zero z2Mod _

theorem witness_not_exact :
    ∀ (δ : (n : Nat) → LinMap (cohomologyMod witnessC''.{u} n) (cohomologyMod witnessC'.{u} (n + 1)))
      (hcomp : ∀ m x, (longSeqDiffAux witnessU witnessV δ 0 (m + 1)).toFun
                        ((longSeqDiffAux witnessU witnessV δ 0 m).toFun x) =
                        (longSeqObjAux witnessC' witnessC witnessC'' 0 (m + 2)).zero),
      (∀ n, IsConnectingHom witnessU witnessV n (δ n)) →
      ¬ IsExactComplex
          (tensorComplex
            { obj := longSeqObjAux witnessC' witnessC witnessC'' 0
              d := longSeqDiffAux witnessU witnessV δ 0
              d_comp_d := hcomp } z2Mod) := by
  intro δ hcomp hδ hexact
  -- Take the generator `[1] ⊗ true ∈ H^0(C'') ⊗ Z/2Z` (degree 2 of complex1).
  let z1 : Cocycle witnessC''.{u} 0 := ⟨ULift.up 1, rfl⟩
  let cls1 : (cohomologyMod witnessC''.{u} 0).carrier := cohomologyClass witnessC'' 0 z1
  let elem : (tensorMod (cohomologyMod witnessC''.{u} 0) z2Mod.{u}).carrier :=
    tmul cls1 (ULift.up true)
  -- Step 1: `δ 0 [1] = [2] = 2 • [1]` in `H^1(C')`.
  let c1' : Cocycle witnessC'.{u} 1 := ⟨ULift.up 1, rfl⟩
  let c2' : Cocycle witnessC'.{u} 1 := ⟨ULift.up 2, rfl⟩
  have hδ1 : (δ 0).toFun cls1 = cohomologyClass witnessC' 1 c2' :=
    hδ 0 z1 (ULift.up 1) c2' rfl rfl
  have hc2'_smul : cohomologyClass witnessC' 1 c2' =
      (cohomologyMod witnessC' 1).smul (ULift.up 2) (cohomologyClass witnessC' 1 c1') := rfl
  -- Step 2: `(δ 0 ⊗ id) ([1] ⊗ true) = 0` in `H^1(C') ⊗ Z/2Z`.
  have hker : (tensorMapLeft (δ 0) z2Mod).toFun elem =
      (tensorMod (cohomologyMod witnessC' 1) z2Mod).zero := by
    have h1 : (tensorMapLeft (δ 0) z2Mod).toFun elem = tmul ((δ 0).toFun cls1) (ULift.up true) := rfl
    have h2 : tmul (N := z2Mod) ((δ 0).toFun cls1) (ULift.up true) =
        tmul (N := z2Mod) ((cohomologyMod witnessC' 1).smul (ULift.up 2) (cohomologyClass witnessC' 1 c1'))
          (ULift.up true) := by rw [hδ1, hc2'_smul]
    have h3 : tmul (N := z2Mod) ((cohomologyMod witnessC' 1).smul (ULift.up 2) (cohomologyClass witnessC' 1 c1'))
          (ULift.up true) =
        tmul (N := z2Mod) (cohomologyClass witnessC' 1 c1') (z2Mod.smul (ULift.up 2) (ULift.up true)) :=
      Quot.sound (TensorRel.smul_mid (N := z2Mod) (ULift.up 2) (cohomologyClass witnessC' 1 c1') (ULift.up true))
    have h4 : tmul (cohomologyClass witnessC' 1 c1') (z2Mod.smul (ULift.up 2) (ULift.up true)) =
        (tensorMod (cohomologyMod witnessC' 1) z2Mod).zero := tmul_zero_right _
    exact h1.trans (h2.trans (h3.trans h4))
  -- Step 3: By exactness at degree 2 (m = 1), `elem` is in the image of `H^0(v) ⊗ id`.
  rcases (hexact.2 1 elem).mp hker with ⟨pre, hpre⟩
  -- Step 4: Every element of `H^0(C)` is zero, so `pre = 0` and hence `elem = 0`.
  have hH0C_zero : ∀ q : (cohomologyMod witnessC.{u} 0).carrier, q = (cohomologyMod witnessC 0).zero := by
    intro q
    induction q using Quot.ind with | _ z =>
    rcases z with ⟨⟨k⟩, hk⟩
    have hk' : (2 : Int) * k = 0 := congrArg ULift.down hk
    have hk0 : k = 0 := by omega
    exact congrArg (cohomologyClass witnessC 0) (Subtype.ext (congrArg ULift.up hk0))
  have hpre0 : pre = (tensorMod (cohomologyMod witnessC 0) z2Mod).zero := by
    clear hpre
    have hgen : ∀ x : (tensorMod (cohomologyMod witnessC 0) z2Mod).carrier,
        x = (tensorMod (cohomologyMod witnessC 0) z2Mod).zero := by
      intro x
      induction x using Quot.ind with | _ l =>
      induction l with
      | nil => rfl
      | cons p t ih =>
          have hcons : Quot.mk (TensorRel (cohomologyMod witnessC 0) z2Mod) (p :: t) =
              (tensorMod (cohomologyMod witnessC 0) z2Mod).add (tmul p.1 p.2)
                (Quot.mk (TensorRel (cohomologyMod witnessC 0) z2Mod) t) := rfl
          have h0 : tmul p.1 p.2 = (tensorMod (cohomologyMod witnessC 0) z2Mod).zero := by
            rw [hH0C_zero p.1]
            exact Quot.sound (TensorRel.zero_left p.2)
          exact hcons.trans ((congrArg (fun a => (tensorMod (cohomologyMod witnessC 0) z2Mod).add a _) h0).trans
            (((tensorMod (cohomologyMod witnessC 0) z2Mod).zero_add _).trans ih))
    exact hgen pre
  have helem0 : elem = (tensorMod (cohomologyMod witnessC'' 0) z2Mod).zero :=
    hpre.symm.trans ((congrArg _ hpre0).trans (lin_map_zero (tensorMapLeft (cohomologyMap witnessV 0) z2Mod)))
  -- Step 5: Evaluate `elem` via the bilinear map `H^0(C'') × Z/2Z → Z/2Z` to get `true = false`.
  let evalB : (cohomologyMod witnessC''.{u} 0).carrier → z2Mod.{u}.carrier → z2Mod.{u}.carrier :=
    fun q b =>
      Quot.lift (fun z : Cocycle witnessC'' 0 => z2Mod.smul z.1 b)
        (fun z1 z2 hz => by
          rcases z1 with ⟨⟨k1⟩, _⟩
          rcases z2 with ⟨⟨k2⟩, _⟩
          have hz0 : k1 + (-k2) = 0 := congrArg ULift.down hz
          have heq : k1 = k2 := by omega
          subst heq; rfl)
        q
  let evalLin : LinMap (tensorMod (cohomologyMod witnessC''.{u} 0) z2Mod.{u}) z2Mod.{u} :=
    tensorLift evalB
      (fun b => by rcases b with ⟨b⟩; cases b <;> rfl)
      (fun q1 q2 b => by
        induction q1 using Quot.ind with | _ a1 =>
        induction q2 using Quot.ind with | _ a2 =>
        exact z2Mod.add_smul a1.1 a2.1 b)
      (fun q b1 b2 => by
        induction q using Quot.ind with | _ a =>
        exact z2Mod.smul_add a.1 b1 b2)
      (fun r q b => by
        induction q using Quot.ind with | _ a =>
        exact z2Mod.mul_smul r a.1 b)
      (fun r q b => by
        induction q using Quot.ind with | _ a =>
        rcases r with ⟨r⟩
        rcases a with ⟨⟨k⟩, _⟩
        have h1 : z2Mod.smul (ULift.up k) (z2Mod.smul (ULift.up r) b) =
            z2Mod.smul (intRing.mul (ULift.up k) (ULift.up r)) b :=
          (z2Mod.mul_smul (ULift.up k) (ULift.up r) b).symm
        have h2 : z2Mod.smul (intRing.mul (ULift.up k) (ULift.up r)) b =
            z2Mod.smul (intRing.mul (ULift.up r) (ULift.up k)) b :=
          congrArg (fun x => z2Mod.smul x b) (intRing.mul_comm (ULift.up k) (ULift.up r))
        have h3 : z2Mod.smul (intRing.mul (ULift.up r) (ULift.up k)) b =
            z2Mod.smul (ULift.up r) (z2Mod.smul (ULift.up k) b) :=
          z2Mod.mul_smul (ULift.up r) (ULift.up k) b
        exact h1.trans (h2.trans h3))
  have htf : evalLin.toFun elem = evalLin.toFun (tensorMod (cohomologyMod witnessC'' 0) z2Mod).zero :=
    congrArg evalLin.toFun helem0
  have hlhs : evalLin.toFun elem = ULift.up true := by
    rw [show evalLin.toFun elem = evalB cls1 (ULift.up true) from tensorLift_tmul _ _ _ _ _ _ _ _]
    rfl
  have hrhs : evalLin.toFun (tensorMod (cohomologyMod witnessC'' 0) z2Mod).zero = ULift.up false := rfl
  rw [hlhs, hrhs] at htf
  exact Bool.noConfusion (congrArg ULift.down htf)

end OMA.P_mo_177430

open OMA.S_mo_177430 OMA.P_mo_177430 in
theorem OMA.solution : type_of% @OMA.S_mo_177430.main := by
  constructor
  · intro R M C' C C'' u v hses hsesM
    refine ⟨connectingHom hses, connectingHom hsesM,
      longSeq_d_comp_d hses, longSeq_d_comp_d hsesM,
      connectingHom_isConnectingHom hses,
      connectingHom_isConnectingHom hsesM,
      ⟨cohomology_u0_inj hses, fun m y => longSeq_exact_aux_clean hses m 0 y⟩,
      ⟨cohomology_u0_inj hsesM, fun m y => longSeq_exact_aux_clean hsesM m 0 y⟩,
      ⟨{ f := baseChangeSeqAux C' C C'' M 0
         comm := fun m x => baseChangeSeqAux_comm M hses hsesM m 0 x },
       fun m => baseChangeSeqAux_spec C' C C'' M m 0⟩⟩
  · exact ⟨intRing, z2Mod, witnessC', witnessC, witnessC'', witnessU, witnessV,
      witness_shortExact, witness_tensor_shortExact, witness_not_exact⟩
