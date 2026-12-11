import OMAStatements.S_mo_219204

open OMA.S_mo_219204

namespace OMA.P_mo_219204

private theorem add_right_neg {S : CommRing} (M : Mod S) (a : M.carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem map_zero {S : CommRing} {M N : Mod S} (f : ModHom M N) :
    f.toFun M.zero = N.zero := by
  have h0 := f.map_add M.zero M.zero
  rw [M.add_zero] at h0
  have h1 := congrArg (N.add (N.neg (f.toFun M.zero))) h0
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h1
  exact h1.symm

private theorem map_neg {S : CommRing} {M N : Mod S} (f : ModHom M N) (a : M.carrier) :
    f.toFun (M.neg a) = N.neg (f.toFun a) := by
  have h0 : N.add (f.toFun (M.neg a)) (f.toFun a) = N.zero := by
    rw [← f.map_add, M.add_left_neg, map_zero]
  have h1 := congrArg (fun w => N.add w (N.neg (f.toFun a))) h0
  rw [N.add_assoc, add_right_neg, N.add_zero, N.zero_add] at h1
  exact h1

private theorem neg_zero {S : CommRing} (M : Mod S) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [M.add_zero] at h
  exact h

private theorem neg_add {S : CommRing} (M : Mod S) (a b : M.carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  have h1 : M.add (M.add (M.neg (M.add a b)) (M.add a b)) (M.add (M.neg a) (M.neg b)) =
      M.add (M.neg a) (M.neg b) := by
    rw [M.add_left_neg, M.zero_add]
  rw [M.add_assoc] at h1
  have h2 : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc b, M.add_comm b (M.neg a), M.add_assoc,
      add_right_neg, M.add_zero, add_right_neg]
  rw [h2, M.add_zero] at h1
  exact h1

private theorem sub_eq_zero_of_eq {S : CommRing} (M : Mod S) {a b : M.carrier} (h : a = b) :
    M.add a (M.neg b) = M.zero := by
  rw [h, add_right_neg]

private theorem eq_of_sub_eq_zero {S : CommRing} (M : Mod S) {a b : M.carrier}
    (h : M.add a (M.neg b) = M.zero) : a = b := by
  have h1 := congrArg (fun w => M.add w b) h
  rw [M.add_assoc, M.add_left_neg, M.add_zero, M.zero_add] at h1
  exact h1

private theorem pure_zero_left {S : CommRing} (A B : Mod S) (b : B.carrier) :
    pureTensor (M := A) (N := B) A.zero b = (tensorProdMod A B).zero := by
  have hp : pureTensor (M := A) (N := B) (A.add A.zero A.zero) b =
      (tensorProdMod A B).add (pureTensor (M := A) (N := B) A.zero b)
        (pureTensor (M := A) (N := B) A.zero b) :=
    Quot.sound (TensorRel.pure_add_left A.zero A.zero b)
  rw [A.add_zero] at hp
  have h1 := congrArg ((tensorProdMod A B).add
    ((tensorProdMod A B).neg (pureTensor (M := A) (N := B) A.zero b))) hp.symm
  rw [← (tensorProdMod A B).add_assoc, (tensorProdMod A B).add_left_neg,
    (tensorProdMod A B).zero_add] at h1
  exact h1

private theorem pure_zero_right {S : CommRing} (A B : Mod S) (a : A.carrier) :
    pureTensor (M := A) (N := B) a B.zero = (tensorProdMod A B).zero := by
  have hp : pureTensor (M := A) (N := B) a (B.add B.zero B.zero) =
      (tensorProdMod A B).add (pureTensor (M := A) (N := B) a B.zero)
        (pureTensor (M := A) (N := B) a B.zero) :=
    Quot.sound (TensorRel.pure_add_right a B.zero B.zero)
  rw [B.add_zero] at hp
  have h1 := congrArg ((tensorProdMod A B).add
    ((tensorProdMod A B).neg (pureTensor (M := A) (N := B) a B.zero))) hp.symm
  rw [← (tensorProdMod A B).add_assoc, (tensorProdMod A B).add_left_neg,
    (tensorProdMod A B).zero_add] at h1
  exact h1

private theorem tensorMap_comp {S : CommRing} {M₁ M₂ M₃ N₁ N₂ N₃ : Mod S}
    (f₂ : ModHom M₂ M₃) (f₁ : ModHom M₁ M₂) (g₂ : ModHom N₂ N₃) (g₁ : ModHom N₁ N₂)
    (x : (tensorProdMod M₁ N₁).carrier) :
    (tensorMap f₂ g₂).toFun ((tensorMap f₁ g₁).toFun x) =
      (tensorMap (compHom f₂ f₁) (compHom g₂ g₁)).toFun x := by
  induction x using Quot.ind with | _ t =>
  induction t with
  | pure m n => rfl
  | zero =>
    change (tensorMap f₂ g₂).toFun ((tensorMap f₁ g₁).toFun (tensorProdMod M₁ N₁).zero) =
      (tensorMap (compHom f₂ f₁) (compHom g₂ g₁)).toFun (tensorProdMod M₁ N₁).zero
    rw [map_zero, map_zero, map_zero]
  | add u v ihu ihv =>
    change (tensorMap f₂ g₂).toFun
        ((tensorMap f₁ g₁).toFun ((tensorProdMod M₁ N₁).add (Quot.mk _ u) (Quot.mk _ v))) =
      (tensorMap (compHom f₂ f₁) (compHom g₂ g₁)).toFun
        ((tensorProdMod M₁ N₁).add (Quot.mk _ u) (Quot.mk _ v))
    rw [(tensorMap f₁ g₁).map_add, (tensorMap f₂ g₂).map_add,
      (tensorMap (compHom f₂ f₁) (compHom g₂ g₁)).map_add, ihu, ihv]
  | neg u ihu =>
    change (tensorMap f₂ g₂).toFun
        ((tensorMap f₁ g₁).toFun ((tensorProdMod M₁ N₁).neg (Quot.mk _ u))) =
      (tensorMap (compHom f₂ f₁) (compHom g₂ g₁)).toFun
        ((tensorProdMod M₁ N₁).neg (Quot.mk _ u))
    rw [map_neg, map_neg, map_neg, ihu]

private theorem tensorMap_comp_id {S : CommRing} {M₁ M₂ M₃ N : Mod S}
    (f₂ : ModHom M₂ M₃) (f₁ : ModHom M₁ M₂)
    (x : (tensorProdMod M₁ N).carrier) :
    (tensorMap f₂ (idHom N)).toFun ((tensorMap f₁ (idHom N)).toFun x) =
      (tensorMap (compHom f₂ f₁) (idHom N)).toFun x := by
  induction x using Quot.ind with | _ t =>
  induction t with
  | pure m n => rfl
  | zero =>
    change (tensorMap f₂ (idHom N)).toFun ((tensorMap f₁ (idHom N)).toFun (tensorProdMod M₁ N).zero) =
      (tensorMap (compHom f₂ f₁) (idHom N)).toFun (tensorProdMod M₁ N).zero
    rw [map_zero, map_zero, map_zero]
  | add u v ihu ihv =>
    change (tensorMap f₂ (idHom N)).toFun
        ((tensorMap f₁ (idHom N)).toFun ((tensorProdMod M₁ N).add (Quot.mk _ u) (Quot.mk _ v))) =
      (tensorMap (compHom f₂ f₁) (idHom N)).toFun
        ((tensorProdMod M₁ N).add (Quot.mk _ u) (Quot.mk _ v))
    rw [(tensorMap f₁ (idHom N)).map_add, (tensorMap f₂ (idHom N)).map_add,
      (tensorMap (compHom f₂ f₁) (idHom N)).map_add, ihu, ihv]
  | neg u ihu =>
    change (tensorMap f₂ (idHom N)).toFun
        ((tensorMap f₁ (idHom N)).toFun ((tensorProdMod M₁ N).neg (Quot.mk _ u))) =
      (tensorMap (compHom f₂ f₁) (idHom N)).toFun
        ((tensorProdMod M₁ N).neg (Quot.mk _ u))
    rw [map_neg, map_neg, map_neg, ihu]

private theorem tensorMap_id {S : CommRing} (M N : Mod S) (x : (tensorProdMod M N).carrier) :
    (tensorMap (idHom M) (idHom N)).toFun x = x := by
  induction x using Quot.ind with | _ t =>
  induction t with
  | pure m n => rfl
  | zero => exact map_zero (tensorMap (idHom M) (idHom N))
  | add u v ihu ihv =>
    change (tensorMap (idHom M) (idHom N)).toFun
        ((tensorProdMod M N).add (Quot.mk _ u) (Quot.mk _ v)) =
      (tensorProdMod M N).add (Quot.mk _ u) (Quot.mk _ v)
    rw [(tensorMap (idHom M) (idHom N)).map_add, ihu, ihv]
  | neg u ihu =>
    change (tensorMap (idHom M) (idHom N)).toFun
        ((tensorProdMod M N).neg (Quot.mk _ u)) =
      (tensorProdMod M N).neg (Quot.mk _ u)
    rw [map_neg, ihu]

private theorem tensorMap_zero_left {S : CommRing} {M₁ M₂ N₁ N₂ : Mod S}
    (g : ModHom N₁ N₂) (x : (tensorProdMod M₁ N₁).carrier) :
    (tensorMap (zeroHom M₁ M₂) g).toFun x = (tensorProdMod M₂ N₂).zero := by
  induction x using Quot.ind with | _ t =>
  induction t with
  | pure m n => exact pure_zero_left M₂ N₂ (g.toFun n)
  | zero => exact map_zero (tensorMap (zeroHom M₁ M₂) g)
  | add u v ihu ihv =>
    change (tensorMap (zeroHom M₁ M₂) g).toFun
        ((tensorProdMod M₁ N₁).add (Quot.mk _ u) (Quot.mk _ v)) =
      (tensorProdMod M₂ N₂).zero
    rw [(tensorMap (zeroHom M₁ M₂) g).map_add, ihu, ihv, (tensorProdMod M₂ N₂).add_zero]
  | neg u ihu =>
    change (tensorMap (zeroHom M₁ M₂) g).toFun
        ((tensorProdMod M₁ N₁).neg (Quot.mk _ u)) =
      (tensorProdMod M₂ N₂).zero
    rw [map_neg, ihu, neg_zero]

private theorem tensorMap_congr_left {S : CommRing} {M₁ M₂ N₁ N₂ : Mod S}
    {f₁ f₂ : ModHom M₁ M₂} (hf : ∀ m, f₁.toFun m = f₂.toFun m)
    (g : ModHom N₁ N₂) (x : (tensorProdMod M₁ N₁).carrier) :
    (tensorMap f₁ g).toFun x = (tensorMap f₂ g).toFun x := by
  induction x using Quot.ind with | _ t =>
  induction t with
  | pure m n =>
    change pureTensor (f₁.toFun m) (g.toFun n) = pureTensor (f₂.toFun m) (g.toFun n)
    rw [hf m]
  | zero =>
    change (tensorMap f₁ g).toFun (tensorProdMod M₁ N₁).zero =
      (tensorMap f₂ g).toFun (tensorProdMod M₁ N₁).zero
    rw [map_zero, map_zero]
  | add u v ihu ihv =>
    change (tensorMap f₁ g).toFun ((tensorProdMod M₁ N₁).add (Quot.mk _ u) (Quot.mk _ v)) =
      (tensorMap f₂ g).toFun ((tensorProdMod M₁ N₁).add (Quot.mk _ u) (Quot.mk _ v))
    rw [(tensorMap f₁ g).map_add, (tensorMap f₂ g).map_add, ihu, ihv]
  | neg u ihu =>
    change (tensorMap f₁ g).toFun ((tensorProdMod M₁ N₁).neg (Quot.mk _ u)) =
      (tensorMap f₂ g).toFun ((tensorProdMod M₁ N₁).neg (Quot.mk _ u))
    rw [map_neg, map_neg, ihu]

private theorem cohomRel_refl {S : CommRing} (K : CochainComplex S) (q : Nat)
    (x : (cocycleMod K q).carrier) : CohomRel K q x x := by
  refine ⟨(prevObj K q).zero, ?_⟩
  rw [map_zero, add_right_neg]

private theorem cohomRel_symm {S : CommRing} (K : CochainComplex S) (q : Nat)
    {x y : (cocycleMod K q).carrier} (h : CohomRel K q x y) : CohomRel K q y x := by
  rcases h with ⟨u, hu⟩
  refine ⟨(prevObj K q).neg u, ?_⟩
  rw [map_neg, hu, neg_add]
  have hnn : (K.obj q).neg ((K.obj q).neg y.val) = y.val := by
    have h0 : (K.obj q).add ((K.obj q).neg ((K.obj q).neg y.val)) ((K.obj q).neg y.val) =
        (K.obj q).zero := (K.obj q).add_left_neg _
    exact eq_of_sub_eq_zero (K.obj q) h0
  rw [hnn, (K.obj q).add_comm]

private theorem cohomRel_trans {S : CommRing} (K : CochainComplex S) (q : Nat)
    {x y z : (cocycleMod K q).carrier} (h1 : CohomRel K q x y) (h2 : CohomRel K q y z) :
    CohomRel K q x z := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨(prevObj K q).add u v, ?_⟩
  rw [(prevMap K q).map_add, hu, hv, (K.obj q).add_assoc, ← (K.obj q).add_assoc ((K.obj q).neg y.val),
    (K.obj q).add_left_neg, (K.obj q).zero_add]

private theorem cohomRel_of_eq {S : CommRing} (K : CochainComplex S) (q : Nat)
    {x y : (cocycleMod K q).carrier}
    (h : Quot.mk (CohomRel K q) x = Quot.mk (CohomRel K q) y) :
    CohomRel K q x y := by
  let P : Quot (CohomRel K q) → Prop :=
    Quot.lift (fun z => CohomRel K q x z) (fun _ _ hab =>
      propext ⟨fun hxa => cohomRel_trans K q hxa hab,
               fun hxb => cohomRel_trans K q hxb (cohomRel_symm K q hab)⟩)
  have hx : P (Quot.mk (CohomRel K q) x) := cohomRel_refl K q x
  rw [h] at hx
  exact hx

private theorem cohom_eq_zero_iff {S : CommRing} (K : CochainComplex S) (q : Nat)
    (z : (cocycleMod K q).carrier) :
    Quot.mk (CohomRel K q) z = (cohomologyMod K q).zero →
      ∃ u : (prevObj K q).carrier, (prevMap K q).toFun u = z.val := by
  intro h
  rcases cohomRel_of_eq K q h with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rw [hu]
  change (K.obj q).add z.val ((K.obj q).neg (K.obj q).zero) = z.val
  rw [neg_zero, (K.obj q).add_zero]

private def cohomProj {S : CommRing} (K : CochainComplex S) (q : Nat) :
    ModHom (cocycleMod K q) (cohomologyMod K q) where
  toFun := Quot.mk (CohomRel K q)
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def prevToCocycle {S : CommRing} (K : CochainComplex S) (q : Nat) :
    ModHom (prevObj K q) (cocycleMod K q) where
  toFun := fun u => ⟨(prevMap K q).toFun u, by
    cases q with
    | zero => exact map_zero (K.d 0)
    | succ n => exact K.d_comp_d n u⟩
  map_add := fun a b => Subtype.ext ((prevMap K q).map_add a b)
  map_smul := fun r a => Subtype.ext ((prevMap K q).map_smul r a)

private theorem cohomProj_comp_prev {S : CommRing} (K : CochainComplex S) (q : Nat)
    (u : (prevObj K q).carrier) :
    (cohomProj K q).toFun ((prevToCocycle K q).toFun u) = (cohomologyMod K q).zero := by
  apply Quot.sound
  refine ⟨u, ?_⟩
  change (prevMap K q).toFun u =
    (K.obj q).add ((prevMap K q).toFun u) ((K.obj q).neg (K.obj q).zero)
  rw [neg_zero, (K.obj q).add_zero]

private theorem cohomProj_tensor_surj {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (x : (tensorProdMod (cohomologyMod K q) M).carrier) :
    ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
      (tensorMap (cohomProj K q) (idHom M)).toFun u = x := by
  induction x using Quot.ind with | _ t =>
  induction t with
  | pure c m =>
    induction c using Quot.ind with | _ z =>
    exact ⟨pureTensor z m, rfl⟩
  | zero =>
    exact ⟨(tensorProdMod (cocycleMod K q) M).zero, map_zero _⟩
  | add t₁ t₂ ih1 ih2 =>
    rcases ih1 with ⟨u₁, hu₁⟩
    rcases ih2 with ⟨u₂, hu₂⟩
    refine ⟨(tensorProdMod (cocycleMod K q) M).add u₁ u₂, ?_⟩
    rw [(tensorMap (cohomProj K q) (idHom M)).map_add, hu₁, hu₂]
  | neg t₁ ih1 =>
    rcases ih1 with ⟨u₁, hu₁⟩
    refine ⟨(tensorProdMod (cocycleMod K q) M).neg u₁, ?_⟩
    rw [map_neg, hu₁]

private theorem cocycleIncl_tensor_is_cocycle {S : CommRing} (K : CochainComplex S) (M : Mod S)
    (q : Nat) (u : (tensorProdMod (cocycleMod K q) M).carrier) :
    (tensorMap (K.d q) (idHom M)).toFun ((tensorMap (cocycleIncl K q) (idHom M)).toFun u) =
      (tensorProdMod (K.obj (q + 1)) M).zero := by
  rw [tensorMap_comp_id]
  have h0 : ∀ z : (cocycleMod K q).carrier,
      (compHom (K.d q) (cocycleIncl K q)).toFun z = (zeroHom (cocycleMod K q) (K.obj (q + 1))).toFun z :=
    fun z => z.property
  rw [tensorMap_congr_left h0, tensorMap_zero_left]

private theorem baseChangeMap_comp_proj {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (u : (tensorProdMod (cocycleMod K q) M).carrier) :
    (baseChangeMap K M q).toFun ((tensorMap (cohomProj K q) (idHom M)).toFun u) =
      Quot.mk (CohomRel (baseChangeComplex K M) q)
        ⟨(tensorMap (cocycleIncl K q) (idHom M)).toFun u, cocycleIncl_tensor_is_cocycle K M q u⟩ := by
  induction u using Quot.ind with | _ t =>
  induction t with
  | pure z m => rfl
  | zero =>
    change (baseChangeMap K M q).toFun
        ((tensorMap (cohomProj K q) (idHom M)).toFun (tensorProdMod (cocycleMod K q) M).zero) = _
    rw [map_zero, map_zero]
    exact congrArg (Quot.mk _) (Subtype.ext (map_zero (tensorMap (cocycleIncl K q) (idHom M))).symm)
  | add t₁ t₂ ih1 ih2 =>
    change (baseChangeMap K M q).toFun
        ((tensorMap (cohomProj K q) (idHom M)).toFun
          ((tensorProdMod (cocycleMod K q) M).add (Quot.mk _ t₁) (Quot.mk _ t₂))) = _
    rw [(tensorMap (cohomProj K q) (idHom M)).map_add, (baseChangeMap K M q).map_add, ih1, ih2]
    exact congrArg (Quot.mk _) (Subtype.ext ((tensorMap (cocycleIncl K q) (idHom M)).map_add (Quot.mk _ t₁) (Quot.mk _ t₂)).symm)
  | neg t₁ ih1 =>
    change (baseChangeMap K M q).toFun
        ((tensorMap (cohomProj K q) (idHom M)).toFun
          ((tensorProdMod (cocycleMod K q) M).neg (Quot.mk _ t₁))) = _
    rw [map_neg, map_neg, ih1]
    exact congrArg (Quot.mk _) (Subtype.ext (map_neg (tensorMap (cocycleIncl K q) (idHom M)) (Quot.mk _ t₁)).symm)

/-- Part 3(a): Injectivity of `Z^q(K) ⊗ M -> K^q ⊗ M` implies injectivity of `b^q(K, M)`. -/
private theorem part3a {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (hInj : ∀ u v, (tensorMap (cocycleIncl K q) (idHom M)).toFun u =
      (tensorMap (cocycleIncl K q) (idHom M)).toFun v → u = v) :
    ∀ x y, (baseChangeMap K M q).toFun x = (baseChangeMap K M q).toFun y → x = y := by
  intro x y hxy
  have hDiff : (baseChangeMap K M q).toFun
      ((tensorProdMod (cohomologyMod K q) M).add x ((tensorProdMod (cohomologyMod K q) M).neg y)) =
      (cohomologyMod (baseChangeComplex K M) q).zero := by
    rw [(baseChangeMap K M q).map_add, map_neg, hxy, add_right_neg]
  rcases cohomProj_tensor_surj K M q
    ((tensorProdMod (cohomologyMod K q) M).add x ((tensorProdMod (cohomologyMod K q) M).neg y))
    with ⟨u, hu⟩
  rw [← hu, baseChangeMap_comp_proj] at hDiff
  rcases cohom_eq_zero_iff (baseChangeComplex K M) q _ hDiff with ⟨v, hv⟩
  have hx0 : (tensorMap (cohomProj K q) (idHom M)).toFun u =
      (tensorProdMod (cohomologyMod K q) M).zero := by
    cases q with
    | zero =>
      change (tensorProdMod (K.obj 0) M).zero = _ at hv
      have hu0 : u = (tensorProdMod (cocycleMod K 0) M).zero := by
        apply hInj
        rw [map_zero]
        exact hv.symm
      rw [hu0, map_zero]
    | succ n =>
      let v' : (tensorProdMod (prevObj K (n + 1)) M).carrier := v
      have hv' : (tensorMap (prevMap K (n + 1)) (idHom M)).toFun v' =
          (tensorMap (cocycleIncl K (n + 1)) (idHom M)).toFun u := hv
      have hu_eq : u = (tensorMap (prevToCocycle K (n + 1)) (idHom M)).toFun v' := by
        apply hInj
        rw [tensorMap_comp_id]
        have hcomp : ∀ a : (prevObj K (n + 1)).carrier,
            (compHom (cocycleIncl K (n + 1)) (prevToCocycle K (n + 1))).toFun a =
              (prevMap K (n + 1)).toFun a :=
          fun _ => rfl
        rw [tensorMap_congr_left hcomp]
        exact hv'.symm
      rw [hu_eq, tensorMap_comp_id]
      have h0 : ∀ a : (prevObj K (n + 1)).carrier,
          (compHom (cohomProj K (n + 1)) (prevToCocycle K (n + 1))).toFun a =
            (zeroHom (prevObj K (n + 1)) (cohomologyMod K (n + 1))).toFun a :=
        fun a => cohomProj_comp_prev K (n + 1) a
      rw [tensorMap_congr_left h0, tensorMap_zero_left]
  rw [hx0] at hu
  exact eq_of_sub_eq_zero (tensorProdMod (cohomologyMod K q) M) hu.symm

/-- Part 3(b): Cocycle lifting implies surjectivity of `b^q(K, M)`. -/
private theorem part3b {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (hLift : ∀ w : (cocycleMod (baseChangeComplex K M) q).carrier,
      ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
        (tensorMap (cocycleIncl K q) (idHom M)).toFun u = w.val) :
    ∀ y, ∃ x, (baseChangeMap K M q).toFun x = y := by
  intro y
  induction y using Quot.ind with | _ w =>
  rcases hLift w with ⟨u, hu⟩
  refine ⟨(tensorMap (cohomProj K q) (idHom M)).toFun u, ?_⟩
  rw [baseChangeMap_comp_proj]
  exact congrArg (Quot.mk _) (Subtype.ext hu)

/-- Part 3(c): Top-degree unconditional isomorphism when `K^{q+1} = 0`. -/
private theorem part3c {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (hZero : ∀ y : (K.obj (q + 1)).carrier, y = (K.obj (q + 1)).zero) :
    IsBijective (baseChangeMap K M q) := by
  let inv : ModHom (K.obj q) (cocycleMod K q) :=
    { toFun := fun x => ⟨x, hZero ((K.d q).toFun x)⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  have hInj : ∀ u v, (tensorMap (cocycleIncl K q) (idHom M)).toFun u =
      (tensorMap (cocycleIncl K q) (idHom M)).toFun v → u = v := by
    intro u v huv
    have h1 := congrArg (tensorMap inv (idHom M)).toFun huv
    rw [tensorMap_comp_id, tensorMap_comp_id] at h1
    have hid : ∀ z : (cocycleMod K q).carrier,
        (compHom inv (cocycleIncl K q)).toFun z = (idHom (cocycleMod K q)).toFun z :=
      fun z => Subtype.ext rfl
    rw [tensorMap_congr_left hid, tensorMap_congr_left hid, tensorMap_id, tensorMap_id] at h1
    exact h1
  have hLift : ∀ w : (cocycleMod (baseChangeComplex K M) q).carrier,
      ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
        (tensorMap (cocycleIncl K q) (idHom M)).toFun u = w.val := by
    intro w
    refine ⟨(tensorMap inv (idHom M)).toFun w.val, ?_⟩
    rw [tensorMap_comp_id]
    have hid : ∀ x : (K.obj q).carrier,
        (compHom (cocycleIncl K q) inv).toFun x = (idHom (K.obj q)).toFun x :=
      fun _ => rfl
    rw [tensorMap_congr_left hid, tensorMap_id]
  exact ⟨part3a K M q hInj, part3b K M q hLift⟩

/-- Part 1(a): Naturality of `b^q(K, M)` in `M`. -/
private theorem part1a {S : CommRing} (K : CochainComplex S) {M N : Mod S}
    (φ : ModHom M N) (q : Nat) (x : (tensorProdMod (cohomologyMod K q) M).carrier) :
    (compHom (cohomologyBaseChangeFunctor K φ q) (baseChangeMap K M q)).toFun x =
    (compHom (baseChangeMap K N q) (tensorMap (idHom (cohomologyMod K q)) φ)).toFun x := by
  induction x using Quot.ind with | _ t =>
  induction t with
  | pure c m =>
    induction c using Quot.ind with | _ z => rfl
  | zero =>
    change (cohomologyBaseChangeFunctor K φ q).toFun
        ((baseChangeMap K M q).toFun (tensorProdMod (cohomologyMod K q) M).zero) =
      (baseChangeMap K N q).toFun
        ((tensorMap (idHom (cohomologyMod K q)) φ).toFun (tensorProdMod (cohomologyMod K q) M).zero)
    rw [map_zero, map_zero, map_zero, map_zero]
  | add u v ihu ihv =>
    change (compHom (cohomologyBaseChangeFunctor K φ q) (baseChangeMap K M q)).toFun
        ((tensorProdMod (cohomologyMod K q) M).add (Quot.mk _ u) (Quot.mk _ v)) =
      (compHom (baseChangeMap K N q) (tensorMap (idHom (cohomologyMod K q)) φ)).toFun
        ((tensorProdMod (cohomologyMod K q) M).add (Quot.mk _ u) (Quot.mk _ v))
    rw [(compHom _ _).map_add, (compHom _ _).map_add, ihu, ihv]
  | neg u ihu =>
    change (compHom (cohomologyBaseChangeFunctor K φ q) (baseChangeMap K M q)).toFun
        ((tensorProdMod (cohomologyMod K q) M).neg (Quot.mk _ u)) =
      (compHom (baseChangeMap K N q) (tensorMap (idHom (cohomologyMod K q)) φ)).toFun
        ((tensorProdMod (cohomologyMod K q) M).neg (Quot.mk _ u))
    rw [map_neg, map_neg, ihu]

/-- Part 1(b): Flat Base Change Theorem. -/
private theorem part1b {S : CommRing} (K : CochainComplex S) (M : Mod S)
    (hFlat : IsFlat M) (q : Nat) : IsBijective (baseChangeMap K M q) := by
  have hEx1 : IsExactAt (zeroHom (zeroMod S) (cocycleMod K q)) (cocycleIncl K q) :=
    ⟨fun _ => rfl, fun z hz => ⟨(), Subtype.ext hz.symm⟩⟩
  have hEx2 : IsExactAt (cocycleIncl K q) (K.d q) :=
    ⟨fun z => z.property, fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hT1 := hFlat (zeroHom (zeroMod S) (cocycleMod K q)) (cocycleIncl K q) hEx1
  have hT2 := hFlat (cocycleIncl K q) (K.d q) hEx2
  have hInj : ∀ u v, (tensorMap (cocycleIncl K q) (idHom M)).toFun u =
      (tensorMap (cocycleIncl K q) (idHom M)).toFun v → u = v := by
    intro u v huv
    have hDiff : (tensorMap (cocycleIncl K q) (idHom M)).toFun
        ((tensorProdMod (cocycleMod K q) M).add u ((tensorProdMod (cocycleMod K q) M).neg v)) =
        (tensorProdMod (K.obj q) M).zero := by
      rw [(tensorMap (cocycleIncl K q) (idHom M)).map_add, map_neg, huv, add_right_neg]
    rcases hT1.2 _ hDiff with ⟨a, ha⟩
    rw [tensorMap_zero_left] at ha
    exact eq_of_sub_eq_zero (tensorProdMod (cocycleMod K q) M) ha.symm
  have hLift : ∀ w : (cocycleMod (baseChangeComplex K M) q).carrier,
      ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
        (tensorMap (cocycleIncl K q) (idHom M)).toFun u = w.val :=
    fun w => hT2.2 w.val w.property
  exact ⟨part3a K M q hInj, part3b K M q hLift⟩

/-- Part 2: Altman-Kleiman Split / Locally-Free Criterion. -/
private theorem part2 {S : CommRing} (K : CochainComplex S) (q : Nat)
    (hSplit : Nonempty (SplitSES (cocycleIncl K q) (dToCoboundary K q)))
    (hRet : Nonempty (Retraction (coboundaryIncl K (q + 1))))
    (M : Mod S) : IsBijective (baseChangeMap K M q) := by
  rcases hSplit with ⟨sp⟩
  rcases hRet with ⟨ret⟩
  have hInj : ∀ u v, (tensorMap (cocycleIncl K q) (idHom M)).toFun u =
      (tensorMap (cocycleIncl K q) (idHom M)).toFun v → u = v := by
    intro u v huv
    have h1 := congrArg (tensorMap sp.retract (idHom M)).toFun huv
    rw [tensorMap_comp_id, tensorMap_comp_id] at h1
    have hid : ∀ z : (cocycleMod K q).carrier,
        (compHom sp.retract (cocycleIncl K q)).toFun z = (idHom (cocycleMod K q)).toFun z :=
      sp.retract_incl
    rw [tensorMap_congr_left hid, tensorMap_congr_left hid, tensorMap_id, tensorMap_id] at h1
    exact h1
  have hCobInj : ∀ u v : (tensorProdMod (coboundaryMod K (q + 1)) M).carrier,
      (tensorMap (coboundaryIncl K (q + 1)) (idHom M)).toFun u =
      (tensorMap (coboundaryIncl K (q + 1)) (idHom M)).toFun v → u = v := by
    intro u v huv
    have h1 := congrArg (tensorMap ret.retract (idHom M)).toFun huv
    rw [tensorMap_comp_id, tensorMap_comp_id] at h1
    have hid : ∀ b : (coboundaryMod K (q + 1)).carrier,
        (compHom ret.retract (coboundaryIncl K (q + 1))).toFun b =
          (idHom (coboundaryMod K (q + 1))).toFun b :=
      ret.retract_incl
    rw [tensorMap_congr_left hid, tensorMap_congr_left hid, tensorMap_id, tensorMap_id] at h1
    exact h1
  have hDecomp : ∀ t : (tensorProdMod (K.obj q) M).carrier,
      (tensorProdMod (K.obj q) M).add
        ((tensorMap (cocycleIncl K q) (idHom M)).toFun ((tensorMap sp.retract (idHom M)).toFun t))
        ((tensorMap sp.sectionMap (idHom M)).toFun ((tensorMap (dToCoboundary K q) (idHom M)).toFun t)) = t := by
    intro t
    induction t using Quot.ind with | _ u =>
    induction u with
    | pure a m =>
      change (tensorProdMod (K.obj q) M).add
          (pureTensor ((cocycleIncl K q).toFun (sp.retract.toFun a)) m)
          (pureTensor (sp.sectionMap.toFun ((dToCoboundary K q).toFun a)) m) =
        pureTensor a m
      have hp : pureTensor (M := K.obj q) (N := M)
          ((K.obj q).add ((cocycleIncl K q).toFun (sp.retract.toFun a))
            (sp.sectionMap.toFun ((dToCoboundary K q).toFun a))) m =
          (tensorProdMod (K.obj q) M).add
            (pureTensor ((cocycleIncl K q).toFun (sp.retract.toFun a)) m)
            (pureTensor (sp.sectionMap.toFun ((dToCoboundary K q).toFun a)) m) :=
        Quot.sound (TensorRel.pure_add_left _ _ m)
      rw [← hp, sp.decomp a]
    | zero =>
      change (tensorProdMod (K.obj q) M).add
          ((tensorMap (cocycleIncl K q) (idHom M)).toFun
            ((tensorMap sp.retract (idHom M)).toFun (tensorProdMod (K.obj q) M).zero))
          ((tensorMap sp.sectionMap (idHom M)).toFun
            ((tensorMap (dToCoboundary K q) (idHom M)).toFun (tensorProdMod (K.obj q) M).zero)) =
        (tensorProdMod (K.obj q) M).zero
      rw [map_zero, map_zero, map_zero, map_zero, (tensorProdMod (K.obj q) M).add_zero]
    | add u₁ u₂ ih1 ih2 =>
      let A := tensorProdMod (K.obj q) M
      let f1 := compHom (tensorMap (cocycleIncl K q) (idHom M)) (tensorMap sp.retract (idHom M))
      let f2 := compHom (tensorMap sp.sectionMap (idHom M)) (tensorMap (dToCoboundary K q) (idHom M))
      change A.add (f1.toFun (A.add (Quot.mk _ u₁) (Quot.mk _ u₂)))
          (f2.toFun (A.add (Quot.mk _ u₁) (Quot.mk _ u₂))) =
        A.add (Quot.mk _ u₁) (Quot.mk _ u₂)
      rw [f1.map_add, f2.map_add]
      have hSwap : A.add (A.add (f1.toFun (Quot.mk _ u₁)) (f1.toFun (Quot.mk _ u₂)))
          (A.add (f2.toFun (Quot.mk _ u₁)) (f2.toFun (Quot.mk _ u₂))) =
          A.add (A.add (f1.toFun (Quot.mk _ u₁)) (f2.toFun (Quot.mk _ u₁)))
            (A.add (f1.toFun (Quot.mk _ u₂)) (f2.toFun (Quot.mk _ u₂))) := by
        rw [A.add_assoc, ← A.add_assoc (f1.toFun (Quot.mk _ u₂)),
          A.add_comm (f1.toFun (Quot.mk _ u₂)) (f2.toFun (Quot.mk _ u₁)),
          A.add_assoc, ← A.add_assoc]
      rw [hSwap]
      exact congr (congrArg A.add ih1) ih2
    | neg u₁ ih1 =>
      let A := tensorProdMod (K.obj q) M
      let f1 := compHom (tensorMap (cocycleIncl K q) (idHom M)) (tensorMap sp.retract (idHom M))
      let f2 := compHom (tensorMap sp.sectionMap (idHom M)) (tensorMap (dToCoboundary K q) (idHom M))
      change A.add (f1.toFun (A.neg (Quot.mk _ u₁))) (f2.toFun (A.neg (Quot.mk _ u₁))) =
        A.neg (Quot.mk _ u₁)
      rw [map_neg, map_neg, ← neg_add]
      exact congrArg A.neg ih1
  have hLift : ∀ w : (cocycleMod (baseChangeComplex K M) q).carrier,
      ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
        (tensorMap (cocycleIncl K q) (idHom M)).toFun u = w.val := by
    intro w
    have hdw0 : (tensorMap (dToCoboundary K q) (idHom M)).toFun w.val =
        (tensorProdMod (coboundaryMod K (q + 1)) M).zero := by
      apply hCobInj
      rw [map_zero, tensorMap_comp_id]
      have hfact : ∀ a : (K.obj q).carrier,
          (compHom (coboundaryIncl K (q + 1)) (dToCoboundary K q)).toFun a = (K.d q).toFun a :=
        fun _ => rfl
      rw [tensorMap_congr_left hfact]
      exact w.property
    refine ⟨(tensorMap sp.retract (idHom M)).toFun w.val, ?_⟩
    have hd := hDecomp w.val
    rw [hdw0, map_zero, (tensorProdMod (K.obj q) M).add_zero] at hd
    exact hd
  exact ⟨part3a K M q hInj, part3b K M q hLift⟩

/-- Evaluation map `Z ⊗_Z (Z/2Z) -> Z/2Z` sending `k ⊗ b` to `k • b`. -/
private def evalIntZMod2 : ModHom (tensorProdMod intMod zMod2Mod) zMod2Mod :=
  tensorLift (fun (k : Int) (b : Bool) => zMod2Mod.smul k b)
    (fun k₁ k₂ b => zMod2Mod.add_smul k₁ k₂ b)
    (fun k b₁ b₂ => zMod2Mod.smul_add k b₁ b₂)
    (fun r k b => zMod2Mod.mul_smul r k b)
    (fun (r k : Int) (b : Bool) => by
      have h1 : zMod2Mod.smul (k * r) b = zMod2Mod.smul k (zMod2Mod.smul r b) :=
        zMod2Mod.mul_smul k r b
      have h2 : zMod2Mod.smul (r * k) b = zMod2Mod.smul r (zMod2Mod.smul k b) :=
        zMod2Mod.mul_smul r k b
      rw [← h1, ← h2, Int.mul_comm])

/-- Part 4: Concrete non-flat counterexample (`0 -> Z --(*2)--> Z -> 0` with `M = Z/2Z`). -/
private theorem part4 :
    IsBijective (baseChangeMap mulTwoComplex zMod2Mod 1) ∧
    ¬ (∀ y, ∃ x, (baseChangeMap mulTwoComplex zMod2Mod 0).toFun x = y) := by
  constructor
  · exact part3c mulTwoComplex zMod2Mod 1 (fun y => by cases y; rfl)
  · intro hSurj
    have hCoc : (tensorMap (mulTwoComplex.d 0) (idHom zMod2Mod)).toFun
        (pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) true) =
        (tensorProdMod intMod zMod2Mod).zero := by
      change pureTensor (M := intMod) (N := zMod2Mod) (2 * (1 : Int)) true =
        (tensorProdMod intMod zMod2Mod).zero
      have hbal : pureTensor (M := intMod) (N := zMod2Mod) (intMod.smul (2 : Int) (1 : Int)) true =
          pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) (zMod2Mod.smul (2 : Int) true) :=
        Quot.sound (TensorRel.pure_smul (M := intMod) (N := zMod2Mod) (2 : Int) (1 : Int) true)
      change pureTensor (M := intMod) (N := zMod2Mod) (2 * (1 : Int)) true =
          pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) false at hbal
      rw [hbal]
      exact pure_zero_right intMod zMod2Mod (1 : Int)
    let y0 : (cohomologyMod (baseChangeComplex mulTwoComplex zMod2Mod) 0).carrier :=
      Quot.mk (CohomRel (baseChangeComplex mulTwoComplex zMod2Mod) 0)
        ⟨pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) true, hCoc⟩
    rcases hSurj y0 with ⟨x, hx⟩
    have hH0Zero : ∀ c : (cohomologyMod mulTwoComplex 0).carrier,
        c = (cohomologyMod mulTwoComplex 0).zero := by
      intro c
      induction c using Quot.ind with | _ z =>
      have hz0 : z.val = (0 : Int) := by
        let zv : Int := z.val
        have h2 : (2 : Int) * zv = 0 := z.property
        have hmul := Int.mul_eq_zero.mp h2
        rcases hmul with h2z | hz
        · exact absurd h2z (by decide)
        · exact hz
      exact congrArg (Quot.mk _) (Subtype.ext hz0)
    have hAllZero : ∀ t : (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).carrier,
        t = (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).zero := by
      intro t
      induction t using Quot.ind with | _ u =>
      induction u with
      | pure c b =>
        change pureTensor c b = (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).zero
        rw [hH0Zero c]
        exact pure_zero_left (cohomologyMod mulTwoComplex 0) zMod2Mod b
      | zero => rfl
      | add u₁ u₂ ih1 ih2 =>
        change (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).add
            (Quot.mk _ u₁) (Quot.mk _ u₂) =
          (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).zero
        rw [ih1, ih2, (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).add_zero]
      | neg u₁ ih1 =>
        change (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).neg (Quot.mk _ u₁) =
          (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).zero
        rw [ih1, neg_zero]
    rw [hAllZero x, map_zero] at hx
    rcases cohom_eq_zero_iff (baseChangeComplex mulTwoComplex zMod2Mod) 0 _ hx.symm with ⟨_, h0⟩
    change (tensorProdMod intMod zMod2Mod).zero =
      pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) true at h0
    have hev := congrArg evalIntZMod2.toFun h0
    rw [map_zero] at hev
    change false = true at hev
    exact Bool.noConfusion hev

end OMA.P_mo_219204

theorem OMA.solution : type_of% @OMA.S_mo_219204.main := by
  exact ⟨fun K _ _ φ q x => OMA.P_mo_219204.part1a K φ q x,
         fun K M hFlat q => OMA.P_mo_219204.part1b K M hFlat q,
         fun K q hSplit hRet M => OMA.P_mo_219204.part2 K q hSplit hRet M,
         fun K M q => ⟨OMA.P_mo_219204.part3a K M q,
                       OMA.P_mo_219204.part3b K M q,
                       OMA.P_mo_219204.part3c K M q⟩,
         OMA.P_mo_219204.part4⟩
