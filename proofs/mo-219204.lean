import OMAStatements.S_mo_219204

open OMA.S_mo_219204

namespace OMA.P_mo_219204

lemma mod_add_right_neg {S : CommRing} (M : Mod S) (a : M.carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

lemma mod_neg_zero {S : CommRing} (M : Mod S) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [M.add_zero] at h
  exact h

lemma mod_add_cancel_right {S : CommRing} (M : Mod S) {a b c : M.carrier}
    (h : M.add a c = M.add b c) : a = b := by
  have h1 := congrArg (fun z => M.add z (M.neg c)) h
  rw [M.add_assoc, M.add_assoc, mod_add_right_neg, M.add_zero, M.add_zero] at h1
  exact h1

lemma mod_sub_eq_zero {S : CommRing} (M : Mod S) {a b : M.carrier}
    (h : M.add a (M.neg b) = M.zero) : a = b := by
  apply mod_add_cancel_right M (c := M.neg b)
  rw [h, mod_add_right_neg]

lemma mod_neg_add {S : CommRing} (M : Mod S) (a b : M.carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  apply mod_add_cancel_right M (c := M.add a b)
  rw [M.add_left_neg, M.add_assoc, ← M.add_assoc (M.neg b) a b,
    M.add_comm (M.neg b) a, M.add_assoc a (M.neg b) b, M.add_left_neg,
    M.add_zero, M.add_left_neg]

lemma mod_smul_zero {S : CommRing} (M : Mod S) (r : S.carrier) :
    M.smul r M.zero = M.zero := by
  apply mod_add_cancel_right M (c := M.smul r M.zero)
  rw [← M.smul_add, M.add_zero, M.zero_add]

lemma modHom_map_zero {S : CommRing} {A B : Mod S} (f : ModHom A B) :
    f.toFun A.zero = B.zero := by
  apply mod_add_cancel_right B (c := f.toFun A.zero)
  rw [← f.map_add, A.add_zero, B.zero_add]

lemma modHom_map_neg {S : CommRing} {A B : Mod S} (f : ModHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply mod_add_cancel_right B (c := f.toFun a)
  rw [← f.map_add, A.add_left_neg, modHom_map_zero, B.add_left_neg]

lemma modHom_map_sub {S : CommRing} {A B : Mod S} (f : ModHom A B) (a b : A.carrier) :
    f.toFun (A.add a (A.neg b)) = B.add (f.toFun a) (B.neg (f.toFun b)) := by
  rw [f.map_add, modHom_map_neg]

lemma modHom_inj_of_ker {S : CommRing} {A B : Mod S} (f : ModHom A B)
    (hker : ∀ x, f.toFun x = B.zero → x = A.zero) :
    ∀ x y, f.toFun x = f.toFun y → x = y := by
  intro x y hxy
  apply mod_sub_eq_zero A
  apply hker
  rw [modHom_map_sub, hxy, mod_add_right_neg]

def addHom {S : CommRing} {A B : Mod S} (f g : ModHom A B) : ModHom A B where
  toFun := fun x => B.add (f.toFun x) (g.toFun x)
  map_add := fun a b => by
    rw [f.map_add, g.map_add, B.add_assoc, ← B.add_assoc (f.toFun b),
      B.add_comm (f.toFun b) (g.toFun a), B.add_assoc (g.toFun a), ← B.add_assoc]
  map_smul := fun r a => by
    rw [f.map_smul, g.map_smul, B.smul_add]

lemma pureTensor_zero_left {S : CommRing} (A B : Mod S) (b : B.carrier) :
    pureTensor (M := A) (N := B) A.zero b = (tensorProdMod A B).zero := by
  apply mod_add_cancel_right (tensorProdMod A B) (c := pureTensor A.zero b)
  have hp : pureTensor (M := A) (N := B) (A.add A.zero A.zero) b =
      (tensorProdMod A B).add (pureTensor A.zero b) (pureTensor A.zero b) :=
    Quot.sound (TensorRel.pure_add_left A.zero A.zero b)
  rw [A.add_zero] at hp
  rw [← hp, (tensorProdMod A B).zero_add]

lemma pureTensor_zero_right {S : CommRing} (A B : Mod S) (a : A.carrier) :
    pureTensor (M := A) (N := B) a B.zero = (tensorProdMod A B).zero := by
  apply mod_add_cancel_right (tensorProdMod A B) (c := pureTensor a B.zero)
  have hp : pureTensor (M := A) (N := B) a (B.add B.zero B.zero) =
      (tensorProdMod A B).add (pureTensor a B.zero) (pureTensor a B.zero) :=
    Quot.sound (TensorRel.pure_add_right a B.zero B.zero)
  rw [B.add_zero] at hp
  rw [← hp, (tensorProdMod A B).zero_add]

lemma pureTensor_add_left {S : CommRing} (A B : Mod S) (a₁ a₂ : A.carrier) (b : B.carrier) :
    pureTensor (M := A) (N := B) (A.add a₁ a₂) b =
      (tensorProdMod A B).add (pureTensor a₁ b) (pureTensor a₂ b) :=
  Quot.sound (TensorRel.pure_add_left a₁ a₂ b)

lemma tensorProd_ind {S : CommRing} {A B : Mod S} {P : (tensorProdMod A B).carrier → Prop}
    (hpure : ∀ a b, P (pureTensor a b))
    (hzero : P (tensorProdMod A B).zero)
    (hadd : ∀ x y, P x → P y → P ((tensorProdMod A B).add x y))
    (hneg : ∀ x, P x → P ((tensorProdMod A B).neg x)) :
    ∀ x, P x := by
  intro x
  induction x using Quot.ind with | _ t =>
  induction t with
  | pure a b => exact hpure a b
  | zero => exact hzero
  | add u v ihu ihv => exact hadd _ _ ihu ihv
  | neg u ihu => exact hneg _ ihu

lemma tensorProd_hom_eq {S : CommRing} {A B C : Mod S} {f g : ModHom (tensorProdMod A B) C}
    (h : ∀ a b, f.toFun (pureTensor a b) = g.toFun (pureTensor a b)) :
    ∀ x, f.toFun x = g.toFun x := by
  apply tensorProd_ind
  · exact h
  · rw [modHom_map_zero, modHom_map_zero]
  · intro x y hx hy
    rw [f.map_add, g.map_add, hx, hy]
  · intro x hx
    rw [modHom_map_neg, modHom_map_neg, hx]

lemma tensorMap_comp {S : CommRing} {A₁ A₂ A₃ B₁ B₂ B₃ : Mod S}
    (f₂ : ModHom A₂ A₃) (f₁ : ModHom A₁ A₂)
    (g₂ : ModHom B₂ B₃) (g₁ : ModHom B₁ B₂)
    (x : (tensorProdMod A₁ B₁).carrier) :
    (compHom (tensorMap f₂ g₂) (tensorMap f₁ g₁)).toFun x =
      (tensorMap (compHom f₂ f₁) (compHom g₂ g₁)).toFun x := by
  apply tensorProd_hom_eq (f := compHom (tensorMap f₂ g₂) (tensorMap f₁ g₁))
    (g := tensorMap (compHom f₂ f₁) (compHom g₂ g₁))
  intro a b
  rfl

lemma tensorMap_comp_id_right {S : CommRing} {A₁ A₂ A₃ M : Mod S}
    (f₂ : ModHom A₂ A₃) (f₁ : ModHom A₁ A₂)
    (x : (tensorProdMod A₁ M).carrier) :
    (compHom (tensorMap f₂ (idHom M)) (tensorMap f₁ (idHom M))).toFun x =
      (tensorMap (compHom f₂ f₁) (idHom M)).toFun x := by
  apply tensorProd_hom_eq (f := compHom (tensorMap f₂ (idHom M)) (tensorMap f₁ (idHom M)))
    (g := tensorMap (compHom f₂ f₁) (idHom M))
  intro a b
  rfl

lemma tensorMap_id {S : CommRing} (A B : Mod S) (x : (tensorProdMod A B).carrier) :
    (tensorMap (idHom A) (idHom B)).toFun x = x := by
  apply tensorProd_hom_eq (f := tensorMap (idHom A) (idHom B)) (g := idHom (tensorProdMod A B))
  intro a b
  rfl

lemma tensorMap_zero_left {S : CommRing} {A₁ A₂ B₁ B₂ : Mod S} (g : ModHom B₁ B₂)
    (x : (tensorProdMod A₁ B₁).carrier) :
    (tensorMap (zeroHom A₁ A₂) g).toFun x = (tensorProdMod A₂ B₂).zero := by
  apply tensorProd_hom_eq (f := tensorMap (zeroHom A₁ A₂) g)
    (g := zeroHom (tensorProdMod A₁ B₁) (tensorProdMod A₂ B₂))
  intro a b
  exact pureTensor_zero_left A₂ B₂ (g.toFun b)

lemma tensorMap_add_left {S : CommRing} {A₁ A₂ B₁ B₂ : Mod S}
    (f₁ f₂ : ModHom A₁ A₂) (g : ModHom B₁ B₂) (x : (tensorProdMod A₁ B₁).carrier) :
    (tensorMap (addHom f₁ f₂) g).toFun x =
      (tensorProdMod A₂ B₂).add ((tensorMap f₁ g).toFun x) ((tensorMap f₂ g).toFun x) := by
  apply tensorProd_hom_eq (f := tensorMap (addHom f₁ f₂) g)
    (g := addHom (tensorMap f₁ g) (tensorMap f₂ g))
  intro a b
  exact pureTensor_add_left A₂ B₂ (f₁.toFun a) (f₂.toFun a) (g.toFun b)

lemma tensorMap_surj_left {S : CommRing} {A B M : Mod S} (f : ModHom A B)
    (hf : ∀ b, ∃ a, f.toFun a = b) :
    ∀ y : (tensorProdMod B M).carrier, ∃ x : (tensorProdMod A M).carrier,
      (tensorMap f (idHom M)).toFun x = y := by
  apply tensorProd_ind
  · intro b m
    rcases hf b with ⟨a, ha⟩
    refine ⟨pureTensor a m, ?_⟩
    show pureTensor (f.toFun a) m = pureTensor b m
    rw [ha]
  · refine ⟨(tensorProdMod A M).zero, ?_⟩
    exact modHom_map_zero (tensorMap f (idHom M))
  · intro y₁ y₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    refine ⟨(tensorProdMod A M).add x₁ x₂, ?_⟩
    rw [(tensorMap f (idHom M)).map_add, hx₁, hx₂]
  · intro y₁ ⟨x₁, hx₁⟩
    refine ⟨(tensorProdMod A M).neg x₁, ?_⟩
    rw [modHom_map_neg, hx₁]

def cocycleProj {S : CommRing} (K : CochainComplex S) (q : Nat) :
    ModHom (cocycleMod K q) (cohomologyMod K q) where
  toFun := Quot.mk (CohomRel K q)
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def prevToCocycle {S : CommRing} (K : CochainComplex S) :
    ∀ q : Nat, ModHom (prevObj K q) (cocycleMod K q)
  | 0 => zeroHom (zeroMod S) (cocycleMod K 0)
  | n + 1 =>
    { toFun := fun x => ⟨(K.d n).toFun x, K.d_comp_d n x⟩
      map_add := fun a b => Subtype.ext ((K.d n).map_add a b)
      map_smul := fun r a => Subtype.ext ((K.d n).map_smul r a) }

lemma cocycleIncl_comp_prevToCocycle {S : CommRing} (K : CochainComplex S) (q : Nat)
    (x : (prevObj K q).carrier) :
    (cocycleIncl K q).toFun ((prevToCocycle K q).toFun x) = (prevMap K q).toFun x := by
  cases q <;> rfl

lemma cocycleProj_comp_prevToCocycle {S : CommRing} (K : CochainComplex S) (q : Nat)
    (x : (prevObj K q).carrier) :
    (cocycleProj K q).toFun ((prevToCocycle K q).toFun x) = (cohomologyMod K q).zero := by
  cases q with
  | zero => rfl
  | succ n =>
    apply Quot.sound
    refine ⟨x, ?_⟩
    change (K.d n).toFun x = (K.obj (n + 1)).add ((K.d n).toFun x) ((K.obj (n + 1)).neg (K.obj (n + 1)).zero)
    rw [mod_neg_zero, (K.obj (n + 1)).add_zero]

def liftCocycleTensor {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat) :
    ModHom (tensorProdMod (cocycleMod K q) M) (cocycleMod (baseChangeComplex K M) q) where
  toFun := fun u => ⟨(tensorMap (cocycleIncl K q) (idHom M)).toFun u, by
    change (compHom (tensorMap (K.d q) (idHom M)) (tensorMap (cocycleIncl K q) (idHom M))).toFun u =
      (tensorProdMod (K.obj (q + 1)) M).zero
    have hcomp : (compHom (tensorMap (K.d q) (idHom M)) (tensorMap (cocycleIncl K q) (idHom M))).toFun u =
        (tensorMap (zeroHom (cocycleMod K q) (K.obj (q + 1))) (idHom M)).toFun u := by
      apply tensorProd_hom_eq (f := compHom (tensorMap (K.d q) (idHom M)) (tensorMap (cocycleIncl K q) (idHom M)))
        (g := tensorMap (zeroHom (cocycleMod K q) (K.obj (q + 1))) (idHom M))
      intro a b
      change pureTensor ((K.d q).toFun a.val) b = pureTensor (K.obj (q + 1)).zero b
      rw [a.property]
    rw [hcomp, tensorMap_zero_left]⟩
  map_add := fun a b => Subtype.ext ((tensorMap (cocycleIncl K q) (idHom M)).map_add a b)
  map_smul := fun r a => Subtype.ext ((tensorMap (cocycleIncl K q) (idHom M)).map_smul r a)

lemma baseChange_comp_cocycleProj {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (u : (tensorProdMod (cocycleMod K q) M).carrier) :
    (compHom (baseChangeMap K M q) (tensorMap (cocycleProj K q) (idHom M))).toFun u =
      (compHom (cocycleProj (baseChangeComplex K M) q) (liftCocycleTensor K M q)).toFun u := by
  apply tensorProd_hom_eq
    (f := compHom (baseChangeMap K M q) (tensorMap (cocycleProj K q) (idHom M)))
    (g := compHom (cocycleProj (baseChangeComplex K M) q) (liftCocycleTensor K M q))
  intro z m
  rfl

lemma cohom_zero_implies_rel {S : CommRing} (K : CochainComplex S) (q : Nat)
    (w : (cocycleMod K q).carrier)
    (hw : Quot.mk (CohomRel K q) w = (cohomologyMod K q).zero) :
    CohomRel K q w (cocycleMod K q).zero := by
  let isBoundary : (cohomologyMod K q).carrier → Prop :=
    Quot.lift (fun z => CohomRel K q z (cocycleMod K q).zero) (by
      intro z₁ z₂ h
      apply propext
      constructor
      · intro ⟨v, hv⟩
        rcases h with ⟨u, hu⟩
        refine ⟨(prevObj K q).add v ((prevObj K q).neg u), ?_⟩
        rw [modHom_map_sub, hv, hu, mod_neg_zero, (K.obj q).add_zero, mod_neg_add]
        have hnegneg : (K.obj q).neg ((K.obj q).neg z₂.val) = z₂.val := by
          apply mod_add_cancel_right (K.obj q) (c := (K.obj q).neg z₂.val)
          rw [(K.obj q).add_left_neg, mod_add_right_neg]
        rw [hnegneg, ← (K.obj q).add_assoc, mod_add_right_neg, (K.obj q).zero_add,
          (K.obj q).add_zero]
      · intro ⟨v, hv⟩
        rcases h with ⟨u, hu⟩
        refine ⟨(prevObj K q).add u v, ?_⟩
        rw [(prevMap K q).map_add, hu, hv, mod_neg_zero, (K.obj q).add_zero,
          (K.obj q).add_assoc, (K.obj q).add_left_neg, (K.obj q).add_zero])
  have h1 : isBoundary (Quot.mk (CohomRel K q) w) = isBoundary (cohomologyMod K q).zero :=
    congrArg isBoundary hw
  have h0 : isBoundary (cohomologyMod K q).zero := by
    refine ⟨(prevObj K q).zero, ?_⟩
    rw [modHom_map_zero, mod_neg_zero, (K.obj q).add_zero]
  rw [← h1] at h0
  exact h0

lemma part1_naturality :
    ∀ {S : CommRing} (K : CochainComplex S) {M N : Mod S} (φ : ModHom M N) (q : Nat)
      (x : (tensorProdMod (cohomologyMod K q) M).carrier),
      (compHom (cohomologyBaseChangeFunctor K φ q) (baseChangeMap K M q)).toFun x =
      (compHom (baseChangeMap K N q) (tensorMap (idHom (cohomologyMod K q)) φ)).toFun x := by
  intro S K M N φ q x
  apply tensorProd_hom_eq
    (f := compHom (cohomologyBaseChangeFunctor K φ q) (baseChangeMap K M q))
    (g := compHom (baseChangeMap K N q) (tensorMap (idHom (cohomologyMod K q)) φ))
  intro c m
  induction c using Quot.ind with | _ z => rfl

lemma part4_inj {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (hinj : ∀ u v, (tensorMap (cocycleIncl K q) (idHom M)).toFun u =
        (tensorMap (cocycleIncl K q) (idHom M)).toFun v → u = v) :
    ∀ x y, (baseChangeMap K M q).toFun x = (baseChangeMap K M q).toFun y → x = y := by
  apply modHom_inj_of_ker
  intro x hx
  have hsurj : ∀ c : (cohomologyMod K q).carrier, ∃ z : (cocycleMod K q).carrier,
      (cocycleProj K q).toFun z = c := fun c => Quot.inductionOn c (fun z => ⟨z, rfl⟩)
  rcases tensorMap_surj_left (M := M) (cocycleProj K q) hsurj x with ⟨u, hu⟩
  have h0 : (cocycleProj (baseChangeComplex K M) q).toFun ((liftCocycleTensor K M q).toFun u) =
      (cohomologyMod (baseChangeComplex K M) q).zero := by
    change (compHom (cocycleProj (baseChangeComplex K M) q) (liftCocycleTensor K M q)).toFun u = _
    rw [← baseChange_comp_cocycleProj]
    change (baseChangeMap K M q).toFun ((tensorMap (cocycleProj K q) (idHom M)).toFun u) = _
    rw [hu, hx]
  rcases cohom_zero_implies_rel (baseChangeComplex K M) q ((liftCocycleTensor K M q).toFun u) h0 with ⟨v, hv⟩
  rw [mod_neg_zero, (tensorProdMod (K.obj q) M).add_zero] at hv
  cases q with
  | zero =>
    change (tensorProdMod (K.obj 0) M).zero =
      (tensorMap (cocycleIncl K 0) (idHom M)).toFun u at hv
    have hu0 : u = (tensorProdMod (cocycleMod K 0) M).zero := by
      apply hinj
      rw [← hv, modHom_map_zero]
    rw [← hu, hu0, modHom_map_zero]
  | succ n =>
    let v' : (tensorProdMod (prevObj K (n + 1)) M).carrier := v
    change (tensorMap (K.d n) (idHom M)).toFun v' =
      (tensorMap (cocycleIncl K (n + 1)) (idHom M)).toFun u at hv
    have hfact : (tensorMap (K.d n) (idHom M)).toFun v' =
        (tensorMap (cocycleIncl K (n + 1)) (idHom M)).toFun
          ((tensorMap (prevToCocycle K (n + 1)) (idHom M)).toFun v') := by
      change _ = (compHom (tensorMap (cocycleIncl K (n + 1)) (idHom M))
        (tensorMap (prevToCocycle K (n + 1)) (idHom M))).toFun v'
      rw [tensorMap_comp_id_right]
      rfl
    rw [hfact] at hv
    have hu_eq : (tensorMap (prevToCocycle K (n + 1)) (idHom M)).toFun v' = u := hinj _ _ hv
    rw [← hu, ← hu_eq]
    change (compHom (tensorMap (cocycleProj K (n + 1)) (idHom M))
      (tensorMap (prevToCocycle K (n + 1)) (idHom M))).toFun v' = _
    rw [tensorMap_comp_id_right]
    have hcomp0 : (tensorMap (compHom (cocycleProj K (n + 1)) (prevToCocycle K (n + 1))) (idHom M)).toFun v' =
        (tensorMap (zeroHom (prevObj K (n + 1)) (cohomologyMod K (n + 1))) (idHom M)).toFun v' := by
      apply tensorProd_hom_eq
        (f := tensorMap (compHom (cocycleProj K (n + 1)) (prevToCocycle K (n + 1))) (idHom M))
        (g := tensorMap (zeroHom (prevObj K (n + 1)) (cohomologyMod K (n + 1))) (idHom M))
      intro a b
      change pureTensor ((cocycleProj K (n + 1)).toFun ((prevToCocycle K (n + 1)).toFun a)) b =
        pureTensor (cohomologyMod K (n + 1)).zero b
      rw [cocycleProj_comp_prevToCocycle]
    rw [hcomp0, tensorMap_zero_left]

lemma part4_surj {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (hlift : ∀ w : (cocycleMod (baseChangeComplex K M) q).carrier,
      ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
        (tensorMap (cocycleIncl K q) (idHom M)).toFun u = w.val) :
    ∀ y, ∃ x, (baseChangeMap K M q).toFun x = y := by
  intro y
  induction y using Quot.ind with | _ w =>
  rcases hlift w with ⟨u, hu⟩
  refine ⟨(tensorMap (cocycleProj K q) (idHom M)).toFun u, ?_⟩
  change (compHom (baseChangeMap K M q) (tensorMap (cocycleProj K q) (idHom M))).toFun u = _
  rw [baseChange_comp_cocycleProj]
  have hw : (liftCocycleTensor K M q).toFun u = w := Subtype.ext hu
  change (cocycleProj (baseChangeComplex K M) q).toFun ((liftCocycleTensor K M q).toFun u) = _
  rw [hw]
  rfl

lemma part4_top {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (htop : ∀ y : (K.obj (q + 1)).carrier, y = (K.obj (q + 1)).zero) :
    IsBijective (baseChangeMap K M q) := by
  let invIncl : ModHom (K.obj q) (cocycleMod K q) :=
    { toFun := fun x => ⟨x, htop ((K.d q).toFun x)⟩
      map_add := fun _ _ => Subtype.ext rfl
      map_smul := fun _ _ => Subtype.ext rfl }
  have hleft : ∀ u, (tensorMap invIncl (idHom M)).toFun
      ((tensorMap (cocycleIncl K q) (idHom M)).toFun u) = u := by
    intro u
    change (compHom (tensorMap invIncl (idHom M)) (tensorMap (cocycleIncl K q) (idHom M))).toFun u = u
    rw [tensorMap_comp_id_right]
    have hid : (tensorMap (compHom invIncl (cocycleIncl K q)) (idHom M)).toFun u =
        (tensorMap (idHom (cocycleMod K q)) (idHom M)).toFun u := by
      apply tensorProd_hom_eq (f := tensorMap (compHom invIncl (cocycleIncl K q)) (idHom M))
        (g := tensorMap (idHom (cocycleMod K q)) (idHom M))
      intro a b
      have ha : (compHom invIncl (cocycleIncl K q)).toFun a = a := Subtype.ext rfl
      change pureTensor ((compHom invIncl (cocycleIncl K q)).toFun a) b = pureTensor a b
      rw [ha]
    rw [hid, tensorMap_id]
  have hright : ∀ w, (tensorMap (cocycleIncl K q) (idHom M)).toFun
      ((tensorMap invIncl (idHom M)).toFun w) = w := by
    intro w
    change (compHom (tensorMap (cocycleIncl K q) (idHom M)) (tensorMap invIncl (idHom M))).toFun w = w
    rw [tensorMap_comp_id_right]
    exact tensorMap_id (K.obj q) M w
  constructor
  · apply part4_inj K M q
    intro u v huv
    rw [← hleft u, huv, hleft v]
  · apply part4_surj K M q
    intro w
    exact ⟨(tensorMap invIncl (idHom M)).toFun w.val, hright w.val⟩

lemma part2_flat :
    ∀ {S : CommRing} (K : CochainComplex S) (M : Mod S),
      IsFlat M → ∀ q : Nat, IsBijective (baseChangeMap K M q) := by
  intro S K M hFlat q
  have hex1 : IsExactAt (zeroHom (zeroMod S) (cocycleMod K q)) (cocycleIncl K q) := by
    constructor
    · intro a; rfl
    · intro b hb; exact ⟨(), Subtype.ext hb.symm⟩
  have hex1M := hFlat (zeroHom (zeroMod S) (cocycleMod K q)) (cocycleIncl K q) hex1
  have hinj1 : ∀ u v, (tensorMap (cocycleIncl K q) (idHom M)).toFun u =
      (tensorMap (cocycleIncl K q) (idHom M)).toFun v → u = v := by
    apply modHom_inj_of_ker
    intro u hu
    rcases hex1M.2 u hu with ⟨a, ha⟩
    rw [← ha, tensorMap_zero_left]
  have hex2 : IsExactAt (zeroHom (zeroMod S) (coboundaryMod K (q + 1))) (coboundaryIncl K (q + 1)) := by
    constructor
    · intro a; rfl
    · intro b hb; exact ⟨(), Subtype.ext hb.symm⟩
  have hex2M := hFlat (zeroHom (zeroMod S) (coboundaryMod K (q + 1))) (coboundaryIncl K (q + 1)) hex2
  have hker2 : ∀ v, (tensorMap (coboundaryIncl K (q + 1)) (idHom M)).toFun v =
      (tensorProdMod (K.obj (q + 1)) M).zero →
      v = (tensorProdMod (coboundaryMod K (q + 1)) M).zero := by
    intro v hv
    rcases hex2M.2 v hv with ⟨a, ha⟩
    rw [← ha, tensorMap_zero_left]
  have hex3 : IsExactAt (cocycleIncl K q) (dToCoboundary K q) := by
    constructor
    · intro a; exact Subtype.ext a.property
    · intro b hb
      have hdb : (K.d q).toFun b = (K.obj (q + 1)).zero := congrArg Subtype.val hb
      exact ⟨⟨b, hdb⟩, rfl⟩
  have hex3M := hFlat (cocycleIncl K q) (dToCoboundary K q) hex3
  have hlift : ∀ w : (cocycleMod (baseChangeComplex K M) q).carrier,
      ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
        (tensorMap (cocycleIncl K q) (idHom M)).toFun u = w.val := by
    intro w
    have hw : (tensorMap (K.d q) (idHom M)).toFun w.val =
        (tensorProdMod (K.obj (q + 1)) M).zero := w.property
    have hcomp : (tensorMap (K.d q) (idHom M)).toFun w.val =
        (tensorMap (coboundaryIncl K (q + 1)) (idHom M)).toFun
          ((tensorMap (dToCoboundary K q) (idHom M)).toFun w.val) := by
      change _ = (compHom (tensorMap (coboundaryIncl K (q + 1)) (idHom M))
        (tensorMap (dToCoboundary K q) (idHom M))).toFun w.val
      rw [tensorMap_comp]
      rfl
    rw [hcomp] at hw
    exact hex3M.2 w.val (hker2 _ hw)
  exact ⟨part4_inj K M q hinj1, part4_surj K M q hlift⟩

lemma part3_split :
    ∀ {S : CommRing} (K : CochainComplex S) (q : Nat),
      Nonempty (SplitSES (cocycleIncl K q) (dToCoboundary K q)) →
      Nonempty (Retraction (coboundaryIncl K (q + 1))) →
      ∀ (M : Mod S), IsBijective (baseChangeMap K M q) := by
  intro S K q ⟨s⟩ ⟨r⟩ M
  have hretZ : ∀ u, (tensorMap s.retract (idHom M)).toFun
      ((tensorMap (cocycleIncl K q) (idHom M)).toFun u) = u := by
    intro u
    change (compHom (tensorMap s.retract (idHom M)) (tensorMap (cocycleIncl K q) (idHom M))).toFun u = u
    rw [tensorMap_comp_id_right]
    have hid : (tensorMap (compHom s.retract (cocycleIncl K q)) (idHom M)).toFun u =
        (tensorMap (idHom (cocycleMod K q)) (idHom M)).toFun u := by
      apply tensorProd_hom_eq (f := tensorMap (compHom s.retract (cocycleIncl K q)) (idHom M))
        (g := tensorMap (idHom (cocycleMod K q)) (idHom M))
      intro a b
      change pureTensor (s.retract.toFun ((cocycleIncl K q).toFun a)) b = pureTensor a b
      rw [s.retract_incl]
    rw [hid, tensorMap_id]
  have hinj : ∀ u v, (tensorMap (cocycleIncl K q) (idHom M)).toFun u =
      (tensorMap (cocycleIncl K q) (idHom M)).toFun v → u = v := by
    intro u v huv
    rw [← hretZ u, huv, hretZ v]
  have hretB : ∀ v, (tensorMap r.retract (idHom M)).toFun
      ((tensorMap (coboundaryIncl K (q + 1)) (idHom M)).toFun v) = v := by
    intro v
    change (compHom (tensorMap r.retract (idHom M))
      (tensorMap (coboundaryIncl K (q + 1)) (idHom M))).toFun v = v
    rw [tensorMap_comp_id_right]
    have hid : (tensorMap (compHom r.retract (coboundaryIncl K (q + 1))) (idHom M)).toFun v =
        (tensorMap (idHom (coboundaryMod K (q + 1))) (idHom M)).toFun v := by
      apply tensorProd_hom_eq
        (f := tensorMap (compHom r.retract (coboundaryIncl K (q + 1))) (idHom M))
        (g := tensorMap (idHom (coboundaryMod K (q + 1))) (idHom M))
      intro a b
      change pureTensor (r.retract.toFun ((coboundaryIncl K (q + 1)).toFun a)) b = pureTensor a b
      rw [r.retract_incl]
    rw [hid, tensorMap_id]
  have hdecomp : ∀ t : (tensorProdMod (K.obj q) M).carrier,
      (tensorProdMod (K.obj q) M).add
        ((tensorMap (cocycleIncl K q) (idHom M)).toFun ((tensorMap s.retract (idHom M)).toFun t))
        ((tensorMap s.sectionMap (idHom M)).toFun ((tensorMap (dToCoboundary K q) (idHom M)).toFun t)) = t := by
    let lhs : ModHom (tensorProdMod (K.obj q) M) (tensorProdMod (K.obj q) M) :=
      addHom
        (compHom (tensorMap (cocycleIncl K q) (idHom M)) (tensorMap s.retract (idHom M)))
        (compHom (tensorMap s.sectionMap (idHom M)) (tensorMap (dToCoboundary K q) (idHom M)))
    apply tensorProd_hom_eq (f := lhs) (g := idHom (tensorProdMod (K.obj q) M))
    intro b m
    change (tensorProdMod (K.obj q) M).add
        (pureTensor ((cocycleIncl K q).toFun (s.retract.toFun b)) m)
        (pureTensor (s.sectionMap.toFun ((dToCoboundary K q).toFun b)) m) =
      pureTensor b m
    rw [← pureTensor_add_left, s.decomp]
  have hlift : ∀ w : (cocycleMod (baseChangeComplex K M) q).carrier,
      ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
        (tensorMap (cocycleIncl K q) (idHom M)).toFun u = w.val := by
    intro w
    have hw : (tensorMap (K.d q) (idHom M)).toFun w.val =
        (tensorProdMod (K.obj (q + 1)) M).zero := w.property
    have hcomp : (tensorMap (K.d q) (idHom M)).toFun w.val =
        (tensorMap (coboundaryIncl K (q + 1)) (idHom M)).toFun
          ((tensorMap (dToCoboundary K q) (idHom M)).toFun w.val) := by
      change _ = (compHom (tensorMap (coboundaryIncl K (q + 1)) (idHom M))
        (tensorMap (dToCoboundary K q) (idHom M))).toFun w.val
      rw [tensorMap_comp]
      rfl
    rw [hcomp] at hw
    have hd0 : (tensorMap (dToCoboundary K q) (idHom M)).toFun w.val =
        (tensorProdMod (coboundaryMod K (q + 1)) M).zero := by
      rw [← hretB ((tensorMap (dToCoboundary K q) (idHom M)).toFun w.val), hw, modHom_map_zero]
    refine ⟨(tensorMap s.retract (idHom M)).toFun w.val, ?_⟩
    have hd := hdecomp w.val
    rw [hd0, modHom_map_zero, (tensorProdMod (K.obj q) M).add_zero] at hd
    exact hd
  exact ⟨part4_inj K M q hinj, part4_surj K M q hlift⟩

lemma part5_counterexample :
    IsBijective (baseChangeMap mulTwoComplex zMod2Mod 1) ∧
      ¬ (∀ y, ∃ x, (baseChangeMap mulTwoComplex zMod2Mod 0).toFun x = y) := by
  constructor
  · apply part4_top
    intro y
    cases y
    rfl
  · intro hsurj
    have hZ0 : ∀ z : (cocycleMod mulTwoComplex 0).carrier, z = (cocycleMod mulTwoComplex 0).zero := by
      intro z
      apply Subtype.ext
      let zv : Int := z.val
      have hz : (2 : Int) * zv = 0 := z.property
      rcases Int.mul_eq_zero.mp hz with h2 | hz0
      · exact absurd h2 (by decide)
      · exact hz0
    have hH0 : ∀ c : (cohomologyMod mulTwoComplex 0).carrier, c = (cohomologyMod mulTwoComplex 0).zero := by
      intro c
      induction c using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (hZ0 z)
    have hT0 : ∀ x : (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).carrier,
        x = (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).zero := by
      apply tensorProd_ind
      · intro c b
        rw [hH0 c, pureTensor_zero_left]
      · rfl
      · intro x₁ x₂ hx₁ hx₂
        rw [hx₁, hx₂, (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).add_zero]
      · intro x₁ hx₁
        rw [hx₁, mod_neg_zero]
    have hIsCocycle : ((baseChangeComplex mulTwoComplex zMod2Mod).d 0).toFun
        (pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) true) =
        (tensorProdMod intMod zMod2Mod).zero := by
      change pureTensor (2 * (1 : Int)) true = (tensorProdMod intMod zMod2Mod).zero
      have hsmul : pureTensor (M := intMod) (N := zMod2Mod) (intMod.smul (2 : Int) (1 : Int)) true =
          pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) (zMod2Mod.smul (2 : Int) true) :=
        Quot.sound (TensorRel.pure_smul (M := intMod) (N := zMod2Mod) (2 : Int) (1 : Int) true)
      change pureTensor (M := intMod) (N := zMod2Mod) (intMod.smul (2 : Int) (1 : Int)) true = _
      rw [hsmul]
      change pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) false = _
      exact pureTensor_zero_right intMod zMod2Mod (1 : Int)
    let w0 : (cocycleMod (baseChangeComplex mulTwoComplex zMod2Mod) 0).carrier :=
      ⟨pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) true, hIsCocycle⟩
    rcases hsurj (Quot.mk _ w0) with ⟨x, hx⟩
    rw [hT0 x, modHom_map_zero] at hx
    let evalIntZMod2 : ModHom (tensorProdMod intMod zMod2Mod) zMod2Mod :=
      tensorLift (fun (k : Int) (b : Bool) => zMod2Mod.smul k b)
        (fun k₁ k₂ b => zMod2Mod.add_smul k₁ k₂ b)
        (fun k b₁ b₂ => zMod2Mod.smul_add k b₁ b₂)
        (fun r k b => zMod2Mod.mul_smul r k b)
        (fun r k b => by
          let kr : intRing.carrier := k
          show zMod2Mod.smul kr (zMod2Mod.smul r b) = zMod2Mod.smul r (zMod2Mod.smul kr b)
          rw [← zMod2Mod.mul_smul, intRing.mul_comm, zMod2Mod.mul_smul])
    let evalCohom : (cohomologyMod (baseChangeComplex mulTwoComplex zMod2Mod) 0).carrier → Bool :=
      Quot.lift (fun w => evalIntZMod2.toFun w.val) (by
        intro w₁ w₂ ⟨u, hu⟩
        change (tensorProdMod intMod zMod2Mod).zero =
          (tensorProdMod intMod zMod2Mod).add w₁.val ((tensorProdMod intMod zMod2Mod).neg w₂.val) at hu
        have hw : w₁.val = w₂.val := mod_sub_eq_zero (tensorProdMod intMod zMod2Mod) hu.symm
        rw [hw])
    have hev := congrArg evalCohom hx
    have hlhs : evalCohom (cohomologyMod (baseChangeComplex mulTwoComplex zMod2Mod) 0).zero = false :=
      modHom_map_zero evalIntZMod2
    have hrhs : evalCohom (Quot.mk _ w0) = true := rfl
    rw [hlhs, hrhs] at hev
    exact Bool.false_ne_true hev

end OMA.P_mo_219204

theorem OMA.solution : type_of% @OMA.S_mo_219204.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact @OMA.P_mo_219204.part1_naturality
  · exact @OMA.P_mo_219204.part2_flat
  · exact @OMA.P_mo_219204.part3_split
  · intro S K M q
    exact ⟨OMA.P_mo_219204.part4_inj K M q,
      OMA.P_mo_219204.part4_surj K M q,
      OMA.P_mo_219204.part4_top K M q⟩
  · exact OMA.P_mo_219204.part5_counterexample
