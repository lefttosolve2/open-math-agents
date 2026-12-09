import OMAStatements.S_mo_187683

/-!
# Proof of MathOverflow #187683: Lax Limits and Obstructions in `Span(Vec)`

Complete constructive proof of all three parts of `OMA.S_mo_187683.main`:
1. **No Terminal Object**: `End((K, 0))` in `Span(Vec K)(0, T)` has `0 ≠ id`,
   while `unitCat` has singleton hom-sets.
2. **No Binary Products**: Under any equivalence
   `E : Span(Vec K)(0, P) ≃ Span(Vec K)(0, V₁) × Span(Vec K)(0, V₂)`,
   the endomorphism monoid of `L = (K, 0)` has no zero divisors, forcing one
   component `T₁` or `T₂` of `E.F.obj L = (T₁, T₂)` to be trivial (`0`).
   This makes `Hom(E.F.obj L, A)` a subsingleton for `A = ((K, 0), (0, 0))`
   (or `((0, 0), (K, 0))`), forcing `E.G.obj A` to have apex `0`, contradicting
   `1 ≠ 0` in `K`.
3. **Positive Local Completeness**: Explicit constructions of the terminal span
   `W × V`, fiber product over `W × V`, and equalizer in `Span(Vec K)(W, V)`.
-/

namespace OMA.P_mo_187683

open OMA.S_mo_187683

/-! ### Basic vector-space & linear-map helpers -/

private lemma field_zero_mul (K : FieldData) (a : K.Carrier) :
    K.mul K.zero a = K.zero := by
  have h1 : K.mul a (K.add K.zero K.zero) = K.add (K.mul a K.zero) (K.mul a K.zero) :=
    K.left_distrib a K.zero K.zero
  rw [K.zero_add] at h1
  have h2 := congrArg (fun x => K.add x (K.neg (K.mul a K.zero))) h1
  rw [K.add_neg, K.add_assoc, K.add_neg, K.add_zero] at h2
  rw [K.mul_comm]
  exact h2.symm

private lemma field_mul_zero (K : FieldData) (a : K.Carrier) :
    K.mul a K.zero = K.zero := by
  rw [K.mul_comm]; exact field_zero_mul K a

private lemma vec_zero_smul {K : FieldData} (V : Vec K) (x : V.Carrier) :
    V.smul K.zero x = V.zero := by
  have h1 : V.smul (K.add K.zero K.zero) x = V.add (V.smul K.zero x) (V.smul K.zero x) :=
    V.add_smul K.zero K.zero x
  rw [K.zero_add] at h1
  have h2 := congrArg (fun v => V.add v (V.neg (V.smul K.zero x))) h1
  rw [V.add_neg, V.add_assoc, V.add_neg, V.add_zero] at h2
  exact h2.symm

private lemma vec_smul_zero {K : FieldData} (V : Vec K) (a : K.Carrier) :
    V.smul a V.zero = V.zero := by
  have h1 : V.smul a (V.add V.zero V.zero) = V.add (V.smul a V.zero) (V.smul a V.zero) :=
    V.smul_add a V.zero V.zero
  rw [V.zero_add] at h1
  have h2 := congrArg (fun v => V.add v (V.neg (V.smul a V.zero))) h1
  rw [V.add_neg, V.add_assoc, V.add_neg, V.add_zero] at h2
  exact h2.symm

private lemma linMap_zero {K : FieldData} {V W : Vec K} (f : LinMap V W) :
    f.toFun V.zero = W.zero := by
  have h := f.map_smul K.zero V.zero
  rw [vec_zero_smul V, vec_zero_smul W] at h
  exact h

private lemma linMap_neg {K : FieldData} {V W : Vec K} (f : LinMap V W) (x : V.Carrier) :
    f.toFun (V.neg x) = W.neg (f.toFun x) := by
  have h : W.add (f.toFun x) (f.toFun (V.neg x)) = W.zero := by
    rw [← f.map_add, V.add_neg, linMap_zero f]
  have h2 := congrArg (fun y => W.add (W.neg (f.toFun x)) y) h
  rw [← W.add_assoc, W.add_comm (W.neg (f.toFun x)), W.add_neg, W.zero_add, W.add_zero] at h2
  exact h2

private lemma LinMap.ext {K : FieldData} {V W : Vec K} {f g : LinMap V W}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [LinMap.mk.injEq]; exact funext h

private lemma VecSpanHom.ext {K : FieldData} {W V : Vec K} {S₁ S₂ : VecSpan W V}
    {f g : VecSpanHom S₁ S₂} (h : ∀ x, f.map.toFun x = g.map.toFun x) : f = g := by
  cases f; cases g; simp only [VecSpanHom.mk.injEq]; exact LinMap.ext h

private def zeroLinMap {K : FieldData} (V W : Vec K) : LinMap V W where
  toFun _ := W.zero
  map_add _ _ := (W.zero_add W.zero).symm
  map_smul a _ := (vec_smul_zero W a).symm

/-- `K` as a 1-dimensional vector space over itself. -/
private def fieldVec (K : FieldData) : Vec K where
  Carrier := K.Carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := K.add_zero
  add_neg := K.add_neg
  add_comm := K.add_comm
  smul_add := K.left_distrib
  add_smul a b x := by rw [K.mul_comm, K.left_distrib, K.mul_comm x a, K.mul_comm x b]
  mul_smul := K.mul_assoc
  one_smul := K.one_mul

/-- The initial span `0 ← 0 → V` in `Span(Vec K)(0, V)`. -/
private def initSpan (K : FieldData) (V : Vec K) : VecSpan (zeroVec K) V where
  apex := zeroVec K
  left := zeroLinMap (zeroVec K) (zeroVec K)
  right := zeroLinMap (zeroVec K) V

/-- The zero-fibred 1-dimensional span `0 ← K → V` (with zero map to `V`). -/
private def lineSpan (K : FieldData) (V : Vec K) : VecSpan (zeroVec K) V where
  apex := fieldVec K
  left := zeroLinMap (fieldVec K) (zeroVec K)
  right := zeroLinMap (fieldVec K) V

/-- Zero morphism from any zero-fibred span `S₁` to `S₂`. -/
private def zeroSpanHom {K : FieldData} {V : Vec K} (S₁ S₂ : VecSpan (zeroVec K) V)
    (h₁ : ∀ x, S₁.right.toFun x = V.zero) : VecSpanHom S₁ S₂ where
  map := zeroLinMap S₁.apex S₂.apex
  comm_left _ := rfl
  comm_right x := (linMap_zero S₂.right).trans (h₁ x).symm

/-- Scalar multiplication map `c ↦ c • v` from `lineSpan K V` to any zero-fibred span `S`. -/
private def scaleSpanHom {K : FieldData} {V : Vec K} (S : VecSpan (zeroVec K) V)
    (hS : ∀ x, S.right.toFun x = V.zero) (v : S.apex.Carrier) :
    VecSpanHom (lineSpan K V) S where
  map :=
    { toFun := fun c => S.apex.smul c v
      map_add := fun a b => S.apex.add_smul a b v
      map_smul := fun a b => S.apex.mul_smul a b v }
  comm_left _ := rfl
  comm_right _ := hS _

/-! ### Part 1: No Terminal Object in `Span(Vec K)` -/

private lemma no_terminal_span (K : FieldData) (T : Vec K) :
    IsEmpty (CatEquiv (spanHomCat (zeroVec K) T) unitCat) := ⟨fun E => by
  let L := lineSpan K T
  let z : VecSpanHom L L := zeroSpanHom L L (fun _ => rfl)
  let i : VecSpanHom L L := VecSpanHom.id L
  have hzi : z = i := (E.homEquiv L L).injective rfl
  exact K.zero_ne_one (congrArg (fun f : VecSpanHom L L => f.map.toFun K.one) hzi)⟩

/-! ### Part 2: No Binary Products in `Span(Vec K)` -/

private lemma zero_fibred_of_hom_init {K : FieldData} {V : Vec K}
    {S : VecSpan (zeroVec K) V} (f : VecSpanHom S (initSpan K V)) (x : S.apex.Carrier) :
    S.right.toFun x = V.zero :=
  (f.comm_right x).symm

private lemma contradiction_of_hom_subsingleton {K : FieldData} {V₁ V₂ P : Vec K}
    (E : CatEquiv (spanHomCat (zeroVec K) P)
      (prodCat (spanHomCat (zeroVec K) V₁) (spanHomCat (zeroVec K) V₂)))
    (A : (prodCat (spanHomCat (zeroVec K) V₁) (spanHomCat (zeroVec K) V₂)).Obj)
    (toZA : (prodCat (spanHomCat (zeroVec K) V₁) (spanHomCat (zeroVec K) V₂)).Hom A
      (initSpan K V₁, initSpan K V₂))
    (hsub : ∀ p q : (prodCat (spanHomCat (zeroVec K) V₁) (spanHomCat (zeroVec K) V₂)).Hom
      (E.F.obj (lineSpan K P)) A, p = q)
    (u v : (prodCat (spanHomCat (zeroVec K) V₁) (spanHomCat (zeroVec K) V₂)).Hom A A)
    (huv : u ≠ v) : False := by
  let D := prodCat (spanHomCat (zeroVec K) V₁) (spanHomCat (zeroVec K) V₂)
  let L := lineSpan K P
  let ZP := initSpan K P
  rcases E.counit_iso A with ⟨cuA, cvA, _, hcvA⟩
  have hLGA_sub : ∀ p q : VecSpanHom L (E.G.obj A), p = q := fun p q => by
    apply (E.homEquiv L (E.G.obj A)).injective
    have h1 : D.comp cuA (E.F.map p) = D.comp cuA (E.F.map q) := hsub _ _
    have h2 := congrArg (D.comp cvA) h1
    rw [← D.assoc, ← D.assoc, hcvA, D.id_comp, D.id_comp] at h2
    exact (E.homEquiv_toFun p).trans (h2.trans (E.homEquiv_toFun q).symm)
  -- `E.G.obj A` is zero-fibred via `A → (Z1, Z2) → E.F.obj ZP` and `unit_iso ZP`
  rcases E.unit_iso ZP with ⟨_, vZ, _, _⟩
  let fromZ : D.Hom (initSpan K V₁, initSpan K V₂) (E.F.obj ZP) :=
    (zeroSpanHom (initSpan K V₁) (E.F.obj ZP).1 (fun _ => rfl),
     zeroSpanHom (initSpan K V₂) (E.F.obj ZP).2 (fun _ => rfl))
  let toZP : VecSpanHom (E.G.obj A) ZP :=
    VecSpanHom.comp vZ (E.G.map (D.comp fromZ toZA))
  have hGA_z : ∀ x, (E.G.obj A).right.toFun x = P.zero := zero_fibred_of_hom_init toZP
  have hGA_triv : ∀ x : (E.G.obj A).apex.Carrier, x = (E.G.obj A).apex.zero := fun x => by
    have heq := hLGA_sub (scaleSpanHom (E.G.obj A) hGA_z x)
      (zeroSpanHom L (E.G.obj A) (fun _ => rfl))
    have h1 := congrArg (fun f : VecSpanHom L (E.G.obj A) => f.map.toFun K.one) heq
    dsimp [scaleSpanHom, zeroSpanHom, zeroLinMap] at h1
    rw [(E.G.obj A).apex.one_smul] at h1
    exact h1
  have hGuGv : E.G.map u = E.G.map v := VecSpanHom.ext fun x => by
    rw [hGA_triv ((E.G.map u).map.toFun x), hGA_triv ((E.G.map v).map.toFun x)]
  apply huv
  apply (E.invHomEquiv A A).injective
  rw [E.invHomEquiv_toFun, E.invHomEquiv_toFun]
  exact hGuGv

private lemma no_binary_product_span (K : FieldData) (V₁ V₂ P : Vec K) :
    IsEmpty (CatEquiv (spanHomCat (zeroVec K) P)
      (prodCat (spanHomCat (zeroVec K) V₁) (spanHomCat (zeroVec K) V₂))) := ⟨fun E => by
  let D := prodCat (spanHomCat (zeroVec K) V₁) (spanHomCat (zeroVec K) V₂)
  let L := lineSpan K P
  let ZP := initSpan K P
  let Z1 := initSpan K V₁
  let Z2 := initSpan K V₂
  rcases E.counit_iso (Z1, Z2) with ⟨cu, _, _, _⟩
  let u0 : VecSpanHom ZP (E.G.obj (Z1, Z2)) := zeroSpanHom ZP (E.G.obj (Z1, Z2)) (fun _ => rfl)
  let toZ : D.Hom (E.F.obj L) (Z1, Z2) :=
    D.comp cu (E.F.map (VecSpanHom.comp u0 (zeroSpanHom L ZP (fun _ => rfl))))
  let T₁ := (E.F.obj L).1
  let T₂ := (E.F.obj L).2
  have hT1_z : ∀ x, T₁.right.toFun x = V₁.zero := zero_fibred_of_hom_init toZ.1
  have hT2_z : ∀ x, T₂.right.toFun x = V₂.zero := zero_fibred_of_hom_init toZ.2
  let e1 : D.Hom (E.F.obj L) (E.F.obj L) := (VecSpanHom.id T₁, zeroSpanHom T₂ T₂ hT2_z)
  let e2 : D.Hom (E.F.obj L) (E.F.obj L) := (zeroSpanHom T₁ T₁ hT1_z, VecSpanHom.id T₂)
  let zz : D.Hom (E.F.obj L) (E.F.obj L) := (zeroSpanHom T₁ T₁ hT1_z, zeroSpanHom T₂ T₂ hT2_z)
  have he12 : D.comp e1 e2 = zz :=
    Prod.ext (VecSpanHom.ext fun _ => rfl) (VecSpanHom.ext fun _ => rfl)
  let f1 : VecSpanHom L L := (E.homEquiv L L).symm e1
  let f2 : VecSpanHom L L := (E.homEquiv L L).symm e2
  let fz : VecSpanHom L L := (E.homEquiv L L).symm zz
  have hfz_zero : fz.map.toFun K.one = K.zero := by
    let zL := zeroSpanHom L L (fun _ => rfl)
    have hcomp_eq : VecSpanHom.comp fz zL = fz := by
      apply (E.homEquiv L L).injective
      have hfz_eq : E.F.map fz = zz := (E.homEquiv_toFun fz).symm.trans (Equiv.apply_symm_apply (E.homEquiv L L) zz)
      exact (E.homEquiv_toFun (VecSpanHom.comp fz zL)).trans
        ((E.F.map_comp fz zL).trans
          ((by rw [hfz_eq]; exact Prod.ext (VecSpanHom.ext fun _ => rfl) (VecSpanHom.ext fun _ => rfl) :
            D.comp (E.F.map fz) (E.F.map zL) = zz).trans
            (Equiv.apply_symm_apply (E.homEquiv L L) zz).symm))
    have h := congrArg (fun f : VecSpanHom L L => f.map.toFun K.one) hcomp_eq
    dsimp [VecSpanHom.comp, zL, zeroSpanHom, zeroLinMap] at h
    rw [linMap_zero fz.map] at h
    exact h.symm
  have hf12 : VecSpanHom.comp f1 f2 = fz := by
    apply (E.homEquiv L L).injective
    have hf1_eq : E.F.map f1 = e1 := (E.homEquiv_toFun f1).symm.trans (Equiv.apply_symm_apply (E.homEquiv L L) e1)
    have hf2_eq : E.F.map f2 = e2 := (E.homEquiv_toFun f2).symm.trans (Equiv.apply_symm_apply (E.homEquiv L L) e2)
    exact (E.homEquiv_toFun (VecSpanHom.comp f1 f2)).trans
      ((E.F.map_comp f1 f2).trans
        ((by rw [hf1_eq, hf2_eq]; exact he12 : D.comp (E.F.map f1) (E.F.map f2) = zz).trans
          (Equiv.apply_symm_apply (E.homEquiv L L) zz).symm))
  have hmul0 : K.mul (f2.map.toFun K.one) (f1.map.toFun K.one) = K.zero := by
    have h := congrArg (fun f : VecSpanHom L L => f.map.toFun K.one) hf12
    dsimp [VecSpanHom.comp] at h
    have hsm := f1.map.map_smul (f2.map.toFun K.one) K.one
    have hmul : K.mul (f2.map.toFun K.one) K.one = f2.map.toFun K.one := K.mul_one _
    exact ((congrArg f1.map.toFun hmul).symm.trans hsm).symm.trans (h.trans hfz_zero)
  have h_either : (∀ x : T₁.apex.Carrier, x = T₁.apex.zero) ∨
      (∀ x : T₂.apex.Carrier, x = T₂.apex.zero) := by
    by_cases h2 : f2.map.toFun K.one = K.zero
    · right
      have hf2z : f2 = fz := VecSpanHom.ext fun c => by
        have h2c : f2.map.toFun c = K.mul c (f2.map.toFun K.one) :=
          (congrArg f2.map.toFun (K.mul_one c).symm).trans (f2.map.map_smul c K.one)
        have hzc : fz.map.toFun c = K.mul c (fz.map.toFun K.one) :=
          (congrArg fz.map.toFun (K.mul_one c).symm).trans (fz.map.map_smul c K.one)
        rw [h2c, hzc, h2, hfz_zero]
      have he2z : e2 = zz := by
        have := congrArg (E.homEquiv L L) hf2z
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
        exact this
      intro x
      exact congrArg (fun p : D.Hom (E.F.obj L) (E.F.obj L) => p.2.map.toFun x) he2z
    · left
      have h1 : f1.map.toFun K.one = K.zero := by
        let a : K.Carrier := f2.map.toFun K.one
        let b : K.Carrier := f1.map.toFun K.one
        have hmul0' : K.mul a b = K.zero := hmul0
        have hinv : K.mul (K.inv a) (K.mul a b) = K.mul (K.inv a) K.zero :=
          congrArg (K.mul (K.inv a)) hmul0'
        rw [field_mul_zero K, ← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv_cancel a h2, K.one_mul] at hinv
        exact hinv
      have hf1z : f1 = fz := VecSpanHom.ext fun c => by
        have h1c : f1.map.toFun c = K.mul c (f1.map.toFun K.one) :=
          (congrArg f1.map.toFun (K.mul_one c).symm).trans (f1.map.map_smul c K.one)
        have hzc : fz.map.toFun c = K.mul c (fz.map.toFun K.one) :=
          (congrArg fz.map.toFun (K.mul_one c).symm).trans (fz.map.map_smul c K.one)
        rw [h1c, hzc, h1, hfz_zero]
      have he1z : e1 = zz := by
        have := congrArg (E.homEquiv L L) hf1z
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
        exact this
      intro x
      exact congrArg (fun p : D.Hom (E.F.obj L) (E.F.obj L) => p.1.map.toFun x) he1z
  rcases h_either with hT1_triv | hT2_triv
  · exact contradiction_of_hom_subsingleton E (lineSpan K V₁, Z2)
      (zeroSpanHom (lineSpan K V₁) Z1 (fun _ => rfl), VecSpanHom.id Z2)
      (fun p q => Prod.ext
        (VecSpanHom.ext fun x => by rw [hT1_triv x, linMap_zero p.1.map, linMap_zero q.1.map])
        (VecSpanHom.ext fun _ => rfl))
      (zeroSpanHom (lineSpan K V₁) (lineSpan K V₁) (fun _ => rfl), VecSpanHom.id Z2)
      (VecSpanHom.id (lineSpan K V₁), VecSpanHom.id Z2)
      (fun h => K.zero_ne_one (congrArg (fun p => p.1.map.toFun K.one) h))
  · exact contradiction_of_hom_subsingleton E (Z1, lineSpan K V₂)
      (VecSpanHom.id Z1, zeroSpanHom (lineSpan K V₂) Z2 (fun _ => rfl))
      (fun p q => Prod.ext
        (VecSpanHom.ext fun _ => rfl)
        (VecSpanHom.ext fun x => by rw [hT2_triv x, linMap_zero p.2.map, linMap_zero q.2.map]))
      (VecSpanHom.id Z1, zeroSpanHom (lineSpan K V₂) (lineSpan K V₂) (fun _ => rfl))
      (VecSpanHom.id Z1, VecSpanHom.id (lineSpan K V₂))
      (fun h => K.zero_ne_one (congrArg (fun p => p.2.map.toFun K.one) h))⟩

/-! ### Part 3: All Finite Local Limits in `Span(Vec K)(W, V)` -/

private def prodVec {K : FieldData} (W V : Vec K) : Vec K where
  Carrier := W.Carrier × V.Carrier
  zero := (W.zero, V.zero)
  add x y := (W.add x.1 y.1, V.add x.2 y.2)
  neg x := (W.neg x.1, V.neg x.2)
  smul a x := (W.smul a x.1, V.smul a x.2)
  add_assoc _ _ _ := Prod.ext (W.add_assoc _ _ _) (V.add_assoc _ _ _)
  zero_add _ := Prod.ext (W.zero_add _) (V.zero_add _)
  add_zero _ := Prod.ext (W.add_zero _) (V.add_zero _)
  add_neg _ := Prod.ext (W.add_neg _) (V.add_neg _)
  add_comm _ _ := Prod.ext (W.add_comm _ _) (V.add_comm _ _)
  smul_add _ _ _ := Prod.ext (W.smul_add _ _ _) (V.smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (W.add_smul _ _ _) (V.add_smul _ _ _)
  mul_smul _ _ _ := Prod.ext (W.mul_smul _ _ _) (V.mul_smul _ _ _)
  one_smul _ := Prod.ext (W.one_smul _) (V.one_smul _)

private def localTerminal {K : FieldData} (W V : Vec K) : VecSpan W V where
  apex := prodVec W V
  left := { toFun := Prod.fst, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  right := { toFun := Prod.snd, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }

private def localProd {K : FieldData} {W V : Vec K} (S₁ S₂ : VecSpan W V) : VecSpan W V where
  apex :=
    { Carrier := { p : S₁.apex.Carrier × S₂.apex.Carrier //
        S₁.left.toFun p.1 = S₂.left.toFun p.2 ∧ S₁.right.toFun p.1 = S₂.right.toFun p.2 }
      zero := ⟨(S₁.apex.zero, S₂.apex.zero),
        ⟨(linMap_zero S₁.left).trans (linMap_zero S₂.left).symm,
         (linMap_zero S₁.right).trans (linMap_zero S₂.right).symm⟩⟩
      add x y := ⟨(S₁.apex.add x.1.1 y.1.1, S₂.apex.add x.1.2 y.1.2),
        ⟨by rw [S₁.left.map_add, S₂.left.map_add, x.2.1, y.2.1],
         by rw [S₁.right.map_add, S₂.right.map_add, x.2.2, y.2.2]⟩⟩
      neg x := ⟨(S₁.apex.neg x.1.1, S₂.apex.neg x.1.2),
        ⟨by rw [linMap_neg S₁.left, linMap_neg S₂.left, x.2.1],
         by rw [linMap_neg S₁.right, linMap_neg S₂.right, x.2.2]⟩⟩
      smul a x := ⟨(S₁.apex.smul a x.1.1, S₂.apex.smul a x.1.2),
        ⟨by rw [S₁.left.map_smul, S₂.left.map_smul, x.2.1],
         by rw [S₁.right.map_smul, S₂.right.map_smul, x.2.2]⟩⟩
      add_assoc _ _ _ := Subtype.ext (Prod.ext (S₁.apex.add_assoc _ _ _) (S₂.apex.add_assoc _ _ _))
      zero_add _ := Subtype.ext (Prod.ext (S₁.apex.zero_add _) (S₂.apex.zero_add _))
      add_zero _ := Subtype.ext (Prod.ext (S₁.apex.add_zero _) (S₂.apex.add_zero _))
      add_neg _ := Subtype.ext (Prod.ext (S₁.apex.add_neg _) (S₂.apex.add_neg _))
      add_comm _ _ := Subtype.ext (Prod.ext (S₁.apex.add_comm _ _) (S₂.apex.add_comm _ _))
      smul_add _ _ _ := Subtype.ext (Prod.ext (S₁.apex.smul_add _ _ _) (S₂.apex.smul_add _ _ _))
      add_smul _ _ _ := Subtype.ext (Prod.ext (S₁.apex.add_smul _ _ _) (S₂.apex.add_smul _ _ _))
      mul_smul _ _ _ := Subtype.ext (Prod.ext (S₁.apex.mul_smul _ _ _) (S₂.apex.mul_smul _ _ _))
      one_smul _ := Subtype.ext (Prod.ext (S₁.apex.one_smul _) (S₂.apex.one_smul _)) }
  left := { toFun := fun x => S₁.left.toFun x.1.1,
            map_add := fun _ _ => S₁.left.map_add _ _,
            map_smul := fun _ _ => S₁.left.map_smul _ _ }
  right := { toFun := fun x => S₁.right.toFun x.1.1,
             map_add := fun _ _ => S₁.right.map_add _ _,
             map_smul := fun _ _ => S₁.right.map_smul _ _ }

private def localEq {K : FieldData} {W V : Vec K} {S₁ S₂ : VecSpan W V}
    (f g : VecSpanHom S₁ S₂) : VecSpan W V where
  apex :=
    { Carrier := { x : S₁.apex.Carrier // f.map.toFun x = g.map.toFun x }
      zero := ⟨S₁.apex.zero, (linMap_zero f.map).trans (linMap_zero g.map).symm⟩
      add x y := ⟨S₁.apex.add x.1 y.1, by rw [f.map.map_add, g.map.map_add, x.2, y.2]⟩
      neg x := ⟨S₁.apex.neg x.1, by rw [linMap_neg f.map, linMap_neg g.map, x.2]⟩
      smul a x := ⟨S₁.apex.smul a x.1, by rw [f.map.map_smul, g.map.map_smul, x.2]⟩
      add_assoc _ _ _ := Subtype.ext (S₁.apex.add_assoc _ _ _)
      zero_add _ := Subtype.ext (S₁.apex.zero_add _)
      add_zero _ := Subtype.ext (S₁.apex.add_zero _)
      add_neg _ := Subtype.ext (S₁.apex.add_neg _)
      add_comm _ _ := Subtype.ext (S₁.apex.add_comm _ _)
      smul_add _ _ _ := Subtype.ext (S₁.apex.smul_add _ _ _)
      add_smul _ _ _ := Subtype.ext (S₁.apex.add_smul _ _ _)
      mul_smul _ _ _ := Subtype.ext (S₁.apex.mul_smul _ _ _)
      one_smul _ := Subtype.ext (S₁.apex.one_smul _) }
  left := { toFun := fun x => S₁.left.toFun x.1,
            map_add := fun _ _ => S₁.left.map_add _ _,
            map_smul := fun _ _ => S₁.left.map_smul _ _ }
  right := { toFun := fun x => S₁.right.toFun x.1,
             map_add := fun _ _ => S₁.right.map_add _ _,
             map_smul := fun _ _ => S₁.right.map_smul _ _ }

private lemma local_finite_limits (K : FieldData) (W V : Vec K) :
    (∃ T : VecSpan W V, ∀ S : VecSpan W V, ∃ f : VecSpanHom S T, ∀ g, g = f) ∧
    (∀ S₁ S₂ : VecSpan W V, ∃ (P : VecSpan W V) (π₁ : VecSpanHom P S₁) (π₂ : VecSpanHom P S₂),
      ∀ (X : VecSpan W V) (f₁ : VecSpanHom X S₁) (f₂ : VecSpanHom X S₂),
        ∃ u : VecSpanHom X P,
          VecSpanHom.comp π₁ u = f₁ ∧ VecSpanHom.comp π₂ u = f₂ ∧
          ∀ u', VecSpanHom.comp π₁ u' = f₁ → VecSpanHom.comp π₂ u' = f₂ → u' = u) ∧
    (∀ (S₁ S₂ : VecSpan W V) (f g : VecSpanHom S₁ S₂),
      ∃ (E : VecSpan W V) (e : VecSpanHom E S₁),
        VecSpanHom.comp f e = VecSpanHom.comp g e ∧
        ∀ (X : VecSpan W V) (h : VecSpanHom X S₁),
          VecSpanHom.comp f h = VecSpanHom.comp g h →
          ∃ u : VecSpanHom X E, VecSpanHom.comp e u = h ∧
            ∀ u', VecSpanHom.comp e u' = h → u' = u) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨localTerminal W V, fun S => ?_⟩
    let f : VecSpanHom S (localTerminal W V) :=
      { map :=
          { toFun := fun x => (S.left.toFun x, S.right.toFun x)
            map_add := fun x y => Prod.ext (S.left.map_add x y) (S.right.map_add x y)
            map_smul := fun a x => Prod.ext (S.left.map_smul a x) (S.right.map_smul a x) }
        comm_left := fun _ => rfl
        comm_right := fun _ => rfl }
    exact ⟨f, fun g => VecSpanHom.ext fun x => Prod.ext (g.comm_left x) (g.comm_right x)⟩
  · intro S₁ S₂
    let P := localProd S₁ S₂
    let π₁ : VecSpanHom P S₁ :=
      { map := { toFun := fun x => x.1.1, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
        comm_left := fun _ => rfl, comm_right := fun _ => rfl }
    let π₂ : VecSpanHom P S₂ :=
      { map := { toFun := fun x => x.1.2, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
        comm_left := fun x => x.2.1.symm, comm_right := fun x => x.2.2.symm }
    refine ⟨P, π₁, π₂, fun X f₁ f₂ => ?_⟩
    let u : VecSpanHom X P :=
      { map :=
          { toFun := fun x => ⟨(f₁.map.toFun x, f₂.map.toFun x),
              ⟨(f₁.comm_left x).trans (f₂.comm_left x).symm,
               (f₁.comm_right x).trans (f₂.comm_right x).symm⟩⟩
            map_add := fun x y => Subtype.ext (Prod.ext (f₁.map.map_add x y) (f₂.map.map_add x y))
            map_smul := fun a x => Subtype.ext (Prod.ext (f₁.map.map_smul a x) (f₂.map.map_smul a x)) }
        comm_left := f₁.comm_left, comm_right := f₁.comm_right }
    refine ⟨u, VecSpanHom.ext fun _ => rfl, VecSpanHom.ext fun _ => rfl, fun u' h1 h2 =>
      VecSpanHom.ext fun x => Subtype.ext (Prod.ext
        (congrArg (fun t : VecSpanHom X S₁ => t.map.toFun x) h1)
        (congrArg (fun t : VecSpanHom X S₂ => t.map.toFun x) h2))⟩
  · intro S₁ S₂ f g
    let E := localEq f g
    let e : VecSpanHom E S₁ :=
      { map := { toFun := Subtype.val, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
        comm_left := fun _ => rfl, comm_right := fun _ => rfl }
    refine ⟨E, e, VecSpanHom.ext fun x => x.2, fun X h hh => ?_⟩
    let u : VecSpanHom X E :=
      { map :=
          { toFun := fun x => ⟨h.map.toFun x, congrArg (fun t : VecSpanHom X S₂ => t.map.toFun x) hh⟩
            map_add := fun x y => Subtype.ext (h.map.map_add x y)
            map_smul := fun a x => Subtype.ext (h.map.map_smul a x) }
        comm_left := h.comm_left, comm_right := h.comm_right }
    refine ⟨u, VecSpanHom.ext fun _ => rfl, fun u' hu' =>
      VecSpanHom.ext fun x => Subtype.ext (congrArg (fun t : VecSpanHom X S₁ => t.map.toFun x) hu')⟩

end OMA.P_mo_187683

open OMA.S_mo_187683 OMA.P_mo_187683 in
theorem OMA.solution : type_of% @OMA.S_mo_187683.main :=
  ⟨no_terminal_span, no_binary_product_span, local_finite_limits⟩
