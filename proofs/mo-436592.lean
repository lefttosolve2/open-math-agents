import OMAStatements.S_mo_436592
import Mathlib

namespace OMA.P_mo_436592

open OMA.S_mo_436592

section GrothendieckMap

private def grothendieckMap {M N : Type} [CommSemiring M] [CommSemiring N] (f : M →+* N) :
    GrothendieckRing M →+* GrothendieckRing N where
  toFun := Quotient.map (fun x => (f x.1, f x.2)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, h⟩
    dsimp only at h
    refine ⟨f e, ?_⟩
    have := congrArg f h
    simpa only [map_add] using this)
  map_one' := Quotient.sound ⟨0, by simp [map_one]⟩
  map_mul' := by
    rintro ⟨⟨a₁, b₁⟩⟩ ⟨⟨a₂, b₂⟩⟩
    exact Quotient.sound ⟨0, by simp [map_add, map_mul]⟩
  map_zero' := Quotient.sound ⟨0, by simp [map_zero]⟩
  map_add' := by
    rintro ⟨⟨a₁, b₁⟩⟩ ⟨⟨a₂, b₂⟩⟩
    exact Quotient.sound ⟨0, by simp [map_add]⟩

private def grothendieckCongr {M N : Type} [CommSemiring M] [CommSemiring N] (e : M ≃+* N) :
    GrothendieckRing M ≃+* GrothendieckRing N where
  toFun := grothendieckMap e.toRingHom
  invFun := grothendieckMap e.symm.toRingHom
  left_inv := by
    rintro ⟨⟨a, b⟩⟩
    exact Quotient.sound ⟨0, by simp⟩
  right_inv := by
    rintro ⟨⟨a, b⟩⟩
    exact Quotient.sound ⟨0, by simp⟩
  map_mul' := map_mul (grothendieckMap e.toRingHom)
  map_add' := map_add (grothendieckMap e.toRingHom)

end GrothendieckMap

section K0Congr

private structure SemilinEq {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] where
  toFun : M → N
  invFun : N → M
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x₁ x₂, toFun (x₁ + x₂) = toFun x₁ + toFun x₂
  map_smul : ∀ (r : R) (x : M), toFun (r • x) = e r • toFun x

private lemma semilinEq_inv_add {R S : Type} [CommRing R] [CommRing S] {e : R ≃+* S}
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : SemilinEq e M N) (y₁ y₂ : N) :
    f.invFun (y₁ + y₂) = f.invFun y₁ + f.invFun y₂ := by
  have h : f.toFun (f.invFun (y₁ + y₂)) = f.toFun (f.invFun y₁ + f.invFun y₂) := by
    rw [f.right_inv, f.map_add, f.right_inv, f.right_inv]
  simpa only [f.left_inv] using congrArg f.invFun h

private lemma semilinEq_inv_smul {R S : Type} [CommRing R] [CommRing S] {e : R ≃+* S}
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : SemilinEq e M N) (s : S) (y : N) :
    f.invFun (s • y) = e.symm s • f.invFun y := by
  have h : f.toFun (f.invFun (s • y)) = f.toFun (e.symm s • f.invFun y) := by
    rw [f.right_inv, f.map_smul, e.apply_symm_apply, f.right_inv]
  simpa only [f.left_inv] using congrArg f.invFun h

private def mapFunHom {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (n : ℕ) :
    (Fin n → R) →ₛₗ[e.toRingHom] (Fin n → S) where
  toFun v i := e (v i)
  map_add' u v := funext fun i => map_add e (u i) (v i)
  map_smul' r v := funext fun i => map_mul e r (v i)

private def mapSubmodule {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (n : ℕ)
    (P : Submodule R (Fin n → R)) : Submodule S (Fin n → S) where
  carrier := mapFunHom e n '' P
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, P.add_mem hu hv, map_add (mapFunHom e n) u v⟩
  zero_mem' := ⟨0, P.zero_mem, map_zero (mapFunHom e n)⟩
  smul_mem' := by
    rintro s _ ⟨u, hu, rfl⟩
    refine ⟨e.symm s • u, P.smul_mem (e.symm s) hu, ?_⟩
    ext i
    change e (e.symm s * u i) = s * e (u i)
    rw [map_mul, e.apply_symm_apply]

private def mapFGProj {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (P : FGProj R) :
    FGProj S where
  n := P.n
  rel := mapSubmodule e P.n P.rel
  proj := by
    have hp : ∃ s : P.mod →ₗ[R] (Fin P.n → R), P.rel.mkQ.comp s = LinearMap.id :=
      Module.projective_lifting_property P.rel.mkQ LinearMap.id
        (Submodule.Quotient.mk_surjective _)
    obtain ⟨s, hs⟩ := hp
    let relS := mapSubmodule e P.n P.rel
    let fwdMap : (Fin P.n → R) →+ (Fin P.n → S) := (mapFunHom e P.n).toAddMonoidHom
    let bwdMap : (Fin P.n → S) →+ (Fin P.n → R) := (mapFunHom e.symm P.n).toAddMonoidHom
    have hbwd_fwd : ∀ v, bwdMap (fwdMap v) = v := fun v => funext fun i => e.symm_apply_apply (v i)
    let fromS : ((Fin P.n → S) ⧸ relS) →+ P.mod :=
      QuotientAddGroup.lift relS.toAddSubgroup (P.rel.mkQ.toAddMonoidHom.comp bwdMap) (by
        rintro w ⟨v, hv, rfl⟩
        change P.rel.mkQ (bwdMap (fwdMap v)) = 0
        rw [hbwd_fwd, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hv)
    let sS : ((Fin P.n → S) ⧸ relS) →ₗ[S] (Fin P.n → S) :=
      { toFun := fun y => fwdMap (s (fromS y))
        map_add' := fun y₁ y₂ => by rw [map_add, map_add, map_add]
        map_smul' := fun c y => by
          have hsm : fromS (c • y) = e.symm c • fromS y := by
            obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
            change P.rel.mkQ (bwdMap (c • w)) = e.symm c • P.rel.mkQ (bwdMap w)
            rw [← map_smul]
            congr 1
            ext i
            exact map_mul e.symm c (w i)
          change fwdMap (s (fromS (c • y))) = c • fwdMap (s (fromS y))
          rw [hsm, map_smul]
          ext i
          change e (e.symm c * s (fromS y) i) = c * e (s (fromS y) i)
          rw [map_mul, e.apply_symm_apply] }
    refine Module.Projective.of_split sS relS.mkQ ?_
    refine LinearMap.ext fun y => ?_
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hs1 : P.rel.mkQ (s (P.rel.mkQ (bwdMap w))) = P.rel.mkQ (bwdMap w) :=
      LinearMap.congr_fun hs (P.rel.mkQ (bwdMap w))
    have hker : s (P.rel.mkQ (bwdMap w)) - bwdMap w ∈ P.rel := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hs1, sub_self]
    change relS.mkQ (fwdMap (s (P.rel.mkQ (bwdMap w)))) = relS.mkQ w
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hdiff : fwdMap (s (P.rel.mkQ (bwdMap w))) - w =
        mapFunHom e P.n (s (P.rel.mkQ (bwdMap w)) - bwdMap w) := by
      ext i
      change e (s (P.rel.mkQ (bwdMap w)) i) - w i =
        e (s (P.rel.mkQ (bwdMap w)) i - e.symm (w i))
      rw [map_sub, e.apply_symm_apply]
    rw [hdiff]
    exact ⟨_, hker, rfl⟩

private def mapFGProjEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (P : FGProj R) :
    SemilinEq e P.mod (mapFGProj e P).mod := by
  let relS : Submodule S (Fin P.n → S) := mapSubmodule e P.n P.rel
  let fwdMap : (Fin P.n → R) →+ (Fin P.n → S) := (mapFunHom e P.n).toAddMonoidHom
  let bwdMap : (Fin P.n → S) →+ (Fin P.n → R) := (mapFunHom e.symm P.n).toAddMonoidHom
  let toS : P.mod →+ (mapFGProj e P).mod :=
    QuotientAddGroup.lift P.rel.toAddSubgroup (relS.mkQ.toAddMonoidHom.comp fwdMap) (by
      intro v hv
      change relS.mkQ (mapFunHom e P.n v) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨v, hv, rfl⟩)
  let fromS : (mapFGProj e P).mod →+ P.mod :=
    QuotientAddGroup.lift relS.toAddSubgroup (P.rel.mkQ.toAddMonoidHom.comp bwdMap) (by
      rintro w ⟨v, hv, rfl⟩
      have hb : bwdMap (fwdMap v) = v := funext fun i => e.symm_apply_apply (v i)
      change P.rel.mkQ (bwdMap (fwdMap v)) = 0
      rw [hb, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hv)
  exact
    { toFun := toS
      invFun := fromS
      left_inv := fun x => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change P.rel.mkQ (bwdMap (fwdMap v)) = P.rel.mkQ v
        have hb : bwdMap (fwdMap v) = v := funext fun i => e.symm_apply_apply (v i)
        rw [hb]
      right_inv := fun y => by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change relS.mkQ (fwdMap (bwdMap w)) = relS.mkQ w
        have hf : fwdMap (bwdMap w) = w := funext fun i => e.apply_symm_apply (w i)
        rw [hf]
      map_add := map_add toS
      map_smul := fun r x => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change relS.mkQ (fwdMap (r • v)) = e r • relS.mkQ (fwdMap v)
        rw [← map_smul]
        congr 1
        ext i
        exact map_mul e r (v i) }

private lemma mapFGProj_respects {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    {P Q : FGProj R} (h : P.mod ≃ₗ[R] Q.mod) :
    Nonempty ((mapFGProj e P).mod ≃ₗ[S] (mapFGProj e Q).mod) := by
  let f := mapFGProjEquiv e P
  let g := mapFGProjEquiv e Q
  refine ⟨{
    toFun := fun x => g.toFun (h (f.invFun x))
    invFun := fun y => f.toFun (h.symm (g.invFun y))
    left_inv := fun x => by simp [g.left_inv, f.right_inv]
    right_inv := fun y => by simp [f.left_inv, g.right_inv]
    map_add' := fun x₁ x₂ => by
      rw [semilinEq_inv_add, map_add, g.map_add]
    map_smul' := fun s x => by
      rw [semilinEq_inv_smul, map_smul, g.map_smul, e.apply_symm_apply]
      rfl }⟩

private lemma mapFGProj_mul_equiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (P Q : FGProj R) :
    Nonempty ((mapFGProj e (P.mul Q)).mod ≃ₗ[S] ((mapFGProj e P).mul (mapFGProj e Q)).mod) := by
  let TR := TensorProduct R P.mod Q.mod
  let TS := TensorProduct S (mapFGProj e P).mod (mapFGProj e Q).mod
  let fP := mapFGProjEquiv e P
  let fQ := mapFGProjEquiv e Q
  let fPQ := mapFGProjEquiv e (P.mul Q)
  letI : Module R TS := Module.compHom TS e.toRingHom
  let bilR : P.mod →ₗ[R] Q.mod →ₗ[R] TS :=
    { toFun := fun x =>
        { toFun := fun y => fP.toFun x ⊗ₜ[S] fQ.toFun y
          map_add' := fun y₁ y₂ => by rw [fQ.map_add, TensorProduct.tmul_add]
          map_smul' := fun r y => by
            change fP.toFun x ⊗ₜ[S] fQ.toFun (r • y) = e r • (fP.toFun x ⊗ₜ[S] fQ.toFun y)
            rw [fQ.map_smul, TensorProduct.tmul_smul] }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        change (fP.toFun (x₁ + x₂)) ⊗ₜ[S] fQ.toFun y =
          fP.toFun x₁ ⊗ₜ[S] fQ.toFun y + fP.toFun x₂ ⊗ₜ[S] fQ.toFun y
        rw [fP.map_add, TensorProduct.add_tmul]
      map_smul' := fun r x => LinearMap.ext fun y => by
        change fP.toFun (r • x) ⊗ₜ[S] fQ.toFun y = e r • (fP.toFun x ⊗ₜ[S] fQ.toFun y)
        rw [fP.map_smul, TensorProduct.smul_tmul'] }
  let fwdR : TR →ₗ[R] TS := TensorProduct.lift bilR
  letI : Module S TR := Module.compHom TR e.symm.toRingHom
  let bilS : (mapFGProj e P).mod →ₗ[S] (mapFGProj e Q).mod →ₗ[S] TR :=
    { toFun := fun x =>
        { toFun := fun y => fP.invFun x ⊗ₜ[R] fQ.invFun y
          map_add' := fun y₁ y₂ => by rw [semilinEq_inv_add, TensorProduct.tmul_add]
          map_smul' := fun s y => by
            change fP.invFun x ⊗ₜ[R] fQ.invFun (s • y) = e.symm s • (fP.invFun x ⊗ₜ[R] fQ.invFun y)
            rw [semilinEq_inv_smul, TensorProduct.tmul_smul] }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        change fP.invFun (x₁ + x₂) ⊗ₜ[R] fQ.invFun y =
          fP.invFun x₁ ⊗ₜ[R] fQ.invFun y + fP.invFun x₂ ⊗ₜ[R] fQ.invFun y
        rw [semilinEq_inv_add, TensorProduct.add_tmul]
      map_smul' := fun s x => LinearMap.ext fun y => by
        change fP.invFun (s • x) ⊗ₜ[R] fQ.invFun y = e.symm s • (fP.invFun x ⊗ₜ[R] fQ.invFun y)
        rw [semilinEq_inv_smul, TensorProduct.smul_tmul'] }
  let bwdS : TS →ₗ[S] TR := TensorProduct.lift bilS
  have hfg : ∀ t : TR, bwdS (fwdR t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | tmul x y =>
      change fP.invFun (fP.toFun x) ⊗ₜ[R] fQ.invFun (fQ.toFun y) = x ⊗ₜ[R] y
      rw [fP.left_inv, fQ.left_inv]
    | add x y hx hy => simp [map_add, hx, hy]
  have hgf : ∀ t : TS, fwdR (bwdS t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | tmul x y =>
      change fP.toFun (fP.invFun x) ⊗ₜ[S] fQ.toFun (fQ.invFun y) = x ⊗ₜ[S] y
      rw [fP.right_inv, fQ.right_inv]
    | add x y hx hy => simp [map_add, hx, hy]
  let mR := IsoClass.mulEquiv P Q
  let mS := IsoClass.mulEquiv (mapFGProj e P) (mapFGProj e Q)
  refine ⟨{
    toFun := fun x => mS.symm (fwdR (mR (fPQ.invFun x)))
    invFun := fun y => fPQ.toFun (mR.symm (bwdS (mS y)))
    left_inv := fun x => by
      simp only [LinearEquiv.apply_symm_apply, hfg, LinearEquiv.symm_apply_apply, fPQ.right_inv]
    right_inv := fun y => by
      simp only [fPQ.left_inv, LinearEquiv.apply_symm_apply, hgf, LinearEquiv.symm_apply_apply]
    map_add' := fun x₁ x₂ => by
      rw [semilinEq_inv_add, map_add, map_add, map_add]
    map_smul' := fun s x => by
      change mS.symm (fwdR (mR (fPQ.invFun (s • x)))) = s • mS.symm (fwdR (mR (fPQ.invFun x)))
      rw [semilinEq_inv_smul, mR.map_smul]
      have hfwd : fwdR (e.symm s • mR (fPQ.invFun x)) = s • fwdR (mR (fPQ.invFun x)) := by
        rw [fwdR.map_smul]
        change e (e.symm s) • fwdR (mR (fPQ.invFun x)) = s • fwdR (mR (fPQ.invFun x))
        rw [e.apply_symm_apply]
      rw [hfwd, mS.symm.map_smul] }⟩

private noncomputable def mapIsoClass {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsoClass R →+* IsoClass S where
  toFun := Quotient.map (mapFGProj e) (fun _ _ ⟨h⟩ => mapFGProj_respects e h)
  map_one' := by
    refine Quotient.sound ⟨?_⟩
    have e1R : (FGProj.one R).mod ≃ₗ[R] R :=
      (Submodule.quotEquivOfEqBot ⊥ rfl).trans (LinearEquiv.funUnique (Fin 1) R R)
    have e1S : (FGProj.one S).mod ≃ₗ[S] S :=
      (Submodule.quotEquivOfEqBot ⊥ rfl).trans (LinearEquiv.funUnique (Fin 1) S S)
    let f1 := mapFGProjEquiv e (FGProj.one R)
    exact
      { toFun := fun x => e1S.symm (e (e1R (f1.invFun x)))
        invFun := fun y => f1.toFun (e1R.symm (e.symm (e1S y)))
        left_inv := fun x => by simp [f1.right_inv]
        right_inv := fun y => by simp [f1.left_inv]
        map_add' := fun x₁ x₂ => by
          rw [semilinEq_inv_add, map_add, map_add, map_add]
        map_smul' := fun s x => by
          change e1S.symm (e (e1R (f1.invFun (s • x)))) = s • e1S.symm (e (e1R (f1.invFun x)))
          rw [semilinEq_inv_smul, e1R.map_smul, smul_eq_mul, map_mul, e.apply_symm_apply,
            ← smul_eq_mul, e1S.symm.map_smul] }
  map_mul' := by
    rintro ⟨P⟩ ⟨Q⟩
    exact Quotient.sound (mapFGProj_mul_equiv e P Q)
  map_zero' := by
    refine Quotient.sound ⟨?_⟩
    have h0S : Subsingleton (FGProj.zero S).mod := by
      dsimp [FGProj.zero, FGProj.mod]
      exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
    have h0R : Subsingleton (FGProj.zero R).mod := by
      dsimp [FGProj.zero, FGProj.mod]
      exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
    have h0m : Subsingleton (mapFGProj e (FGProj.zero R)).mod :=
      ⟨fun x y => by
        rw [← (mapFGProjEquiv e (FGProj.zero R)).right_inv x,
          ← (mapFGProjEquiv e (FGProj.zero R)).right_inv y,
          Subsingleton.elim ((mapFGProjEquiv e (FGProj.zero R)).invFun x) _]⟩
    exact LinearEquiv.ofBijective 0
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  map_add' := by
    rintro ⟨P⟩ ⟨Q⟩
    refine Quotient.sound ⟨?_⟩
    let fP := mapFGProjEquiv e P
    let fQ := mapFGProjEquiv e Q
    let fPQ := mapFGProjEquiv e (P.add Q)
    let aR := IsoClass.addEquiv P Q
    let aS := IsoClass.addEquiv (mapFGProj e P) (mapFGProj e Q)
    exact
      { toFun := fun x => aS.symm (fP.toFun (aR (fPQ.invFun x)).1, fQ.toFun (aR (fPQ.invFun x)).2)
        invFun := fun y => fPQ.toFun (aR.symm (fP.invFun (aS y).1, fQ.invFun (aS y).2))
        left_inv := fun x => by
          simp only [LinearEquiv.apply_symm_apply, fP.left_inv, fQ.left_inv, Prod.mk.eta,
            LinearEquiv.symm_apply_apply, fPQ.right_inv]
        right_inv := fun y => by
          simp only [fPQ.left_inv, LinearEquiv.apply_symm_apply, fP.right_inv, fQ.right_inv,
            Prod.mk.eta, LinearEquiv.symm_apply_apply]
        map_add' := fun x₁ x₂ => by
          change aS.symm (fP.toFun (aR (fPQ.invFun (x₁ + x₂))).1,
            fQ.toFun (aR (fPQ.invFun (x₁ + x₂))).2) = _
          rw [semilinEq_inv_add, map_add, Prod.fst_add, Prod.snd_add, fP.map_add, fQ.map_add,
            ← Prod.mk_add_mk, map_add aS.symm]
        map_smul' := fun s x => by
          change aS.symm (fP.toFun (aR (fPQ.invFun (s • x))).1,
            fQ.toFun (aR (fPQ.invFun (s • x))).2) =
            s • aS.symm (fP.toFun (aR (fPQ.invFun x)).1, fQ.toFun (aR (fPQ.invFun x)).2)
          rw [semilinEq_inv_smul, aR.map_smul, Prod.smul_fst, Prod.smul_snd,
            fP.map_smul, fQ.map_smul, e.apply_symm_apply, ← Prod.smul_mk, aS.symm.map_smul] }

private lemma mapIsoClass_comp {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (x : IsoClass R) : mapIsoClass e.symm (mapIsoClass e x) = x := by
  rcases x with ⟨P⟩
  refine Quotient.sound ⟨?_⟩
  let f1 := mapFGProjEquiv e P
  let f2 := mapFGProjEquiv e.symm (mapFGProj e P)
  exact
    { toFun := fun x => f1.invFun (f2.invFun x)
      invFun := fun y => f2.toFun (f1.toFun y)
      left_inv := fun x => by dsimp only; rw [f1.right_inv, f2.right_inv]
      right_inv := fun y => by dsimp only; rw [f2.left_inv, f1.left_inv]
      map_add' := fun x₁ x₂ => by
        rw [semilinEq_inv_add, semilinEq_inv_add]
      map_smul' := fun r x => by
        rw [semilinEq_inv_smul, semilinEq_inv_smul]
        simp }

private lemma K0_congr {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Nonempty (K0 R ≃+* K0 S) := by
  refine ⟨{ toFun := grothendieckMap (mapIsoClass e)
            invFun := grothendieckMap (mapIsoClass e.symm)
            left_inv := ?_
            right_inv := ?_
            map_mul' := map_mul (grothendieckMap (mapIsoClass e))
            map_add' := map_add (grothendieckMap (mapIsoClass e)) }⟩
  · rintro ⟨⟨a, b⟩⟩
    exact Quotient.sound ⟨0, by simp [mapIsoClass_comp e]⟩
  · rintro ⟨⟨a, b⟩⟩
    have h := mapIsoClass_comp e.symm
    rw [RingEquiv.symm_symm] at h
    exact Quotient.sound ⟨0, by simp [h]⟩

end K0Congr

section ProdInt

private lemma smul_int_eq_diag {M : Type} [AddCommGroup M] [Module (ℤ × ℤ) M] (c : ℤ) (x : M) :
    c • x = ((c, c) : ℤ × ℤ) • x := by
  have hnat : ∀ n : ℕ, (n : ℤ) • x = ((n : ℤ), (n : ℤ)) • x := by
    intro n
    induction n with
    | zero =>
      change (0 : ℤ) • x = (0 : ℤ × ℤ) • x
      simp
    | succ n ih =>
      have h1 : ((n + 1 : ℕ) : ℤ) • x = (n : ℤ) • x + x := by
        rw [Nat.cast_succ, add_smul, one_smul]
      have h2 : (((n + 1 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ)) = ((n : ℤ), (n : ℤ)) + (1, 1) := by
        ext <;> simp
      rw [h1, ih, h2, add_smul, show ((1 : ℤ), (1 : ℤ)) = 1 from rfl, one_smul]
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · exact hnat n
  · rw [neg_smul, hnat n]
    have hneg : ((-(n : ℤ), -(n : ℤ)) : ℤ × ℤ) = -((n : ℤ), (n : ℤ)) := rfl
    rw [hneg, neg_smul]

private def part1 (M : Type) [AddCommGroup M] [Module (ℤ × ℤ) M] : Submodule ℤ M where
  carrier := { x : M | ((1 : ℤ), (0 : ℤ)) • x = x }
  add_mem' {x y} hx hy := by
    change ((1 : ℤ), (0 : ℤ)) • (x + y) = x + y
    rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  smul_mem' c {x} hx := by
    change ((1 : ℤ), (0 : ℤ)) • (c • x) = c • x
    rw [smul_int_eq_diag c x, smul_smul,
      show ((1 : ℤ), (0 : ℤ)) * (c, c) = (c, c) * (1, 0) by ext <;> simp [mul_comm],
      ← smul_smul, hx, ← smul_int_eq_diag]

private def part2 (M : Type) [AddCommGroup M] [Module (ℤ × ℤ) M] : Submodule ℤ M where
  carrier := { x : M | ((0 : ℤ), (1 : ℤ)) • x = x }
  add_mem' {x y} hx hy := by
    change ((0 : ℤ), (1 : ℤ)) • (x + y) = x + y
    rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  smul_mem' c {x} hx := by
    change ((0 : ℤ), (1 : ℤ)) • (c • x) = c • x
    rw [smul_int_eq_diag c x, smul_smul,
      show ((0 : ℤ), (1 : ℤ)) * (c, c) = (c, c) * ((0 : ℤ), (1 : ℤ)) by ext <;> simp [mul_comm],
      ← smul_smul, hx, ← smul_int_eq_diag]

private lemma mem_part1_smul {M : Type} [AddCommGroup M] [Module (ℤ × ℤ) M] (x : M) :
    ((1 : ℤ), (0 : ℤ)) • x ∈ part1 M := by
  change ((1 : ℤ), (0 : ℤ)) • (((1 : ℤ), (0 : ℤ)) • x) = ((1 : ℤ), (0 : ℤ)) • x
  rw [smul_smul, show ((1 : ℤ), (0 : ℤ)) * (1, 0) = (1, 0) by ext <;> simp]

private lemma mem_part2_smul {M : Type} [AddCommGroup M] [Module (ℤ × ℤ) M] (x : M) :
    ((0 : ℤ), (1 : ℤ)) • x ∈ part2 M := by
  change ((0 : ℤ), (1 : ℤ)) • (((0 : ℤ), (1 : ℤ)) • x) = ((0 : ℤ), (1 : ℤ)) • x
  rw [smul_smul, show ((0 : ℤ), (1 : ℤ)) * (0, 1) = (0, 1) by ext <;> simp]

private lemma part1_smul_pair {M : Type} [AddCommGroup M] [Module (ℤ × ℤ) M]
    {x : M} (hx : x ∈ part1 M) (a b : ℤ) : ((a, b) : ℤ × ℤ) • x = a • x := by
  have h : ((a, b) : ℤ × ℤ) * (1, 0) = (a, a) * (1, 0) := by ext <;> simp
  calc ((a, b) : ℤ × ℤ) • x
      = ((a, b) : ℤ × ℤ) • (((1 : ℤ), (0 : ℤ)) • x) := by rw [hx]
    _ = (((a, b) : ℤ × ℤ) * (1, 0)) • x := by rw [smul_smul]
    _ = (((a, a) : ℤ × ℤ) * (1, 0)) • x := by rw [h]
    _ = ((a, a) : ℤ × ℤ) • (((1 : ℤ), (0 : ℤ)) • x) := by rw [← smul_smul]
    _ = a • x := by rw [hx, ← smul_int_eq_diag]

private lemma part2_smul_pair {M : Type} [AddCommGroup M] [Module (ℤ × ℤ) M]
    {x : M} (hx : x ∈ part2 M) (a b : ℤ) : ((a, b) : ℤ × ℤ) • x = b • x := by
  have h : ((a, b) : ℤ × ℤ) * (0, 1) = (b, b) * (0, 1) := by ext <;> simp
  calc ((a, b) : ℤ × ℤ) • x
      = ((a, b) : ℤ × ℤ) • (((0 : ℤ), (1 : ℤ)) • x) := by rw [hx]
    _ = (((a, b) : ℤ × ℤ) * (0, 1)) • x := by rw [smul_smul]
    _ = (((b, b) : ℤ × ℤ) * (0, 1)) • x := by rw [h]
    _ = ((b, b) : ℤ × ℤ) • (((0 : ℤ), (1 : ℤ)) • x) := by rw [← smul_smul]
    _ = b • x := by rw [hx, ← smul_int_eq_diag]

private def part1Equiv {M N : Type} [AddCommGroup M] [Module (ℤ × ℤ) M]
    [AddCommGroup N] [Module (ℤ × ℤ) N] (e : M ≃ₗ[ℤ × ℤ] N) :
    part1 M ≃ₗ[ℤ] part1 N where
  toFun x := ⟨e x.1, by
    change ((1 : ℤ), (0 : ℤ)) • e x.1 = e x.1
    rw [← map_smul, x.2]⟩
  invFun y := ⟨e.symm y.1, by
    change ((1 : ℤ), (0 : ℤ)) • e.symm y.1 = e.symm y.1
    rw [← map_smul, y.2]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' c x := Subtype.ext (by
    change e (c • x.1) = c • e x.1
    rw [smul_int_eq_diag, map_smul, ← smul_int_eq_diag])

private def part2Equiv {M N : Type} [AddCommGroup M] [Module (ℤ × ℤ) M]
    [AddCommGroup N] [Module (ℤ × ℤ) N] (e : M ≃ₗ[ℤ × ℤ] N) :
    part2 M ≃ₗ[ℤ] part2 N where
  toFun x := ⟨e x.1, by
    change ((0 : ℤ), (1 : ℤ)) • e x.1 = e x.1
    rw [← map_smul, x.2]⟩
  invFun y := ⟨e.symm y.1, by
    change ((0 : ℤ), (1 : ℤ)) • e.symm y.1 = e.symm y.1
    rw [← map_smul, y.2]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' c x := Subtype.ext (by
    change e (c • x.1) = c • e x.1
    rw [smul_int_eq_diag, map_smul, ← smul_int_eq_diag])

private def equivOfParts {M N : Type} [AddCommGroup M] [Module (ℤ × ℤ) M]
    [AddCommGroup N] [Module (ℤ × ℤ) N]
    (e₁ : part1 M ≃ₗ[ℤ] part1 N) (e₂ : part2 M ≃ₗ[ℤ] part2 N) :
    M ≃ₗ[ℤ × ℤ] N where
  toFun x := (e₁ ⟨((1 : ℤ), (0 : ℤ)) • x, mem_part1_smul x⟩).1 +
    (e₂ ⟨((0 : ℤ), (1 : ℤ)) • x, mem_part2_smul x⟩).1
  invFun y := (e₁.symm ⟨((1 : ℤ), (0 : ℤ)) • y, mem_part1_smul y⟩).1 +
    (e₂.symm ⟨((0 : ℤ), (1 : ℤ)) • y, mem_part2_smul y⟩).1
  left_inv x := by
    dsimp only
    have h1 : ((1 : ℤ), (0 : ℤ)) •
        ((e₁ ⟨(1, 0) • x, mem_part1_smul x⟩).1 + (e₂ ⟨(0, 1) • x, mem_part2_smul x⟩).1) =
        (e₁ ⟨(1, 0) • x, mem_part1_smul x⟩).1 := by
      rw [smul_add, (e₁ ⟨(1, 0) • x, mem_part1_smul x⟩).2,
        part2_smul_pair (e₂ ⟨(0, 1) • x, mem_part2_smul x⟩).2 1 0, zero_smul, add_zero]
    have h2 : ((0 : ℤ), (1 : ℤ)) •
        ((e₁ ⟨(1, 0) • x, mem_part1_smul x⟩).1 + (e₂ ⟨(0, 1) • x, mem_part2_smul x⟩).1) =
        (e₂ ⟨(0, 1) • x, mem_part2_smul x⟩).1 := by
      rw [smul_add, part1_smul_pair (e₁ ⟨(1, 0) • x, mem_part1_smul x⟩).2 0 1, zero_smul,
        zero_add, (e₂ ⟨(0, 1) • x, mem_part2_smul x⟩).2]
    have hx1 : (⟨((1 : ℤ), (0 : ℤ)) •
        ((e₁ ⟨(1, 0) • x, mem_part1_smul x⟩).1 + (e₂ ⟨(0, 1) • x, mem_part2_smul x⟩).1),
        mem_part1_smul _⟩ : part1 N) = e₁ ⟨(1, 0) • x, mem_part1_smul x⟩ :=
      Subtype.ext h1
    have hx2 : (⟨((0 : ℤ), (1 : ℤ)) •
        ((e₁ ⟨(1, 0) • x, mem_part1_smul x⟩).1 + (e₂ ⟨(0, 1) • x, mem_part2_smul x⟩).1),
        mem_part2_smul _⟩ : part2 N) = e₂ ⟨(0, 1) • x, mem_part2_smul x⟩ :=
      Subtype.ext h2
    rw [hx1, hx2, e₁.symm_apply_apply, e₂.symm_apply_apply]
    dsimp only
    rw [← add_smul, show ((1 : ℤ), (0 : ℤ)) + (0, 1) = (1 : ℤ × ℤ) by ext <;> simp, one_smul]
  right_inv y := by
    dsimp only
    have h1 : ((1 : ℤ), (0 : ℤ)) •
        ((e₁.symm ⟨(1, 0) • y, mem_part1_smul y⟩).1 +
          (e₂.symm ⟨(0, 1) • y, mem_part2_smul y⟩).1) =
        (e₁.symm ⟨(1, 0) • y, mem_part1_smul y⟩).1 := by
      rw [smul_add, (e₁.symm ⟨(1, 0) • y, mem_part1_smul y⟩).2,
        part2_smul_pair (e₂.symm ⟨(0, 1) • y, mem_part2_smul y⟩).2 1 0, zero_smul, add_zero]
    have h2 : ((0 : ℤ), (1 : ℤ)) •
        ((e₁.symm ⟨(1, 0) • y, mem_part1_smul y⟩).1 +
          (e₂.symm ⟨(0, 1) • y, mem_part2_smul y⟩).1) =
        (e₂.symm ⟨(0, 1) • y, mem_part2_smul y⟩).1 := by
      rw [smul_add, part1_smul_pair (e₁.symm ⟨(1, 0) • y, mem_part1_smul y⟩).2 0 1, zero_smul,
        zero_add, (e₂.symm ⟨(0, 1) • y, mem_part2_smul y⟩).2]
    have hy1 : (⟨((1 : ℤ), (0 : ℤ)) •
        ((e₁.symm ⟨(1, 0) • y, mem_part1_smul y⟩).1 +
          (e₂.symm ⟨(0, 1) • y, mem_part2_smul y⟩).1),
        mem_part1_smul _⟩ : part1 M) = e₁.symm ⟨(1, 0) • y, mem_part1_smul y⟩ :=
      Subtype.ext h1
    have hy2 : (⟨((0 : ℤ), (1 : ℤ)) •
        ((e₁.symm ⟨(1, 0) • y, mem_part1_smul y⟩).1 +
          (e₂.symm ⟨(0, 1) • y, mem_part2_smul y⟩).1),
        mem_part2_smul _⟩ : part2 M) = e₂.symm ⟨(0, 1) • y, mem_part2_smul y⟩ :=
      Subtype.ext h2
    rw [hy1, hy2, e₁.apply_symm_apply, e₂.apply_symm_apply]
    dsimp only
    rw [← add_smul, show ((1 : ℤ), (0 : ℤ)) + (0, 1) = (1 : ℤ × ℤ) by ext <;> simp, one_smul]
  map_add' x y := by
    have h1 : (⟨((1 : ℤ), (0 : ℤ)) • (x + y), mem_part1_smul _⟩ : part1 M) =
        ⟨(1, 0) • x, mem_part1_smul x⟩ + ⟨(1, 0) • y, mem_part1_smul y⟩ :=
      Subtype.ext (smul_add _ x y)
    have h2 : (⟨((0 : ℤ), (1 : ℤ)) • (x + y), mem_part2_smul _⟩ : part2 M) =
        ⟨(0, 1) • x, mem_part2_smul x⟩ + ⟨(0, 1) • y, mem_part2_smul y⟩ :=
      Subtype.ext (smul_add _ x y)
    rw [h1, h2, map_add, map_add]
    simp only [Submodule.coe_add]
    abel
  map_smul' r x := by
    rcases r with ⟨a, b⟩
    have h1 : (⟨((1 : ℤ), (0 : ℤ)) • ((a, b) • x), mem_part1_smul _⟩ : part1 M) =
        a • ⟨(1, 0) • x, mem_part1_smul x⟩ := by
      refine Subtype.ext ?_
      change ((1 : ℤ), (0 : ℤ)) • ((a, b) • x) = a • ((1, 0) • x)
      rw [smul_smul, show ((1 : ℤ), (0 : ℤ)) * (a, b) = (a, a) * (1, 0) by ext <;> simp,
        ← smul_smul, ← smul_int_eq_diag]
    have h2 : (⟨((0 : ℤ), (1 : ℤ)) • ((a, b) • x), mem_part2_smul _⟩ : part2 M) =
        b • ⟨(0, 1) • x, mem_part2_smul x⟩ := by
      refine Subtype.ext ?_
      change ((0 : ℤ), (1 : ℤ)) • ((a, b) • x) = b • ((0, 1) • x)
      rw [smul_smul, show ((0 : ℤ), (1 : ℤ)) * (a, b) = (b, b) * (0, 1) by ext <;> simp,
        ← smul_smul, ← smul_int_eq_diag]
    rw [h1, h2, map_smul, map_smul]
    dsimp only [RingHom.id_apply, SetLike.val_smul]
    rw [smul_add, part1_smul_pair (e₁ ⟨(1, 0) • x, mem_part1_smul x⟩).2 a b,
      part2_smul_pair (e₂ ⟨(0, 1) • x, mem_part2_smul x⟩).2 a b]

private lemma fgproj_part1_finite (P : FGProj (ℤ × ℤ)) : Module.Finite ℤ (part1 P.mod) := by
  let f : (Fin P.n → ℤ) →ₗ[ℤ] part1 P.mod :=
    { toFun := fun v => ⟨((1 : ℤ), (0 : ℤ)) • P.rel.mkQ (fun i => (v i, 0)), mem_part1_smul _⟩
      map_add' := fun u v => by
        refine Subtype.ext ?_
        have hu : (fun i => (u i + v i, (0 : ℤ))) = (fun i => (u i, 0)) + (fun i => (v i, 0)) := by
          ext i <;> simp
        change ((1 : ℤ), (0 : ℤ)) • P.rel.mkQ (fun i => (u i + v i, 0)) =
          ((1 : ℤ), (0 : ℤ)) • P.rel.mkQ (fun i => (u i, 0)) +
            ((1 : ℤ), (0 : ℤ)) • P.rel.mkQ (fun i => (v i, 0))
        rw [hu, map_add, smul_add]
      map_smul' := fun c v => by
        refine Subtype.ext ?_
        have hc : (fun i => (c * v i, (0 : ℤ))) = ((c, c) : ℤ × ℤ) • (fun i => (v i, 0)) := by
          ext i <;> simp
        change ((1 : ℤ), (0 : ℤ)) • P.rel.mkQ (fun i => (c * v i, 0)) =
          c • (((1 : ℤ), (0 : ℤ)) • P.rel.mkQ (fun i => (v i, 0)))
        rw [hc, map_smul, smul_smul,
          show ((1 : ℤ), (0 : ℤ)) * (c, c) = (c, c) * (1, 0) by ext <;> simp,
          ← smul_smul, ← smul_int_eq_diag] }
  refine Module.Finite.of_surjective f ?_
  rintro ⟨y, hy⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨fun i => (w i).1, Subtype.ext ?_⟩
  change ((1 : ℤ), (0 : ℤ)) • P.rel.mkQ (fun i => ((w i).1, 0)) = P.rel.mkQ w
  have hy' : ((1 : ℤ), (0 : ℤ)) • P.rel.mkQ w = P.rel.mkQ w := hy
  have hw : ((1 : ℤ), (0 : ℤ)) • (fun i => ((w i).1, (0 : ℤ))) = ((1 : ℤ), (0 : ℤ)) • w := by
    ext i <;> simp
  rw [← map_smul, hw, map_smul, hy']

private lemma fgproj_part2_finite (P : FGProj (ℤ × ℤ)) : Module.Finite ℤ (part2 P.mod) := by
  let f : (Fin P.n → ℤ) →ₗ[ℤ] part2 P.mod :=
    { toFun := fun v => ⟨((0 : ℤ), (1 : ℤ)) • P.rel.mkQ (fun i => (0, v i)), mem_part2_smul _⟩
      map_add' := fun u v => by
        refine Subtype.ext ?_
        have hu : (fun i => ((0 : ℤ), u i + v i)) = (fun i => (0, u i)) + (fun i => (0, v i)) := by
          ext i <;> simp
        change ((0 : ℤ), (1 : ℤ)) • P.rel.mkQ (fun i => (0, u i + v i)) =
          ((0 : ℤ), (1 : ℤ)) • P.rel.mkQ (fun i => (0, u i)) +
            ((0 : ℤ), (1 : ℤ)) • P.rel.mkQ (fun i => (0, v i))
        rw [hu, map_add, smul_add]
      map_smul' := fun c v => by
        refine Subtype.ext ?_
        have hc : (fun i => ((0 : ℤ), c * v i)) = ((c, c) : ℤ × ℤ) • (fun i => (0, v i)) := by
          ext i <;> simp
        change ((0 : ℤ), (1 : ℤ)) • P.rel.mkQ (fun i => (0, c * v i)) =
          c • (((0 : ℤ), (1 : ℤ)) • P.rel.mkQ (fun i => (0, v i)))
        rw [hc, map_smul, smul_smul,
          show ((0 : ℤ), (1 : ℤ)) * (c, c) = (c, c) * (0, 1) by ext <;> simp,
          ← smul_smul, ← smul_int_eq_diag] }
  refine Module.Finite.of_surjective f ?_
  rintro ⟨y, hy⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨fun i => (w i).2, Subtype.ext ?_⟩
  change ((0 : ℤ), (1 : ℤ)) • P.rel.mkQ (fun i => (0, (w i).2)) = P.rel.mkQ w
  have hy' : ((0 : ℤ), (1 : ℤ)) • P.rel.mkQ w = P.rel.mkQ w := hy
  have hw : ((0 : ℤ), (1 : ℤ)) • (fun i => ((0 : ℤ), (w i).2)) = ((0 : ℤ), (1 : ℤ)) • w := by
    ext i <;> simp
  rw [← map_smul, hw, map_smul, hy']

private lemma fgproj_mod_torsionFree (P : FGProj (ℤ × ℤ)) :
    ∀ (c : ℤ) (x : P.mod), c ≠ 0 → c • x = 0 → x = 0 := by
  have hp : ∃ s : P.mod →ₗ[ℤ × ℤ] (Fin P.n → ℤ × ℤ), P.rel.mkQ.comp s = LinearMap.id :=
    Module.projective_lifting_property P.rel.mkQ LinearMap.id
      (Submodule.Quotient.mk_surjective _)
  obtain ⟨s, hs⟩ := hp
  intro c x hc hcx
  have hs0 : s (c • x) = 0 := by rw [hcx, map_zero]
  rw [smul_int_eq_diag, map_smul] at hs0
  have sw : s x = 0 := by
    ext i
    · have h1 := congrArg (fun v => (v i).1) hs0
      change c * (s x i).1 = 0 at h1
      exact (mul_eq_zero.mp h1).resolve_left hc
    · have h2 := congrArg (fun v => (v i).2) hs0
      change c * (s x i).2 = 0 at h2
      exact (mul_eq_zero.mp h2).resolve_left hc
  have hsx : P.rel.mkQ (s x) = x := LinearMap.congr_fun hs x
  rw [sw, map_zero] at hsx
  exact hsx.symm

private lemma fgproj_part1_free (P : FGProj (ℤ × ℤ)) : Module.Free ℤ (part1 P.mod) := by
  have : Module.Finite ℤ (part1 P.mod) := fgproj_part1_finite P
  have : Module.IsTorsionFree ℤ (part1 P.mod) := by
    refine ⟨fun c hc x y hxy => ?_⟩
    have h0 : c • (x.1 - y.1) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hdiff := fgproj_mod_torsionFree P c (x.1 - y.1) hc.ne_zero h0
    exact Subtype.ext (sub_eq_zero.mp hdiff)
  exact Module.free_of_finite_type_torsion_free'

private lemma fgproj_part2_free (P : FGProj (ℤ × ℤ)) : Module.Free ℤ (part2 P.mod) := by
  have : Module.Finite ℤ (part2 P.mod) := fgproj_part2_finite P
  have : Module.IsTorsionFree ℤ (part2 P.mod) := by
    refine ⟨fun c hc x y hxy => ?_⟩
    have h0 : c • (x.1 - y.1) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hdiff := fgproj_mod_torsionFree P c (x.1 - y.1) hc.ne_zero h0
    exact Subtype.ext (sub_eq_zero.mp hdiff)
  exact Module.free_of_finite_type_torsion_free'

private noncomputable def rank1 (P : FGProj (ℤ × ℤ)) : ℕ :=
  Module.finrank ℤ (part1 P.mod)

private noncomputable def rank2 (P : FGProj (ℤ × ℤ)) : ℕ :=
  Module.finrank ℤ (part2 P.mod)

private def part1ProdEquiv {M N : Type} [AddCommGroup M] [Module (ℤ × ℤ) M]
    [AddCommGroup N] [Module (ℤ × ℤ) N] :
    part1 (M × N) ≃ₗ[ℤ] part1 M × part1 N where
  toFun x := (⟨x.1.1, (Prod.ext_iff.mp x.2).1⟩, ⟨x.1.2, (Prod.ext_iff.mp x.2).2⟩)
  invFun p := ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def part2ProdEquiv {M N : Type} [AddCommGroup M] [Module (ℤ × ℤ) M]
    [AddCommGroup N] [Module (ℤ × ℤ) N] :
    part2 (M × N) ≃ₗ[ℤ] part2 M × part2 N where
  toFun x := (⟨x.1.1, (Prod.ext_iff.mp x.2).1⟩, ⟨x.1.2, (Prod.ext_iff.mp x.2).2⟩)
  invFun p := ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def part1TensorEquiv {M N : Type} [AddCommGroup M] [Module (ℤ × ℤ) M]
    [AddCommGroup N] [Module (ℤ × ℤ) N] :
    part1 (TensorProduct (ℤ × ℤ) M N) ≃ₗ[ℤ] TensorProduct ℤ (part1 M) (part1 N) := by
  let Tℤ := TensorProduct ℤ (part1 M) (part1 N)
  letI : Module (ℤ × ℤ) Tℤ := Module.compHom Tℤ (RingHom.fst ℤ ℤ)
  let bilF : M →ₗ[ℤ × ℤ] N →ₗ[ℤ × ℤ] Tℤ :=
    { toFun := fun m =>
        { toFun := fun n =>
            ⟨((1 : ℤ), (0 : ℤ)) • m, mem_part1_smul m⟩ ⊗ₜ[ℤ]
              ⟨((1 : ℤ), (0 : ℤ)) • n, mem_part1_smul n⟩
          map_add' := fun n₁ n₂ => by
            have h : (⟨((1 : ℤ), (0 : ℤ)) • (n₁ + n₂), mem_part1_smul _⟩ : part1 N) =
                ⟨(1, 0) • n₁, mem_part1_smul n₁⟩ + ⟨(1, 0) • n₂, mem_part1_smul n₂⟩ :=
              Subtype.ext (smul_add _ n₁ n₂)
            rw [h, TensorProduct.tmul_add]
          map_smul' := fun r n => by
            rcases r with ⟨a, b⟩
            have hn : (⟨((1 : ℤ), (0 : ℤ)) • ((a, b) • n), mem_part1_smul _⟩ : part1 N) =
                a • ⟨(1, 0) • n, mem_part1_smul n⟩ := by
              refine Subtype.ext ?_
              change ((1 : ℤ), (0 : ℤ)) • ((a, b) • n) = a • ((1, 0) • n)
              rw [smul_smul, show ((1 : ℤ), (0 : ℤ)) * (a, b) = (a, a) * (1, 0) by ext <;> simp,
                ← smul_smul, ← smul_int_eq_diag]
            rw [hn, TensorProduct.tmul_smul]
            rfl }
      map_add' := fun m₁ m₂ => by
        ext n
        have h : (⟨((1 : ℤ), (0 : ℤ)) • (m₁ + m₂), mem_part1_smul _⟩ : part1 M) =
            ⟨(1, 0) • m₁, mem_part1_smul m₁⟩ + ⟨(1, 0) • m₂, mem_part1_smul m₂⟩ :=
          Subtype.ext (smul_add _ m₁ m₂)
        change _ ⊗ₜ[ℤ] _ = _ ⊗ₜ[ℤ] _ + _ ⊗ₜ[ℤ] _
        rw [h, TensorProduct.add_tmul]
      map_smul' := fun r m => by
        rcases r with ⟨a, b⟩
        ext n
        have hm : (⟨((1 : ℤ), (0 : ℤ)) • ((a, b) • m), mem_part1_smul _⟩ : part1 M) =
            a • ⟨(1, 0) • m, mem_part1_smul m⟩ := by
          refine Subtype.ext ?_
          change ((1 : ℤ), (0 : ℤ)) • ((a, b) • m) = a • ((1, 0) • m)
          rw [smul_smul, show ((1 : ℤ), (0 : ℤ)) * (a, b) = (a, a) * (1, 0) by ext <;> simp,
            ← smul_smul, ← smul_int_eq_diag]
        change (⟨((1 : ℤ), (0 : ℤ)) • ((a, b) • m), mem_part1_smul _⟩ : part1 M) ⊗ₜ[ℤ]
            (⟨(1, 0) • n, mem_part1_smul n⟩ : part1 N) =
          a • ((⟨(1, 0) • m, mem_part1_smul m⟩ : part1 M) ⊗ₜ[ℤ]
            (⟨(1, 0) • n, mem_part1_smul n⟩ : part1 N))
        rw [hm, TensorProduct.smul_tmul'] }
  let fwd : TensorProduct (ℤ × ℤ) M N →ₗ[ℤ × ℤ] Tℤ := TensorProduct.lift bilF
  let bilB : part1 M →ₗ[ℤ] part1 N →ₗ[ℤ] part1 (TensorProduct (ℤ × ℤ) M N) :=
    { toFun := fun x =>
        { toFun := fun y => (⟨x.1 ⊗ₜ[ℤ × ℤ] y.1, by
            change ((1 : ℤ), (0 : ℤ)) • (x.1 ⊗ₜ[ℤ × ℤ] y.1) = x.1 ⊗ₜ[ℤ × ℤ] y.1
            rw [TensorProduct.smul_tmul', x.2]⟩ : part1 (TensorProduct (ℤ × ℤ) M N))
          map_add' := fun y₁ y₂ => Subtype.ext (TensorProduct.tmul_add x.1 y₁.1 y₂.1)
          map_smul' := fun c y => Subtype.ext (by
            change x.1 ⊗ₜ[ℤ × ℤ] (c • y.1) = c • (x.1 ⊗ₜ[ℤ × ℤ] y.1)
            rw [smul_int_eq_diag, TensorProduct.tmul_smul, ← smul_int_eq_diag]) }
      map_add' := fun x₁ x₂ => by
        ext y
        change (x₁.1 + x₂.1) ⊗ₜ[ℤ × ℤ] y.1 = x₁.1 ⊗ₜ[ℤ × ℤ] y.1 + x₂.1 ⊗ₜ[ℤ × ℤ] y.1
        exact TensorProduct.add_tmul x₁.1 x₂.1 y.1
      map_smul' := fun c x => by
        ext y
        change (c • x.1) ⊗ₜ[ℤ × ℤ] y.1 = c • (x.1 ⊗ₜ[ℤ × ℤ] y.1)
        rw [smul_int_eq_diag, TensorProduct.smul_tmul', ← smul_int_eq_diag] }
  let bwd : Tℤ →ₗ[ℤ] part1 (TensorProduct (ℤ × ℤ) M N) := TensorProduct.lift bilB
  have hbwd_fwd : ∀ t : TensorProduct (ℤ × ℤ) M N, (bwd (fwd t)).1 = ((1 : ℤ), (0 : ℤ)) • t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | tmul m n =>
      change (((1 : ℤ), (0 : ℤ)) • m) ⊗ₜ[ℤ × ℤ] (((1 : ℤ), (0 : ℤ)) • n) =
        ((1 : ℤ), (0 : ℤ)) • (m ⊗ₜ[ℤ × ℤ] n)
      rw [← TensorProduct.smul_tmul, smul_smul,
        show ((1 : ℤ), (0 : ℤ)) * (1, 0) = (1, 0) by ext <;> simp,
        TensorProduct.smul_tmul']
    | add x y hx hy =>
      rw [map_add, map_add, Submodule.coe_add, hx, hy, smul_add]
  have hfwd_bwd : ∀ w : Tℤ, fwd (bwd w).1 = w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | tmul x y =>
      change ⟨((1 : ℤ), (0 : ℤ)) • x.1, mem_part1_smul x.1⟩ ⊗ₜ[ℤ]
          ⟨((1 : ℤ), (0 : ℤ)) • y.1, mem_part1_smul y.1⟩ = x ⊗ₜ[ℤ] y
      congr 1
      · exact Subtype.ext x.2
      · exact Subtype.ext y.2
    | add u v hu hv =>
      rw [map_add, Submodule.coe_add, map_add, hu, hv]
  exact
    { toFun := fun z => fwd z.1
      invFun := bwd
      left_inv := fun z => Subtype.ext (by rw [hbwd_fwd z.1, z.2])
      right_inv := hfwd_bwd
      map_add' := fun z₁ z₂ => map_add fwd z₁.1 z₂.1
      map_smul' := fun c z => by
        change fwd (c • z.1) = c • fwd z.1
        rw [smul_int_eq_diag, map_smul]
        rfl }

private def part2TensorEquiv {M N : Type} [AddCommGroup M] [Module (ℤ × ℤ) M]
    [AddCommGroup N] [Module (ℤ × ℤ) N] :
    part2 (TensorProduct (ℤ × ℤ) M N) ≃ₗ[ℤ] TensorProduct ℤ (part2 M) (part2 N) := by
  let Tℤ := TensorProduct ℤ (part2 M) (part2 N)
  letI : Module (ℤ × ℤ) Tℤ := Module.compHom Tℤ (RingHom.snd ℤ ℤ)
  let bilF : M →ₗ[ℤ × ℤ] N →ₗ[ℤ × ℤ] Tℤ :=
    { toFun := fun m =>
        { toFun := fun n =>
            ⟨((0 : ℤ), (1 : ℤ)) • m, mem_part2_smul m⟩ ⊗ₜ[ℤ]
              ⟨((0 : ℤ), (1 : ℤ)) • n, mem_part2_smul n⟩
          map_add' := fun n₁ n₂ => by
            have h : (⟨((0 : ℤ), (1 : ℤ)) • (n₁ + n₂), mem_part2_smul _⟩ : part2 N) =
                ⟨(0, 1) • n₁, mem_part2_smul n₁⟩ + ⟨(0, 1) • n₂, mem_part2_smul n₂⟩ :=
              Subtype.ext (smul_add _ n₁ n₂)
            rw [h, TensorProduct.tmul_add]
          map_smul' := fun r n => by
            rcases r with ⟨a, b⟩
            have hn : (⟨((0 : ℤ), (1 : ℤ)) • ((a, b) • n), mem_part2_smul _⟩ : part2 N) =
                b • ⟨(0, 1) • n, mem_part2_smul n⟩ := by
              refine Subtype.ext ?_
              change ((0 : ℤ), (1 : ℤ)) • ((a, b) • n) = b • ((0, 1) • n)
              rw [smul_smul, show ((0 : ℤ), (1 : ℤ)) * (a, b) = (b, b) * (0, 1) by ext <;> simp,
                ← smul_smul, ← smul_int_eq_diag]
            rw [hn, TensorProduct.tmul_smul]
            rfl }
      map_add' := fun m₁ m₂ => by
        ext n
        have h : (⟨((0 : ℤ), (1 : ℤ)) • (m₁ + m₂), mem_part2_smul _⟩ : part2 M) =
            ⟨(0, 1) • m₁, mem_part2_smul m₁⟩ + ⟨(0, 1) • m₂, mem_part2_smul m₂⟩ :=
          Subtype.ext (smul_add _ m₁ m₂)
        change _ ⊗ₜ[ℤ] _ = _ ⊗ₜ[ℤ] _ + _ ⊗ₜ[ℤ] _
        rw [h, TensorProduct.add_tmul]
      map_smul' := fun r m => by
        rcases r with ⟨a, b⟩
        ext n
        have hm : (⟨((0 : ℤ), (1 : ℤ)) • ((a, b) • m), mem_part2_smul _⟩ : part2 M) =
            b • ⟨(0, 1) • m, mem_part2_smul m⟩ := by
          refine Subtype.ext ?_
          change ((0 : ℤ), (1 : ℤ)) • ((a, b) • m) = b • ((0, 1) • m)
          rw [smul_smul, show ((0 : ℤ), (1 : ℤ)) * (a, b) = (b, b) * (0, 1) by ext <;> simp,
            ← smul_smul, ← smul_int_eq_diag]
        change (⟨((0 : ℤ), (1 : ℤ)) • ((a, b) • m), mem_part2_smul _⟩ : part2 M) ⊗ₜ[ℤ]
            (⟨(0, 1) • n, mem_part2_smul n⟩ : part2 N) =
          b • ((⟨(0, 1) • m, mem_part2_smul m⟩ : part2 M) ⊗ₜ[ℤ]
            (⟨(0, 1) • n, mem_part2_smul n⟩ : part2 N))
        rw [hm, TensorProduct.smul_tmul'] }
  let fwd : TensorProduct (ℤ × ℤ) M N →ₗ[ℤ × ℤ] Tℤ := TensorProduct.lift bilF
  let bilB : part2 M →ₗ[ℤ] part2 N →ₗ[ℤ] part2 (TensorProduct (ℤ × ℤ) M N) :=
    { toFun := fun x =>
        { toFun := fun y => (⟨x.1 ⊗ₜ[ℤ × ℤ] y.1, by
            change ((0 : ℤ), (1 : ℤ)) • (x.1 ⊗ₜ[ℤ × ℤ] y.1) = x.1 ⊗ₜ[ℤ × ℤ] y.1
            rw [TensorProduct.smul_tmul', x.2]⟩ : part2 (TensorProduct (ℤ × ℤ) M N))
          map_add' := fun y₁ y₂ => Subtype.ext (TensorProduct.tmul_add x.1 y₁.1 y₂.1)
          map_smul' := fun c y => Subtype.ext (by
            change x.1 ⊗ₜ[ℤ × ℤ] (c • y.1) = c • (x.1 ⊗ₜ[ℤ × ℤ] y.1)
            rw [smul_int_eq_diag, TensorProduct.tmul_smul, ← smul_int_eq_diag]) }
      map_add' := fun x₁ x₂ => by
        ext y
        change (x₁.1 + x₂.1) ⊗ₜ[ℤ × ℤ] y.1 = x₁.1 ⊗ₜ[ℤ × ℤ] y.1 + x₂.1 ⊗ₜ[ℤ × ℤ] y.1
        exact TensorProduct.add_tmul x₁.1 x₂.1 y.1
      map_smul' := fun c x => by
        ext y
        change (c • x.1) ⊗ₜ[ℤ × ℤ] y.1 = c • (x.1 ⊗ₜ[ℤ × ℤ] y.1)
        rw [smul_int_eq_diag, TensorProduct.smul_tmul', ← smul_int_eq_diag] }
  let bwd : Tℤ →ₗ[ℤ] part2 (TensorProduct (ℤ × ℤ) M N) := TensorProduct.lift bilB
  have hbwd_fwd : ∀ t : TensorProduct (ℤ × ℤ) M N, (bwd (fwd t)).1 = ((0 : ℤ), (1 : ℤ)) • t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | tmul m n =>
      change (((0 : ℤ), (1 : ℤ)) • m) ⊗ₜ[ℤ × ℤ] (((0 : ℤ), (1 : ℤ)) • n) =
        ((0 : ℤ), (1 : ℤ)) • (m ⊗ₜ[ℤ × ℤ] n)
      rw [← TensorProduct.smul_tmul, smul_smul,
        show ((0 : ℤ), (1 : ℤ)) * (0, 1) = (0, 1) by ext <;> simp,
        TensorProduct.smul_tmul']
    | add x y hx hy =>
      rw [map_add, map_add, Submodule.coe_add, hx, hy, smul_add]
  have hfwd_bwd : ∀ w : Tℤ, fwd (bwd w).1 = w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | tmul x y =>
      change ⟨((0 : ℤ), (1 : ℤ)) • x.1, mem_part2_smul x.1⟩ ⊗ₜ[ℤ]
          ⟨((0 : ℤ), (1 : ℤ)) • y.1, mem_part2_smul y.1⟩ = x ⊗ₜ[ℤ] y
      congr 1
      · exact Subtype.ext x.2
      · exact Subtype.ext y.2
    | add u v hu hv =>
      rw [map_add, Submodule.coe_add, map_add, hu, hv]
  exact
    { toFun := fun z => fwd z.1
      invFun := bwd
      left_inv := fun z => Subtype.ext (by rw [hbwd_fwd z.1, z.2])
      right_inv := hfwd_bwd
      map_add' := fun z₁ z₂ => map_add fwd z₁.1 z₂.1
      map_smul' := fun c z => by
        change fwd (c • z.1) = c • fwd z.1
        rw [smul_int_eq_diag, map_smul]
        rfl }

private lemma rank1_zero : rank1 (FGProj.zero (ℤ × ℤ)) = 0 := by
  have h0 : Subsingleton (FGProj.zero (ℤ × ℤ)).mod := by
    dsimp [FGProj.zero, FGProj.mod]
    exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
  have : Subsingleton (part1 (FGProj.zero (ℤ × ℤ)).mod) :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

private lemma rank2_zero : rank2 (FGProj.zero (ℤ × ℤ)) = 0 := by
  have h0 : Subsingleton (FGProj.zero (ℤ × ℤ)).mod := by
    dsimp [FGProj.zero, FGProj.mod]
    exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
  have : Subsingleton (part2 (FGProj.zero (ℤ × ℤ)).mod) :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

private lemma rank1_one : rank1 (FGProj.one (ℤ × ℤ)) = 1 := by
  have e1 : (FGProj.one (ℤ × ℤ)).mod ≃ₗ[ℤ × ℤ] (ℤ × ℤ) :=
    (Submodule.quotEquivOfEqBot ⊥ rfl).trans (LinearEquiv.funUnique (Fin 1) (ℤ × ℤ) (ℤ × ℤ))
  have ep : part1 (FGProj.one (ℤ × ℤ)).mod ≃ₗ[ℤ] part1 (ℤ × ℤ) := part1Equiv e1
  have ez : part1 (ℤ × ℤ) ≃ₗ[ℤ] ℤ :=
    { toFun := fun x => x.1.1
      invFun := fun a => ⟨(a, 0), by ext <;> simp⟩
      left_inv := fun x => Subtype.ext (by
        have hx := x.2
        change ((1 : ℤ), (0 : ℤ)) * x.1 = x.1 at hx
        have h2 := congrArg Prod.snd hx
        simp at h2
        ext <;> simp [h2])
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [rank1, (ep.trans ez).finrank_eq, Module.finrank_self]

private lemma rank2_one : rank2 (FGProj.one (ℤ × ℤ)) = 1 := by
  have e1 : (FGProj.one (ℤ × ℤ)).mod ≃ₗ[ℤ × ℤ] (ℤ × ℤ) :=
    (Submodule.quotEquivOfEqBot ⊥ rfl).trans (LinearEquiv.funUnique (Fin 1) (ℤ × ℤ) (ℤ × ℤ))
  have ep : part2 (FGProj.one (ℤ × ℤ)).mod ≃ₗ[ℤ] part2 (ℤ × ℤ) := part2Equiv e1
  have ez : part2 (ℤ × ℤ) ≃ₗ[ℤ] ℤ :=
    { toFun := fun x => x.1.2
      invFun := fun b => ⟨(0, b), by ext <;> simp⟩
      left_inv := fun x => Subtype.ext (by
        have hx := x.2
        change ((0 : ℤ), (1 : ℤ)) * x.1 = x.1 at hx
        have h1 := congrArg Prod.fst hx
        simp at h1
        ext <;> simp [h1])
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [rank2, (ep.trans ez).finrank_eq, Module.finrank_self]

private lemma rank1_add (P Q : FGProj (ℤ × ℤ)) : rank1 (P.add Q) = rank1 P + rank1 Q := by
  have : Module.Free ℤ (part1 P.mod) := fgproj_part1_free P
  have : Module.Free ℤ (part1 Q.mod) := fgproj_part1_free Q
  have : Module.Finite ℤ (part1 P.mod) := fgproj_part1_finite P
  have : Module.Finite ℤ (part1 Q.mod) := fgproj_part1_finite Q
  have e : part1 (P.add Q).mod ≃ₗ[ℤ] part1 P.mod × part1 Q.mod :=
    (part1Equiv (IsoClass.addEquiv P Q)).trans part1ProdEquiv
  rw [rank1, e.finrank_eq, Module.finrank_prod]
  rfl

private lemma rank2_add (P Q : FGProj (ℤ × ℤ)) : rank2 (P.add Q) = rank2 P + rank2 Q := by
  have : Module.Free ℤ (part2 P.mod) := fgproj_part2_free P
  have : Module.Free ℤ (part2 Q.mod) := fgproj_part2_free Q
  have : Module.Finite ℤ (part2 P.mod) := fgproj_part2_finite P
  have : Module.Finite ℤ (part2 Q.mod) := fgproj_part2_finite Q
  have e : part2 (P.add Q).mod ≃ₗ[ℤ] part2 P.mod × part2 Q.mod :=
    (part2Equiv (IsoClass.addEquiv P Q)).trans part2ProdEquiv
  rw [rank2, e.finrank_eq, Module.finrank_prod]
  rfl

private lemma rank1_mul (P Q : FGProj (ℤ × ℤ)) : rank1 (P.mul Q) = rank1 P * rank1 Q := by
  haveI : Module.Free ℤ (part1 P.mod) := fgproj_part1_free P
  haveI : Module.Free ℤ (part1 Q.mod) := fgproj_part1_free Q
  have e : part1 (P.mul Q).mod ≃ₗ[ℤ] TensorProduct ℤ (part1 P.mod) (part1 Q.mod) :=
    (part1Equiv (IsoClass.mulEquiv P Q)).trans part1TensorEquiv
  rw [rank1, e.finrank_eq]
  exact Module.finrank_tensorProduct (R := ℤ) (S := ℤ) (M := part1 P.mod) (M' := part1 Q.mod)

private lemma rank2_mul (P Q : FGProj (ℤ × ℤ)) : rank2 (P.mul Q) = rank2 P * rank2 Q := by
  haveI : Module.Free ℤ (part2 P.mod) := fgproj_part2_free P
  haveI : Module.Free ℤ (part2 Q.mod) := fgproj_part2_free Q
  have e : part2 (P.mul Q).mod ≃ₗ[ℤ] TensorProduct ℤ (part2 P.mod) (part2 Q.mod) :=
    (part2Equiv (IsoClass.mulEquiv P Q)).trans part2TensorEquiv
  rw [rank2, e.finrank_eq]
  exact Module.finrank_tensorProduct (R := ℤ) (S := ℤ) (M := part2 P.mod) (M' := part2 Q.mod)

private noncomputable def isoToNatProdHom : IsoClass (ℤ × ℤ) →+* ℕ × ℕ where
  toFun := Quotient.lift (fun P => (rank1 P, rank2 P)) (by
    rintro P Q ⟨e⟩
    ext
    · exact (part1Equiv e).finrank_eq
    · exact (part2Equiv e).finrank_eq)
  map_one' := Prod.ext rank1_one rank2_one
  map_mul' := by rintro ⟨P⟩ ⟨Q⟩; exact Prod.ext (rank1_mul P Q) (rank2_mul P Q)
  map_zero' := Prod.ext rank1_zero rank2_zero
  map_add' := by rintro ⟨P⟩ ⟨Q⟩; exact Prod.ext (rank1_add P Q) (rank2_add P Q)

private noncomputable def basisProjMap (a b : ℕ) :
    (Fin (a + b) → ℤ × ℤ) →ₗ[ℤ × ℤ] (Fin (a + b) → ℤ × ℤ) where
  toFun v k := if k.1 < a then ((v k).1, 0) else (0, (v k).2)
  map_add' u v := by ext k <;> by_cases hk : k.1 < a <;> simp [hk]
  map_smul' r v := by ext k <;> by_cases hk : k.1 < a <;> simp [hk]

private noncomputable def basisKerMap (a b : ℕ) :
    (Fin (a + b) → ℤ × ℤ) →ₗ[ℤ × ℤ] (Fin (a + b) → ℤ × ℤ) where
  toFun v k := if k.1 < a then (0, (v k).2) else ((v k).1, 0)
  map_add' u v := by ext k <;> by_cases hk : k.1 < a <;> simp [hk]
  map_smul' r v := by ext k <;> by_cases hk : k.1 < a <;> simp [hk]

private lemma basisProj_comp_ker (a b : ℕ) (y : Fin (a + b) → ℤ × ℤ) :
    basisProjMap a b (basisKerMap a b y) = 0 := by
  ext k <;> by_cases hk : k.1 < a <;> simp [basisProjMap, basisKerMap, hk]

private noncomputable def basisFGProj (a b : ℕ) : FGProj (ℤ × ℤ) where
  n := a + b
  rel := LinearMap.range (basisKerMap a b)
  proj := by
    let rel : Submodule (ℤ × ℤ) (Fin (a + b) → ℤ × ℤ) := LinearMap.range (basisKerMap a b)
    let incl : ((Fin (a + b) → ℤ × ℤ) ⧸ rel) →ₗ[ℤ × ℤ] (Fin (a + b) → ℤ × ℤ) :=
      rel.liftQ (basisProjMap a b) (by
        rintro x ⟨y, rfl⟩
        exact basisProj_comp_ker a b y)
    refine Module.Projective.of_split incl rel.mkQ ?_
    refine LinearMap.ext fun x => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hv : v - basisProjMap a b v ∈ rel := by
      refine ⟨v, ?_⟩
      ext k <;> by_cases hk : k.1 < a <;> simp [basisKerMap, basisProjMap, hk]
    change rel.mkQ (basisProjMap a b v) = rel.mkQ v
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have : basisProjMap a b v - v = -(v - basisProjMap a b v) := by abel
    rw [this]
    exact rel.neg_mem hv

private lemma basisFGProj_ranks (a b : ℕ) :
    rank1 (basisFGProj a b) = a ∧ rank2 (basisFGProj a b) = b := by
  let P := basisFGProj a b
  let rel : Submodule (ℤ × ℤ) (Fin (a + b) → ℤ × ℤ) := LinearMap.range (basisKerMap a b)
  let incl : ((Fin (a + b) → ℤ × ℤ) ⧸ rel) →ₗ[ℤ × ℤ] (Fin (a + b) → ℤ × ℤ) :=
    rel.liftQ (basisProjMap a b) (by
      rintro x ⟨y, rfl⟩
      exact basisProj_comp_ker a b y)
  have hincl_mk : ∀ v, incl (rel.mkQ v) = basisProjMap a b v := fun _ => rfl
  have hmk_incl : ∀ x : (Fin (a + b) → ℤ × ℤ) ⧸ rel, rel.mkQ (incl x) = x := by
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change rel.mkQ (incl (rel.mkQ v)) = rel.mkQ v
    rw [hincl_mk]
    have hv : v - basisProjMap a b v ∈ rel :=
      ⟨v, by ext k <;> by_cases hk : k.1 < a <;> simp [basisKerMap, basisProjMap, hk]⟩
    change rel.mkQ (basisProjMap a b v) = rel.mkQ v
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have : basisProjMap a b v - v = -(v - basisProjMap a b v) := by abel
    rw [this]
    exact rel.neg_mem hv
  have hincl_idem : ∀ x : (Fin (a + b) → ℤ × ℤ) ⧸ rel, basisProjMap a b (incl x) = incl x := by
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change basisProjMap a b (incl (rel.mkQ v)) = incl (rel.mkQ v)
    rw [hincl_mk]
    ext k <;> by_cases hk : k.1 < a <;> simp [basisProjMap, hk]
  have e1 : part1 ((Fin (a + b) → ℤ × ℤ) ⧸ rel) ≃ₗ[ℤ] (Fin a → ℤ) :=
    { toFun := fun x i => (incl x.1 (Fin.castAdd b i)).1
      invFun := fun f => ⟨rel.mkQ (fun k => if hk : k.1 < a then (f ⟨k.1, hk⟩, 0) else (0, 0)), by
        change ((1 : ℤ), (0 : ℤ)) • rel.mkQ _ = rel.mkQ _
        rw [← map_smul]
        congr 1
        ext k <;> by_cases hk : k.1 < a <;> simp [hk]⟩
      left_inv := fun x => Subtype.ext (by
        rw [← hmk_incl x.1]
        have heq : (fun k : Fin (a + b) =>
            if hk : k.1 < a then ((incl x.1 (Fin.castAdd b ⟨k.1, hk⟩)).1, (0 : ℤ)) else (0, 0)) =
            incl x.1 := by
          have hxsm : ((1 : ℤ), (0 : ℤ)) • incl x.1 = incl x.1 := by
            rw [← map_smul, x.2]
          ext k
          · by_cases hk : k.1 < a
            · rw [dif_pos hk]
              have hk_eq : Fin.castAdd b ⟨k.1, hk⟩ = k := Fin.ext rfl
              rw [hk_eq]
            · rw [dif_neg hk]
              have h1 := congrArg (fun v => (v k).1) (hincl_idem x.1)
              simp [basisProjMap, hk] at h1
              exact h1
          · have h2 := congrArg (fun v => (v k).2) hxsm
            simp at h2
            split_ifs <;> simp [h2]
        dsimp only
        rw [heq])
      right_inv := fun f => by
        ext i
        change (incl (rel.mkQ _) (Fin.castAdd b i)).1 = f i
        rw [hincl_mk]
        simp [basisProjMap, i.isLt]
      map_add' := fun x y => by
        ext i
        change (incl (x.1 + y.1) (Fin.castAdd b i)).1 = _
        rw [map_add]
        rfl
      map_smul' := fun c x => by
        ext i
        change (incl (c • x.1) (Fin.castAdd b i)).1 = _
        rw [smul_int_eq_diag, map_smul]
        rfl }
  have e2 : part2 ((Fin (a + b) → ℤ × ℤ) ⧸ rel) ≃ₗ[ℤ] (Fin b → ℤ) :=
    { toFun := fun x j => (incl x.1 (Fin.natAdd a j)).2
      invFun := fun g =>
        ⟨rel.mkQ (fun k : Fin (a + b) =>
          if hk : k.1 < a then (0, 0) else (0, g ⟨k.1 - a, by omega⟩)), by
        change ((0 : ℤ), (1 : ℤ)) • rel.mkQ _ = rel.mkQ _
        rw [← map_smul]
        congr 1
        ext k <;> by_cases hk : k.1 < a <;> simp [hk]⟩
      left_inv := fun x => Subtype.ext (by
        rw [← hmk_incl x.1]
        have heq : (fun k : Fin (a + b) =>
            if hk : k.1 < a then ((0 : ℤ), (0 : ℤ))
            else (0, (incl x.1 (Fin.natAdd a ⟨k.1 - a, by omega⟩)).2)) =
            incl x.1 := by
          have hxsm : ((0 : ℤ), (1 : ℤ)) • incl x.1 = incl x.1 := by
            rw [← map_smul, x.2]
          ext k
          · have h1 := congrArg (fun v => (v k).1) hxsm
            simp at h1
            split_ifs <;> simp [h1]
          · by_cases hk : k.1 < a
            · rw [dif_pos hk]
              have h2 := congrArg (fun v => (v k).2) (hincl_idem x.1)
              simp [basisProjMap, hk] at h2
              exact h2
            · rw [dif_neg hk]
              have hk_eq : Fin.natAdd a ⟨k.1 - a, by omega⟩ = k := Fin.ext (by dsimp; omega)
              rw [hk_eq]
        dsimp only
        rw [heq])
      right_inv := fun g => by
        ext j
        change (incl (rel.mkQ _) (Fin.natAdd a j)).2 = g j
        rw [hincl_mk]
        have hlt : ¬ (Fin.natAdd a j).1 < a := by simp
        simp [basisProjMap, hlt]
      map_add' := fun x y => by
        ext j
        change (incl (x.1 + y.1) (Fin.natAdd a j)).2 = _
        rw [map_add]
        rfl
      map_smul' := fun c x => by
        ext j
        change (incl (c • x.1) (Fin.natAdd a j)).2 = _
        rw [smul_int_eq_diag, map_smul]
        rfl }
  refine ⟨?_, ?_⟩
  · change Module.finrank ℤ (part1 ((Fin (a + b) → ℤ × ℤ) ⧸ rel)) = a
    rw [e1.finrank_eq, Module.finrank_fin_fun]
  · change Module.finrank ℤ (part2 ((Fin (a + b) → ℤ × ℤ) ⧸ rel)) = b
    rw [e2.finrank_eq, Module.finrank_fin_fun]

private noncomputable def freeEquivFin {M : Type} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    M ≃ₗ[ℤ] (Fin (Module.finrank ℤ M) → ℤ) := by
  let b := Module.Free.chooseBasis ℤ M
  letI : Fintype (Module.Free.ChooseBasisIndex ℤ M) :=
    Module.Free.ChooseBasisIndex.fintype ℤ M
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = Module.finrank ℤ M :=
    (Module.finrank_eq_card_basis b).symm
  let eqv := (Fintype.equivFinOfCardEq hcard)
  exact b.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ eqv.symm)

private noncomputable def isoEquivNatProd : IsoClass (ℤ × ℤ) ≃+* ℕ × ℕ where
  toFun := isoToNatProdHom
  invFun p := Quotient.mk _ (basisFGProj p.1 p.2)
  left_inv := by
    rintro ⟨P⟩
    refine Quotient.sound ⟨?_⟩
    have : Module.Free ℤ (part1 P.mod) := fgproj_part1_free P
    have : Module.Finite ℤ (part1 P.mod) := fgproj_part1_finite P
    have : Module.Free ℤ (part2 P.mod) := fgproj_part2_free P
    have : Module.Finite ℤ (part2 P.mod) := fgproj_part2_finite P
    let Q := basisFGProj (rank1 P) (rank2 P)
    have : Module.Free ℤ (part1 Q.mod) := fgproj_part1_free Q
    have : Module.Finite ℤ (part1 Q.mod) := fgproj_part1_finite Q
    have : Module.Free ℤ (part2 Q.mod) := fgproj_part2_free Q
    have : Module.Finite ℤ (part2 Q.mod) := fgproj_part2_finite Q
    obtain ⟨hr1, hr2⟩ := basisFGProj_ranks (rank1 P) (rank2 P)
    have hr1' : Module.finrank ℤ (part1 Q.mod) = Module.finrank ℤ (part1 P.mod) := hr1
    have hr2' : Module.finrank ℤ (part2 Q.mod) = Module.finrank ℤ (part2 P.mod) := hr2
    have e1 : part1 P.mod ≃ₗ[ℤ] part1 Q.mod :=
      (freeEquivFin (M := part1 P.mod)).trans
        ((LinearEquiv.funCongrLeft ℤ ℤ (finCongr hr1')).trans
          (freeEquivFin (M := part1 Q.mod)).symm)
    have e2 : part2 P.mod ≃ₗ[ℤ] part2 Q.mod :=
      (freeEquivFin (M := part2 P.mod)).trans
        ((LinearEquiv.funCongrLeft ℤ ℤ (finCongr hr2')).trans
          (freeEquivFin (M := part2 Q.mod)).symm)
    exact (equivOfParts e1 e2).symm
  right_inv := by
    rintro ⟨a, b⟩
    exact Prod.ext (basisFGProj_ranks a b).1 (basisFGProj_ranks a b).2
  map_mul' := map_mul isoToNatProdHom
  map_add' := map_add isoToNatProdHom

private def grothendieckNatProdEquiv : GrothendieckRing (ℕ × ℕ) ≃+* (ℤ × ℤ) where
  toFun := Quotient.lift
    (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ((p.1.1 : ℤ) - p.2.1, (p.1.2 : ℤ) - p.2.2))
    (by
      rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, h⟩
      dsimp only at h
      have h1 : a.1 + d.1 + e.1 = c.1 + b.1 + e.1 := congrArg Prod.fst h
      have h2 : a.2 + d.2 + e.2 = c.2 + b.2 + e.2 := congrArg Prod.snd h
      ext <;> dsimp only <;> omega)
  invFun z := GrothendieckRing.mk (z.1.toNat, z.2.toNat) ((-z.1).toNat, (-z.2).toNat)
  left_inv := by
    rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩
    refine Quotient.sound ⟨(0, 0), ?_⟩
    ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega
  right_inv := by
    rintro ⟨x, y⟩
    change ((x.toNat : ℤ) - (-x).toNat, (y.toNat : ℤ) - (-y).toNat) = (x, y)
    ext <;> dsimp only <;> omega
  map_mul' := by
    rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ ⟨⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩⟩
    change ((↑(a₁ * c₁ + b₁ * d₁) - ↑(a₁ * d₁ + b₁ * c₁) : ℤ),
        (↑(a₂ * c₂ + b₂ * d₂) - ↑(a₂ * d₂ + b₂ * c₂) : ℤ)) =
      (((a₁ : ℤ) - (b₁ : ℤ)) * ((c₁ : ℤ) - (d₁ : ℤ)),
        ((a₂ : ℤ) - (b₂ : ℤ)) * ((c₂ : ℤ) - (d₂ : ℤ)))
    ext <;> dsimp only <;> push_cast <;> ring
  map_add' := by
    rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ ⟨⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩⟩
    change ((↑(a₁ + c₁) - ↑(b₁ + d₁) : ℤ), (↑(a₂ + c₂) - ↑(b₂ + d₂) : ℤ)) =
      (((a₁ : ℤ) - (b₁ : ℤ)) + ((c₁ : ℤ) - (d₁ : ℤ)),
        ((a₂ : ℤ) - (b₂ : ℤ)) + ((c₂ : ℤ) - (d₂ : ℤ)))
    ext <;> dsimp only <;> push_cast <;> ring

private noncomputable def K0_prod_int : K0 (ℤ × ℤ) ≃+* (ℤ × ℤ) :=
  (grothendieckCongr isoEquivNatProd).trans grothendieckNatProdEquiv

private lemma iterK0_prod_int (k : ℕ) :
    Nonempty ((iterK0 k ⟨ℤ × ℤ, inferInstance⟩).carrier ≃+* (ℤ × ℤ)) := by
  induction k with
  | zero => exact ⟨RingEquiv.refl (ℤ × ℤ)⟩
  | succ k ih =>
    obtain ⟨ek⟩ := ih
    obtain ⟨ek'⟩ := K0_congr ek
    exact ⟨ek'.trans K0_prod_int⟩

end ProdInt

end OMA.P_mo_436592

open OMA.P_mo_436592 OMA.S_mo_436592 in
theorem OMA.solution : type_of% @OMA.S_mo_436592.main := by
  refine ⟨ℤ × ℤ, inferInstance, ?_, 1, one_pos, ⟨K0_prod_int⟩⟩
  intro k
  obtain ⟨ek⟩ := iterK0_prod_int k
  refine ⟨?_, ?_⟩
  · intro hsub
    have hsub' : Subsingleton (ℤ × ℤ) := ek.symm.toEquiv.subsingleton
    have hne : ((1 : ℤ), (0 : ℤ)) ≠ ((0 : ℤ), (0 : ℤ)) := by decide
    exact hne (Subsingleton.elim _ _)
  · refine ⟨fun f => ?_⟩
    let g : (ℤ × ℤ) ≃+* ℤ := ek.symm.trans f
    have hmul : g (1, 0) * g (0, 1) = 0 := by
      rw [← map_mul, show ((1 : ℤ), (0 : ℤ)) * (0, 1) = (0, 0) by ext <;> simp]
      exact map_zero g
    rcases mul_eq_zero.mp hmul with h1 | h2
    · have := g.injective (h1.trans (map_zero g).symm)
      have hne : ((1 : ℤ), (0 : ℤ)) ≠ (0, 0) := by decide
      exact hne this
    · have := g.injective (h2.trans (map_zero g).symm)
      have hne : ((0 : ℤ), (1 : ℤ)) ≠ (0, 0) := by decide
      exact hne this
