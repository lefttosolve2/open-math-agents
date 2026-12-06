import OMAStatements.S_mo_370077

namespace OMA.P_mo_370077

open CategoryTheory OMA.S_mo_370077

private lemma liePseudoalgebraHom_ext {k : Type} [CommRing k] {P Q : LiePseudoalgebra k}
    {f g : LiePseudoalgebraHom P Q} (h₁ : f.base = g.base)
    (h₂ : ∀ x, f.map x = g.map x) : f = g := by
  cases f with
  | mk b₁ m₁ ml₁ ac₁ =>
    cases g with
    | mk b₂ m₂ ml₂ ac₂ =>
      dsimp only at h₁ h₂
      subst h₁
      have hm : m₁ = m₂ := LinearMap.ext h₂
      subst hm
      rfl

section Counterexamples

private structure ZeroVec (k : Type) : Type where
  unit : Unit := ()

private lemma zeroVec_subsingleton (k : Type) (x y : ZeroVec k) : x = y := by
  cases x; cases y; rfl

private instance (k : Type) : Bracket (ZeroVec k) (ZeroVec k) := ⟨fun _ _ => ⟨()⟩⟩

private instance (k : Type) : LieRing (ZeroVec k) where
  add _ _ := ⟨()⟩
  add_assoc _ _ _ := zeroVec_subsingleton k _ _
  zero := ⟨()⟩
  zero_add _ := zeroVec_subsingleton k _ _
  add_zero _ := zeroVec_subsingleton k _ _
  nsmul _ _ := ⟨()⟩
  nsmul_zero := fun _ => zeroVec_subsingleton k _ _
  nsmul_succ := fun _ _ => zeroVec_subsingleton k _ _
  neg _ := ⟨()⟩
  zsmul _ _ := ⟨()⟩
  zsmul_zero' := fun _ => zeroVec_subsingleton k _ _
  zsmul_succ' := fun _ _ => zeroVec_subsingleton k _ _
  zsmul_neg' := fun _ _ => zeroVec_subsingleton k _ _
  neg_add_cancel _ := zeroVec_subsingleton k _ _
  add_comm _ _ := zeroVec_subsingleton k _ _
  add_lie _ _ _ := zeroVec_subsingleton k _ _
  lie_add _ _ _ := zeroVec_subsingleton k _ _
  lie_self _ := zeroVec_subsingleton k _ _
  leibniz_lie _ _ _ := zeroVec_subsingleton k _ _

private instance {k : Type} [CommRing k] : LieAlgebra k (ZeroVec k) where
  smul _ _ := ⟨()⟩
  one_smul _ := zeroVec_subsingleton k _ _
  mul_smul _ _ _ := zeroVec_subsingleton k _ _
  smul_zero _ := zeroVec_subsingleton k _ _
  smul_add _ _ _ := zeroVec_subsingleton k _ _
  add_smul _ _ _ := zeroVec_subsingleton k _ _
  zero_smul _ := zeroVec_subsingleton k _ _
  lie_smul _ _ _ := zeroVec_subsingleton k _ _

private abbrev zeroPs (k : Type) [CommRing k] : LiePseudoalgebra k where
  A := k
  g := ZeroVec k
  commRingA := inferInstance
  algebraA := inferInstance
  lieRingG := inferInstance
  lieAlgebraG := inferInstance
  moduleAG := inferInstance
  isScalarTower := inferInstance
  anchor := 0
  anchor_lie _ _ := by simp
  leibniz _ _ _ := zeroVec_subsingleton k _ _

private structure ConstVec (k : Type) : Type where
  val : k

private instance {k : Type} [CommRing k] : Bracket (ConstVec k) (ConstVec k) := ⟨fun _ _ => ⟨0⟩⟩

private instance {k : Type} [CommRing k] : LieRing (ConstVec k) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg ConstVec.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add x := congrArg ConstVec.mk (zero_add _)
  add_zero x := congrArg ConstVec.mk (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg ConstVec.mk (zero_nsmul _)
  nsmul_succ n x := congrArg ConstVec.mk (succ_nsmul _ _)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg ConstVec.mk (zero_zsmul _)
  zsmul_succ' n x := congrArg ConstVec.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg ConstVec.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg ConstVec.mk (neg_add_cancel _)
  add_comm x y := congrArg ConstVec.mk (add_comm _ _)
  add_lie _ _ _ := congrArg ConstVec.mk (add_zero _).symm
  lie_add _ _ _ := congrArg ConstVec.mk (add_zero _).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := congrArg ConstVec.mk (add_zero _).symm

private instance {k : Type} [CommRing k] : LieAlgebra k (ConstVec k) where
  smul r x := ⟨r * x.val⟩
  one_smul x := congrArg ConstVec.mk (one_mul _)
  mul_smul r s x := congrArg ConstVec.mk (mul_assoc _ _ _)
  smul_zero r := congrArg ConstVec.mk (mul_zero _)
  smul_add r x y := congrArg ConstVec.mk (mul_add _ _ _)
  add_smul r s x := congrArg ConstVec.mk (add_mul _ _ _)
  zero_smul x := congrArg ConstVec.mk (zero_mul _)
  lie_smul r x y := congrArg ConstVec.mk (by
    change (0 : k) = r * 0
    exact (mul_zero r).symm)

private abbrev constPs (k : Type) [CommRing k] : LiePseudoalgebra k where
  A := k
  g := ConstVec k
  commRingA := inferInstance
  algebraA := inferInstance
  lieRingG := inferInstance
  lieAlgebraG := inferInstance
  moduleAG := inferInstance
  isScalarTower := inferInstance
  anchor := 0
  anchor_lie _ _ := by simp
  leibniz _ _ _ := congrArg ConstVec.mk (by
    change (0 : k) = _ * 0 + (0 : k) * _
    simp)

private structure PolyVec (k : Type) [CommRing k] (m : Polynomial k) : Type where
  val : Polynomial k

private noncomputable instance {k : Type} [CommRing k] (m : Polynomial k) :
    Bracket (PolyVec k m) (PolyVec k m) where
  bracket x y := ⟨m * (x.val * Polynomial.derivative y.val - y.val * Polynomial.derivative x.val)⟩

private noncomputable instance {k : Type} [CommRing k] (m : Polynomial k) :
    LieRing (PolyVec k m) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg PolyVec.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add x := congrArg PolyVec.mk (zero_add _)
  add_zero x := congrArg PolyVec.mk (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg PolyVec.mk (zero_nsmul _)
  nsmul_succ n x := congrArg PolyVec.mk (succ_nsmul _ _)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg PolyVec.mk (zero_zsmul _)
  zsmul_succ' n x := congrArg PolyVec.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg PolyVec.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg PolyVec.mk (neg_add_cancel _)
  add_comm x y := congrArg PolyVec.mk (add_comm _ _)
  add_lie x y z := congrArg PolyVec.mk (by
    change m * ((x.val + y.val) * Polynomial.derivative z.val -
        z.val * Polynomial.derivative (x.val + y.val)) =
      m * (x.val * Polynomial.derivative z.val - z.val * Polynomial.derivative x.val) +
        m * (y.val * Polynomial.derivative z.val - z.val * Polynomial.derivative y.val)
    rw [Polynomial.derivative_add]
    ring)
  lie_add x y z := congrArg PolyVec.mk (by
    change m * (x.val * Polynomial.derivative (y.val + z.val) -
        (y.val + z.val) * Polynomial.derivative x.val) =
      m * (x.val * Polynomial.derivative y.val - y.val * Polynomial.derivative x.val) +
        m * (x.val * Polynomial.derivative z.val - z.val * Polynomial.derivative x.val)
    rw [Polynomial.derivative_add]
    ring)
  lie_self x := congrArg PolyVec.mk (by rw [sub_self, mul_zero])
  leibniz_lie x y z := congrArg PolyVec.mk (by
    change m * (x.val * Polynomial.derivative
        (m * (y.val * Polynomial.derivative z.val - z.val * Polynomial.derivative y.val)) -
        m * (y.val * Polynomial.derivative z.val - z.val * Polynomial.derivative y.val) *
          Polynomial.derivative x.val) =
      m * (m * (x.val * Polynomial.derivative y.val - y.val * Polynomial.derivative x.val) *
          Polynomial.derivative z.val -
        z.val * Polynomial.derivative
          (m * (x.val * Polynomial.derivative y.val - y.val * Polynomial.derivative x.val))) +
      m * (y.val * Polynomial.derivative
          (m * (x.val * Polynomial.derivative z.val - z.val * Polynomial.derivative x.val)) -
        m * (x.val * Polynomial.derivative z.val - z.val * Polynomial.derivative x.val) *
          Polynomial.derivative y.val)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub]
    ring)

private noncomputable instance {k : Type} [CommRing k] (m : Polynomial k) :
    LieAlgebra k (PolyVec k m) where
  smul c x := ⟨Polynomial.C c * x.val⟩
  one_smul x := congrArg PolyVec.mk (by simp)
  mul_smul c₁ c₂ x := congrArg PolyVec.mk (by
    change Polynomial.C (c₁ * c₂) * x.val = Polynomial.C c₁ * (Polynomial.C c₂ * x.val)
    simp [map_mul, mul_assoc])
  smul_zero c := congrArg PolyVec.mk (by
    change Polynomial.C c * (0 : Polynomial k) = 0
    simp)
  smul_add c x y := congrArg PolyVec.mk (by
    change Polynomial.C c * (x.val + y.val) = Polynomial.C c * x.val + Polynomial.C c * y.val
    simp [mul_add])
  add_smul c₁ c₂ x := congrArg PolyVec.mk (by
    change Polynomial.C (c₁ + c₂) * x.val = Polynomial.C c₁ * x.val + Polynomial.C c₂ * x.val
    simp [add_mul])
  zero_smul x := congrArg PolyVec.mk (by simp)
  lie_smul c x y := congrArg PolyVec.mk (by
    change m * (x.val * Polynomial.derivative (Polynomial.C c * y.val) -
        (Polynomial.C c * y.val) * Polynomial.derivative x.val) =
      Polynomial.C c * (m * (x.val * Polynomial.derivative y.val - y.val * Polynomial.derivative x.val))
    rw [Polynomial.derivative_C_mul]
    ring)

private noncomputable instance {k : Type} [CommRing k] (m : Polynomial k) :
    Module (Polynomial k) (PolyVec k m) where
  smul a x := ⟨a * x.val⟩
  one_smul _ := congrArg PolyVec.mk (one_mul _)
  mul_smul _ _ _ := congrArg PolyVec.mk (mul_assoc _ _ _)
  smul_zero _ := congrArg PolyVec.mk (mul_zero _)
  smul_add _ _ _ := congrArg PolyVec.mk (mul_add _ _ _)
  add_smul _ _ _ := congrArg PolyVec.mk (add_mul _ _ _)
  zero_smul _ := congrArg PolyVec.mk (zero_mul _)

private noncomputable instance {k : Type} [CommRing k] (m : Polynomial k) :
    IsScalarTower k (Polynomial k) (PolyVec k m) where
  smul_assoc c a x := congrArg PolyVec.mk (by
    change (c • a) * x.val = Polynomial.C c * (a * x.val)
    rw [Algebra.smul_def, Polynomial.algebraMap_eq]
    ring)

private noncomputable def polyDerAnchor {k : Type} [CommRing k] (m : Polynomial k) :
    PolyVec k m →ₗ[Polynomial k] Derivation k (Polynomial k) (Polynomial k) where
  toFun x :=
    { toFun := fun q => m * x.val * Polynomial.derivative q
      map_add' := fun q₁ q₂ => by simp only [Polynomial.derivative_add]; ring
      map_smul' := fun c q => by
        simp only [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.derivative_C_mul,
          RingHom.id_apply]
        ring
      map_one_eq_zero' := by simp
      leibniz' := fun q₁ q₂ => by
        change m * x.val * Polynomial.derivative (q₁ * q₂) =
          q₁ * (m * x.val * Polynomial.derivative q₂) +
            q₂ * (m * x.val * Polynomial.derivative q₁)
        rw [Polynomial.derivative_mul]
        ring }
  map_add' x y := by
    refine Derivation.ext fun q => ?_
    change m * (x.val + y.val) * Polynomial.derivative q =
      m * x.val * Polynomial.derivative q + m * y.val * Polynomial.derivative q
    ring
  map_smul' a x := by
    refine Derivation.ext fun q => ?_
    change m * (a * x.val) * Polynomial.derivative q =
      a * (m * x.val * Polynomial.derivative q)
    ring

private noncomputable abbrev polyPs (k : Type) [CommRing k] (m : Polynomial k) :
    LiePseudoalgebra k where
  A := Polynomial k
  g := PolyVec k m
  commRingA := inferInstance
  algebraA := inferInstance
  lieRingG := inferInstance
  lieAlgebraG := inferInstance
  moduleAG := inferInstance
  isScalarTower := inferInstance
  anchor := polyDerAnchor m
  anchor_lie x y := by
    refine Derivation.ext fun q => ?_
    rw [Derivation.commutator_apply]
    change m * (m * (x.val * y.val.derivative - y.val * x.val.derivative)) * q.derivative =
      m * x.val * (m * y.val * q.derivative).derivative -
        m * y.val * (m * x.val * q.derivative).derivative
    simp only [Polynomial.derivative_mul]
    ring
  leibniz x y a := congrArg PolyVec.mk (by
    change m * (x.val * (a * y.val).derivative - (a * y.val) * x.val.derivative) =
      a * (m * (x.val * y.val.derivative - y.val * x.val.derivative)) +
        (m * x.val * a.derivative) * y.val
    rw [Polynomial.derivative_mul]
    ring)

private lemma not_isOpfibration (k : Type) [CommRing k] [Nontrivial k] :
    ¬ IsOpfibration (forget k) := by
  intro hop
  let φ : (forget k).obj (polyPs k 1) ⟶ CommAlgCat.of k k :=
    CommAlgCat.ofHom (Polynomial.aeval (0 : k))
  obtain ⟨Y, e, u, hu, _⟩ := hop φ
  have hbase : u.base = (φ ≫ e.hom).hom := congrArg CommAlgCat.Hom.hom hu
  have hcompat := u.anchor_compat ⟨1⟩ Polynomial.X
  have hL : (polyPs k 1).anchor ⟨1⟩ Polynomial.X = 1 := by
    change (1 : Polynomial k) * (1 : Polynomial k) * Polynomial.derivative Polynomial.X = 1
    simp
  have hX : u.base Polynomial.X = 0 := by
    rw [hbase]
    change e.hom.hom (Polynomial.aeval (0 : k) Polynomial.X) = 0
    simp
  rw [hL, map_one, hX, map_zero] at hcompat
  have h10 : (1 : k) = 0 := by
    calc (1 : k) = e.inv.hom (1 : Y.A) := (map_one e.inv.hom).symm
      _ = e.inv.hom (0 : Y.A) := congrArg e.inv.hom hcompat
      _ = 0 := map_zero e.inv.hom
  exact one_ne_zero h10

private lemma algHom_id_k {k : Type} [CommRing k] (f : k →ₐ[k] k) : f = AlgHom.id k k :=
  AlgHom.ext fun x => by
    rw [← mul_one x, ← smul_eq_mul, map_smul, map_one, smul_eq_mul, mul_one]
    rfl

private def zeroHom {k : Type} [CommRing k] (P Q : LiePseudoalgebra k)
    (base : P.A →ₐ[k] Q.A) (h : ∀ ξ a, base (P.anchor ξ a) = 0) : P ⟶ Q where
  base := base
  map := 0
  map_lie := fun _ _ => by simp only [LinearMap.zero_apply, lie_zero]
  anchor_compat := fun ξ a => by
    simp only [LinearMap.zero_apply, map_zero, Derivation.coe_zero, Pi.zero_apply]
    exact h ξ a

private lemma not_isFibration (k : Type) [CommRing k] [Nontrivial k] :
    ¬ IsFibration (forget k) := by
  intro hfib
  let φ : CommAlgCat.of k (Polynomial k) ⟶ (forget k).obj (zeroPs k) :=
    CommAlgCat.ofHom (Polynomial.aeval (0 : k))
  obtain ⟨X, e, u, hu, hcart⟩ := hfib φ
  have hX_sub : ∀ ξ : X.g, ξ = 0 := by
    intro ξ
    let iA : (constPs k).A →ₐ[k] X.A := Algebra.ofId k X.A
    let w₁ : constPs k ⟶ X := zeroHom (constPs k) X iA (fun _ _ => by
      change iA 0 = 0; exact map_zero iA)
    let w₂ : constPs k ⟶ X :=
      { base := iA
        map :=
          { toFun := fun c => c.val • ξ
            map_add' := fun c₁ c₂ => by
              cases c₁ with | mk a₁ => cases c₂ with | mk a₂ =>
              exact add_smul a₁ a₂ ξ
            map_smul' := fun r c => by
              change (r * c.val) • ξ = (iA r) • (c.val • ξ)
              rw [mul_smul]
              exact (algebraMap_smul X.A r (c.val • ξ)).symm }
        map_lie := fun c₁ c₂ => by
          change (0 : k) • ξ = ⁅c₁.val • ξ, c₂.val • ξ⁆
          rw [zero_smul, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
        anchor_compat := fun c r => by
          change iA 0 = X.anchor (c.val • ξ) (iA r)
          rw [map_zero, ← algebraMap_smul X.A c.val ξ, X.anchor.map_smul]
          change 0 = (algebraMap k X.A c.val) • X.anchor ξ (algebraMap k X.A r)
          rw [Derivation.map_algebraMap, smul_zero] }
    let v : constPs k ⟶ zeroPs k := zeroHom (constPs k) (zeroPs k) (AlgHom.id k k) (fun _ _ => rfl)
    have hv_eq : (forget k).map v = CommAlgCat.ofHom iA ≫ (forget k).map u := by
      apply CommAlgCat.hom_ext
      exact (algHom_id_k _).trans (algHom_id_k _).symm
    obtain ⟨w₀, _, hw₀_uniq⟩ := hcart v (CommAlgCat.ofHom iA) hv_eq
    have hw₁ : w₁ = w₀ := hw₀_uniq w₁ ⟨rfl, liePseudoalgebraHom_ext (algHom_id_k _) (fun _ => zeroVec_subsingleton k _ _)⟩
    have hw₂ : w₂ = w₀ := hw₀_uniq w₂ ⟨rfl, liePseudoalgebraHom_ext (algHom_id_k _) (fun _ => zeroVec_subsingleton k _ _)⟩
    have heq := congrArg (fun (f : constPs k ⟶ X) => f.map ⟨1⟩) (hw₁.trans hw₂.symm)
    change (0 : X.g) = (1 : k) • ξ at heq
    rw [one_smul] at heq
    exact heq.symm
  let Z := polyPs k Polynomial.X
  let v' : Z ⟶ zeroPs k := zeroHom Z (zeroPs k) (Polynomial.aeval (0 : k)) (fun ξ a => by
    change Polynomial.aeval (0 : k) (Polynomial.X * ξ.val * Polynomial.derivative a) = 0
    simp)
  have hv'_eq : (forget k).map v' = e.inv ≫ (forget k).map u := by
    rw [hu, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rfl
  obtain ⟨w, hw, _⟩ := hcart v' e.inv hv'_eq
  have hw_hom : w.base = e.inv.hom := congrArg CommAlgCat.Hom.hom hw.1
  have hcompat := w.anchor_compat ⟨1⟩ Polynomial.X
  have hL : Z.anchor ⟨1⟩ Polynomial.X = Polynomial.X := by
    change Polynomial.X * (1 : Polynomial k) * Polynomial.derivative Polynomial.X = Polynomial.X
    simp
  have hR : w.map ⟨1⟩ = 0 := hX_sub _
  rw [hL, hR, map_zero, Derivation.coe_zero, Pi.zero_apply, hw_hom] at hcompat
  have hX0 : Polynomial.X = (0 : Polynomial k) := by
    calc Polynomial.X = e.hom.hom (e.inv.hom Polynomial.X) := by
          have := congrArg (fun (f : CommAlgCat.of k (Polynomial k) ⟶ CommAlgCat.of k (Polynomial k)) => f.hom Polynomial.X) e.inv_hom_id
          simp only [CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply,
            CommAlgCat.hom_id, AlgHom.coe_id, id_eq] at this
          exact this.symm
      _ = e.hom.hom 0 := congrArg e.hom.hom hcompat
      _ = 0 := map_zero e.hom.hom
  exact Polynomial.X_ne_zero hX0

end Counterexamples

end OMA.P_mo_370077

theorem OMA.solution : type_of% @OMA.S_mo_370077.main := fun k _ _ =>
  ⟨OMA.P_mo_370077.not_isFibration k, OMA.P_mo_370077.not_isOpfibration k⟩
