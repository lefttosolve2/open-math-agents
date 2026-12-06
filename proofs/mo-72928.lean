import OMAStatements.S_mo_72928

/-!
# Proof of MathOverflow 72928

For any group `G`, we construct the inverse additive equivalences between `AugIdeal G ⧸ augSquare G`
and `Additive (Abelianization G)`:

1. Equipping `DualAb G = ℤ × Additive (Abelianization G)` with the square-zero ring structure
   `(c₁, x₁) * (c₂, x₂) = (c₁ * c₂, c₁ • x₂ + c₂ • x₁)`, lifting `g ↦ (1, Additive.ofMul (Abelianization.of g))`
   yields a `ℤ`-algebra homomorphism `augDual G` whose first coordinate is `augmentation G` and
   whose second coordinate `fMon G` satisfies `fMon G (a * b) = augmentation G a • fMon G b +
   augmentation G b • fMon G a`. Hence `fMon G` vanishes on `augSquare G` and descends to `toAb`.
2. Since `delta G (g * h) - (delta G g + delta G h) = delta G g * delta G h ∈ augSquare G`, the map
   `g ↦ Multiplicative.ofAdd ((augSquare G).mkQ (delta G g))` lifts via `Abelianization.lift` to
   `fromAb`.
3. Comparing `x ↦ (augSquare G).mkQ ⟨x - augmentation G x • 1, _⟩` with `x ↦ fromAb (fMon x)` via
   `MonoidAlgebra.induction_linear` proves `fromAb (toAb z) = z`, while `Abelianization.hom_ext`
   proves `toAb (fromAb x) = x`.
-/

namespace OMA.S_mo_72928_proof

open OMA.S_mo_72928

private structure DualAb (G : Type) [Group G] where
  fst : ℤ
  snd : Additive (Abelianization G)

private lemma DualAb.ext {G : Type} [Group G] {x y : DualAb G}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

private instance (G : Type) [Group G] : Zero (DualAb G) := ⟨⟨0, 0⟩⟩
private instance (G : Type) [Group G] : One (DualAb G) := ⟨⟨1, 0⟩⟩
private instance (G : Type) [Group G] : Add (DualAb G) :=
  ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private instance (G : Type) [Group G] : Neg (DualAb G) :=
  ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private instance (G : Type) [Group G] : Mul (DualAb G) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩⟩
private instance (G : Type) [Group G] : SMul ℕ (DualAb G) :=
  ⟨fun n x => ⟨(n : ℤ) * x.fst, n • x.snd⟩⟩
private instance (G : Type) [Group G] : SMul ℤ (DualAb G) :=
  ⟨fun c x => ⟨c * x.fst, c • x.snd⟩⟩

private lemma dual_zero_fst {G : Type} [Group G] : (0 : DualAb G).fst = 0 := rfl
private lemma dual_zero_snd {G : Type} [Group G] : (0 : DualAb G).snd = 0 := rfl
private lemma dual_one_fst {G : Type} [Group G] : (1 : DualAb G).fst = 1 := rfl
private lemma dual_one_snd {G : Type} [Group G] : (1 : DualAb G).snd = 0 := rfl
private lemma dual_add_fst {G : Type} [Group G] (x y : DualAb G) :
    (x + y).fst = x.fst + y.fst := rfl
private lemma dual_add_snd {G : Type} [Group G] (x y : DualAb G) :
    (x + y).snd = x.snd + y.snd := rfl
private lemma dual_mul_fst {G : Type} [Group G] (x y : DualAb G) :
    (x * y).fst = x.fst * y.fst := rfl
private lemma dual_mul_snd {G : Type} [Group G] (x y : DualAb G) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := rfl
private lemma dual_smul_fst {G : Type} [Group G] (c : ℤ) (x : DualAb G) :
    (c • x).fst = c * x.fst := rfl
private lemma dual_smul_snd {G : Type} [Group G] (c : ℤ) (x : DualAb G) :
    (c • x).snd = c • x.snd := rfl

private instance instAddCommGroupDualAb (G : Type) [Group G] : AddCommGroup (DualAb G) where
  add_assoc x y z := DualAb.ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := DualAb.ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := DualAb.ext (add_zero x.fst) (add_zero x.snd)
  nsmul := (· • ·)
  nsmul_zero x := DualAb.ext (by change (0 : ℤ) * x.fst = 0; simp) (zero_nsmul x.snd)
  nsmul_succ n x := DualAb.ext
    (by change ((n + 1 : ℕ) : ℤ) * x.fst = (n : ℤ) * x.fst + x.fst; push_cast; ring)
    (by change (n + 1) • x.snd = n • x.snd + x.snd; rw [add_nsmul, one_nsmul])
  zsmul := (· • ·)
  zsmul_zero' x := DualAb.ext (zero_mul x.fst) (zero_zsmul x.snd)
  zsmul_succ' n x := DualAb.ext
    (by change ((n.succ : ℕ) : ℤ) * x.fst = (n : ℤ) * x.fst + x.fst; push_cast; ring)
    (by change ((n.succ : ℕ) : ℤ) • x.snd = (n : ℤ) • x.snd + x.snd; push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := DualAb.ext
    (by change (Int.negSucc n : ℤ) * x.fst = -(((n.succ : ℕ) : ℤ) * x.fst); rw [Int.negSucc_eq]; push_cast; ring)
    (by change (Int.negSucc n : ℤ) • x.snd = -(((n.succ : ℕ) : ℤ) • x.snd); rw [Int.negSucc_eq, Nat.cast_succ, neg_zsmul])
  neg_add_cancel x := DualAb.ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)
  add_comm x y := DualAb.ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)

private instance instRingDualAb (G : Type) [Group G] : Ring (DualAb G) where
  left_distrib x y z := DualAb.ext (mul_add x.fst y.fst z.fst) (by
    simp only [dual_mul_snd, dual_add_snd, dual_add_fst, smul_add, add_smul]
    abel)
  right_distrib x y z := DualAb.ext (add_mul x.fst y.fst z.fst) (by
    simp only [dual_mul_snd, dual_add_snd, dual_add_fst, smul_add, add_smul]
    abel)
  zero_mul x := DualAb.ext (zero_mul x.fst)
    (by simp only [dual_mul_snd, dual_zero_fst, dual_zero_snd, zero_smul, smul_zero, add_zero])
  mul_zero x := DualAb.ext (mul_zero x.fst)
    (by simp only [dual_mul_snd, dual_zero_fst, dual_zero_snd, smul_zero, zero_smul, add_zero])
  mul_assoc x y z := DualAb.ext (mul_assoc x.fst y.fst z.fst) (by
    simp only [dual_mul_snd, dual_mul_fst, smul_add, ← mul_smul]
    rw [mul_comm z.fst x.fst, mul_comm z.fst y.fst]
    abel)
  one_mul x := DualAb.ext (one_mul x.fst)
    (by simp only [dual_mul_snd, dual_one_fst, dual_one_snd, one_smul, smul_zero, add_zero])
  mul_one x := DualAb.ext (mul_one x.fst)
    (by simp only [dual_mul_snd, dual_one_fst, dual_one_snd, smul_zero, one_smul, zero_add])
  npow := npowRec
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := DualAb.ext (by change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; rfl)
    (by change (0 : Additive _) = 0 + 0; simp)
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := DualAb.ext rfl (by change (0 : Additive _) = -0; simp)

private instance instAlgebraDualAb (G : Type) [Group G] : Algebra ℤ (DualAb G) where
  algebraMap :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun a b => DualAb.ext rfl (by simp [dual_mul_snd])
      map_zero' := rfl
      map_add' := fun a b => DualAb.ext rfl (by simp [dual_add_snd]) }
  smul := (· • ·)
  commutes' c x := DualAb.ext (mul_comm c x.fst) (by simp [dual_mul_snd, add_comm])
  smul_def' c x := DualAb.ext rfl (by simp [dual_mul_snd])

private noncomputable def dualLiftHom (G : Type) [Group G] : G →* DualAb G where
  toFun g := ⟨1, Additive.ofMul (Abelianization.of g)⟩
  map_one' := DualAb.ext rfl (by simp [dual_one_snd])
  map_mul' g h := DualAb.ext (by simp [dual_mul_fst]) (by simp [dual_mul_snd, add_comm])

private noncomputable def augDual (G : Type) [Group G] :
    MonoidAlgebra ℤ G →ₐ[ℤ] DualAb G :=
  MonoidAlgebra.lift ℤ (DualAb G) G (dualLiftHom G)

private noncomputable def fMon (G : Type) [Group G] :
    MonoidAlgebra ℤ G →ₗ[ℤ] Additive (Abelianization G) where
  toFun a := (augDual G a).snd
  map_add' a b := by
    rw [map_add]
    rfl
  map_smul' c a := by
    rw [map_smul]
    rfl

private lemma augDual_fst (G : Type) [Group G] (a : MonoidAlgebra ℤ G) :
    (augDual G a).fst = augmentation G a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [dual_zero_fst]
  | add x y hx hy =>
    rw [map_add, dual_add_fst, hx, hy, map_add]
  | single g c =>
    have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.of ℤ G g := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, dual_smul_fst, smul_eq_mul]
    have h1 : (augDual G (MonoidAlgebra.of ℤ G g)).fst = 1 := by
      rw [augDual, MonoidAlgebra.lift_of]
      rfl
    have h2 : augmentation G (MonoidAlgebra.of ℤ G g) = 1 := by simp [augmentation]
    rw [h1, h2]

private lemma fMon_of (G : Type) [Group G] (g : G) :
    fMon G (MonoidAlgebra.of ℤ G g) = Additive.ofMul (Abelianization.of g) := by
  simp [fMon, augDual, dualLiftHom]

private lemma fMon_one (G : Type) [Group G] : fMon G 1 = 0 := by
  change (augDual G 1).snd = 0
  rw [map_one]
  rfl

private lemma fMon_mul (G : Type) [Group G] (a b : MonoidAlgebra ℤ G) :
    fMon G (a * b) = augmentation G a • fMon G b + augmentation G b • fMon G a := by
  change (augDual G (a * b)).snd = _
  rw [map_mul]
  change (augDual G a).fst • (augDual G b).snd + (augDual G b).fst • (augDual G a).snd = _
  rw [augDual_fst, augDual_fst]
  rfl

private noncomputable def toAb (G : Type) [Group G] :
    (AugIdeal G ⧸ augSquare G) →+ Additive (Abelianization G) :=
  let φ : AugIdeal G →ₗ[ℤ] Additive (Abelianization G) :=
    (fMon G).comp (AugIdeal G).subtype
  have hker : augSquare G ≤ LinearMap.ker φ := by
    rw [augSquare, Submodule.span_le]
    rintro z ⟨a, b, hz⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change fMon G (z : MonoidAlgebra ℤ G) = 0
    rw [hz, fMon_mul]
    have ha : augmentation G (a : MonoidAlgebra ℤ G) = 0 := a.2
    have hb : augmentation G (b : MonoidAlgebra ℤ G) = 0 := b.2
    rw [ha, hb, zero_smul, zero_smul, add_zero]
  ((augSquare G).liftQ φ hker).toAddMonoidHom

private lemma toAb_delta (G : Type) [Group G] (g : G) :
    toAb G ((augSquare G).mkQ (delta G g)) = Additive.ofMul (Abelianization.of g) := by
  change fMon G (delta G g : MonoidAlgebra ℤ G) = Additive.ofMul (Abelianization.of g)
  change fMon G (MonoidAlgebra.of ℤ G g - 1) = Additive.ofMul (Abelianization.of g)
  rw [map_sub, fMon_of, fMon_one, sub_zero]

private noncomputable def toMulHom (G : Type) [Group G] :
    G →* Multiplicative (AugIdeal G ⧸ augSquare G) where
  toFun g := Multiplicative.ofAdd ((augSquare G).mkQ (delta G g))
  map_one' := by
    have h1 : delta G (1 : G) = 0 := by
      apply Subtype.ext
      change MonoidAlgebra.of ℤ G 1 - 1 = 0
      rw [map_one, sub_self]
    rw [h1, map_zero]
    rfl
  map_mul' g h := by
    change Multiplicative.ofAdd ((augSquare G).mkQ (delta G (g * h))) =
      Multiplicative.ofAdd ((augSquare G).mkQ (delta G g) + (augSquare G).mkQ (delta G h))
    rw [← map_add]
    congr 1
    simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hdiff : ((delta G (g * h) - (delta G g + delta G h) : AugIdeal G) : MonoidAlgebra ℤ G) =
        (delta G g : MonoidAlgebra ℤ G) * (delta G h : MonoidAlgebra ℤ G) := by
      simp only [Submodule.coe_sub, Submodule.coe_add, delta, map_mul]
      noncomm_ring
    exact Submodule.subset_span ⟨delta G g, delta G h, hdiff⟩

private noncomputable def fromAb (G : Type) [Group G] :
    Additive (Abelianization G) →+ (AugIdeal G ⧸ augSquare G) where
  toFun x := Multiplicative.toAdd (Abelianization.lift (toMulHom G) x.toMul)
  map_zero' := by simp
  map_add' _ _ := by simp

private lemma fromAb_of (G : Type) [Group G] (g : G) :
    fromAb G (Additive.ofMul (Abelianization.of g)) = (augSquare G).mkQ (delta G g) := by
  simp [fromAb, toMulHom]

private lemma fromAb_fMon_eq (G : Type) [Group G] (x : MonoidAlgebra ℤ G) :
    fromAb G (fMon G x) = (augSquare G).mkQ
      ⟨x - augmentation G x • (1 : MonoidAlgebra ℤ G), by
        rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, map_smul, map_one,
          smul_eq_mul, mul_one, sub_self]⟩ := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero, zero_smul, sub_zero]
    have h0 : (⟨0, by simp⟩ : AugIdeal G) = 0 := rfl
    rw [h0, map_zero]
  | add x y hx hy =>
    have hsum : (⟨(x + y) - augmentation G (x + y) • (1 : MonoidAlgebra ℤ G), by
        rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, map_smul, map_one,
          smul_eq_mul, mul_one, sub_self]⟩ : AugIdeal G) =
        ⟨x - augmentation G x • 1, by
          rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, map_smul, map_one,
            smul_eq_mul, mul_one, sub_self]⟩ +
        ⟨y - augmentation G y • 1, by
          rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, map_smul, map_one,
            smul_eq_mul, mul_one, sub_self]⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add, map_add, add_smul]
      abel
    rw [map_add, map_add, hx, hy, ← map_add, hsum]
  | single g c =>
    have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.of ℤ G g := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have haug : augmentation G (MonoidAlgebra.single g c) = c := by
      rw [hs, map_smul]
      simp [augmentation]
    have hsmul : (⟨MonoidAlgebra.single g c - augmentation G (MonoidAlgebra.single g c) •
        (1 : MonoidAlgebra ℤ G), by
          rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, map_smul, map_one,
            smul_eq_mul, mul_one, sub_self]⟩ : AugIdeal G) = c • delta G g := by
      apply Subtype.ext
      dsimp only
      rw [haug, hs]
      simp [delta, smul_sub]
    rw [hsmul, map_zsmul, hs, map_smul, fMon_of, map_zsmul, fromAb_of]

private lemma main_proof : type_of% @OMA.S_mo_72928.main := by
  intro G _
  refine ⟨{
    toFun := toAb G
    invFun := fromAb G
    left_inv := ?_
    right_inv := ?_
    map_add' := map_add (toAb G) }, toAb_delta G⟩
  · intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨a, rfl⟩
    change fromAb G (toAb G ((augSquare G).mkQ a)) = (augSquare G).mkQ a
    have hto : toAb G ((augSquare G).mkQ a) = fMon G (a : MonoidAlgebra ℤ G) := rfl
    rw [hto, fromAb_fMon_eq]
    have ha : (⟨(a : MonoidAlgebra ℤ G) - augmentation G (a : MonoidAlgebra ℤ G) • 1, by
        rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, map_smul, map_one,
          smul_eq_mul, mul_one, sub_self]⟩ : AugIdeal G) = a := by
      apply Subtype.ext
      dsimp only
      have ha0 : augmentation G (a : MonoidAlgebra ℤ G) = 0 := a.2
      rw [ha0, zero_smul, sub_zero]
    rw [ha]
  · intro x
    let F : Abelianization G →* Abelianization G :=
      { toFun := fun y => (toAb G (fromAb G (Additive.ofMul y))).toMul
        map_one' := by simp
        map_mul' := fun y₁ y₂ => by simp }
    have hF : F = MonoidHom.id (Abelianization G) := by
      apply Abelianization.hom_ext
      ext g
      change (toAb G (fromAb G (Additive.ofMul (Abelianization.of g)))).toMul =
        Abelianization.of g
      rw [fromAb_of, toAb_delta]
      rfl
    have hx := congrArg (fun φ : Abelianization G →* Abelianization G =>
      Additive.ofMul (φ x.toMul)) hF
    simpa [F] using hx

end OMA.S_mo_72928_proof

open OMA.S_mo_72928_proof in
theorem OMA.solution : type_of% @OMA.S_mo_72928.main := main_proof
