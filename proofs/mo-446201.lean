import OMAStatements.S_mo_446201

/-!
# Proof of mo-446201

We establish all three claims over an arbitrary field `k`:
1. Every smooth affine `k`-superscheme `SSpec A` has smooth bosonic reduction
   `A_bos = A₀ / A₁²`: finite presentation descends from `A₀` via Noetherianity of `k`, and
   formal smoothness of `A_bos` follows from formal smoothness of `A` tested against purely even
   square-zero thickenings `R → R ⧸ I`.
2. The affine superplane `𝔸^{0|2}_k = SSpec(k[θ₁, θ₂])` is smooth over `k`, yet its even part
   `A₀ ≅ k[ε] / (ε²)` (`DualNumber k`) fails formal smoothness against `k[t] / (t³) → k[t] / (t²)`.
3. The finite-type affine superscheme `SSpec(k[x, θ] / (x θ))` has both even part `A₀ = k[x]` and
   bosonic reduction `A_bos ≅ k[x]` smooth over `k`, yet fails formal smoothness against the
   square-zero thickening `k[t]/(t²) ⊕ (k[t]/(t²))·η → k[t]/(t²) ⊕ k·η` via `x ↦ t, θ ↦ η`.
-/

namespace OMA.S_mo_446201.Proof

open OMA.S_mo_446201

section BosonicSmooth

private abbrev purelyEven (k : Type) [CommRing k] (R : Type) [CommRing R] [Algebra k R] :
    SuperCommAlg k where
  Even := R
  Odd := PUnit
  oddMul := 0
  oddMul_self _ := rfl
  oddMul_symm _ _ := by simp [LinearMap.zero_apply]
  oddMul_assoc _ _ _ := by simp [LinearMap.zero_apply]

private lemma bosonic_smooth_of_smooth (k : Type) [Field k] (A : SuperCommAlg k)
    (hA : IsSmoothSuper k A) : Algebra.Smooth k A.BosonicReduction := by
  have hft_even : Algebra.FiniteType k A.Even := hA.1.1
  have hft_bos : Algebra.FiniteType k A.BosonicReduction :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k A.oddSqIdeal)
      (Ideal.Quotient.mkₐ_surjective k A.oddSqIdeal)
  have hfp_bos : Algebra.FinitePresentation k A.BosonicReduction :=
    (Algebra.FinitePresentation.of_finiteType (R := k) (A := A.BosonicReduction)).mp hft_bos
  have hfs_bos : Algebra.FormallySmooth k A.BosonicReduction := by
    rw [Algebra.FormallySmooth.iff_comp_surjective]
    intro R _ _ I hI f
    let B := purelyEven k R
    let C := purelyEven k (R ⧸ I)
    let π : SuperAlgHom k B C :=
      { toEven := Ideal.Quotient.mkₐ k I
        toOdd := 0
        map_smul_odd := fun _ _ => rfl
        map_oddMul := fun _ _ => by simp [B, C, purelyEven, LinearMap.zero_apply] }
    have hπ : π.IsSqZeroSurj := by
      refine ⟨Ideal.Quotient.mkₐ_surjective k I, fun _ => ⟨PUnit.unit, rfl⟩, ?_, ?_, ?_⟩
      · intro x y hx hy
        have hx' : x ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hx
        have hy' : y ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hy
        have hxy : x * y ∈ I ^ 2 := by
          rw [sq]
          exact Ideal.mul_mem_mul hx' hy'
        rw [hI] at hxy
        exact Ideal.mem_bot.mp hxy
      · intro _ _ _ _
        rfl
      · intro _ _ _ _
        rfl
    let f_super : SuperAlgHom k A C :=
      { toEven := f.comp (Ideal.Quotient.mkₐ k A.oddSqIdeal)
        toOdd := 0
        map_smul_odd := fun _ _ => rfl
        map_oddMul := fun x y => by
          change f (Ideal.Quotient.mk A.oddSqIdeal (A.oddMul x y)) = 0
          have hmem : A.oddMul x y ∈ A.oddSqIdeal :=
            Ideal.subset_span ⟨(x, y), rfl⟩
          have hzero : Ideal.Quotient.mk A.oddSqIdeal (A.oddMul x y) = 0 :=
            (Submodule.Quotient.mk_eq_zero A.oddSqIdeal).mpr hmem
          rw [hzero, map_zero] }
    obtain ⟨g, hge, _⟩ := hA.2 B C π hπ f_super
    have hker : ∀ a ∈ A.oddSqIdeal, g.toEven a = 0 := by
      intro a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨⟨x, y⟩, rfl⟩
        have := g.map_oddMul x y
        simpa [B, purelyEven, LinearMap.zero_apply] using this
      · exact map_zero g.toEven
      · intro x y _ _ hx hy
        rw [map_add, hx, hy, add_zero]
      · intro r x _ hx
        change g.toEven (r * x) = 0
        rw [map_mul, hx, mul_zero]
    refine ⟨Ideal.Quotient.liftₐ A.oddSqIdeal g.toEven hker, ?_⟩
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k A.oddSqIdeal x
    exact hge a
  exact ⟨hfs_bos, hfp_bos⟩

end BosonicSmooth

section SmoothNonSmoothEven

/-- Truncated polynomial ring `k[t]/(t³)` used to refute smoothness of `DualNumber k`. -/
private structure TruncPoly3 (k : Type) where
  c0 : k
  c1 : k
  c2 : k

private lemma TruncPoly3.ext {k : Type} {a b : TruncPoly3 k}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; simp only at h0 h1 h2; subst h0; subst h1; subst h2; rfl

private instance (k : Type) [CommRing k] : Zero (TruncPoly3 k) := ⟨⟨0, 0, 0⟩⟩
private instance (k : Type) [CommRing k] : One (TruncPoly3 k) := ⟨⟨1, 0, 0⟩⟩
private instance (k : Type) [CommRing k] : Add (TruncPoly3 k) :=
  ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
private instance (k : Type) [CommRing k] : Neg (TruncPoly3 k) :=
  ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
private instance (k : Type) [CommRing k] : Sub (TruncPoly3 k) :=
  ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
private instance (k : Type) [CommRing k] : Mul (TruncPoly3 k) :=
  ⟨fun a b => ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0,
    a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩

private instance (k : Type) [CommRing k] : CommRing (TruncPoly3 k) where
  add_assoc _ _ _ := TruncPoly3.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := TruncPoly3.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := TruncPoly3.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ :=
    TruncPoly3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := TruncPoly3.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := TruncPoly3.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul_assoc a b c := by
    apply TruncPoly3.ext
    · change a.c0 * b.c0 * c.c0 = a.c0 * (b.c0 * c.c0); ring
    · change a.c0 * b.c0 * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring
    · change a.c0 * b.c0 * c.c2 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c1 +
        (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) +
        a.c1 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c2 * (b.c0 * c.c0); ring
  one_mul a := by
    apply TruncPoly3.ext
    · change 1 * a.c0 = a.c0; ring
    · change 1 * a.c1 + 0 * a.c0 = a.c1; ring
    · change 1 * a.c2 + 0 * a.c1 + 0 * a.c0 = a.c2; ring
  mul_one a := by
    apply TruncPoly3.ext
    · change a.c0 * 1 = a.c0; ring
    · change a.c0 * 0 + a.c1 * 1 = a.c1; ring
    · change a.c0 * 0 + a.c1 * 0 + a.c2 * 1 = a.c2; ring
  left_distrib a b c := by
    apply TruncPoly3.ext
    · change a.c0 * (b.c0 + c.c0) = a.c0 * b.c0 + a.c0 * c.c0; ring
    · change a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring
    · change a.c0 * (b.c2 + c.c2) + a.c1 * (b.c1 + c.c1) + a.c2 * (b.c0 + c.c0) =
        (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) +
        (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0); ring
  right_distrib a b c := by
    apply TruncPoly3.ext
    · change (a.c0 + b.c0) * c.c0 = a.c0 * c.c0 + b.c0 * c.c0; ring
    · change (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring
    · change (a.c0 + b.c0) * c.c2 + (a.c1 + b.c1) * c.c1 + (a.c2 + b.c2) * c.c0 =
        (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0) +
        (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0); ring
  zero_mul a := by
    apply TruncPoly3.ext
    · change 0 * a.c0 = 0; ring
    · change 0 * a.c1 + 0 * a.c0 = 0; ring
    · change 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = 0; ring
  mul_zero a := by
    apply TruncPoly3.ext
    · change a.c0 * 0 = 0; ring
    · change a.c0 * 0 + a.c1 * 0 = 0; ring
    · change a.c0 * 0 + a.c1 * 0 + a.c2 * 0 = 0; ring
  mul_comm a b := by
    apply TruncPoly3.ext
    · change a.c0 * b.c0 = b.c0 * a.c0; ring
    · change a.c0 * b.c1 + a.c1 * b.c0 = b.c0 * a.c1 + b.c1 * a.c0; ring
    · change a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 =
        b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0; ring

private instance (k : Type) [CommRing k] : Algebra k (TruncPoly3 k) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by
        apply TruncPoly3.ext
        · change a * b = a * b; rfl
        · change 0 = a * 0 + 0 * b; ring
        · change 0 = a * 0 + 0 * 0 + 0 * b; ring
      map_zero' := rfl
      map_add' := fun a b => by
        apply TruncPoly3.ext
        · change a + b = a + b; rfl
        · change 0 = (0 : k) + 0; ring
        · change 0 = (0 : k) + 0; ring }
  smul r a := ⟨r * a.c0, r * a.c1, r * a.c2⟩
  commutes' r a := by
    apply TruncPoly3.ext
    · change r * a.c0 = a.c0 * r; ring
    · change r * a.c1 + 0 * a.c0 = a.c0 * 0 + a.c1 * r; ring
    · change r * a.c2 + 0 * a.c1 + 0 * a.c0 = a.c0 * 0 + a.c1 * 0 + a.c2 * r; ring
  smul_def' r a := by
    apply TruncPoly3.ext
    · change r * a.c0 = r * a.c0; rfl
    · change r * a.c1 = r * a.c1 + 0 * a.c0; ring
    · change r * a.c2 = r * a.c2 + 0 * a.c1 + 0 * a.c0; ring

private lemma not_smooth_dualNumber (k : Type) [Field k] : ¬ Algebra.Smooth k (DualNumber k) := by
  intro hsm
  have hfs : Algebra.FormallySmooth k (DualNumber k) := hsm.formallySmooth
  let I : Ideal (TruncPoly3 k) :=
    { carrier := {x | x.c0 = 0 ∧ x.c1 = 0}
      add_mem' := fun {a b} ha hb => ⟨by change a.c0 + b.c0 = 0; rw [ha.1, hb.1, add_zero],
        by change a.c1 + b.c1 = 0; rw [ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r {x} hx =>
        ⟨by change r.c0 * x.c0 = 0; rw [hx.1, mul_zero],
         by change r.c0 * x.c1 + r.c1 * x.c0 = 0; rw [hx.1, hx.2, mul_zero, mul_zero, add_zero]⟩ }
  have hI2 : I ^ 2 = ⊥ := by
    rw [eq_bot_iff, sq]
    refine Ideal.mul_le.mpr ?_
    intro a ha b hb
    rw [Ideal.mem_bot]
    apply TruncPoly3.ext
    · change a.c0 * b.c0 = 0; rw [ha.1, zero_mul]
    · change a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [ha.1, ha.2, zero_mul, zero_mul, add_zero]
    · change a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 = 0
      rw [ha.1, ha.2, hb.1, zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  let f : DualNumber k →ₐ[k] TruncPoly3 k ⧸ I :=
    { toFun := fun d => Ideal.Quotient.mk I ⟨d.fst, d.snd, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by
        rw [← map_mul, Ideal.Quotient.eq]
        refine ⟨?_, ?_⟩
        · change (a * b).fst - a.fst * b.fst = 0
          simp
        · change (a * b).snd - (a.fst * b.snd + a.snd * b.fst) = 0
          simp [mul_comm]
      map_zero' := rfl
      map_add' := fun a b => by
        rw [← map_add]
        congr 1
        apply TruncPoly3.ext
        · change (a + b).fst = a.fst + b.fst; simp
        · change (a + b).snd = a.snd + b.snd; simp
        · change (0 : k) = 0 + 0; simp
      commutes' := fun r => rfl }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective k (DualNumber k) I hI2 f
  have hgeps : Ideal.Quotient.mk I (g DualNumber.eps) = Ideal.Quotient.mk I ⟨0, 1, 0⟩ := by
    have h := AlgHom.congr_fun hg DualNumber.eps
    change Ideal.Quotient.mk I (g DualNumber.eps) =
      Ideal.Quotient.mk I ⟨DualNumber.eps.fst, DualNumber.eps.snd, 0⟩ at h
    rwa [DualNumber.fst_eps, DualNumber.snd_eps] at h
  have hmem : g DualNumber.eps - ⟨0, 1, 0⟩ ∈ I := Ideal.Quotient.eq.mp hgeps
  have hc0 : (g DualNumber.eps).c0 = 0 := by
    have h0 : (g DualNumber.eps).c0 - 0 = 0 := hmem.1
    exact sub_eq_zero.mp h0
  have hc1 : (g DualNumber.eps).c1 = 1 := by
    have h1 : (g DualNumber.eps).c1 - 1 = 0 := hmem.2
    exact sub_eq_zero.mp h1
  have hsq : g DualNumber.eps * g DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hc2 : (g DualNumber.eps * g DualNumber.eps).c2 = 0 := by rw [hsq]; rfl
  change (g DualNumber.eps).c0 * (g DualNumber.eps).c2 +
      (g DualNumber.eps).c1 * (g DualNumber.eps).c1 +
      (g DualNumber.eps).c2 * (g DualNumber.eps).c0 = 0 at hc2
  rw [hc0, hc1] at hc2
  simp at hc2

/-- Wrapper for `k × k` carrying the `DualNumber k`-module structure via `fst`. -/
private structure DualPair (k : Type) where
  fst : k
  snd : k

private lemma DualPair.ext {k : Type} {a b : DualPair k}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

private instance (k : Type) [CommRing k] : Zero (DualPair k) := ⟨⟨0, 0⟩⟩
private instance (k : Type) [CommRing k] : Add (DualPair k) :=
  ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
private instance (k : Type) [CommRing k] : Neg (DualPair k) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
private instance (k : Type) [CommRing k] : Sub (DualPair k) :=
  ⟨fun a b => ⟨a.fst - b.fst, a.snd - b.snd⟩⟩

private instance (k : Type) [CommRing k] : AddCommGroup (DualPair k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := DualPair.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := DualPair.ext (zero_add _) (zero_add _)
  add_zero _ := DualPair.ext (add_zero _) (add_zero _)
  sub_eq_add_neg _ _ := DualPair.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := DualPair.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := DualPair.ext (add_comm _ _) (add_comm _ _)

private instance (k : Type) [CommRing k] : SMul k (DualPair k) :=
  ⟨fun r a => ⟨r * a.fst, r * a.snd⟩⟩

private instance (k : Type) [CommRing k] : Module k (DualPair k) where
  one_smul _ := DualPair.ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := DualPair.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := DualPair.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := DualPair.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := DualPair.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := DualPair.ext (zero_mul _) (zero_mul _)

private instance (k : Type) [CommRing k] : SMul (DualNumber k) (DualPair k) :=
  ⟨fun d a => ⟨d.fst * a.fst, d.fst * a.snd⟩⟩

private instance (k : Type) [CommRing k] : Module (DualNumber k) (DualPair k) where
  one_smul a := DualPair.ext (by change (1 : DualNumber k).fst * a.fst = a.fst; simp)
    (by change (1 : DualNumber k).fst * a.snd = a.snd; simp)
  mul_smul d e a := DualPair.ext
    (by change (d * e).fst * a.fst = d.fst * (e.fst * a.fst); simp [mul_assoc])
    (by change (d * e).fst * a.snd = d.fst * (e.fst * a.snd); simp [mul_assoc])
  smul_zero _ := DualPair.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := DualPair.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul d e a := DualPair.ext
    (by change (d + e).fst * a.fst = d.fst * a.fst + e.fst * a.fst; simp [add_mul])
    (by change (d + e).fst * a.snd = d.fst * a.snd + e.fst * a.snd; simp [add_mul])
  zero_smul a := DualPair.ext (by change (0 : DualNumber k).fst * a.fst = 0; simp)
    (by change (0 : DualNumber k).fst * a.snd = 0; simp)

private instance (k : Type) [CommRing k] : IsScalarTower k (DualNumber k) (DualPair k) where
  smul_assoc r d a := DualPair.ext
    (by change (r • d).fst * a.fst = r * (d.fst * a.fst); simp [mul_assoc])
    (by change (r • d).fst * a.snd = r * (d.fst * a.snd); simp [mul_assoc])

private def superPlane02OddMul (k : Type) [CommRing k] :
    DualPair k →ₗ[DualNumber k] DualPair k →ₗ[DualNumber k] DualNumber k where
  toFun x :=
    { toFun := fun y => TrivSqZeroExt.inr (x.fst * y.snd - x.snd * y.fst)
      map_add' := fun y z => by
        apply TrivSqZeroExt.ext
        · simp
        · change x.fst * (y.snd + z.snd) - x.snd * (y.fst + z.fst) =
            (x.fst * y.snd - x.snd * y.fst) + (x.fst * z.snd - x.snd * z.fst)
          ring
      map_smul' := fun d y => by
        apply TrivSqZeroExt.ext
        · simp
        · change x.fst * (d.fst * y.snd) - x.snd * (d.fst * y.fst) =
            d.fst * (x.fst * y.snd - x.snd * y.fst) + d.snd * 0
          ring }
  map_add' x y := by
    ext z
    · simp
    · change (x.fst + y.fst) * z.snd - (x.snd + y.snd) * z.fst =
        (x.fst * z.snd - x.snd * z.fst) + (y.fst * z.snd - y.snd * z.fst)
      ring
  map_smul' d x := by
    ext z
    · simp
    · change (d.fst * x.fst) * z.snd - (d.fst * x.snd) * z.fst =
        d.fst * (x.fst * z.snd - x.snd * z.fst) + d.snd * 0
      ring

/-- The affine superplane `𝔸^{0|2}_k = k[θ₁, θ₂]`, with even part `DualNumber k`. -/
private abbrev superPlane02 (k : Type) [CommRing k] : SuperCommAlg k where
  Even := DualNumber k
  Odd := DualPair k
  oddMul := superPlane02OddMul k
  oddMul_self x := by
    apply TrivSqZeroExt.ext
    · change TrivSqZeroExt.fst (TrivSqZeroExt.inr (x.fst * x.snd - x.snd * x.fst)) = 0
      simp
    · change TrivSqZeroExt.snd (TrivSqZeroExt.inr (x.fst * x.snd - x.snd * x.fst)) = 0
      simp; ring
  oddMul_symm x y := by
    apply TrivSqZeroExt.ext
    · change TrivSqZeroExt.fst (TrivSqZeroExt.inr (x.fst * y.snd - x.snd * y.fst)) =
        - TrivSqZeroExt.fst (TrivSqZeroExt.inr (y.fst * x.snd - y.snd * x.fst))
      simp
    · change TrivSqZeroExt.snd (TrivSqZeroExt.inr (x.fst * y.snd - x.snd * y.fst)) =
        - TrivSqZeroExt.snd (TrivSqZeroExt.inr (y.fst * x.snd - y.snd * x.fst))
      simp; ring
  oddMul_assoc _ _ _ := by
    apply DualPair.ext <;> change (0 : k) * _ = (0 : k) * _ <;> simp

private lemma oddMul_smul_left_zero {k : Type} [CommRing k] (B : SuperCommAlg k) (x y : B.Odd) :
    B.oddMul x y • x = 0 := by
  have h1 : B.oddMul y x • x = B.oddMul x x • y := B.oddMul_assoc y x x
  rw [B.oddMul_self, zero_smul, B.oddMul_symm y x, neg_smul] at h1
  exact neg_eq_zero.mp h1

private lemma oddMul_smul_right_zero {k : Type} [CommRing k] (B : SuperCommAlg k) (x y : B.Odd) :
    B.oddMul x y • y = 0 := by
  rw [B.oddMul_assoc x y y, B.oddMul_self, zero_smul]

private lemma oddMul_sq_zero {k : Type} [CommRing k] (B : SuperCommAlg k) (x y : B.Odd) :
    B.oddMul x y * B.oddMul x y = 0 := by
  have h : B.oddMul (B.oddMul x y • x) y = B.oddMul x y * B.oddMul x y := by
    simp [smul_eq_mul]
  rw [← h, oddMul_smul_left_zero, map_zero, LinearMap.zero_apply]

private lemma smooth_superPlane02 (k : Type) [Field k] : IsSmoothSuper k (superPlane02 k) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨⟨{DualNumber.eps}, ?_⟩⟩
    rw [eq_top_iff]
    intro d _
    have hd : d = algebraMap k (DualNumber k) d.fst +
        algebraMap k (DualNumber k) d.snd * DualNumber.eps := by
      apply TrivSqZeroExt.ext
      · simp [TrivSqZeroExt.algebraMap_eq_inl, DualNumber.fst_eps]
      · simp [TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_eps]
    rw [hd]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin (by simp)))
  · refine ⟨⟨{⟨1, 0⟩, ⟨0, 1⟩}, ?_⟩⟩
    rw [eq_top_iff]
    intro p _
    have hp : p = (algebraMap k (DualNumber k) p.fst) • (⟨1, 0⟩ : DualPair k) +
        (algebraMap k (DualNumber k) p.snd) • (⟨0, 1⟩ : DualPair k) := by
      apply DualPair.ext
      · change p.fst = (algebraMap k (DualNumber k) p.fst).fst * 1 +
          (algebraMap k (DualNumber k) p.snd).fst * 0
        simp [TrivSqZeroExt.algebraMap_eq_inl]
      · change p.snd = (algebraMap k (DualNumber k) p.fst).fst * 0 +
          (algebraMap k (DualNumber k) p.snd).fst * 1
        simp [TrivSqZeroExt.algebraMap_eq_inl]
    rw [hp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro B C π hπ f
    let e1 : DualPair k := ⟨1, 0⟩
    let e2 : DualPair k := ⟨0, 1⟩
    obtain ⟨b1, hb1⟩ := hπ.2.1 (f.toOdd e1)
    obtain ⟨b2, hb2⟩ := hπ.2.1 (f.toOdd e2)
    let m : B.Even := B.oddMul b1 b2
    have hm_sq : m * m = 0 := oddMul_sq_zero B b1 b2
    have hm_b1 : m • b1 = 0 := oddMul_smul_left_zero B b1 b2
    have hm_b2 : m • b2 = 0 := oddMul_smul_right_zero B b1 b2
    let gEven : DualNumber k →ₐ[k] B.Even :=
      { toFun := fun d => algebraMap k B.Even d.fst + d.snd • m
        map_one' := by simp
        map_mul' := fun a b => by
          have hmul : (algebraMap k B.Even a.fst + a.snd • m) *
              (algebraMap k B.Even b.fst + b.snd • m) =
              algebraMap k B.Even (a.fst * b.fst) +
              (a.fst * b.snd + a.snd * b.fst) • m := by
            simp only [add_mul, mul_add, map_mul, map_add, Algebra.smul_def, mul_assoc]
            have h1 : algebraMap k B.Even a.snd * (m * (algebraMap k B.Even b.snd * m)) = 0 := by
              calc algebraMap k B.Even a.snd * (m * (algebraMap k B.Even b.snd * m))
                  = algebraMap k B.Even a.snd * algebraMap k B.Even b.snd * (m * m) := by ring
                _ = 0 := by rw [hm_sq, mul_zero]
            rw [h1, add_zero]
            ring
          have hfst : (a * b).fst = a.fst * b.fst := by simp
          have hsnd : (a * b).snd = a.fst * b.snd + a.snd * b.fst := by
            simp [mul_comm]
          rw [hfst, hsnd]
          exact hmul.symm
        map_zero' := by simp
        map_add' := fun a b => by
          have hfst : (a + b).fst = a.fst + b.fst := by simp
          have hsnd : (a + b).snd = a.snd + b.snd := by simp
          rw [hfst, hsnd, map_add, add_smul]
          ring
        commutes' := fun r => by simp [TrivSqZeroExt.algebraMap_eq_inl] }
    let gOdd : DualPair k →ₗ[k] B.Odd :=
      { toFun := fun p => p.fst • b1 + p.snd • b2
        map_add' := fun p q => by
          change (p.fst + q.fst) • b1 + (p.snd + q.snd) • b2 =
            (p.fst • b1 + p.snd • b2) + (q.fst • b1 + q.snd • b2)
          rw [add_smul, add_smul]
          abel
        map_smul' := fun r p => by
          change (r * p.fst) • b1 + (r * p.snd) • b2 = r • (p.fst • b1 + p.snd • b2)
          rw [smul_add, mul_smul, mul_smul] }
    let g : SuperAlgHom k (superPlane02 k) B :=
      { toEven := gEven
        toOdd := gOdd
        map_smul_odd := fun d p => by
          change (d.fst * p.fst) • b1 + (d.fst * p.snd) • b2 =
            (algebraMap k B.Even d.fst + d.snd • m) • (p.fst • b1 + p.snd • b2)
          have hmb1 : (d.snd • m) • (p.fst • b1) = 0 := by
            rw [smul_comm (d.snd • m) p.fst b1, smul_assoc, hm_b1, smul_zero, smul_zero]
          have hmb2 : (d.snd • m) • (p.snd • b2) = 0 := by
            rw [smul_comm (d.snd • m) p.snd b2, smul_assoc, hm_b2, smul_zero, smul_zero]
          rw [add_smul, smul_add, smul_add, algebraMap_smul, algebraMap_smul,
            hmb1, hmb2, add_zero, add_zero, mul_smul, mul_smul]
        map_oddMul := fun x y => by
          change algebraMap k B.Even 0 + (x.fst * y.snd - x.snd * y.fst) • m =
            B.oddMul (x.fst • b1 + x.snd • b2) (y.fst • b1 + y.snd • b2)
          rw [map_zero, zero_add, B.oddMul.map_add, LinearMap.add_apply, map_add, map_add]
          rw [B.oddMul.map_smul_of_tower, B.oddMul.map_smul_of_tower]
          simp only [LinearMap.smul_apply, LinearMap.map_smul_of_tower,
            B.oddMul_self, smul_zero, zero_add, add_zero, B.oddMul_symm b2 b1, smul_neg]
          rw [sub_smul, mul_smul, mul_smul, smul_comm x.snd y.fst]
          abel }
    refine ⟨g, ?_, ?_⟩
    · intro d
      have hd : d = algebraMap k (DualNumber k) d.fst +
          d.snd • (superPlane02 k).oddMul e1 e2 := by
        apply TrivSqZeroExt.ext
        · change d.fst = (algebraMap k (DualNumber k) d.fst).fst + d.snd * 0
          simp [TrivSqZeroExt.algebraMap_eq_inl]
        · change d.snd = (algebraMap k (DualNumber k) d.fst).snd + d.snd * (1 * 1 - 0 * 0)
          simp [TrivSqZeroExt.algebraMap_eq_inl]
      calc π.toEven (g.toEven d)
          = algebraMap k C.Even d.fst + d.snd • π.toEven (B.oddMul b1 b2) := by
            simp [g, gEven, m, map_add, map_smul]
        _ = algebraMap k C.Even d.fst +
              d.snd • C.oddMul (f.toOdd e1) (f.toOdd e2) := by
            rw [π.map_oddMul, hb1, hb2]
        _ = f.toEven (algebraMap k (DualNumber k) d.fst +
              d.snd • (superPlane02 k).oddMul e1 e2) := by
            rw [map_add, AlgHom.commutes, map_smul, f.map_oddMul]
        _ = f.toEven d := by rw [← hd]
    · intro p
      have hp : p = p.fst • e1 + p.snd • e2 := by
        apply DualPair.ext
        · change p.fst = p.fst * 1 + p.snd * 0; ring
        · change p.snd = p.fst * 0 + p.snd * 1; ring
      calc π.toOdd (g.toOdd p)
          = p.fst • π.toOdd b1 + p.snd • π.toOdd b2 := by
            simp [g, gOdd, map_add, map_smul]
        _ = p.fst • f.toOdd e1 + p.snd • f.toOdd e2 := by
            rw [hb1, hb2]
        _ = f.toOdd (p.fst • e1 + p.snd • e2) := by
            rw [map_add, map_smul, map_smul]
        _ = f.toOdd p := by rw [← hp]

end SmoothNonSmoothEven

section NonSmoothSmoothBosonic

/-- Wrapper for `k` carrying the `Polynomial k`-module structure via evaluation at `0`. -/
private structure PolyZeroMod (k : Type) where
  val : k

private lemma PolyZeroMod.ext {k : Type} {a b : PolyZeroMod k} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

private instance (k : Type) [CommRing k] : Zero (PolyZeroMod k) := ⟨⟨0⟩⟩
private instance (k : Type) [CommRing k] : Add (PolyZeroMod k) := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance (k : Type) [CommRing k] : Neg (PolyZeroMod k) := ⟨fun a => ⟨-a.val⟩⟩
private instance (k : Type) [CommRing k] : Sub (PolyZeroMod k) := ⟨fun a b => ⟨a.val - b.val⟩⟩

private instance (k : Type) [CommRing k] : AddCommGroup (PolyZeroMod k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := PolyZeroMod.ext (add_assoc _ _ _)
  zero_add _ := PolyZeroMod.ext (zero_add _)
  add_zero _ := PolyZeroMod.ext (add_zero _)
  sub_eq_add_neg _ _ := PolyZeroMod.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := PolyZeroMod.ext (neg_add_cancel _)
  add_comm _ _ := PolyZeroMod.ext (add_comm _ _)

private instance (k : Type) [CommRing k] : SMul k (PolyZeroMod k) := ⟨fun r a => ⟨r * a.val⟩⟩

private instance (k : Type) [CommRing k] : Module k (PolyZeroMod k) where
  one_smul _ := PolyZeroMod.ext (one_mul _)
  mul_smul _ _ _ := PolyZeroMod.ext (mul_assoc _ _ _)
  smul_zero _ := PolyZeroMod.ext (mul_zero _)
  smul_add _ _ _ := PolyZeroMod.ext (mul_add _ _ _)
  add_smul _ _ _ := PolyZeroMod.ext (add_mul _ _ _)
  zero_smul _ := PolyZeroMod.ext (zero_mul _)

private noncomputable instance (k : Type) [CommRing k] : SMul (Polynomial k) (PolyZeroMod k) :=
  ⟨fun p a => ⟨Polynomial.aeval (0 : k) p * a.val⟩⟩

private noncomputable instance (k : Type) [CommRing k] : Module (Polynomial k) (PolyZeroMod k) where
  one_smul a := PolyZeroMod.ext (by change Polynomial.aeval (0 : k) 1 * a.val = a.val; simp)
  mul_smul p q a := PolyZeroMod.ext (by
    change Polynomial.aeval (0 : k) (p * q) * a.val =
      Polynomial.aeval (0 : k) p * (Polynomial.aeval (0 : k) q * a.val)
    simp [mul_assoc])
  smul_zero _ := PolyZeroMod.ext (mul_zero _)
  smul_add _ _ _ := PolyZeroMod.ext (mul_add _ _ _)
  add_smul p q a := PolyZeroMod.ext (by
    change Polynomial.aeval (0 : k) (p + q) * a.val =
      Polynomial.aeval (0 : k) p * a.val + Polynomial.aeval (0 : k) q * a.val
    simp [add_mul])
  zero_smul a := PolyZeroMod.ext (by change Polynomial.aeval (0 : k) 0 * a.val = 0; simp)

private noncomputable instance (k : Type) [CommRing k] :
    IsScalarTower k (Polynomial k) (PolyZeroMod k) where
  smul_assoc r p a := PolyZeroMod.ext (by
    change Polynomial.aeval (0 : k) (r • p) * a.val = r * (Polynomial.aeval (0 : k) p * a.val)
    rw [map_smul, smul_eq_mul, mul_assoc])

/-- The non-smooth affine superscheme `SSpec(k[x, θ] / (x θ))`, whose even part and bosonic
reduction are both `k[x]`. -/
private noncomputable abbrev superPinchedLine (k : Type) [CommRing k] : SuperCommAlg k where
  Even := Polynomial k
  Odd := PolyZeroMod k
  oddMul := 0
  oddMul_self _ := rfl
  oddMul_symm _ _ := by simp [LinearMap.zero_apply]
  oddMul_assoc _ _ _ := by simp [LinearMap.zero_apply]

/-- Wrapper for `k` carrying the `DualNumber k`-module structure via `fst`. -/
private structure DualZeroMod (k : Type) where
  val : k

private lemma DualZeroMod.ext {k : Type} {a b : DualZeroMod k} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

private instance (k : Type) [CommRing k] : Zero (DualZeroMod k) := ⟨⟨0⟩⟩
private instance (k : Type) [CommRing k] : Add (DualZeroMod k) := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance (k : Type) [CommRing k] : Neg (DualZeroMod k) := ⟨fun a => ⟨-a.val⟩⟩
private instance (k : Type) [CommRing k] : Sub (DualZeroMod k) := ⟨fun a b => ⟨a.val - b.val⟩⟩

private instance (k : Type) [CommRing k] : AddCommGroup (DualZeroMod k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := DualZeroMod.ext (add_assoc _ _ _)
  zero_add _ := DualZeroMod.ext (zero_add _)
  add_zero _ := DualZeroMod.ext (add_zero _)
  sub_eq_add_neg _ _ := DualZeroMod.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := DualZeroMod.ext (neg_add_cancel _)
  add_comm _ _ := DualZeroMod.ext (add_comm _ _)

private instance (k : Type) [CommRing k] : SMul k (DualZeroMod k) := ⟨fun r a => ⟨r * a.val⟩⟩

private instance (k : Type) [CommRing k] : Module k (DualZeroMod k) where
  one_smul _ := DualZeroMod.ext (one_mul _)
  mul_smul _ _ _ := DualZeroMod.ext (mul_assoc _ _ _)
  smul_zero _ := DualZeroMod.ext (mul_zero _)
  smul_add _ _ _ := DualZeroMod.ext (mul_add _ _ _)
  add_smul _ _ _ := DualZeroMod.ext (add_mul _ _ _)
  zero_smul _ := DualZeroMod.ext (zero_mul _)

private instance (k : Type) [CommRing k] : SMul (DualNumber k) (DualZeroMod k) :=
  ⟨fun d a => ⟨d.fst * a.val⟩⟩

private instance (k : Type) [CommRing k] : Module (DualNumber k) (DualZeroMod k) where
  one_smul a := DualZeroMod.ext (by change (1 : DualNumber k).fst * a.val = a.val; simp)
  mul_smul d e a := DualZeroMod.ext (by
    change (d * e).fst * a.val = d.fst * (e.fst * a.val); simp [mul_assoc])
  smul_zero _ := DualZeroMod.ext (mul_zero _)
  smul_add _ _ _ := DualZeroMod.ext (mul_add _ _ _)
  add_smul d e a := DualZeroMod.ext (by
    change (d + e).fst * a.val = d.fst * a.val + e.fst * a.val; simp [add_mul])
  zero_smul a := DualZeroMod.ext (by change (0 : DualNumber k).fst * a.val = 0; simp)

private instance (k : Type) [CommRing k] : IsScalarTower k (DualNumber k) (DualZeroMod k) where
  smul_assoc r d a := DualZeroMod.ext (by
    change (r • d).fst * a.val = r * (d.fst * a.val); simp [mul_assoc])

private abbrev testB (k : Type) [CommRing k] : SuperCommAlg k where
  Even := DualNumber k
  Odd := DualNumber k
  oddMul := 0
  oddMul_self _ := rfl
  oddMul_symm _ _ := by simp [LinearMap.zero_apply]
  oddMul_assoc _ _ _ := by simp [LinearMap.zero_apply]

private abbrev testC (k : Type) [CommRing k] : SuperCommAlg k where
  Even := DualNumber k
  Odd := DualZeroMod k
  oddMul := 0
  oddMul_self _ := rfl
  oddMul_symm _ _ := by simp [LinearMap.zero_apply]
  oddMul_assoc _ _ _ := by simp [LinearMap.zero_apply]

private lemma finiteType_superPinchedLine (k : Type) [Field k] :
    (superPinchedLine k).IsFiniteType := by
  refine ⟨?_, ?_⟩
  · change Algebra.FiniteType k (Polynomial k)
    have hfp : Algebra.FinitePresentation k (Polynomial k) :=
      Algebra.FinitePresentation.polynomial k k
    exact (Algebra.FinitePresentation.of_finiteType (R := k) (A := Polynomial k)).mpr hfp
  · refine ⟨⟨{⟨1⟩}, ?_⟩⟩
    rw [eq_top_iff]
    intro a _
    have ha : a = (Polynomial.C a.val) • (⟨1⟩ : PolyZeroMod k) := by
      apply PolyZeroMod.ext
      change a.val = Polynomial.aeval (0 : k) (Polynomial.C a.val) * 1
      simp
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma not_smooth_superPinchedLine (k : Type) [Field k] :
    ¬ IsSmoothSuper k (superPinchedLine k) := by
  intro hsm
  let π : SuperAlgHom k (testB k) (testC k) :=
    { toEven := AlgHom.id k (DualNumber k)
      toOdd :=
        { toFun := fun d => ⟨d.fst⟩
          map_add' := fun a b => DualZeroMod.ext (by change (a + b).fst = a.fst + b.fst; simp)
          map_smul' := fun r a => DualZeroMod.ext (by change (r • a).fst = r * a.fst; simp) }
      map_smul_odd := fun d e => DualZeroMod.ext (by
        change (d * e).fst = d.fst * e.fst; simp)
      map_oddMul := fun _ _ => by simp [testB, testC, LinearMap.zero_apply] }
  have hπ : π.IsSqZeroSurj := by
    refine ⟨Function.surjective_id, fun c => ⟨TrivSqZeroExt.inl c.val, DualZeroMod.ext rfl⟩,
      ?_, ?_, ?_⟩
    · intro x _ hx _
      change x = 0 at hx
      rw [hx, zero_mul]
    · intro x _ hx _
      change x = 0 at hx
      change x * _ = 0
      rw [hx, zero_mul]
    · intro _ _ _ _; rfl
  let f : SuperAlgHom k (superPinchedLine k) (testC k) :=
    { toEven := Polynomial.aeval (DualNumber.eps : DualNumber k)
      toOdd :=
        { toFun := fun a => ⟨a.val⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_smul_odd := fun p a => by
        apply DualZeroMod.ext
        change Polynomial.aeval (0 : k) p * a.val =
          (Polynomial.aeval (DualNumber.eps : DualNumber k) p).fst * a.val
        have hfst : (TrivSqZeroExt.fstHom k k k).comp
            (Polynomial.aeval (DualNumber.eps : DualNumber k)) =
            Polynomial.aeval (0 : k) := by
          ext
          simp [DualNumber.fst_eps]
        have hp := AlgHom.congr_fun hfst p
        change (Polynomial.aeval (DualNumber.eps : DualNumber k) p).fst =
          Polynomial.aeval (0 : k) p at hp
        rw [hp]
      map_oddMul := fun _ _ => by simp [superPinchedLine, testC, LinearMap.zero_apply] }
  obtain ⟨g, hge, hgo⟩ := hsm.2 (testB k) (testC k) π hπ f
  have hX : g.toEven Polynomial.X = DualNumber.eps := by
    have := hge Polynomial.X
    simpa [π, f] using this
  have h1 : (g.toOdd ⟨1⟩).fst = 1 := by
    have := congrArg DualZeroMod.val (hgo ⟨1⟩)
    simpa [π, f] using this
  have hzero : g.toOdd ((Polynomial.X : Polynomial k) • (⟨1⟩ : PolyZeroMod k)) = 0 := by
    have hsm0 : (Polynomial.X : Polynomial k) • (⟨1⟩ : PolyZeroMod k) = 0 := by
      apply PolyZeroMod.ext
      change Polynomial.aeval (0 : k) Polynomial.X * 1 = 0
      simp
    rw [hsm0, map_zero]
  rw [g.map_smul_odd, hX] at hzero
  have hsnd : (DualNumber.eps * g.toOdd ⟨1⟩).snd = 0 := by
    rw [← smul_eq_mul, hzero]
    rfl
  have hmul : (DualNumber.eps * g.toOdd ⟨1⟩).snd = (g.toOdd ⟨1⟩).fst := by
    simp [DualNumber.fst_eps, DualNumber.snd_eps]
  rw [hmul, h1] at hsnd
  exact one_ne_zero hsnd

private lemma smooth_even_superPinchedLine (k : Type) [Field k] :
    Algebra.Smooth k (superPinchedLine k).Even := by
  change Algebra.Smooth k (Polynomial k)
  exact ⟨Algebra.FormallySmooth.polynomial k, Algebra.FinitePresentation.polynomial k k⟩

private lemma smooth_bosonic_superPinchedLine (k : Type) [Field k] :
    Algebra.Smooth k (superPinchedLine k).BosonicReduction := by
  have hker : ∀ p ∈ (superPinchedLine k).oddSqIdeal, AlgHom.id k (Polynomial k) p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨_, rfl⟩; rfl
    · rfl
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx
      change x = 0 at hx
      change r * x = 0
      rw [hx, mul_zero]
  have hsm : Algebra.Smooth k (Polynomial k) := smooth_even_superPinchedLine k
  let e : Polynomial k ≃ₐ[k] (superPinchedLine k).BosonicReduction :=
    { toFun := Ideal.Quotient.mkₐ k (superPinchedLine k).oddSqIdeal
      invFun := Ideal.Quotient.liftₐ (superPinchedLine k).oddSqIdeal
        (AlgHom.id k (Polynomial k)) hker
      left_inv := fun _ => rfl
      right_inv := fun x => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      map_mul' := map_mul _
      map_add' := map_add _
      commutes' := (Ideal.Quotient.mkₐ k (superPinchedLine k).oddSqIdeal).commutes }
  exact @Algebra.Smooth.of_equiv k _ (Polynomial k) (superPinchedLine k).BosonicReduction
    _ _ _ _ hsm e

end NonSmoothSmoothBosonic

end OMA.S_mo_446201.Proof

theorem OMA.solution : type_of% @OMA.S_mo_446201.main := by
  intro k _
  exact ⟨OMA.S_mo_446201.Proof.bosonic_smooth_of_smooth k,
    ⟨OMA.S_mo_446201.Proof.superPlane02 k,
      OMA.S_mo_446201.Proof.smooth_superPlane02 k,
      OMA.S_mo_446201.Proof.not_smooth_dualNumber k⟩,
    ⟨OMA.S_mo_446201.Proof.superPinchedLine k,
      OMA.S_mo_446201.Proof.finiteType_superPinchedLine k,
      OMA.S_mo_446201.Proof.not_smooth_superPinchedLine k,
      OMA.S_mo_446201.Proof.smooth_bosonic_superPinchedLine k,
      OMA.S_mo_446201.Proof.smooth_even_superPinchedLine k⟩⟩
