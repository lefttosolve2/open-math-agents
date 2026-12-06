import OMAStatements.S_mo_314916
import Mathlib

/-!
# Counterexample to Quotient Quasi-Isomorphism for `A / m² → B / n²`

For any field `k`, we construct finite-dimensional nonpositively graded CDGAs
`A = k[t, x] / (t³, tx, x²)` (`deg t = 0`, `deg x = -1`, `d x = t²`) and
`B = k[t] / (t²)` (`deg t = 0`, `d = 0`), with maximal homogeneous `d`-closed
ideals `m = (t, x)` and `n = (t)` and augmentation-compatible quasi-isomorphism
`φ : A →ₐ[k] B`. While `φ` is a quasi-isomorphism, `x` represents a nontrivial
cocycle in `H⁻¹(A / m²)` mapping to `0` in `H⁻¹(B / n²) = 0`.
-/

namespace OMA.P_mo_314916

private structure A4 (k : Type) where
  c0 : k
  c1 : k
  c2 : k
  c3 : k

private lemma A4.ext {k : Type} {x y : A4 k}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  simp_all

private def zeroA4 (k : Type) [Field k] : A4 k := ⟨0, 0, 0, 0⟩
private def oneA4 (k : Type) [Field k] : A4 k := ⟨1, 0, 0, 0⟩
private def addA4 {k : Type} [Field k] (a b : A4 k) : A4 k :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
private def negA4 {k : Type} [Field k] (a : A4 k) : A4 k := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
private def mulA4 {k : Type} [Field k] (a b : A4 k) : A4 k :=
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
   a.c0 * b.c3 + a.c3 * b.c0⟩
private def smulA4 {k : Type} [Field k] (r : k) (a : A4 k) : A4 k :=
  ⟨r * a.c0, r * a.c1, r * a.c2, r * a.c3⟩

private instance instZeroA4 (k : Type) [Field k] : Zero (A4 k) := ⟨zeroA4 k⟩
private instance instOneA4 (k : Type) [Field k] : One (A4 k) := ⟨oneA4 k⟩
private instance instAddA4 (k : Type) [Field k] : Add (A4 k) := ⟨addA4⟩
private instance instNegA4 (k : Type) [Field k] : Neg (A4 k) := ⟨negA4⟩
private instance instMulA4 (k : Type) [Field k] : Mul (A4 k) := ⟨mulA4⟩
private instance instSMulA4 (k : Type) [Field k] : SMul k (A4 k) := ⟨smulA4⟩

private lemma c0_zero (k : Type) [Field k] : (0 : A4 k).c0 = 0 := rfl
private lemma c1_zero (k : Type) [Field k] : (0 : A4 k).c1 = 0 := rfl
private lemma c2_zero (k : Type) [Field k] : (0 : A4 k).c2 = 0 := rfl
private lemma c3_zero (k : Type) [Field k] : (0 : A4 k).c3 = 0 := rfl
private lemma c0_one (k : Type) [Field k] : (1 : A4 k).c0 = 1 := rfl
private lemma c1_one (k : Type) [Field k] : (1 : A4 k).c1 = 0 := rfl
private lemma c2_one (k : Type) [Field k] : (1 : A4 k).c2 = 0 := rfl
private lemma c3_one (k : Type) [Field k] : (1 : A4 k).c3 = 0 := rfl
private lemma c0_add {k : Type} [Field k] (a b : A4 k) : (a + b).c0 = a.c0 + b.c0 := rfl
private lemma c1_add {k : Type} [Field k] (a b : A4 k) : (a + b).c1 = a.c1 + b.c1 := rfl
private lemma c2_add {k : Type} [Field k] (a b : A4 k) : (a + b).c2 = a.c2 + b.c2 := rfl
private lemma c3_add {k : Type} [Field k] (a b : A4 k) : (a + b).c3 = a.c3 + b.c3 := rfl
private lemma c0_neg {k : Type} [Field k] (a : A4 k) : (-a).c0 = -a.c0 := rfl
private lemma c1_neg {k : Type} [Field k] (a : A4 k) : (-a).c1 = -a.c1 := rfl
private lemma c2_neg {k : Type} [Field k] (a : A4 k) : (-a).c2 = -a.c2 := rfl
private lemma c3_neg {k : Type} [Field k] (a : A4 k) : (-a).c3 = -a.c3 := rfl
private lemma c0_mul {k : Type} [Field k] (a b : A4 k) : (a * b).c0 = a.c0 * b.c0 := rfl
private lemma c1_mul {k : Type} [Field k] (a b : A4 k) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
private lemma c2_mul {k : Type} [Field k] (a b : A4 k) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
private lemma c3_mul {k : Type} [Field k] (a b : A4 k) :
    (a * b).c3 = a.c0 * b.c3 + a.c3 * b.c0 := rfl
private lemma c0_smul {k : Type} [Field k] (r : k) (a : A4 k) : (r • a).c0 = r * a.c0 := rfl
private lemma c1_smul {k : Type} [Field k] (r : k) (a : A4 k) : (r • a).c1 = r * a.c1 := rfl
private lemma c2_smul {k : Type} [Field k] (r : k) (a : A4 k) : (r • a).c2 = r * a.c2 := rfl
private lemma c3_smul {k : Type} [Field k] (r : k) (a : A4 k) : (r • a).c3 = r * a.c3 := rfl

private instance instCommRingA4 (k : Type) [Field k] : CommRing (A4 k) where
  sub a b := a + -b
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  natCast n := ⟨(n : k), 0, 0, 0⟩
  intCast z := ⟨(z : k), 0, 0, 0⟩
  add_assoc a b c := by apply A4.ext <;> simp only [c0_add, c1_add, c2_add, c3_add] <;> ring
  zero_add a := by
    apply A4.ext <;> simp only [c0_add, c1_add, c2_add, c3_add, c0_zero, c1_zero, c2_zero, c3_zero] <;> ring
  add_zero a := by
    apply A4.ext <;> simp only [c0_add, c1_add, c2_add, c3_add, c0_zero, c1_zero, c2_zero, c3_zero] <;> ring
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by
    apply A4.ext <;> simp only [c0_add, c1_add, c2_add, c3_add, c0_neg, c1_neg, c2_neg, c3_neg,
      c0_zero, c1_zero, c2_zero, c3_zero] <;> ring
  sub_eq_add_neg _ _ := rfl
  add_comm a b := by apply A4.ext <;> simp only [c0_add, c1_add, c2_add, c3_add] <;> ring
  left_distrib a b c := by
    apply A4.ext <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_add, c1_add, c2_add, c3_add] <;> ring
  right_distrib a b c := by
    apply A4.ext <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_add, c1_add, c2_add, c3_add] <;> ring
  zero_mul a := by
    apply A4.ext <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_zero, c1_zero, c2_zero, c3_zero] <;> ring
  mul_zero a := by
    apply A4.ext <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_zero, c1_zero, c2_zero, c3_zero] <;> ring
  mul_assoc a b c := by
    apply A4.ext <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul] <;> ring
  one_mul a := by
    apply A4.ext <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_one, c1_one, c2_one, c3_one] <;> ring
  mul_one a := by
    apply A4.ext <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_one, c1_one, c2_one, c3_one] <;> ring
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast_zero := by apply A4.ext <;> simp [c0_zero, c1_zero, c2_zero, c3_zero]
  natCast_succ n := by
    apply A4.ext
    · change ((n + 1 : ℕ) : k) = (n : k) + 1; simp
    · change (0 : k) = 0 + 0; simp
    · change (0 : k) = 0 + 0; simp
    · change (0 : k) = 0 + 0; simp
  intCast_ofNat n := by
    apply A4.ext
    · change ((n : ℤ) : k) = (n : k); simp
    · rfl
    · rfl
    · rfl
  intCast_negSucc n := by
    apply A4.ext
    · change ((Int.negSucc n : ℤ) : k) = -((n + 1 : ℕ) : k); simp
    · change (0 : k) = -0; simp
    · change (0 : k) = -0; simp
    · change (0 : k) = -0; simp
  mul_comm a b := by
    apply A4.ext <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul] <;> ring

private lemma c0_sub {k : Type} [Field k] (a b : A4 k) : (a - b).c0 = a.c0 - b.c0 := by
  rw [sub_eq_add_neg, c0_add, c0_neg, sub_eq_add_neg]
private lemma c1_sub {k : Type} [Field k] (a b : A4 k) : (a - b).c1 = a.c1 - b.c1 := by
  rw [sub_eq_add_neg, c1_add, c1_neg, sub_eq_add_neg]
private lemma c2_sub {k : Type} [Field k] (a b : A4 k) : (a - b).c2 = a.c2 - b.c2 := by
  rw [sub_eq_add_neg, c2_add, c2_neg, sub_eq_add_neg]
private lemma c3_sub {k : Type} [Field k] (a b : A4 k) : (a - b).c3 = a.c3 - b.c3 := by
  rw [sub_eq_add_neg, c3_add, c3_neg, sub_eq_add_neg]

private instance instModuleA4 (k : Type) [Field k] : Module k (A4 k) where
  one_smul a := by apply A4.ext <;> simp only [c0_smul, c1_smul, c2_smul, c3_smul, one_mul]
  mul_smul r s a := by
    apply A4.ext <;> simp only [c0_smul, c1_smul, c2_smul, c3_smul] <;> ring
  smul_zero r := by
    apply A4.ext <;> simp only [c0_smul, c1_smul, c2_smul, c3_smul, c0_zero, c1_zero, c2_zero, c3_zero, mul_zero]
  smul_add r a b := by
    apply A4.ext <;> simp only [c0_smul, c1_smul, c2_smul, c3_smul, c0_add, c1_add, c2_add, c3_add] <;> ring
  add_smul r s a := by
    apply A4.ext <;> simp only [c0_smul, c1_smul, c2_smul, c3_smul, c0_add, c1_add, c2_add, c3_add] <;> ring
  zero_smul a := by
    apply A4.ext <;> simp only [c0_smul, c1_smul, c2_smul, c3_smul, c0_zero, c1_zero, c2_zero, c3_zero, zero_mul]

private def algHomA4 (k : Type) [Field k] : k →+* A4 k where
  toFun r := ⟨r, 0, 0, 0⟩
  map_one' := rfl
  map_mul' r s := by apply A4.ext <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul] <;> ring
  map_zero' := rfl
  map_add' r s := by apply A4.ext <;> simp only [c0_add, c1_add, c2_add, c3_add] <;> ring

private instance instAlgebraA4 (k : Type) [Field k] : Algebra k (A4 k) where
  algebraMap := algHomA4 k
  commutes' r a := by
    change algHomA4 k r * a = a * algHomA4 k r
    have h0 : (algHomA4 k r).c0 = r := rfl
    have h1 : (algHomA4 k r).c1 = 0 := rfl
    have h2 : (algHomA4 k r).c2 = 0 := rfl
    have h3 : (algHomA4 k r).c3 = 0 := rfl
    apply A4.ext <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul, h0, h1, h2, h3] <;> ring
  smul_def' r a := by
    change r • a = algHomA4 k r * a
    have h0 : (algHomA4 k r).c0 = r := rfl
    have h1 : (algHomA4 k r).c1 = 0 := rfl
    have h2 : (algHomA4 k r).c2 = 0 := rfl
    have h3 : (algHomA4 k r).c3 = 0 := rfl
    apply A4.ext <;> simp only [c0_smul, c1_smul, c2_smul, c3_smul,
      c0_mul, c1_mul, c2_mul, c3_mul, h0, h1, h2, h3] <;> ring

private def degA0 (k : Type) [Field k] : Submodule k (A4 k) where
  carrier := {a | a.c3 = 0}
  zero_mem' := rfl
  add_mem' := fun ha hb => by change _ + _ = 0; rw [show _ = (0 : k) from ha, show _ = (0 : k) from hb, add_zero]
  smul_mem' := fun r a ha => by change r * a.c3 = 0; rw [show a.c3 = 0 from ha, mul_zero]

private def degAn1 (k : Type) [Field k] : Submodule k (A4 k) where
  carrier := {a | a.c0 = 0 ∧ a.c1 = 0 ∧ a.c2 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' := fun ha hb => by
    rcases ha with ⟨h0, h1, h2⟩
    rcases hb with ⟨g0, g1, g2⟩
    refine ⟨?_, ?_, ?_⟩
    · change _ + _ = 0; rw [h0, g0, add_zero]
    · change _ + _ = 0; rw [h1, g1, add_zero]
    · change _ + _ = 0; rw [h2, g2, add_zero]
  smul_mem' := fun r a ha => by
    rcases ha with ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · change r * a.c0 = 0; rw [h0, mul_zero]
    · change r * a.c1 = 0; rw [h1, mul_zero]
    · change r * a.c2 = 0; rw [h2, mul_zero]

private def degA (k : Type) [Field k] (i : ℤ) : Submodule k (A4 k) :=
  if i = 0 then degA0 k else if i = -1 then degAn1 k else ⊥

private lemma degA_zero (k : Type) [Field k] : degA k 0 = degA0 k := if_pos rfl
private lemma degA_neg1 (k : Type) [Field k] : degA k (-1) = degAn1 k := by
  rw [degA, if_neg (by decide), if_pos rfl]
private lemma degA_other (k : Type) [Field k] {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ -1) :
    degA k i = ⊥ := by
  rw [degA, if_neg h0, if_neg h1]

private def decompA (k : Type) [Field k] (a : A4 k) : DirectSum ℤ (fun i => degA k i) :=
  DirectSum.of (fun i => degA k i) 0 ⟨⟨a.c0, a.c1, a.c2, 0⟩, by rw [degA_zero]; rfl⟩ +
    DirectSum.of (fun i => degA k i) (-1) ⟨⟨0, 0, 0, a.c3⟩, by rw [degA_neg1]; exact ⟨rfl, rfl, rfl⟩⟩

private instance instGradedAlgebraA4 (k : Type) [Field k] : GradedAlgebra (degA k) where
  one_mem := by rw [degA_zero]; rfl
  mul_mem := by
    intro i j a b ha hb
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [degA_zero] at ha
      change a.c3 = 0 at ha
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [degA_zero] at hb
        rw [zero_add, degA_zero]
        change b.c3 = 0 at hb
        change (a * b).c3 = 0
        rw [c3_mul, ha, hb, mul_zero, zero_mul, add_zero]
      · rcases eq_or_ne j (-1) with rfl | hj1
        · rw [degA_neg1] at hb
          rw [zero_add, degA_neg1]
          rcases hb with ⟨hb0, hb1, hb2⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [c0_mul, hb0, mul_zero]
          · rw [c1_mul, hb0, hb1, mul_zero, mul_zero, add_zero]
          · rw [c2_mul, hb0, hb1, hb2]; ring
        · rw [degA_other k hj0 hj1] at hb
          rw [hb, mul_zero]
          exact Submodule.zero_mem _
    · rcases eq_or_ne i (-1) with rfl | hi1
      · rw [degA_neg1] at ha
        rcases ha with ⟨ha0, ha1, ha2⟩
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [degA_zero] at hb
          change b.c3 = 0 at hb
          rw [add_zero, degA_neg1]
          refine ⟨?_, ?_, ?_⟩
          · rw [c0_mul, ha0, zero_mul]
          · rw [c1_mul, ha0, ha1, zero_mul, zero_mul, add_zero]
          · rw [c2_mul, ha0, ha1, ha2]; ring
        · rcases eq_or_ne j (-1) with rfl | hj1
          · rw [degA_neg1] at hb
            rcases hb with ⟨hb0, hb1, hb2⟩
            have hmul : a * b = 0 := by
              apply A4.ext
              · rw [c0_mul, c0_zero, ha0, zero_mul]
              · rw [c1_mul, c1_zero, ha0, ha1, zero_mul, zero_mul, add_zero]
              · rw [c2_mul, c2_zero, ha0, ha1, ha2, hb0, hb1]; ring
              · rw [c3_mul, c3_zero, ha0, hb0, zero_mul, mul_zero, add_zero]
            rw [hmul]
            exact Submodule.zero_mem _
          · rw [degA_other k hj0 hj1] at hb
            rw [hb, mul_zero]
            exact Submodule.zero_mem _
      · rw [degA_other k hi0 hi1] at ha
        rw [ha, zero_mul]
        exact Submodule.zero_mem _
  decompose' := decompA k
  left_inv a := by
    dsimp [decompA]
    rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    apply A4.ext <;> simp only [c0_add, c1_add, c2_add, c3_add] <;> ring
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      change decompA k 0 = 0
      dsimp [decompA]
      have h0 : (⟨⟨(0 : A4 k).c0, (0 : A4 k).c1, (0 : A4 k).c2, 0⟩, by rw [degA_zero]; rfl⟩ : degA k 0) = 0 :=
        Subtype.ext (A4.ext rfl rfl rfl rfl)
      have h1 : (⟨⟨0, 0, 0, (0 : A4 k).c3⟩, by rw [degA_neg1]; exact ⟨rfl, rfl, rfl⟩⟩ : degA k (-1)) = 0 :=
        Subtype.ext (A4.ext rfl rfl rfl rfl)
      rw [h0, h1, map_zero, map_zero, add_zero]
    | of i y =>
      rcases y with ⟨y, hy⟩
      dsimp [decompA]
      rw [DirectSum.coeAddMonoidHom_of]
      rcases eq_or_ne i 0 with rfl | hi0
      · have hy3 : y.c3 = 0 := by rw [degA_zero] at hy; exact hy
        have h1 : (⟨⟨0, 0, 0, y.c3⟩, by rw [degA_neg1]; exact ⟨rfl, rfl, rfl⟩⟩ : degA k (-1)) = 0 :=
          Subtype.ext (A4.ext rfl rfl rfl hy3)
        have h0 : (⟨⟨y.c0, y.c1, y.c2, 0⟩, by rw [degA_zero]; rfl⟩ : degA k 0) = ⟨y, hy⟩ :=
          Subtype.ext (A4.ext rfl rfl rfl hy3.symm)
        rw [h1, map_zero, add_zero, h0]
      · rcases eq_or_ne i (-1) with rfl | hi1
        · rw [degA_neg1] at hy
          rcases hy with ⟨hy0, hy1, hy2⟩
          have h0 : (⟨⟨y.c0, y.c1, y.c2, 0⟩, by rw [degA_zero]; rfl⟩ : degA k 0) = 0 :=
            Subtype.ext (A4.ext hy0 hy1 hy2 rfl)
          have h1 : (⟨⟨0, 0, 0, y.c3⟩, by rw [degA_neg1]; exact ⟨rfl, rfl, rfl⟩⟩ : degA k (-1)) =
              ⟨y, by rw [degA_neg1]; exact ⟨hy0, hy1, hy2⟩⟩ :=
            Subtype.ext (A4.ext hy0.symm hy1.symm hy2.symm rfl)
          rw [h0, map_zero, zero_add, h1]
        · rw [degA_other k hi0 hi1] at hy
          have hyz : y = 0 := hy
          have hy_sub : (⟨y, by rw [degA_other k hi0 hi1]; exact hy⟩ : degA k i) = 0 :=
            Subtype.ext hyz
          rw [hy_sub, map_zero, ZeroMemClass.coe_zero]
          have h0 : (⟨⟨(0 : A4 k).c0, (0 : A4 k).c1, (0 : A4 k).c2, 0⟩, by rw [degA_zero]; rfl⟩ : degA k 0) = 0 :=
            Subtype.ext (A4.ext rfl rfl rfl rfl)
          have h1 : (⟨⟨0, 0, 0, (0 : A4 k).c3⟩, by rw [degA_neg1]; exact ⟨rfl, rfl, rfl⟩⟩ : degA k (-1)) = 0 :=
            Subtype.ext (A4.ext rfl rfl rfl rfl)
          rw [h0, h1, map_zero, map_zero, add_zero]
    | add x y hx hy =>
      rw [map_add]
      have hdecomp_add : ∀ u v : A4 k, decompA k (u + v) = decompA k u + decompA k v := by
        intro u v
        dsimp [decompA]
        have hsum0 :
            (⟨⟨(u + v).c0, (u + v).c1, (u + v).c2, 0⟩, by rw [degA_zero]; rfl⟩ : degA k 0) =
              ⟨⟨u.c0, u.c1, u.c2, 0⟩, by rw [degA_zero]; rfl⟩ +
                ⟨⟨v.c0, v.c1, v.c2, 0⟩, by rw [degA_zero]; rfl⟩ :=
          Subtype.ext (A4.ext rfl rfl rfl (add_zero 0).symm)
        have hsum1 :
            (⟨⟨0, 0, 0, (u + v).c3⟩, by rw [degA_neg1]; exact ⟨rfl, rfl, rfl⟩⟩ : degA k (-1)) =
              ⟨⟨0, 0, 0, u.c3⟩, by rw [degA_neg1]; exact ⟨rfl, rfl, rfl⟩⟩ +
                ⟨⟨0, 0, 0, v.c3⟩, by rw [degA_neg1]; exact ⟨rfl, rfl, rfl⟩⟩ :=
          Subtype.ext (A4.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm rfl)
        rw [hsum0, hsum1, map_add, map_add]
        abel
      rw [hdecomp_add, hx, hy]

private def dA (k : Type) [Field k] : A4 k →ₗ[k] A4 k where
  toFun a := ⟨0, 0, a.c3, 0⟩
  map_add' _ _ := by apply A4.ext <;> simp [c0_add, c1_add, c2_add, c3_add]
  map_smul' _ _ := by apply A4.ext <;> simp [c0_smul, c1_smul, c2_smul, c3_smul]

private def cdgaA (k : Type) [Field k] : OMA.S_mo_314916.CDGA k where
  carrier := A4 k
  deg := degA k
  d := dA k
  d_mem := by
    intro i a ha
    rcases eq_or_ne i (-1) with rfl | hi1
    · rw [show (-1 : ℤ) + 1 = 0 by ring, degA_zero]
      rfl
    · have ha3 : a.c3 = 0 := by
        rcases eq_or_ne i 0 with rfl | hi0
        · rw [degA_zero] at ha; exact ha
        · rw [degA_other k hi0 hi1] at ha
          rw [ha]
          rfl
      have hda0 : dA k a = 0 := by apply A4.ext <;> simp [dA, ha3, c0_zero, c1_zero, c2_zero, c3_zero]
      rw [hda0]
      exact Submodule.zero_mem _
  d_d _ := rfl
  leibniz := by
    intro i a b ha
    rcases eq_or_ne i (-1) with rfl | hi1
    · rw [degA_neg1] at ha
      rcases ha with ⟨ha0, ha1, ha2⟩
      simp only [show ((-1 : ℤ).negOnePow : ℤˣ) = -1 by decide, Units.val_neg, Units.val_one,
        neg_one_zsmul]
      apply A4.ext <;>
        simp [dA, c0_mul, c1_mul, c2_mul, c3_mul, c0_add, c1_add, c2_add, c3_add,
          c0_neg, c1_neg, c2_neg, c3_neg, ha0, ha1, ha2]
    · rcases eq_or_ne i 0 with rfl | hi0
      · rw [degA_zero] at ha
        have ha3 : a.c3 = 0 := ha
        simp only [show ((0 : ℤ).negOnePow : ℤˣ) = 1 by decide, Units.val_one, one_zsmul]
        apply A4.ext <;>
          simp [dA, c0_mul, c1_mul, c2_mul, c3_mul, c0_add, c1_add, c2_add, c3_add, ha3]
      · rw [degA_other k hi0 hi1] at ha
        rw [ha, zero_mul]
        have hd0 : dA k 0 = 0 := map_zero _
        rw [hd0, zero_mul, zero_mul, zero_add, smul_zero]
  comm := by
    intro i j a b ha hb
    rcases eq_or_ne i (-1) with rfl | hi1
    · rw [degA_neg1] at ha
      rcases ha with ⟨ha0, ha1, ha2⟩
      rcases eq_or_ne j (-1) with rfl | hj1
      · rw [degA_neg1] at hb
        rcases hb with ⟨hb0, hb1, hb2⟩
        have h0 : a * b = 0 := by
          apply A4.ext
          · rw [c0_mul, c0_zero, ha0, zero_mul]
          · rw [c1_mul, c1_zero, ha0, ha1, zero_mul, zero_mul, add_zero]
          · rw [c2_mul, c2_zero, ha0, ha1, ha2, hb0, hb1]; ring
          · rw [c3_mul, c3_zero, ha0, hb0, zero_mul, mul_zero, add_zero]
        have h1 : b * a = 0 := by
          apply A4.ext
          · rw [c0_mul, c0_zero, hb0, zero_mul]
          · rw [c1_mul, c1_zero, hb0, hb1, zero_mul, zero_mul, add_zero]
          · rw [c2_mul, c2_zero, hb0, hb1, hb2, ha0, ha1]; ring
          · rw [c3_mul, c3_zero, hb0, ha0, zero_mul, mul_zero, add_zero]
        rw [h0, h1, smul_zero]
      · rcases eq_or_ne j 0 with rfl | hj0
        · simp [mul_comm]
        · rw [degA_other k hj0 hj1] at hb
          rw [hb, mul_zero, zero_mul, smul_zero]
    · rcases eq_or_ne i 0 with rfl | hi0
      · simp [mul_comm]
      · rw [degA_other k hi0 hi1] at ha
        rw [ha, zero_mul, mul_zero, smul_zero]
  sq_zero := by
    intro i a ha hodd
    rcases eq_or_ne i 0 with rfl | hi0
    · exact absurd hodd (by decide)
    · rcases eq_or_ne i (-1) with rfl | hi1
      · rw [degA_neg1] at ha
        rcases ha with ⟨ha0, ha1, ha2⟩
        apply A4.ext
        · rw [c0_mul, c0_zero, ha0, zero_mul]
        · rw [c1_mul, c1_zero, ha0, ha1, zero_mul, add_zero]
        · rw [c2_mul, c2_zero, ha0, ha1, ha2]; ring
        · rw [c3_mul, c3_zero, ha0, mul_zero, zero_mul, add_zero]
      · rw [degA_other k hi0 hi1] at ha
        rw [ha, mul_zero]

private structure B2 (k : Type) where
  b0 : k
  b1 : k

private lemma B2.ext {k : Type} {x y : B2 k} (h0 : x.b0 = y.b0) (h1 : x.b1 = y.b1) : x = y := by
  cases x
  cases y
  simp_all

private def zeroB2 (k : Type) [Field k] : B2 k := ⟨0, 0⟩
private def oneB2 (k : Type) [Field k] : B2 k := ⟨1, 0⟩
private def addB2 {k : Type} [Field k] (a b : B2 k) : B2 k := ⟨a.b0 + b.b0, a.b1 + b.b1⟩
private def negB2 {k : Type} [Field k] (a : B2 k) : B2 k := ⟨-a.b0, -a.b1⟩
private def mulB2 {k : Type} [Field k] (a b : B2 k) : B2 k :=
  ⟨a.b0 * b.b0, a.b0 * b.b1 + a.b1 * b.b0⟩
private def smulB2 {k : Type} [Field k] (r : k) (a : B2 k) : B2 k := ⟨r * a.b0, r * a.b1⟩

private instance instZeroB2 (k : Type) [Field k] : Zero (B2 k) := ⟨zeroB2 k⟩
private instance instOneB2 (k : Type) [Field k] : One (B2 k) := ⟨oneB2 k⟩
private instance instAddB2 (k : Type) [Field k] : Add (B2 k) := ⟨addB2⟩
private instance instNegB2 (k : Type) [Field k] : Neg (B2 k) := ⟨negB2⟩
private instance instMulB2 (k : Type) [Field k] : Mul (B2 k) := ⟨mulB2⟩
private instance instSMulB2 (k : Type) [Field k] : SMul k (B2 k) := ⟨smulB2⟩

private lemma b0_zero (k : Type) [Field k] : (0 : B2 k).b0 = 0 := rfl
private lemma b1_zero (k : Type) [Field k] : (0 : B2 k).b1 = 0 := rfl
private lemma b0_one (k : Type) [Field k] : (1 : B2 k).b0 = 1 := rfl
private lemma b1_one (k : Type) [Field k] : (1 : B2 k).b1 = 0 := rfl
private lemma b0_add {k : Type} [Field k] (a b : B2 k) : (a + b).b0 = a.b0 + b.b0 := rfl
private lemma b1_add {k : Type} [Field k] (a b : B2 k) : (a + b).b1 = a.b1 + b.b1 := rfl
private lemma b0_neg {k : Type} [Field k] (a : B2 k) : (-a).b0 = -a.b0 := rfl
private lemma b1_neg {k : Type} [Field k] (a : B2 k) : (-a).b1 = -a.b1 := rfl
private lemma b0_mul {k : Type} [Field k] (a b : B2 k) : (a * b).b0 = a.b0 * b.b0 := rfl
private lemma b1_mul {k : Type} [Field k] (a b : B2 k) : (a * b).b1 = a.b0 * b.b1 + a.b1 * b.b0 := rfl
private lemma b0_smul {k : Type} [Field k] (r : k) (a : B2 k) : (r • a).b0 = r * a.b0 := rfl
private lemma b1_smul {k : Type} [Field k] (r : k) (a : B2 k) : (r • a).b1 = r * a.b1 := rfl

private instance instCommRingB2 (k : Type) [Field k] : CommRing (B2 k) where
  sub a b := a + -b
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  natCast n := ⟨(n : k), 0⟩
  intCast z := ⟨(z : k), 0⟩
  add_assoc a b c := by apply B2.ext <;> simp only [b0_add, b1_add] <;> ring
  zero_add a := by apply B2.ext <;> simp only [b0_add, b1_add, b0_zero, b1_zero] <;> ring
  add_zero a := by apply B2.ext <;> simp only [b0_add, b1_add, b0_zero, b1_zero] <;> ring
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by apply B2.ext <;> simp only [b0_add, b1_add, b0_neg, b1_neg, b0_zero, b1_zero] <;> ring
  sub_eq_add_neg _ _ := rfl
  add_comm a b := by apply B2.ext <;> simp only [b0_add, b1_add] <;> ring
  left_distrib a b c := by apply B2.ext <;> simp only [b0_mul, b1_mul, b0_add, b1_add] <;> ring
  right_distrib a b c := by apply B2.ext <;> simp only [b0_mul, b1_mul, b0_add, b1_add] <;> ring
  zero_mul a := by apply B2.ext <;> simp only [b0_mul, b1_mul, b0_zero, b1_zero] <;> ring
  mul_zero a := by apply B2.ext <;> simp only [b0_mul, b1_mul, b0_zero, b1_zero] <;> ring
  mul_assoc a b c := by apply B2.ext <;> simp only [b0_mul, b1_mul] <;> ring
  one_mul a := by apply B2.ext <;> simp only [b0_mul, b1_mul, b0_one, b1_one] <;> ring
  mul_one a := by apply B2.ext <;> simp only [b0_mul, b1_mul, b0_one, b1_one] <;> ring
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast_zero := by apply B2.ext <;> simp [b0_zero, b1_zero]
  natCast_succ n := by
    apply B2.ext
    · change ((n + 1 : ℕ) : k) = (n : k) + 1; simp
    · change (0 : k) = 0 + 0; simp
  intCast_ofNat n := by
    apply B2.ext
    · change ((n : ℤ) : k) = (n : k); simp
    · rfl
  intCast_negSucc n := by
    apply B2.ext
    · change ((Int.negSucc n : ℤ) : k) = -((n + 1 : ℕ) : k); simp
    · change (0 : k) = -0; simp
  mul_comm a b := by apply B2.ext <;> simp only [b0_mul, b1_mul] <;> ring

private lemma b0_sub {k : Type} [Field k] (a b : B2 k) : (a - b).b0 = a.b0 - b.b0 := by
  rw [sub_eq_add_neg, b0_add, b0_neg, sub_eq_add_neg]
private lemma b1_sub {k : Type} [Field k] (a b : B2 k) : (a - b).b1 = a.b1 - b.b1 := by
  rw [sub_eq_add_neg, b1_add, b1_neg, sub_eq_add_neg]

private instance instModuleB2 (k : Type) [Field k] : Module k (B2 k) where
  one_smul a := by apply B2.ext <;> simp only [b0_smul, b1_smul, one_mul]
  mul_smul r s a := by apply B2.ext <;> simp only [b0_smul, b1_smul] <;> ring
  smul_zero r := by apply B2.ext <;> simp only [b0_smul, b1_smul, b0_zero, b1_zero, mul_zero]
  smul_add r a b := by apply B2.ext <;> simp only [b0_smul, b1_smul, b0_add, b1_add] <;> ring
  add_smul r s a := by apply B2.ext <;> simp only [b0_smul, b1_smul, b0_add, b1_add] <;> ring
  zero_smul a := by apply B2.ext <;> simp only [b0_smul, b1_smul, b0_zero, b1_zero, zero_mul]

private def algHomB2 (k : Type) [Field k] : k →+* B2 k where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' r s := by (apply B2.ext <;> simp only [b0_mul, b1_mul]); ring
  map_zero' := rfl
  map_add' r s := by (apply B2.ext <;> simp only [b0_add, b1_add]); ring

private instance instAlgebraB2 (k : Type) [Field k] : Algebra k (B2 k) where
  algebraMap := algHomB2 k
  commutes' r a := by
    change algHomB2 k r * a = a * algHomB2 k r
    have h0 : (algHomB2 k r).b0 = r := rfl
    have h1 : (algHomB2 k r).b1 = 0 := rfl
    apply B2.ext <;> simp only [b0_mul, b1_mul, h0, h1] <;> ring
  smul_def' r a := by
    change r • a = algHomB2 k r * a
    have h0 : (algHomB2 k r).b0 = r := rfl
    have h1 : (algHomB2 k r).b1 = 0 := rfl
    (apply B2.ext <;> simp only [b0_smul, b1_smul, b0_mul, b1_mul, h0, h1]); ring

private def degB (k : Type) [Field k] (i : ℤ) : Submodule k (B2 k) :=
  if i = 0 then ⊤ else ⊥

private lemma degB_zero (k : Type) [Field k] : degB k 0 = ⊤ := if_pos rfl
private lemma degB_ne (k : Type) [Field k] {i : ℤ} (h0 : i ≠ 0) : degB k i = ⊥ := if_neg h0

private instance instGradedAlgebraB2 (k : Type) [Field k] : GradedAlgebra (degB k) where
  one_mem := by rw [degB_zero]; trivial
  mul_mem := by
    intro i j a b ha hb
    rcases eq_or_ne i 0 with rfl | hi0
    · rcases eq_or_ne j 0 with rfl | hj0
      · rw [zero_add, degB_zero]; trivial
      · rw [degB_ne k hj0] at hb
        rw [hb, mul_zero]
        exact Submodule.zero_mem _
    · rw [degB_ne k hi0] at ha
      rw [ha, zero_mul]
      exact Submodule.zero_mem _
  decompose' b := DirectSum.of (fun i => degB k i) 0 ⟨b, by rw [degB_zero]; trivial⟩
  left_inv b := by simp
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      dsimp only
      have h0 : (⟨(0 : B2 k), by rw [degB_zero]; trivial⟩ : degB k 0) = 0 := Subtype.ext rfl
      rw [map_zero, h0, map_zero]
    | of i y =>
      rcases y with ⟨y, hy⟩
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      rcases eq_or_ne i 0 with rfl | hi0
      · rfl
      · rw [degB_ne k hi0] at hy
        have hy0 : y = 0 := hy
        have hsub : (⟨y, by rw [degB_ne k hi0]; exact hy⟩ : degB k i) = 0 := Subtype.ext hy0
        rw [hsub, map_zero, ZeroMemClass.coe_zero]
        have h0 : (⟨(0 : B2 k), by rw [degB_zero]; trivial⟩ : degB k 0) = 0 := Subtype.ext rfl
        rw [h0, map_zero]
    | add x y hx hy =>
      rw [map_add]
      dsimp only
      dsimp only at hx hy
      have hadd : ∀ u v : B2 k,
          DirectSum.of (fun i => degB k i) 0 ⟨u + v, by rw [degB_zero]; trivial⟩ =
            DirectSum.of (fun i => degB k i) 0 ⟨u, by rw [degB_zero]; trivial⟩ +
              DirectSum.of (fun i => degB k i) 0 ⟨v, by rw [degB_zero]; trivial⟩ := by
        intro u v
        rw [← map_add]
        rfl
      rw [hadd]
      conv_rhs => rw [← hx, ← hy]

private def cdgaB (k : Type) [Field k] : OMA.S_mo_314916.CDGA k where
  carrier := B2 k
  deg := degB k
  d := 0
  d_mem := fun _ _ _ => Submodule.zero_mem _
  d_d _ := rfl
  leibniz _ _ _ _ := by simp
  comm i j a b ha _ := by
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [mul_comm]
    · rw [degB_ne k hi0] at ha
      rw [ha, zero_mul, mul_zero, smul_zero]
  sq_zero i a ha hodd := by
    rcases eq_or_ne i 0 with rfl | hi0
    · exact absurd hodd (by decide)
    · rw [degB_ne k hi0] at ha
      rw [ha, mul_zero]

private def idealM (k : Type) [Field k] : Ideal (A4 k) where
  carrier := {a | a.c0 = 0}
  zero_mem' := rfl
  add_mem' := fun ha hb => by
    change _ + _ = 0
    rw [show _ = (0 : k) from ha, show _ = (0 : k) from hb, add_zero]
  smul_mem' c a ha := by
    change c.c0 * a.c0 = 0
    rw [show a.c0 = 0 from ha, mul_zero]

private def augA (k : Type) [Field k] : A4 k →+* k where
  toFun a := a.c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma idealM_maximal (k : Type) [Field k] : (idealM k).IsMaximal := by
  have hker : RingHom.ker (augA k) = idealM k := by
    ext a
    rfl
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective (augA k) fun r => ⟨⟨r, 0, 0, 0⟩, rfl⟩

private lemma idealM_twoSided (k : Type) [Field k] : (idealM k).IsTwoSided :=
  ⟨fun {a b} ha => by rw [mul_comm]; exact (idealM k).mul_mem_left b ha⟩

private lemma idealM_homog (k : Type) [Field k] :
    Ideal.IsHomogeneous (degA k) (idealM k) := by
  intro i a ha
  change ((DirectSum.decompose (degA k) a i : degA k i) : A4 k).c0 = 0
  have hdec : DirectSum.decompose (degA k) a = decompA k a := rfl
  rw [hdec]
  dsimp [decompA]
  simp only [c0_add]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [DirectSum.of_eq_same, DirectSum.of_apply, dif_neg (by decide : (-1 : ℤ) ≠ 0),
      ZeroMemClass.coe_zero, c0_zero, add_zero]
    exact ha
  · rcases eq_or_ne i (-1) with rfl | hi1
    · rw [DirectSum.of_apply, dif_neg (by decide : (0 : ℤ) ≠ -1),
        DirectSum.of_eq_same, ZeroMemClass.coe_zero, c0_zero, zero_add]
    · rw [DirectSum.of_apply, dif_neg hi0.symm, DirectSum.of_apply, dif_neg hi1.symm,
        ZeroMemClass.coe_zero, c0_zero, add_zero]

private def idealN (k : Type) [Field k] : Ideal (B2 k) where
  carrier := {b | b.b0 = 0}
  zero_mem' := rfl
  add_mem' := fun ha hb => by
    change _ + _ = 0
    rw [show _ = (0 : k) from ha, show _ = (0 : k) from hb, add_zero]
  smul_mem' c b hb := by
    change c.b0 * b.b0 = 0
    rw [show b.b0 = 0 from hb, mul_zero]

private def augB (k : Type) [Field k] : B2 k →+* k where
  toFun b := b.b0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma idealN_maximal (k : Type) [Field k] : (idealN k).IsMaximal := by
  have hker : RingHom.ker (augB k) = idealN k := by
    ext b
    rfl
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective (augB k) fun r => ⟨⟨r, 0⟩, rfl⟩

private lemma idealN_twoSided (k : Type) [Field k] : (idealN k).IsTwoSided :=
  ⟨fun {a b} ha => by rw [mul_comm]; exact (idealN k).mul_mem_left b ha⟩

private lemma idealN_homog (k : Type) [Field k] :
    Ideal.IsHomogeneous (degB k) (idealN k) := by
  intro i b hb
  change ((DirectSum.decompose (degB k) b i : degB k i) : B2 k).b0 = 0
  have hdec : DirectSum.decompose (degB k) b =
      DirectSum.of (fun j => degB k j) 0 ⟨b, by rw [degB_zero]; trivial⟩ := rfl
  rw [hdec]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [DirectSum.of_eq_same]
    exact hb
  · rw [DirectSum.of_apply, dif_neg hi0.symm, ZeroMemClass.coe_zero, b0_zero]

private def phi (k : Type) [Field k] : A4 k →ₐ[k] B2 k where
  toFun a := ⟨a.c0, a.c1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end OMA.P_mo_314916

/-- Disproves the general quotient quasi-isomorphism claim over every field `k`
    via `A = k[t, x] / (t³, tx, x²)` (`deg x = -1`, `d x = t²`) and `B = k[t] / (t²)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_314916.main := by
  intro k _ hforall
  have hqi := hforall
    (OMA.P_mo_314916.cdgaA k)
    (OMA.P_mo_314916.cdgaB k)
    (OMA.P_mo_314916.idealM k)
    (OMA.P_mo_314916.idealN k)
    (OMA.P_mo_314916.phi k)
    (fun i hi => OMA.P_mo_314916.degA_other k (ne_of_gt hi) (by omega))
    (fun i hi => OMA.P_mo_314916.degB_ne k (ne_of_gt hi))
    (OMA.P_mo_314916.idealM_maximal k)
    (OMA.P_mo_314916.idealM_twoSided k)
    (OMA.P_mo_314916.idealM_homog k)
    (fun _ _ => rfl)
    (OMA.P_mo_314916.idealN_maximal k)
    (OMA.P_mo_314916.idealN_twoSided k)
    (OMA.P_mo_314916.idealN_homog k)
    (fun _ _ => Submodule.zero_mem _)
    (by
      intro i a ha
      change a ∈ OMA.P_mo_314916.degA k i at ha
      change (OMA.P_mo_314916.phi k) a ∈ OMA.P_mo_314916.degB k i
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [OMA.P_mo_314916.degB_zero]; trivial
      · have hzero : (OMA.P_mo_314916.phi k) a = 0 := by
          rcases eq_or_ne i (-1) with rfl | hi1
          · rw [OMA.P_mo_314916.degA_neg1] at ha
            rcases ha with ⟨h0, h1, _⟩
            exact OMA.P_mo_314916.B2.ext h0 h1
          · rw [OMA.P_mo_314916.degA_other k hi0 hi1] at ha
            rw [ha, map_zero]
        rw [hzero]
        exact Submodule.zero_mem _)
    (fun _ => rfl)
    (by
      constructor
      · intro y _
        refine ⟨⟨y.b0, y.b1, 0, 0⟩, Submodule.zero_mem _, 0, ?_⟩
        rw [Submodule.mem_bot]
        have hy_zero : (y - y - (0 : (OMA.P_mo_314916.cdgaB k).carrier)) = 0 := by
          rw [sub_self, sub_zero]
        exact hy_zero
      · intro x hx ⟨z, hz⟩
        rw [Submodule.mem_bot] at hx hz
        have hx3 : x.c3 = 0 := by
          have hx' := congrArg OMA.P_mo_314916.A4.c2 hx
          exact hx'
        have hphi : (OMA.P_mo_314916.phi k) x = 0 := by
          have hz' : (OMA.P_mo_314916.phi k) x - 0 = 0 := hz
          rwa [sub_zero] at hz'
        have hx0 : x.c0 = 0 := congrArg OMA.P_mo_314916.B2.b0 hphi
        have hx1 : x.c1 = 0 := congrArg OMA.P_mo_314916.B2.b1 hphi
        refine ⟨⟨0, 0, 0, x.c2⟩, ?_⟩
        rw [Submodule.mem_bot]
        have hx_eq : x = (OMA.P_mo_314916.cdgaA k).d ⟨0, 0, 0, x.c2⟩ := by
          apply OMA.P_mo_314916.A4.ext
          · exact hx0
          · exact hx1
          · rfl
          · exact hx3
        rw [← hx_eq, sub_self])
    (fun _ ha => ha)
  have hsq_le : OMA.S_mo_314916.sq (k := k) (OMA.P_mo_314916.idealM k) ≤ OMA.P_mo_314916.degA0 k := by
    rw [OMA.S_mo_314916.sq, Submodule.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    change (a * b).c3 = 0
    rw [OMA.P_mo_314916.c3_mul, show a.c0 = 0 from ha, show b.c0 = 0 from hb, zero_mul, mul_zero, add_zero]
  let x : (OMA.P_mo_314916.cdgaA k).carrier := ⟨0, 0, 0, 1⟩
  have hdx : (OMA.P_mo_314916.cdgaA k).d x ∈ OMA.S_mo_314916.sq (k := k) (OMA.P_mo_314916.idealM k) := by
    rw [OMA.S_mo_314916.sq]
    apply Submodule.subset_span
    refine ⟨⟨0, 1, 0, 0⟩, rfl, ⟨0, 1, 0, 0⟩, rfl, ?_⟩
    have hmul : (⟨0, 1, 0, 0⟩ : OMA.P_mo_314916.A4 k) * ⟨0, 1, 0, 0⟩ = ⟨0, 0, 1, 0⟩ := by
      apply OMA.P_mo_314916.A4.ext <;>
        simp [OMA.P_mo_314916.c0_mul, OMA.P_mo_314916.c1_mul,
          OMA.P_mo_314916.c2_mul, OMA.P_mo_314916.c3_mul]
    exact hmul
  obtain ⟨w, hw⟩ := hqi.2 x hdx ⟨0, by
    have hzero : (0 : (OMA.P_mo_314916.cdgaB k).carrier) - 0 = 0 := sub_self 0
    change (0 : (OMA.P_mo_314916.cdgaB k).carrier) - 0 ∈ _
    rw [hzero]
    exact Submodule.zero_mem _⟩
  have hw0 := hsq_le hw
  change (1 : k) + -0 = 0 at hw0
  rw [neg_zero, add_zero] at hw0
  exact one_ne_zero hw0
