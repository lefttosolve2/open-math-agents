import OMAStatements.S_mo_186098

/-!
# Disproof of MO 186098 (Case 2): No Beggs–Brzeziński DGA Model Structure

We prove that for every field `k` (of any characteristic), for both the
`ι(B^0)`-balanced tensor product and the `k`-tensor product, there is no Quillen
model structure on non-negatively graded (not necessarily graded-commutative)
unital DGAs over `k` with weak equivalences equal to quasi-isomorphisms and
either fibrations or cofibrations equal to the Beggs–Brzeziński Case 2 maps
(with or without injectivity):

1. **Composition failure (fibrations or cofibrations = Case 2)**:
   `B = Λ(x) ↪ C = Λ(x, y) ↠ A = Λ(x, y)/(x ∧ y)` are two Case 2 maps between
   connected degree-1-generated DGAs whose composition fails Case 2 at `(n, p) = (2, 1)`.
2. **Factorization failure (fibrations = injective + Case 2)**:
   The augmentation `B = Λ(x) → k` cannot factor as a quasi-isomorphism `j : B → Z`
   followed by an injective DGA map `p : Z → k`, because injectivity forces `Z^1 = 0`
   and hence `H^1(Z) = 0 ≠ H^1(B)`.
3. **Cobase-change failure (cofibrations = injective + Case 2)**:
   The pushout `i_D : D → P` of the injective Case 2 map `ι : B = Λ(x) ↪ C = Λ(x, y)`
   along `g : B ↪ D = k⟨x, z⟩/(x², xz, zx, z²)` fails Case 2 at `(n, p) = (3, 1)`
   because `X · (Y · Z) = -(Y · (X · Z)) = 0` in `P` while `X ⊗ [Y · Z] ≠ 0`, detected
   by universal-property maps `P → D` and `P → E = k ⊕ kȳ ⊕ kz̄ ⊕ k(ȳz̄)` (`z̄ȳ = 0`).
-/

namespace OMA.P_mo_186098

open CategoryTheory HomotopicalAlgebra OMA.S_mo_186098

section ConnectedHelpers

variable {k : Type} [Field k]

/-- A DGA `B` is connected when `B^0` consists of scalar multiples of `1`. -/
def IsConnectedDGA (B : DGA k) : Prop :=
  ∀ b ∈ B.grade 0, ∃ c : k, b = algebraMap k B.carrier c

lemma dgaHom_ext {B A : DGA k} {f g : DGAHom B A} (h : f.toAlgHom = g.toAlgHom) :
    (f : B ⟶ A) = g := by
  cases f; cases g; cases h; rfl

lemma balancedSub_eq_bot_of_connected {B A : DGA k} (hB : IsConnectedDGA B)
    (f : DGAHom B A) (p q : ℕ) : balancedSub f p q = ⊥ := by
  rw [eq_bot_iff, Submodule.span_le]
  rintro t ⟨β, b₀, ξ, rfl⟩
  obtain ⟨c, hc⟩ := hB b₀.1 b₀.2
  have hfb₀ : f.toAlgHom b₀.1 = algebraMap k A.carrier c := by
    rw [hc, AlgHom.commutes]
  have hβr :
      (⟨β.1 * f.toAlgHom b₀.1, by
        rcases β.2 with ⟨b, hb, hfb⟩
        refine ⟨b * b₀.1, ?_, ?_⟩
        · exact Eq.ndrec (motive := fun m => b * b₀.1 ∈ B.grade m)
            (SetLike.GradedMul.mul_mem hb b₀.2) (Nat.add_zero p)
        · change f.toAlgHom (b * b₀.1) = β.1 * f.toAlgHom b₀.1
          rw [map_mul]
          exact congrArg (· * f.toAlgHom b₀.1) hfb⟩ : imgGrade f p) = c • β := by
    apply Subtype.ext
    change β.1 * f.toAlgHom b₀.1 = c • β.1
    rw [hfb₀, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have hξl :
      (⟨f.toAlgHom b₀.1 * ξ.1, by
        exact Eq.ndrec (motive := fun m => f.toAlgHom b₀.1 * ξ.1 ∈ A.grade m)
          (SetLike.GradedMul.mul_mem (f.map_grade 0 b₀.1 b₀.2) ξ.2) (Nat.zero_add q)⟩ :
        A.grade q) = c • ξ := by
    apply Subtype.ext
    change f.toAlgHom b₀.1 * ξ.1 = c • ξ.1
    rw [hfb₀, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  change TensorProduct.tmul k _ (Submodule.Quotient.mk ξ) -
      TensorProduct.tmul k β (Submodule.Quotient.mk _) = 0
  rw [hβr, hξl, Submodule.Quotient.mk_smul, TensorProduct.smul_tmul, sub_self]

lemma isBBFibration_iff_bijective_of_connected {B A : DGA k} (hB : IsConnectedDGA B)
    (tr : TensorRing) (f : DGAHom B A) :
    IsBBFibration tr f ↔
      ∀ (n p : ℕ) (hp : p ≤ n), Function.Bijective (bbMapOverField f p n hp) := by
  cases tr with
  | overField => rfl
  | overImageB0 =>
    simp only [IsBBFibration]
    constructor <;> intro h n p hp
    · obtain ⟨hsurj, hker⟩ := h n p hp
      rw [balancedSub_eq_bot_of_connected hB] at hker
      refine ⟨fun x y hxy => ?_, hsurj⟩
      have hmem : x - y ∈ LinearMap.ker (bbMapOverField f p n hp) := by
        rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
      rw [hker, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    · obtain ⟨hinj, hsurj⟩ := h n p hp
      refine ⟨hsurj, ?_⟩
      rw [balancedSub_eq_bot_of_connected hB, eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [Submodule.mem_bot]
      exact hinj (hx.trans (map_zero _).symm)

lemma filtSub_le_grade {B A : DGA k} (f : DGAHom B A) (p n : ℕ) :
    filtSub f p n ≤ A.grade n := by
  rw [Submodule.span_le]
  rintro _ ⟨r, _, hrn, b, hb, a, ha, rfl⟩
  have hm := SetLike.GradedMul.mul_mem (f.map_grade r b hb) ha
  rwa [Nat.add_sub_of_le hrn] at hm

lemma imgGrade_zero_of_connected {B A : DGA k} (hB : IsConnectedDGA B) (f : DGAHom B A)
    (β : imgGrade f 0) :
    ∃ c : k, β = c • ⟨1, ⟨1, SetLike.GradedOne.one_mem, map_one f.toAlgHom⟩⟩ := by
  rcases β.2 with ⟨b, hb, hfb⟩
  obtain ⟨c, rfl⟩ := hB b hb
  refine ⟨c, Subtype.ext ?_⟩
  change β.1 = c • (1 : A.carrier)
  rw [← hfb]
  change f.toAlgHom (algebraMap k B.carrier c) = c • (1 : A.carrier)
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

/-- For any morphism out of a connected DGA, the `p = 0` Beggs–Brzeziński map is bijective. -/
lemma bbMapOverField_zero_bijective {B A : DGA k} (hB : IsConnectedDGA B)
    (f : DGAHom B A) (n : ℕ) :
    Function.Bijective (bbMapOverField f 0 n (Nat.zero_le n)) := by
  let oneImg : imgGrade f 0 := ⟨1, ⟨1, SetLike.GradedOne.one_mem, map_one f.toAlgHom⟩⟩
  let toFib : filtSub f 0 n →ₗ[k] fiberForm f (n - 0) :=
    { toFun := fun a => Submodule.Quotient.mk ⟨a.1, by simpa using filtSub_le_grade f 0 n a.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let liftToFib : grFilt f 0 n →ₗ[k] fiberForm f (n - 0) :=
    Submodule.liftQ ((filtSub f 1 n).comap (filtSub f 0 n).subtype) toFib (fun a ha => by
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (⟨a.1, _⟩ : A.grade (n - 0)) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      simpa using Submodule.mem_comap.mp ha)
  let invMap : grFilt f 0 n →ₗ[k] TensorProduct k (imgGrade f 0) (fiberForm f (n - 0)) :=
    { toFun := fun x => TensorProduct.tmul k oneImg (liftToFib x)
      map_add' := fun x y => by simp [map_add, TensorProduct.tmul_add]
      map_smul' := fun c x => by simp [map_smul, TensorProduct.tmul_smul] }
  refine Function.bijective_iff_has_inverse.mpr ⟨invMap, ?_, ?_⟩
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul β q =>
      obtain ⟨c, rfl⟩ := imgGrade_zero_of_connected hB f β
      refine Quotient.inductionOn' q fun ξ => ?_
      change TensorProduct.tmul k oneImg
        (liftToFib (bbRawBilin f 0 n (Nat.zero_le n) (c • oneImg) ξ)) =
        TensorProduct.tmul k (c • oneImg) (Submodule.Quotient.mk ξ)
      have h1 :
          liftToFib (bbRawBilin f 0 n (Nat.zero_le n) (c • oneImg) ξ) =
            c • Submodule.Quotient.mk ξ := by
        have hmem : (c • (1 : A.carrier)) * ξ.1 ∈ A.grade (n - 0) := by
          rw [smul_mul_assoc, one_mul]; exact Submodule.smul_mem _ c ξ.2
        change Submodule.Quotient.mk (⟨(c • (1 : A.carrier)) * ξ.1, hmem⟩ : A.grade (n - 0)) =
          c • Submodule.Quotient.mk ξ
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        apply Subtype.ext
        change (c • (1 : A.carrier)) * ξ.1 = c • ξ.1
        rw [smul_mul_assoc, one_mul]
      rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · intro y
    refine Quotient.inductionOn' y fun a => ?_
    change Submodule.Quotient.mk (⟨1 * a.1, _⟩ : filtSub f 0 n) = Submodule.Quotient.mk a
    congr 1
    exact Subtype.ext (one_mul a.1)

lemma tensor_tmul_ne_zero {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N]
    (φ : M →ₗ[k] k) (ψ : N →ₗ[k] k) (m : M) (n : N)
    (hm : φ m = 1) (hn : ψ n = 1) :
    TensorProduct.tmul k m n ≠ 0 := by
  let bil : M →ₗ[k] N →ₗ[k] k :=
    LinearMap.mk₂ k (fun x y => φ x * ψ y)
      (fun _ _ _ => by simp [map_add, add_mul])
      (fun _ _ _ => by simp [map_smul, smul_eq_mul, mul_assoc])
      (fun _ _ _ => by simp [map_add, mul_add])
      (fun _ _ _ => by simp [map_smul, smul_eq_mul, mul_left_comm])
  intro h0
  have h1 : TensorProduct.lift bil (TensorProduct.tmul k m n) = 0 := by rw [h0, map_zero]
  simp only [TensorProduct.lift.tmul, bil, LinearMap.mk₂_apply, hm, hn, mul_one] at h1
  exact one_ne_zero h1

lemma subsingleton_bijective {M N : Type} [Subsingleton M] [Subsingleton N]
    [Nonempty M] [Nonempty N] (f : M → N) : Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨Classical.arbitrary M, Subsingleton.elim _ y⟩⟩

lemma tensor_subsingleton_left {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [Subsingleton M] :
    Subsingleton (TensorProduct k M N) := by
  refine ⟨fun x y => ?_⟩
  have hz : ∀ t : TensorProduct k M N, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hz x, hz y]

lemma tensor_subsingleton_right {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [Subsingleton N] :
    Subsingleton (TensorProduct k M N) := by
  refine ⟨fun x y => ?_⟩
  have hz : ∀ t : TensorProduct k M N, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q => rw [Subsingleton.elim q 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hz x, hz y]

/-- Generic `DirectSum.Decomposition` from an additive `decompose'` matching `of` on each grade. -/
abbrev decompOfAddHom {A : Type} [AddCommGroup A] [Module k A] (g : ℕ → Submodule k A)
    (dec : A →+ DirectSum ℕ (fun n => ↥(g n)))
    (hleft : ∀ a, DirectSum.coeAddMonoidHom g (dec a) = a)
    (hof : ∀ (i : ℕ) (v : ↥(g i)), dec v.1 = DirectSum.of (fun n => ↥(g n)) i v) :
    DirectSum.Decomposition g where
  decompose' := dec
  left_inv := hleft
  right_inv := fun x => by
    induction x using DirectSum.induction_on with
    | zero => simp [map_zero]
    | of i v => simp [DirectSum.coeAddMonoidHom_of, hof]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

end ConnectedHelpers

/-! ## Explicit finite-dimensional connected DGAs with `d = 0` -/

/-- Carrier of `B = Λ(x) = k ⊕ kx` (`deg x = 1`, `x² = 0`). -/
structure BCarrier (k : Type) where
  c0 : k
  c1 : k

lemma BCarrier.eq_of {k : Type} {a b : BCarrier k}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) : a = b := by
  cases a; cases b; simp_all

/-- Carrier of `A = k ⊕ k e₁ ⊕ k e₂` (both `Λ(x, y)/(xy)` and `D = k⟨x, z⟩/(deg ≥ 2)`). -/
structure ACarrier (k : Type) where
  c0 : k
  c1 : k
  c2 : k

lemma ACarrier.eq_of {k : Type} {a b : ACarrier k}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; simp_all

/-- Unified 4-dimensional graded algebra `k ⊕ k e₁ ⊕ k e₂ ⊕ k e₁₂` with
`e₁ * e₂ = e₁₂`, `e₂ * e₁ = s • e₁₂`, and `e₁² = e₂² = 0`.
Setting `s = -1` gives `C = Λ(x, y)`; setting `s = 0` gives `E = k ⊕ kȳ ⊕ kz̄ ⊕ k(ȳz̄)`. -/
structure QCarrier (k : Type) (s : k) where
  c0 : k
  c1 : k
  c2 : k
  c12 : k

lemma QCarrier.eq_of {k : Type} {s : k} {a b : QCarrier k s}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h12 : a.c12 = b.c12) : a = b := by
  cases a; cases b; simp_all

section CounterexampleDGAs

variable (k : Type) [Field k]

/-- Ground field `k` concentrated in degree `0`. -/
def kGrade : ℕ → Submodule k k
  | 0 => ⊤
  | _ + 1 => ⊥

abbrev dgaK : DGA k where
  carrier := k
  ring := inferInstance
  algebra := inferInstance
  grade := kGrade k
  gradedAlgebra := by
    letI : SetLike.GradedMonoid (kGrade k) :=
      { one_mem := trivial
        mul_mem := fun {i j} x y hx hy => by
          match i, j with
          | 0, 0 => trivial
          | 0, _ + 1 =>
            have hy0 : y = 0 := (Submodule.mem_bot k).mp hy
            rw [hy0, mul_zero]; exact Submodule.zero_mem _
          | _ + 1, _ =>
            have hx0 : x = 0 := (Submodule.mem_bot k).mp hx
            rw [hx0, zero_mul]; exact Submodule.zero_mem _ }
    letI : DirectSum.Decomposition (kGrade k) :=
      decompOfAddHom (kGrade k)
        { toFun := fun x => DirectSum.of (fun n => ↥(kGrade k n)) 0 ⟨x, trivial⟩
          map_zero' := by
            have hz : (⟨(0 : k), trivial⟩ : ↥(kGrade k 0)) = 0 := rfl
            rw [hz, map_zero]
          map_add' := fun a b => by
            have ha : (⟨a + b, trivial⟩ : ↥(kGrade k 0)) = ⟨a, trivial⟩ + ⟨b, trivial⟩ := rfl
            rw [ha, map_add] }
        (fun x => by simp)
        (fun i v => by
          cases i with
          | zero => rfl
          | succ i =>
            have hv : v = 0 := Subtype.ext ((Submodule.mem_bot k).mp v.2)
            subst hv
            have hz : (⟨(0 : k), trivial⟩ : ↥(kGrade k 0)) = 0 := rfl
            change DirectSum.of (fun n => ↥(kGrade k n)) 0 ⟨(0 : k), trivial⟩ = _
            rw [hz, map_zero, map_zero])
    exact { toGradedMonoid := inferInstance, toDecomposition := inferInstance }
  d := 0
  d_mapsTo := fun _ _ _ => Submodule.zero_mem _
  d_sq := fun _ => rfl
  d_mul := fun _ _ _ _ => by simp

instance : AddCommGroup (BCarrier k) where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.c0, -a.c1⟩
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1⟩
  nsmul n a := ⟨n • a.c0, n • a.c1⟩
  zsmul z a := ⟨z • a.c0, z • a.c1⟩
  nsmul_zero a := BCarrier.eq_of (zero_nsmul a.c0) (zero_nsmul a.c1)
  nsmul_succ n a := BCarrier.eq_of (succ_nsmul a.c0 n) (succ_nsmul a.c1 n)
  zsmul_zero' a := BCarrier.eq_of (zero_zsmul a.c0) (zero_zsmul a.c1)
  zsmul_succ' n a := BCarrier.eq_of (SubNegMonoid.zsmul_succ' n a.c0)
    (SubNegMonoid.zsmul_succ' n a.c1)
  zsmul_neg' n a := BCarrier.eq_of (SubNegMonoid.zsmul_neg' n a.c0)
    (SubNegMonoid.zsmul_neg' n a.c1)
  add_assoc _ _ _ := BCarrier.eq_of (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := BCarrier.eq_of (zero_add _) (zero_add _)
  add_zero _ := BCarrier.eq_of (add_zero _) (add_zero _)
  neg_add_cancel _ := BCarrier.eq_of (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := BCarrier.eq_of (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := BCarrier.eq_of (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Ring (BCarrier k) where
  one := ⟨1, 0⟩
  mul a b := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0⟩
  mul_assoc a b c := BCarrier.eq_of
    (by show (a.c0 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c0); ring)
    (by show (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring)
  one_mul a := BCarrier.eq_of (by show 1 * a.c0 = a.c0; ring)
    (by show 1 * a.c1 + 0 * a.c0 = a.c1; ring)
  mul_one a := BCarrier.eq_of (by show a.c0 * 1 = a.c0; ring)
    (by show a.c0 * 0 + a.c1 * 1 = a.c1; ring)
  left_distrib a b c := BCarrier.eq_of
    (by show a.c0 * (b.c0 + c.c0) = a.c0 * b.c0 + a.c0 * c.c0; ring)
    (by show a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring)
  right_distrib a b c := BCarrier.eq_of
    (by show (a.c0 + b.c0) * c.c0 = a.c0 * c.c0 + b.c0 * c.c0; ring)
    (by show (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring)
  zero_mul a := BCarrier.eq_of (by show 0 * a.c0 = 0; ring)
    (by show 0 * a.c1 + 0 * a.c0 = 0; ring)
  mul_zero a := BCarrier.eq_of (by show a.c0 * 0 = 0; ring)
    (by show a.c0 * 0 + a.c1 * 0 = 0; ring)

instance : Algebra k (BCarrier k) where
  smul c a := ⟨c * a.c0, c * a.c1⟩
  algebraMap :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun a b => BCarrier.eq_of rfl (by show 0 = a * 0 + 0 * b; ring)
      map_zero' := rfl
      map_add' := fun _ _ => BCarrier.eq_of rfl (by show 0 = 0 + 0; ring) }
  commutes' c a := BCarrier.eq_of (by show c * a.c0 = a.c0 * c; ring)
    (by show c * a.c1 + 0 * a.c0 = a.c0 * 0 + a.c1 * c; ring)
  smul_def' c a := BCarrier.eq_of (by show c * a.c0 = c * a.c0; ring)
    (by show c * a.c1 = c * a.c1 + 0 * a.c0; ring)

def bGrade : ℕ → Submodule k (BCarrier k)
  | 0 =>
    { carrier := {a | a.c1 = 0}
      add_mem' := fun ha hb => by show _ + _ = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c _ ha => by show c * _ = 0; rw [ha, mul_zero] }
  | 1 =>
    { carrier := {a | a.c0 = 0}
      add_mem' := fun ha hb => by show _ + _ = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c _ ha => by show c * _ = 0; rw [ha, mul_zero] }
  | _ + 2 => ⊥

abbrev dgaB : DGA k where
  carrier := BCarrier k
  ring := inferInstance
  algebra := inferInstance
  grade := bGrade k
  gradedAlgebra := by
    letI : SetLike.GradedMonoid (bGrade k) :=
      { one_mem := rfl
        mul_mem := fun {i j} a b ha hb => by
          match i, j with
          | 0, 0 => show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [ha, hb]; ring
          | 0, 1 => show a.c0 * b.c0 = 0; rw [hb]; ring
          | 1, 0 => show a.c0 * b.c0 = 0; rw [ha]; ring
          | 1, 1 =>
            exact (Submodule.mem_bot k).mpr (BCarrier.eq_of
              (by show a.c0 * b.c0 = 0; rw [ha]; ring)
              (by show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [ha, hb]; ring))
          | _ + 2, _ =>
            have ha0 : a = 0 := (Submodule.mem_bot k).mp ha
            rw [ha0, zero_mul]; exact Submodule.zero_mem _
          | _, _ + 2 =>
            have hb0 : b = 0 := (Submodule.mem_bot k).mp hb
            rw [hb0, mul_zero]; exact Submodule.zero_mem _ }
    letI : DirectSum.Decomposition (bGrade k) :=
      decompOfAddHom (bGrade k)
        { toFun := fun a =>
            DirectSum.of (fun n => ↥(bGrade k n)) 0 ⟨⟨a.c0, 0⟩, rfl⟩ +
              DirectSum.of (fun n => ↥(bGrade k n)) 1 ⟨⟨0, a.c1⟩, rfl⟩
          map_zero' := by
            have h0 : (⟨⟨(0 : BCarrier k).c0, 0⟩, rfl⟩ : ↥(bGrade k 0)) = 0 := rfl
            have h1 : (⟨⟨0, (0 : BCarrier k).c1⟩, rfl⟩ : ↥(bGrade k 1)) = 0 := rfl
            rw [h0, h1, map_zero, map_zero, add_zero]
          map_add' := fun a b => by
            have h0 : (⟨⟨(a + b).c0, 0⟩, rfl⟩ : ↥(bGrade k 0)) =
                ⟨⟨a.c0, 0⟩, rfl⟩ + ⟨⟨b.c0, 0⟩, rfl⟩ :=
              Subtype.ext (BCarrier.eq_of rfl (by show 0 = 0 + 0; ring))
            have h1 : (⟨⟨0, (a + b).c1⟩, rfl⟩ : ↥(bGrade k 1)) =
                ⟨⟨0, a.c1⟩, rfl⟩ + ⟨⟨0, b.c1⟩, rfl⟩ :=
              Subtype.ext (BCarrier.eq_of (by show 0 = 0 + 0; ring) rfl)
            rw [h0, h1, map_add, map_add]; abel }
        (fun a => by
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, DirectSum.coeAddMonoidHom_of]
          exact BCarrier.eq_of (by show a.c0 + 0 = a.c0; ring) (by show 0 + a.c1 = a.c1; ring))
        (fun i v => by
          match i with
          | 0 =>
            have hv : v = ⟨⟨v.1.c0, 0⟩, rfl⟩ := Subtype.ext (BCarrier.eq_of rfl v.2)
            have h1 : (⟨⟨0, v.1.c1⟩, rfl⟩ : ↥(bGrade k 1)) = 0 :=
              Subtype.ext (BCarrier.eq_of rfl v.2)
            change DirectSum.of (fun n => ↥(bGrade k n)) 0 _ +
              DirectSum.of (fun n => ↥(bGrade k n)) 1 _ = _
            rw [h1, map_zero, add_zero, ← hv]
          | 1 =>
            have hv : v = ⟨⟨0, v.1.c1⟩, rfl⟩ := Subtype.ext (BCarrier.eq_of v.2 rfl)
            have h0 : (⟨⟨v.1.c0, 0⟩, rfl⟩ : ↥(bGrade k 0)) = 0 :=
              Subtype.ext (BCarrier.eq_of v.2 rfl)
            change DirectSum.of (fun n => ↥(bGrade k n)) 0 _ +
              DirectSum.of (fun n => ↥(bGrade k n)) 1 _ = _
            rw [h0, map_zero, zero_add, ← hv]
          | _ + 2 =>
            have hv : v = 0 := Subtype.ext ((Submodule.mem_bot k).mp v.2)
            subst hv
            have h0 : (⟨⟨(0 : BCarrier k).c0, 0⟩, rfl⟩ : ↥(bGrade k 0)) = 0 := rfl
            have h1 : (⟨⟨0, (0 : BCarrier k).c1⟩, rfl⟩ : ↥(bGrade k 1)) = 0 := rfl
            change DirectSum.of (fun n => ↥(bGrade k n)) 0 ⟨⟨(0 : BCarrier k).c0, 0⟩, rfl⟩ +
              DirectSum.of (fun n => ↥(bGrade k n)) 1 ⟨⟨0, (0 : BCarrier k).c1⟩, rfl⟩ = _
            rw [h0, h1, map_zero, map_zero, add_zero, map_zero])
    exact { toGradedMonoid := inferInstance, toDecomposition := inferInstance }
  d := 0
  d_mapsTo := fun _ _ _ => Submodule.zero_mem _
  d_sq := fun _ => rfl
  d_mul := fun _ _ _ _ => by simp

lemma dgaB_connected : IsConnectedDGA (dgaB k) := fun b hb =>
  ⟨b.c0, BCarrier.eq_of rfl hb⟩

instance : AddCommGroup (ACarrier k) where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
  zero := ⟨0, 0, 0⟩
  neg a := ⟨-a.c0, -a.c1, -a.c2⟩
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
  nsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2⟩
  zsmul z a := ⟨z • a.c0, z • a.c1, z • a.c2⟩
  nsmul_zero a := ACarrier.eq_of (zero_nsmul a.c0) (zero_nsmul a.c1) (zero_nsmul a.c2)
  nsmul_succ n a := ACarrier.eq_of (succ_nsmul a.c0 n) (succ_nsmul a.c1 n) (succ_nsmul a.c2 n)
  zsmul_zero' a := ACarrier.eq_of (zero_zsmul a.c0) (zero_zsmul a.c1) (zero_zsmul a.c2)
  zsmul_succ' n a := ACarrier.eq_of (SubNegMonoid.zsmul_succ' n a.c0)
    (SubNegMonoid.zsmul_succ' n a.c1) (SubNegMonoid.zsmul_succ' n a.c2)
  zsmul_neg' n a := ACarrier.eq_of (SubNegMonoid.zsmul_neg' n a.c0)
    (SubNegMonoid.zsmul_neg' n a.c1) (SubNegMonoid.zsmul_neg' n a.c2)
  add_assoc _ _ _ := ACarrier.eq_of (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ACarrier.eq_of (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := ACarrier.eq_of (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel _ :=
    ACarrier.eq_of (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ACarrier.eq_of (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ :=
    ACarrier.eq_of (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Ring (ACarrier k) where
  one := ⟨1, 0, 0⟩
  mul a b := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c2 * b.c0⟩
  mul_assoc a b c := ACarrier.eq_of
    (by show (a.c0 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c0); ring)
    (by show (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring)
    (by show (a.c0 * b.c0) * c.c2 + (a.c0 * b.c2 + a.c2 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c2 + b.c2 * c.c0) + a.c2 * (b.c0 * c.c0); ring)
  one_mul a := ACarrier.eq_of (by show 1 * a.c0 = a.c0; ring)
    (by show 1 * a.c1 + 0 * a.c0 = a.c1; ring) (by show 1 * a.c2 + 0 * a.c0 = a.c2; ring)
  mul_one a := ACarrier.eq_of (by show a.c0 * 1 = a.c0; ring)
    (by show a.c0 * 0 + a.c1 * 1 = a.c1; ring) (by show a.c0 * 0 + a.c2 * 1 = a.c2; ring)
  left_distrib a b c := ACarrier.eq_of
    (by show a.c0 * (b.c0 + c.c0) = a.c0 * b.c0 + a.c0 * c.c0; ring)
    (by show a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring)
    (by show a.c0 * (b.c2 + c.c2) + a.c2 * (b.c0 + c.c0) =
        (a.c0 * b.c2 + a.c2 * b.c0) + (a.c0 * c.c2 + a.c2 * c.c0); ring)
  right_distrib a b c := ACarrier.eq_of
    (by show (a.c0 + b.c0) * c.c0 = a.c0 * c.c0 + b.c0 * c.c0; ring)
    (by show (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring)
    (by show (a.c0 + b.c0) * c.c2 + (a.c2 + b.c2) * c.c0 =
        (a.c0 * c.c2 + a.c2 * c.c0) + (b.c0 * c.c2 + b.c2 * c.c0); ring)
  zero_mul a := ACarrier.eq_of (by show 0 * a.c0 = 0; ring)
    (by show 0 * a.c1 + 0 * a.c0 = 0; ring) (by show 0 * a.c2 + 0 * a.c0 = 0; ring)
  mul_zero a := ACarrier.eq_of (by show a.c0 * 0 = 0; ring)
    (by show a.c0 * 0 + a.c1 * 0 = 0; ring) (by show a.c0 * 0 + a.c2 * 0 = 0; ring)

instance : Algebra k (ACarrier k) where
  smul c a := ⟨c * a.c0, c * a.c1, c * a.c2⟩
  algebraMap :=
    { toFun := fun c => ⟨c, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => ACarrier.eq_of rfl
        (by show 0 = a * 0 + 0 * b; ring) (by show 0 = a * 0 + 0 * b; ring)
      map_zero' := rfl
      map_add' := fun _ _ => ACarrier.eq_of rfl
        (by show 0 = 0 + 0; ring) (by show 0 = 0 + 0; ring) }
  commutes' c a := ACarrier.eq_of (by show c * a.c0 = a.c0 * c; ring)
    (by show c * a.c1 + 0 * a.c0 = a.c0 * 0 + a.c1 * c; ring)
    (by show c * a.c2 + 0 * a.c0 = a.c0 * 0 + a.c2 * c; ring)
  smul_def' c a := ACarrier.eq_of (by show c * a.c0 = c * a.c0; ring)
    (by show c * a.c1 = c * a.c1 + 0 * a.c0; ring)
    (by show c * a.c2 = c * a.c2 + 0 * a.c0; ring)

def aGrade : ℕ → Submodule k (ACarrier k)
  | 0 =>
    { carrier := {a | a.c1 = 0 ∧ a.c2 = 0}
      add_mem' := fun ⟨h11, h21⟩ ⟨h12, h22⟩ =>
        ⟨by show _ + _ = 0; rw [h11, h12, add_zero], by show _ + _ = 0; rw [h21, h22, add_zero]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c _ ⟨h1, h2⟩ =>
        ⟨by show c * _ = 0; rw [h1, mul_zero], by show c * _ = 0; rw [h2, mul_zero]⟩ }
  | 1 =>
    { carrier := {a | a.c0 = 0}
      add_mem' := fun ha hb => by show _ + _ = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c _ ha => by show c * _ = 0; rw [ha, mul_zero] }
  | _ + 2 => ⊥

abbrev dgaA : DGA k where
  carrier := ACarrier k
  ring := inferInstance
  algebra := inferInstance
  grade := aGrade k
  gradedAlgebra := by
    letI : SetLike.GradedMonoid (aGrade k) :=
      { one_mem := ⟨rfl, rfl⟩
        mul_mem := fun {i j} a b ha hb => by
          match i, j with
          | 0, 0 =>
            exact ⟨by show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [ha.1, hb.1]; ring,
              by show a.c0 * b.c2 + a.c2 * b.c0 = 0; rw [ha.2, hb.2]; ring⟩
          | 0, 1 => show a.c0 * b.c0 = 0; rw [hb]; ring
          | 1, 0 => show a.c0 * b.c0 = 0; rw [ha]; ring
          | 1, 1 =>
            exact (Submodule.mem_bot k).mpr (ACarrier.eq_of
              (by show a.c0 * b.c0 = 0; rw [ha]; ring)
              (by show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [ha, hb]; ring)
              (by show a.c0 * b.c2 + a.c2 * b.c0 = 0; rw [ha, hb]; ring))
          | _ + 2, _ =>
            have ha0 : a = 0 := (Submodule.mem_bot k).mp ha
            rw [ha0, zero_mul]; exact Submodule.zero_mem _
          | _, _ + 2 =>
            have hb0 : b = 0 := (Submodule.mem_bot k).mp hb
            rw [hb0, mul_zero]; exact Submodule.zero_mem _ }
    letI : DirectSum.Decomposition (aGrade k) :=
      decompOfAddHom (aGrade k)
        { toFun := fun a =>
            DirectSum.of (fun n => ↥(aGrade k n)) 0 ⟨⟨a.c0, 0, 0⟩, ⟨rfl, rfl⟩⟩ +
              DirectSum.of (fun n => ↥(aGrade k n)) 1 ⟨⟨0, a.c1, a.c2⟩, rfl⟩
          map_zero' := by
            have h0 : (⟨⟨(0 : ACarrier k).c0, 0, 0⟩, ⟨rfl, rfl⟩⟩ : ↥(aGrade k 0)) = 0 := rfl
            have h1 : (⟨⟨0, (0 : ACarrier k).c1, (0 : ACarrier k).c2⟩, rfl⟩ : ↥(aGrade k 1)) = 0 :=
              rfl
            rw [h0, h1, map_zero, map_zero, add_zero]
          map_add' := fun a b => by
            have h0 : (⟨⟨(a + b).c0, 0, 0⟩, ⟨rfl, rfl⟩⟩ : ↥(aGrade k 0)) =
                ⟨⟨a.c0, 0, 0⟩, ⟨rfl, rfl⟩⟩ + ⟨⟨b.c0, 0, 0⟩, ⟨rfl, rfl⟩⟩ :=
              Subtype.ext (ACarrier.eq_of rfl (by show 0 = 0 + 0; ring) (by show 0 = 0 + 0; ring))
            have h1 : (⟨⟨0, (a + b).c1, (a + b).c2⟩, rfl⟩ : ↥(aGrade k 1)) =
                ⟨⟨0, a.c1, a.c2⟩, rfl⟩ + ⟨⟨0, b.c1, b.c2⟩, rfl⟩ :=
              Subtype.ext (ACarrier.eq_of (by show 0 = 0 + 0; ring) rfl rfl)
            rw [h0, h1, map_add, map_add]; abel }
        (fun a => by
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, DirectSum.coeAddMonoidHom_of]
          exact ACarrier.eq_of (by show a.c0 + 0 = a.c0; ring)
            (by show 0 + a.c1 = a.c1; ring) (by show 0 + a.c2 = a.c2; ring))
        (fun i v => by
          match i with
          | 0 =>
            have hv : v = ⟨⟨v.1.c0, 0, 0⟩, ⟨rfl, rfl⟩⟩ :=
              Subtype.ext (ACarrier.eq_of rfl v.2.1 v.2.2)
            have h1 : (⟨⟨0, v.1.c1, v.1.c2⟩, rfl⟩ : ↥(aGrade k 1)) = 0 :=
              Subtype.ext (ACarrier.eq_of rfl v.2.1 v.2.2)
            change DirectSum.of (fun n => ↥(aGrade k n)) 0 _ +
              DirectSum.of (fun n => ↥(aGrade k n)) 1 _ = _
            rw [h1, map_zero, add_zero, ← hv]
          | 1 =>
            have hv : v = ⟨⟨0, v.1.c1, v.1.c2⟩, rfl⟩ :=
              Subtype.ext (ACarrier.eq_of v.2 rfl rfl)
            have h0 : (⟨⟨v.1.c0, 0, 0⟩, ⟨rfl, rfl⟩⟩ : ↥(aGrade k 0)) = 0 :=
              Subtype.ext (ACarrier.eq_of v.2 rfl rfl)
            change DirectSum.of (fun n => ↥(aGrade k n)) 0 _ +
              DirectSum.of (fun n => ↥(aGrade k n)) 1 _ = _
            rw [h0, map_zero, zero_add, ← hv]
          | _ + 2 =>
            have hv : v = 0 := Subtype.ext ((Submodule.mem_bot k).mp v.2)
            subst hv
            have h0 : (⟨⟨(0 : ACarrier k).c0, 0, 0⟩, ⟨rfl, rfl⟩⟩ : ↥(aGrade k 0)) = 0 := rfl
            have h1 : (⟨⟨0, (0 : ACarrier k).c1, (0 : ACarrier k).c2⟩, rfl⟩ : ↥(aGrade k 1)) = 0 :=
              rfl
            change DirectSum.of (fun n => ↥(aGrade k n)) 0 ⟨⟨(0 : ACarrier k).c0, 0, 0⟩, _⟩ +
              DirectSum.of (fun n => ↥(aGrade k n)) 1
                ⟨⟨0, (0 : ACarrier k).c1, (0 : ACarrier k).c2⟩, rfl⟩ = _
            rw [h0, h1, map_zero, map_zero, add_zero, map_zero])
    exact { toGradedMonoid := inferInstance, toDecomposition := inferInstance }
  d := 0
  d_mapsTo := fun _ _ _ => Submodule.zero_mem _
  d_sq := fun _ => rfl
  d_mul := fun _ _ _ _ => by simp

lemma dgaA_connected : IsConnectedDGA (dgaA k) := fun b ⟨h1, h2⟩ =>
  ⟨b.c0, ACarrier.eq_of rfl h1 h2⟩

instance (s : k) : AddCommGroup (QCarrier k s) where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c12 + b.c12⟩
  zero := ⟨0, 0, 0, 0⟩
  neg a := ⟨-a.c0, -a.c1, -a.c2, -a.c12⟩
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c12 - b.c12⟩
  nsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2, n • a.c12⟩
  zsmul z a := ⟨z • a.c0, z • a.c1, z • a.c2, z • a.c12⟩
  nsmul_zero a := QCarrier.eq_of (zero_nsmul a.c0) (zero_nsmul a.c1)
    (zero_nsmul a.c2) (zero_nsmul a.c12)
  nsmul_succ n a := QCarrier.eq_of (succ_nsmul a.c0 n) (succ_nsmul a.c1 n)
    (succ_nsmul a.c2 n) (succ_nsmul a.c12 n)
  zsmul_zero' a := QCarrier.eq_of (zero_zsmul a.c0) (zero_zsmul a.c1)
    (zero_zsmul a.c2) (zero_zsmul a.c12)
  zsmul_succ' n a := QCarrier.eq_of (SubNegMonoid.zsmul_succ' n a.c0)
    (SubNegMonoid.zsmul_succ' n a.c1) (SubNegMonoid.zsmul_succ' n a.c2)
    (SubNegMonoid.zsmul_succ' n a.c12)
  zsmul_neg' n a := QCarrier.eq_of (SubNegMonoid.zsmul_neg' n a.c0)
    (SubNegMonoid.zsmul_neg' n a.c1) (SubNegMonoid.zsmul_neg' n a.c2)
    (SubNegMonoid.zsmul_neg' n a.c12)
  add_assoc _ _ _ :=
    QCarrier.eq_of (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := QCarrier.eq_of (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := QCarrier.eq_of (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel _ :=
    QCarrier.eq_of (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := QCarrier.eq_of (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ :=
    QCarrier.eq_of (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
      (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance (s : k) : Ring (QCarrier k s) where
  one := ⟨1, 0, 0, 0⟩
  mul a b :=
    ⟨a.c0 * b.c0,
      a.c0 * b.c1 + a.c1 * b.c0,
      a.c0 * b.c2 + a.c2 * b.c0,
      a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 + s * (a.c2 * b.c1)⟩
  mul_assoc a b c := QCarrier.eq_of
    (by show (a.c0 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c0); ring)
    (by show (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring)
    (by show (a.c0 * b.c0) * c.c2 + (a.c0 * b.c2 + a.c2 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c2 + b.c2 * c.c0) + a.c2 * (b.c0 * c.c0); ring)
    (by show (a.c0 * b.c0) * c.c12 +
          (a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 + s * (a.c2 * b.c1)) * c.c0 +
          (a.c0 * b.c1 + a.c1 * b.c0) * c.c2 + s * ((a.c0 * b.c2 + a.c2 * b.c0) * c.c1) =
        a.c0 * (b.c0 * c.c12 + b.c12 * c.c0 + b.c1 * c.c2 + s * (b.c2 * c.c1)) +
          a.c12 * (b.c0 * c.c0) + a.c1 * (b.c0 * c.c2 + b.c2 * c.c0) +
          s * (a.c2 * (b.c0 * c.c1 + b.c1 * c.c0)); ring)
  one_mul a := QCarrier.eq_of
    (by show 1 * a.c0 = a.c0; ring)
    (by show 1 * a.c1 + 0 * a.c0 = a.c1; ring)
    (by show 1 * a.c2 + 0 * a.c0 = a.c2; ring)
    (by show 1 * a.c12 + 0 * a.c0 + 0 * a.c2 + s * (0 * a.c1) = a.c12; ring)
  mul_one a := QCarrier.eq_of
    (by show a.c0 * 1 = a.c0; ring)
    (by show a.c0 * 0 + a.c1 * 1 = a.c1; ring)
    (by show a.c0 * 0 + a.c2 * 1 = a.c2; ring)
    (by show a.c0 * 0 + a.c12 * 1 + a.c1 * 0 + s * (a.c2 * 0) = a.c12; ring)
  left_distrib a b c := QCarrier.eq_of
    (by show a.c0 * (b.c0 + c.c0) = a.c0 * b.c0 + a.c0 * c.c0; ring)
    (by show a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring)
    (by show a.c0 * (b.c2 + c.c2) + a.c2 * (b.c0 + c.c0) =
        (a.c0 * b.c2 + a.c2 * b.c0) + (a.c0 * c.c2 + a.c2 * c.c0); ring)
    (by show a.c0 * (b.c12 + c.c12) + a.c12 * (b.c0 + c.c0) + a.c1 * (b.c2 + c.c2) +
          s * (a.c2 * (b.c1 + c.c1)) =
        (a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 + s * (a.c2 * b.c1)) +
        (a.c0 * c.c12 + a.c12 * c.c0 + a.c1 * c.c2 + s * (a.c2 * c.c1)); ring)
  right_distrib a b c := QCarrier.eq_of
    (by show (a.c0 + b.c0) * c.c0 = a.c0 * c.c0 + b.c0 * c.c0; ring)
    (by show (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring)
    (by show (a.c0 + b.c0) * c.c2 + (a.c2 + b.c2) * c.c0 =
        (a.c0 * c.c2 + a.c2 * c.c0) + (b.c0 * c.c2 + b.c2 * c.c0); ring)
    (by show (a.c0 + b.c0) * c.c12 + (a.c12 + b.c12) * c.c0 + (a.c1 + b.c1) * c.c2 +
          s * ((a.c2 + b.c2) * c.c1) =
        (a.c0 * c.c12 + a.c12 * c.c0 + a.c1 * c.c2 + s * (a.c2 * c.c1)) +
        (b.c0 * c.c12 + b.c12 * c.c0 + b.c1 * c.c2 + s * (b.c2 * c.c1)); ring)
  zero_mul a := QCarrier.eq_of
    (by show 0 * a.c0 = 0; ring)
    (by show 0 * a.c1 + 0 * a.c0 = 0; ring)
    (by show 0 * a.c2 + 0 * a.c0 = 0; ring)
    (by show 0 * a.c12 + 0 * a.c0 + 0 * a.c2 + s * (0 * a.c1) = 0; ring)
  mul_zero a := QCarrier.eq_of
    (by show a.c0 * 0 = 0; ring)
    (by show a.c0 * 0 + a.c1 * 0 = 0; ring)
    (by show a.c0 * 0 + a.c2 * 0 = 0; ring)
    (by show a.c0 * 0 + a.c12 * 0 + a.c1 * 0 + s * (a.c2 * 0) = 0; ring)

instance (s : k) : Algebra k (QCarrier k s) where
  smul c a := ⟨c * a.c0, c * a.c1, c * a.c2, c * a.c12⟩
  algebraMap :=
    { toFun := fun c => ⟨c, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => QCarrier.eq_of rfl
        (by show 0 = a * 0 + 0 * b; ring) (by show 0 = a * 0 + 0 * b; ring)
        (by show 0 = a * 0 + 0 * b + 0 * 0 + s * (0 * 0); ring)
      map_zero' := rfl
      map_add' := fun _ _ => QCarrier.eq_of rfl
        (by show 0 = 0 + 0; ring) (by show 0 = 0 + 0; ring) (by show 0 = 0 + 0; ring) }
  commutes' c a := QCarrier.eq_of
    (by show c * a.c0 = a.c0 * c; ring)
    (by show c * a.c1 + 0 * a.c0 = a.c0 * 0 + a.c1 * c; ring)
    (by show c * a.c2 + 0 * a.c0 = a.c0 * 0 + a.c2 * c; ring)
    (by show c * a.c12 + 0 * a.c0 + 0 * a.c2 + s * (0 * a.c1) =
        a.c0 * 0 + a.c12 * c + a.c1 * 0 + s * (a.c2 * 0); ring)
  smul_def' c a := QCarrier.eq_of
    (by show c * a.c0 = c * a.c0; ring)
    (by show c * a.c1 = c * a.c1 + 0 * a.c0; ring)
    (by show c * a.c2 = c * a.c2 + 0 * a.c0; ring)
    (by show c * a.c12 = c * a.c12 + 0 * a.c0 + 0 * a.c2 + s * (0 * a.c1); ring)

def qGrade (s : k) : ℕ → Submodule k (QCarrier k s)
  | 0 =>
    { carrier := {a | a.c1 = 0 ∧ a.c2 = 0 ∧ a.c12 = 0}
      add_mem' := fun ⟨h1, h2, h12⟩ ⟨h1', h2', h12'⟩ =>
        ⟨by show _ + _ = 0; rw [h1, h1', add_zero],
          by show _ + _ = 0; rw [h2, h2', add_zero],
          by show _ + _ = 0; rw [h12, h12', add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun c _ ⟨h1, h2, h12⟩ =>
        ⟨by show c * _ = 0; rw [h1, mul_zero],
          by show c * _ = 0; rw [h2, mul_zero],
          by show c * _ = 0; rw [h12, mul_zero]⟩ }
  | 1 =>
    { carrier := {a | a.c0 = 0 ∧ a.c12 = 0}
      add_mem' := fun ⟨h0, h12⟩ ⟨h0', h12'⟩ =>
        ⟨by show _ + _ = 0; rw [h0, h0', add_zero],
          by show _ + _ = 0; rw [h12, h12', add_zero]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c _ ⟨h0, h12⟩ =>
        ⟨by show c * _ = 0; rw [h0, mul_zero], by show c * _ = 0; rw [h12, mul_zero]⟩ }
  | 2 =>
    { carrier := {a | a.c0 = 0 ∧ a.c1 = 0 ∧ a.c2 = 0}
      add_mem' := fun ⟨h0, h1, h2⟩ ⟨h0', h1', h2'⟩ =>
        ⟨by show _ + _ = 0; rw [h0, h0', add_zero],
          by show _ + _ = 0; rw [h1, h1', add_zero],
          by show _ + _ = 0; rw [h2, h2', add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun c _ ⟨h0, h1, h2⟩ =>
        ⟨by show c * _ = 0; rw [h0, mul_zero],
          by show c * _ = 0; rw [h1, mul_zero],
          by show c * _ = 0; rw [h2, mul_zero]⟩ }
  | _ + 3 => ⊥

abbrev dgaQ (s : k) : DGA k where
  carrier := QCarrier k s
  ring := inferInstance
  algebra := inferInstance
  grade := qGrade k s
  gradedAlgebra := by
    letI : SetLike.GradedMonoid (qGrade k s) :=
      { one_mem := ⟨rfl, rfl, rfl⟩
        mul_mem := fun {i j} a b ha hb => by
          match i, j with
          | 0, 0 =>
            rcases ha with ⟨h1, h2, h12⟩; rcases hb with ⟨h1', h2', h12'⟩
            exact ⟨by show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [h1, h1']; ring,
              by show a.c0 * b.c2 + a.c2 * b.c0 = 0; rw [h2, h2']; ring,
              by show a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 + s * (a.c2 * b.c1) = 0
                 rw [h1, h2, h12, h1', h2', h12']; ring⟩
          | 0, 1 =>
            rcases ha with ⟨h1, h2, h12⟩; rcases hb with ⟨h0', h12'⟩
            exact ⟨by show a.c0 * b.c0 = 0; rw [h0']; ring,
              by show a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 + s * (a.c2 * b.c1) = 0
                 rw [h1, h2, h12, h0', h12']; ring⟩
          | 1, 0 =>
            rcases ha with ⟨h0, h12⟩; rcases hb with ⟨h1', h2', h12'⟩
            exact ⟨by show a.c0 * b.c0 = 0; rw [h0]; ring,
              by show a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 + s * (a.c2 * b.c1) = 0
                 rw [h0, h12, h1', h2', h12']; ring⟩
          | 0, 2 =>
            rcases ha with ⟨h1, h2, _⟩; rcases hb with ⟨h0', h1', h2'⟩
            exact ⟨by show a.c0 * b.c0 = 0; rw [h0']; ring,
              by show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [h1, h0', h1']; ring,
              by show a.c0 * b.c2 + a.c2 * b.c0 = 0; rw [h2, h0', h2']; ring⟩
          | 2, 0 =>
            rcases ha with ⟨h0, h1, h2⟩; rcases hb with ⟨h1', h2', _⟩
            exact ⟨by show a.c0 * b.c0 = 0; rw [h0]; ring,
              by show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [h0, h1, h1']; ring,
              by show a.c0 * b.c2 + a.c2 * b.c0 = 0; rw [h0, h2, h2']; ring⟩
          | 1, 1 =>
            rcases ha with ⟨h0, _⟩; rcases hb with ⟨h0', _⟩
            exact ⟨by show a.c0 * b.c0 = 0; rw [h0]; ring,
              by show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [h0, h0']; ring,
              by show a.c0 * b.c2 + a.c2 * b.c0 = 0; rw [h0, h0']; ring⟩
          | 1, 2 =>
            rcases ha with ⟨h0, _⟩; rcases hb with ⟨h0', h1', h2'⟩
            exact (Submodule.mem_bot k).mpr (QCarrier.eq_of
              (by show a.c0 * b.c0 = 0; rw [h0]; ring)
              (by show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [h0, h0']; ring)
              (by show a.c0 * b.c2 + a.c2 * b.c0 = 0; rw [h0, h0']; ring)
              (by show a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 + s * (a.c2 * b.c1) = 0
                  rw [h0, h0', h1', h2']; ring))
          | 2, 1 =>
            rcases ha with ⟨h0, h1, h2⟩; rcases hb with ⟨h0', _⟩
            exact (Submodule.mem_bot k).mpr (QCarrier.eq_of
              (by show a.c0 * b.c0 = 0; rw [h0]; ring)
              (by show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [h0, h0']; ring)
              (by show a.c0 * b.c2 + a.c2 * b.c0 = 0; rw [h0, h0']; ring)
              (by show a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 + s * (a.c2 * b.c1) = 0
                  rw [h0, h0', h1, h2]; ring))
          | 2, 2 =>
            rcases ha with ⟨h0, h1, h2⟩; rcases hb with ⟨h0', _, _⟩
            exact (Submodule.mem_bot k).mpr (QCarrier.eq_of
              (by show a.c0 * b.c0 = 0; rw [h0]; ring)
              (by show a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [h0, h0']; ring)
              (by show a.c0 * b.c2 + a.c2 * b.c0 = 0; rw [h0, h0']; ring)
              (by show a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 + s * (a.c2 * b.c1) = 0
                  rw [h0, h0', h1, h2]; ring))
          | _ + 3, _ =>
            have ha0 : a = 0 := (Submodule.mem_bot k).mp ha
            rw [ha0, zero_mul]; exact Submodule.zero_mem _
          | _, _ + 3 =>
            have hb0 : b = 0 := (Submodule.mem_bot k).mp hb
            rw [hb0, mul_zero]; exact Submodule.zero_mem _ }
    letI : DirectSum.Decomposition (qGrade k s) :=
      decompOfAddHom (qGrade k s)
        { toFun := fun a =>
            DirectSum.of (fun n => ↥(qGrade k s n)) 0 ⟨⟨a.c0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ +
              DirectSum.of (fun n => ↥(qGrade k s n)) 1 ⟨⟨0, a.c1, a.c2, 0⟩, ⟨rfl, rfl⟩⟩ +
              DirectSum.of (fun n => ↥(qGrade k s n)) 2 ⟨⟨0, 0, 0, a.c12⟩, ⟨rfl, rfl, rfl⟩⟩
          map_zero' := by
            have h0 : (⟨⟨(0 : QCarrier k s).c0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ :
                ↥(qGrade k s 0)) = 0 := rfl
            have h1 : (⟨⟨0, (0 : QCarrier k s).c1, (0 : QCarrier k s).c2, 0⟩, ⟨rfl, rfl⟩⟩ :
                ↥(qGrade k s 1)) = 0 := rfl
            have h2 : (⟨⟨0, 0, 0, (0 : QCarrier k s).c12⟩, ⟨rfl, rfl, rfl⟩⟩ :
                ↥(qGrade k s 2)) = 0 := rfl
            rw [h0, h1, h2, map_zero, map_zero, map_zero, add_zero, add_zero]
          map_add' := fun a b => by
            have h0 : (⟨⟨(a + b).c0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ : ↥(qGrade k s 0)) =
                ⟨⟨a.c0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ + ⟨⟨b.c0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ :=
              Subtype.ext (QCarrier.eq_of rfl (by show 0 = 0 + 0; ring)
                (by show 0 = 0 + 0; ring) (by show 0 = 0 + 0; ring))
            have h1 : (⟨⟨0, (a + b).c1, (a + b).c2, 0⟩, ⟨rfl, rfl⟩⟩ : ↥(qGrade k s 1)) =
                ⟨⟨0, a.c1, a.c2, 0⟩, ⟨rfl, rfl⟩⟩ + ⟨⟨0, b.c1, b.c2, 0⟩, ⟨rfl, rfl⟩⟩ :=
              Subtype.ext (QCarrier.eq_of (by show 0 = 0 + 0; ring) rfl rfl
                (by show 0 = 0 + 0; ring))
            have h2 : (⟨⟨0, 0, 0, (a + b).c12⟩, ⟨rfl, rfl, rfl⟩⟩ : ↥(qGrade k s 2)) =
                ⟨⟨0, 0, 0, a.c12⟩, ⟨rfl, rfl, rfl⟩⟩ + ⟨⟨0, 0, 0, b.c12⟩, ⟨rfl, rfl, rfl⟩⟩ :=
              Subtype.ext (QCarrier.eq_of (by show 0 = 0 + 0; ring) (by show 0 = 0 + 0; ring)
                (by show 0 = 0 + 0; ring) rfl)
            rw [h0, h1, h2, map_add, map_add, map_add]; abel }
        (fun a => by
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, DirectSum.coeAddMonoidHom_of]
          exact QCarrier.eq_of (by show a.c0 + 0 + 0 = a.c0; ring)
            (by show 0 + a.c1 + 0 = a.c1; ring) (by show 0 + a.c2 + 0 = a.c2; ring)
            (by show 0 + 0 + a.c12 = a.c12; ring))
        (fun i v => by
          match i with
          | 0 =>
            rcases v.2 with ⟨h1, h2, h12⟩
            have hv : v = ⟨⟨v.1.c0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ :=
              Subtype.ext (QCarrier.eq_of rfl h1 h2 h12)
            have hz1 : (⟨⟨0, v.1.c1, v.1.c2, 0⟩, ⟨rfl, rfl⟩⟩ : ↥(qGrade k s 1)) = 0 :=
              Subtype.ext (QCarrier.eq_of rfl h1 h2 rfl)
            have hz2 : (⟨⟨0, 0, 0, v.1.c12⟩, ⟨rfl, rfl, rfl⟩⟩ : ↥(qGrade k s 2)) = 0 :=
              Subtype.ext (QCarrier.eq_of rfl rfl rfl h12)
            change DirectSum.of (fun n => ↥(qGrade k s n)) 0 _ +
              DirectSum.of (fun n => ↥(qGrade k s n)) 1 _ +
              DirectSum.of (fun n => ↥(qGrade k s n)) 2 _ = _
            rw [hz1, hz2, map_zero, map_zero, add_zero, add_zero, ← hv]
          | 1 =>
            rcases v.2 with ⟨h0, h12⟩
            have hv : v = ⟨⟨0, v.1.c1, v.1.c2, 0⟩, ⟨rfl, rfl⟩⟩ :=
              Subtype.ext (QCarrier.eq_of h0 rfl rfl h12)
            have hz0 : (⟨⟨v.1.c0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ : ↥(qGrade k s 0)) = 0 :=
              Subtype.ext (QCarrier.eq_of h0 rfl rfl rfl)
            have hz2 : (⟨⟨0, 0, 0, v.1.c12⟩, ⟨rfl, rfl, rfl⟩⟩ : ↥(qGrade k s 2)) = 0 :=
              Subtype.ext (QCarrier.eq_of rfl rfl rfl h12)
            change DirectSum.of (fun n => ↥(qGrade k s n)) 0 _ +
              DirectSum.of (fun n => ↥(qGrade k s n)) 1 _ +
              DirectSum.of (fun n => ↥(qGrade k s n)) 2 _ = _
            rw [hz0, hz2, map_zero, map_zero, zero_add, add_zero, ← hv]
          | 2 =>
            rcases v.2 with ⟨h0, h1, h2⟩
            have hv : v = ⟨⟨0, 0, 0, v.1.c12⟩, ⟨rfl, rfl, rfl⟩⟩ :=
              Subtype.ext (QCarrier.eq_of h0 h1 h2 rfl)
            have hz0 : (⟨⟨v.1.c0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ : ↥(qGrade k s 0)) = 0 :=
              Subtype.ext (QCarrier.eq_of h0 rfl rfl rfl)
            have hz1 : (⟨⟨0, v.1.c1, v.1.c2, 0⟩, ⟨rfl, rfl⟩⟩ : ↥(qGrade k s 1)) = 0 :=
              Subtype.ext (QCarrier.eq_of rfl h1 h2 rfl)
            change DirectSum.of (fun n => ↥(qGrade k s n)) 0 _ +
              DirectSum.of (fun n => ↥(qGrade k s n)) 1 _ +
              DirectSum.of (fun n => ↥(qGrade k s n)) 2 _ = _
            rw [hz0, hz1, map_zero, map_zero, zero_add, zero_add, ← hv]
          | _ + 3 =>
            have hv : v = 0 := Subtype.ext ((Submodule.mem_bot k).mp v.2)
            subst hv
            have h0 : (⟨⟨(0 : QCarrier k s).c0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ :
                ↥(qGrade k s 0)) = 0 := rfl
            have h1 : (⟨⟨0, (0 : QCarrier k s).c1, (0 : QCarrier k s).c2, 0⟩, ⟨rfl, rfl⟩⟩ :
                ↥(qGrade k s 1)) = 0 := rfl
            have h2 : (⟨⟨0, 0, 0, (0 : QCarrier k s).c12⟩, ⟨rfl, rfl, rfl⟩⟩ :
                ↥(qGrade k s 2)) = 0 := rfl
            change DirectSum.of (fun n => ↥(qGrade k s n)) 0 ⟨⟨(0 : QCarrier k s).c0, 0, 0, 0⟩, _⟩ +
              DirectSum.of (fun n => ↥(qGrade k s n)) 1
                ⟨⟨0, (0 : QCarrier k s).c1, (0 : QCarrier k s).c2, 0⟩, _⟩ +
              DirectSum.of (fun n => ↥(qGrade k s n)) 2
                ⟨⟨0, 0, 0, (0 : QCarrier k s).c12⟩, _⟩ = _
            rw [h0, h1, h2, map_zero, map_zero, map_zero, add_zero, add_zero, map_zero])
    exact { toGradedMonoid := inferInstance, toDecomposition := inferInstance }
  d := 0
  d_mapsTo := fun _ _ _ => Submodule.zero_mem _
  d_sq := fun _ => rfl
  d_mul := fun _ _ _ _ => by simp

abbrev dgaC : DGA k := dgaQ k (-1)
abbrev dgaE : DGA k := dgaQ k 0

lemma dgaC_connected : IsConnectedDGA (dgaC k) := fun b ⟨h1, h2, h12⟩ =>
  ⟨b.c0, QCarrier.eq_of rfl h1 h2 h12⟩

/-! ## Explicit DGA morphisms -/

/-- Augmentation `B = Λ(x) → k`. -/
def homAug : dgaB k ⟶ dgaK k where
  toAlgHom :=
    { toFun := fun a => a.c0, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  map_grade := fun n x hx => by
    match n with
    | 0 => trivial
    | 1 => change x.c0 ∈ (⊥ : Submodule k k); exact (Submodule.mem_bot k).mpr hx
    | _ + 2 =>
      have hx0 : x = 0 := (Submodule.mem_bot k).mp hx
      rw [hx0]; exact Submodule.zero_mem _
  map_d := fun _ => rfl

/-- Inclusion `ι : B = Λ(x) ↪ C = Λ(x, y)`. -/
def homIota : dgaB k ⟶ dgaC k where
  toAlgHom :=
    { toFun := fun a => ⟨a.c0, a.c1, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => QCarrier.eq_of rfl rfl
        (by show 0 = a.c0 * 0 + 0 * b.c0; ring)
        (by show 0 = a.c0 * 0 + 0 * b.c0 + a.c1 * 0 + (-1 : k) * (0 * b.c1); ring)
      map_zero' := rfl
      map_add' := fun _ _ => QCarrier.eq_of rfl rfl
        (by show 0 = 0 + 0; ring) (by show 0 = 0 + 0; ring)
      commutes' := fun _ => rfl }
  map_grade := fun n x hx => by
    match n with
    | 0 => exact ⟨hx, rfl, rfl⟩
    | 1 => exact ⟨hx, rfl⟩
    | _ + 2 =>
      have hx0 : x = 0 := (Submodule.mem_bot k).mp hx
      rw [hx0]; exact Submodule.zero_mem _
  map_d := fun _ => rfl

lemma homIota_injective : Function.Injective (homIota k).toAlgHom := fun _ _ h =>
  BCarrier.eq_of (congrArg QCarrier.c0 h) (congrArg QCarrier.c1 h)

/-- Surjection `κ : C = Λ(x, y) ↠ A = Λ(x, y)/(x ∧ y)`. -/
def homKappa : dgaC k ⟶ dgaA k where
  toAlgHom :=
    { toFun := fun a => ⟨a.c0, a.c1, a.c2⟩
      map_one' := rfl, map_mul' := fun _ _ => ACarrier.eq_of rfl rfl rfl
      map_zero' := rfl, map_add' := fun _ _ => ACarrier.eq_of rfl rfl rfl
      commutes' := fun _ => rfl }
  map_grade := fun n x hx => by
    match n with
    | 0 => exact ⟨hx.1, hx.2.1⟩
    | 1 => exact hx.1
    | 2 =>
      change (⟨x.c0, x.c1, x.c2⟩ : ACarrier k) ∈ (⊥ : Submodule k (ACarrier k))
      exact (Submodule.mem_bot k).mpr (ACarrier.eq_of hx.1 hx.2.1 hx.2.2)
    | _ + 3 =>
      have hx0 : x = 0 := (Submodule.mem_bot k).mp hx
      rw [hx0]; exact Submodule.zero_mem _
  map_d := fun _ => rfl

/-- Inclusion `g : B = Λ(x) ↪ A = D` (`x ↦ e₁`). -/
def homG : dgaB k ⟶ dgaA k where
  toAlgHom :=
    { toFun := fun a => ⟨a.c0, a.c1, 0⟩
      map_one' := rfl
      map_mul' := fun a b => ACarrier.eq_of rfl rfl (by show 0 = a.c0 * 0 + 0 * b.c0; ring)
      map_zero' := rfl
      map_add' := fun _ _ => ACarrier.eq_of rfl rfl (by show 0 = 0 + 0; ring)
      commutes' := fun _ => rfl }
  map_grade := fun n x hx => by
    match n with
    | 0 => exact ⟨hx, rfl⟩
    | 1 => exact hx
    | _ + 2 =>
      have hx0 : x = 0 := (Submodule.mem_bot k).mp hx
      rw [hx0]; exact Submodule.zero_mem _
  map_d := fun _ => rfl

/-- Test map `u₂ : D → E` (`x ↦ 0`, `z ↦ z̄`). -/
def homU2 : dgaA k ⟶ dgaE k where
  toAlgHom :=
    { toFun := fun a => ⟨a.c0, 0, a.c2, 0⟩
      map_one' := rfl
      map_mul' := fun a b => QCarrier.eq_of rfl (by show 0 = a.c0 * 0 + 0 * b.c0; ring) rfl
        (by show 0 = a.c0 * 0 + 0 * b.c0 + 0 * b.c2 + (0 : k) * (a.c2 * 0); ring)
      map_zero' := rfl
      map_add' := fun _ _ => QCarrier.eq_of rfl
        (by show 0 = 0 + 0; ring) rfl (by show 0 = 0 + 0; ring)
      commutes' := fun _ => rfl }
  map_grade := fun n x hx => by
    match n with
    | 0 => exact ⟨rfl, hx.2, rfl⟩
    | 1 => exact ⟨hx, rfl⟩
    | _ + 2 =>
      have hx0 : x = 0 := (Submodule.mem_bot k).mp hx
      rw [hx0]; exact Submodule.zero_mem _
  map_d := fun _ => rfl

/-- Test map `v₂ : C → E` (`x ↦ 0`, `y ↦ ȳ`, `xy ↦ 0`). -/
def homV2 : dgaC k ⟶ dgaE k where
  toAlgHom :=
    { toFun := fun a => ⟨a.c0, a.c2, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => QCarrier.eq_of rfl rfl (by show 0 = a.c0 * 0 + 0 * b.c0; ring)
        (by show 0 = a.c0 * 0 + 0 * b.c0 + a.c2 * 0 + (0 : k) * (0 * b.c2); ring)
      map_zero' := rfl
      map_add' := fun _ _ => QCarrier.eq_of rfl rfl
        (by show 0 = 0 + 0; ring) (by show 0 = 0 + 0; ring)
      commutes' := fun _ => rfl }
  map_grade := fun n x hx => by
    match n with
    | 0 => exact ⟨hx.2.1, rfl, rfl⟩
    | 1 => exact ⟨hx.1, rfl⟩
    | 2 => exact ⟨hx.1, hx.2.2, rfl⟩
    | _ + 3 =>
      have hx0 : x = 0 := (Submodule.mem_bot k).mp hx
      rw [hx0]; exact Submodule.zero_mem _
  map_d := fun _ => rfl

/-! ## Case 2 verification for `ι`, `κ`, and failure of `ι ≫ κ` -/

lemma homIota_isBBFibration (tr : TensorRing) : IsBBFibration tr (homIota k) := by
  rw [isBBFibration_iff_bijective_of_connected (dgaB_connected k)]
  intro n p hp
  have hfilt2 : ∀ m, filtSub (homIota k) 2 m = ⊥ := fun m => by
    rw [eq_bot_iff, Submodule.span_le]
    rintro _ ⟨r, hr, _, b, hb, _, _, rfl⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    have hb0 : b = 0 := (Submodule.mem_bot k).mp hb
    rw [hb0, map_zero, zero_mul]; exact Submodule.zero_mem _
  match p with
  | 0 => exact bbMapOverField_zero_bijective (dgaB_connected k) (homIota k) n
  | p' + 2 =>
    have himg : imgGrade (homIota k) (p' + 2) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨b, hb, rfl⟩
      have hb0 : b = 0 := (Submodule.mem_bot k).mp hb
      rw [hb0, map_zero]; exact Submodule.zero_mem _
    have hfilt : filtSub (homIota k) (p' + 2) n = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]; rintro _ ⟨r, hr, _, b, hb, _, _, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      have hb0 : b = 0 := (Submodule.mem_bot k).mp hb
      rw [hb0, map_zero, zero_mul]; exact Submodule.zero_mem _
    have : Subsingleton (imgGrade (homIota k) (p' + 2)) :=
      ⟨fun a b => Subtype.ext (by
        have ha : a.1 = 0 := (Submodule.mem_bot k).mp (by rw [← himg]; exact a.2)
        have hb : b.1 = 0 := (Submodule.mem_bot k).mp (by rw [← himg]; exact b.2)
        rw [ha, hb])⟩
    have : Subsingleton _ := tensor_subsingleton_left (k := k)
      (M := imgGrade (homIota k) (p' + 2)) (N := fiberForm (homIota k) (n - (p' + 2)))
    have : Subsingleton (grFilt (homIota k) (p' + 2) n) :=
      ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg Submodule.Quotient.mk
        (Subtype.ext (by
          have ha : a.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfilt]; exact a.2)
          have hb : b.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfilt]; exact b.2)
          rw [ha, hb]))⟩
    exact subsingleton_bijective _
  | 1 =>
    have hxImg : (⟨0, 1, 0, 0⟩ : QCarrier k (-1)) ∈ imgGrade (homIota k) 1 := ⟨⟨0, 1⟩, rfl, rfl⟩
    have himg1 : ∀ β : imgGrade (homIota k) 1,
        β = β.1.c1 • ⟨⟨0, 1, 0, 0⟩, hxImg⟩ := fun β => by
      rcases β.2 with ⟨b, hb, hfb⟩
      apply Subtype.ext; rw [← hfb]
      exact QCarrier.eq_of (by show b.c0 = b.c1 * 0; rw [hb]; ring)
        (by show b.c1 = b.c1 * 1; ring) (by show 0 = b.c1 * 0; ring) (by show 0 = b.c1 * 0; ring)
    match n with
    | 0 => omega
    | 1 =>
      let e0 : (dgaC k).grade 0 := ⟨⟨1, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩
      let xImg : imgGrade (homIota k) 1 := ⟨⟨0, 1, 0, 0⟩, hxImg⟩
      let raw1 : filtSub (homIota k) 1 1 →ₗ[k]
          TensorProduct k (imgGrade (homIota k) 1) (fiberForm (homIota k) 0) :=
        { toFun := fun a => a.1.c1 • TensorProduct.tmul k xImg (Submodule.Quotient.mk e0)
          map_add' := fun a b => by show (a.1.c1 + b.1.c1) • _ = _; rw [add_smul]
          map_smul' := fun c a => by show (c * a.1.c1) • _ = _; rw [mul_smul]; rfl }
      let inv1 : grFilt (homIota k) 1 1 →ₗ[k]
          TensorProduct k (imgGrade (homIota k) 1) (fiberForm (homIota k) 0) :=
        Submodule.liftQ ((filtSub (homIota k) 2 1).comap (filtSub (homIota k) 1 1).subtype) raw1
          (fun a ha => by
            rw [LinearMap.mem_ker]
            have ha0 : a.1 = 0 :=
              (Submodule.mem_bot k).mp (by rw [← hfilt2 1]; exact Submodule.mem_comap.mp ha)
            dsimp only [raw1, LinearMap.coe_mk, AddHom.coe_mk]
            rw [ha0]; exact zero_smul k _)
      refine Function.bijective_iff_has_inverse.mpr ⟨inv1, ?_, ?_⟩
      · intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul β q =>
          refine Quotient.inductionOn' q fun ξ => ?_
          have hξ : ξ = ξ.1.c0 • e0 :=
            Subtype.ext (QCarrier.eq_of (by show ξ.1.c0 = ξ.1.c0 * 1; ring)
              (by show ξ.1.c1 = ξ.1.c0 * 0; rw [ξ.2.1]; ring)
              (by show ξ.1.c2 = ξ.1.c0 * 0; rw [ξ.2.2.1]; ring)
              (by show ξ.1.c12 = ξ.1.c0 * 0; rw [ξ.2.2.2]; ring))
          change (β.1 * ξ.1).c1 • TensorProduct.tmul k ⟨⟨0, 1, 0, 0⟩, hxImg⟩
              (Submodule.Quotient.mk e0) = TensorProduct.tmul k β (Submodule.Quotient.mk ξ)
          conv_rhs => rw [himg1 β, hξ, Submodule.Quotient.mk_smul, ← TensorProduct.smul_tmul',
            TensorProduct.tmul_smul, smul_smul]
          congr 1
          have hβ0 : β.1.c0 = 0 := by rcases β.2 with ⟨b, hb, hfb⟩; rw [← hfb]; exact hb
          show β.1.c0 * ξ.1.c1 + β.1.c1 * ξ.1.c0 = β.1.c1 * ξ.1.c0
          rw [hβ0, zero_mul, zero_add]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      · intro y
        refine Quotient.inductionOn' y fun a => ?_
        have ha : a.1 = a.1.c1 • (⟨0, 1, 0, 0⟩ : QCarrier k (-1)) := by
          have hmem : ∀ z ∈ filtSub (homIota k) 1 1,
              z = z.c1 • (⟨0, 1, 0, 0⟩ : QCarrier k (-1)) := fun z hz => by
            induction hz using Submodule.span_induction with
            | mem _ h =>
              rcases h with ⟨r, hr1, hr2, b, hb, c, hc, rfl⟩
              have hr : r = 1 := by omega
              subst hr
              exact QCarrier.eq_of
                (by show b.c0 * c.c0 = (b.c0 * c.c1 + b.c1 * c.c0) * 0; rw [hb]; ring)
                (by show b.c0 * c.c1 + b.c1 * c.c0 = (b.c0 * c.c1 + b.c1 * c.c0) * 1; ring)
                (by show b.c0 * c.c2 + 0 * c.c0 = (b.c0 * c.c1 + b.c1 * c.c0) * 0; rw [hb]; ring)
                (by show b.c0 * c.c12 + 0 * c.c0 + b.c1 * c.c2 + (-1 : k) * (0 * c.c1) =
                      (b.c0 * c.c1 + b.c1 * c.c0) * 0
                    rw [hb, hc.2.1]; ring)
            | zero => exact (zero_smul k _).symm
            | add u v _ _ hu hv =>
              conv_lhs => rw [hu, hv]
              rw [← add_smul]; rfl
            | smul s u _ hu =>
              conv_lhs => rw [hu]
              rw [smul_smul]; rfl
          exact hmem a.1 a.2
        change bbMapOverField (homIota k) 1 1 (le_refl 1)
          (a.1.c1 • TensorProduct.tmul k ⟨⟨0, 1, 0, 0⟩, hxImg⟩ (Submodule.Quotient.mk e0)) =
          Submodule.Quotient.mk a
        rw [map_smul]
        change a.1.c1 • Submodule.Quotient.mk
          (⟨⟨0, 1, 0, 0⟩ * ⟨1, 0, 0, 0⟩, _⟩ : filtSub (homIota k) 1 1) = Submodule.Quotient.mk a
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; conv_rhs => rw [ha]
        exact QCarrier.eq_of (by show a.1.c1 * (0 * 1) = a.1.c1 * 0; ring)
          (by show a.1.c1 * (0 * 0 + 1 * 1) = a.1.c1 * 1; ring)
          (by show a.1.c1 * (0 * 0 + 0 * 1) = a.1.c1 * 0; ring)
          (by show a.1.c1 * (0 * 0 + 0 * 1 + 1 * 0 + (-1 : k) * (0 * 0)) = a.1.c1 * 0; ring)
    | 2 =>
      let ey : (dgaC k).grade 1 := ⟨⟨0, 0, 1, 0⟩, ⟨rfl, rfl⟩⟩
      let xImg : imgGrade (homIota k) 1 := ⟨⟨0, 1, 0, 0⟩, hxImg⟩
      let raw2 : filtSub (homIota k) 1 2 →ₗ[k]
          TensorProduct k (imgGrade (homIota k) 1) (fiberForm (homIota k) 1) :=
        { toFun := fun a => a.1.c12 • TensorProduct.tmul k xImg (Submodule.Quotient.mk ey)
          map_add' := fun a b => by show (a.1.c12 + b.1.c12) • _ = _; rw [add_smul]
          map_smul' := fun c a => by show (c * a.1.c12) • _ = _; rw [mul_smul]; rfl }
      let inv2 : grFilt (homIota k) 1 2 →ₗ[k]
          TensorProduct k (imgGrade (homIota k) 1) (fiberForm (homIota k) 1) :=
        Submodule.liftQ ((filtSub (homIota k) 2 2).comap (filtSub (homIota k) 1 2).subtype) raw2
          (fun a ha => by
            rw [LinearMap.mem_ker]
            have ha0 : a.1 = 0 :=
              (Submodule.mem_bot k).mp (by rw [← hfilt2 2]; exact Submodule.mem_comap.mp ha)
            dsimp only [raw2, LinearMap.coe_mk, AddHom.coe_mk]
            rw [ha0]; exact zero_smul k _)
      refine Function.bijective_iff_has_inverse.mpr ⟨inv2, ?_, ?_⟩
      · intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul β q =>
          refine Quotient.inductionOn' q fun ξ => ?_
          have hξq :
              (Submodule.Quotient.mk ξ : fiberForm (homIota k) 1) =
                ξ.1.c2 • Submodule.Quotient.mk ey := by
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap]
            refine Submodule.subset_span ⟨1, le_refl 1, le_refl 1, ⟨0, ξ.1.c1⟩, rfl,
              ⟨1, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
            exact QCarrier.eq_of (by show ξ.1.c0 - ξ.1.c2 * 0 = 0 * 1; rw [ξ.2.1]; ring)
              (by show ξ.1.c1 - ξ.1.c2 * 0 = 0 * 0 + ξ.1.c1 * 1; ring)
              (by show ξ.1.c2 - ξ.1.c2 * 1 = 0 * 0 + 0 * 1; ring)
              (by show ξ.1.c12 - ξ.1.c2 * 0 =
                    0 * 0 + 0 * 1 + ξ.1.c1 * 0 + (-1 : k) * (0 * 0)
                  rw [ξ.2.2]; ring)
          change (β.1 * ξ.1).c12 • TensorProduct.tmul k ⟨⟨0, 1, 0, 0⟩, hxImg⟩
              (Submodule.Quotient.mk ey) = TensorProduct.tmul k β (Submodule.Quotient.mk ξ)
          conv_rhs => rw [himg1 β, hξq, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
            smul_smul]
          congr 1
          rcases β.2 with ⟨b, hb, hfb⟩
          rw [← hfb]
          show b.c0 * ξ.1.c12 + 0 * ξ.1.c0 + b.c1 * ξ.1.c2 + (-1 : k) * (0 * ξ.1.c1) =
            b.c1 * ξ.1.c2
          rw [hb]; ring
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      · intro y
        refine Quotient.inductionOn' y fun a => ?_
        have hgrade := filtSub_le_grade (homIota k) 1 2 a.2
        change bbMapOverField (homIota k) 1 2 (by omega)
          (a.1.c12 • TensorProduct.tmul k ⟨⟨0, 1, 0, 0⟩, hxImg⟩ (Submodule.Quotient.mk ey)) =
          Submodule.Quotient.mk a
        rw [map_smul]
        change a.1.c12 • Submodule.Quotient.mk
          (⟨⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩, _⟩ : filtSub (homIota k) 1 2) = Submodule.Quotient.mk a
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        exact QCarrier.eq_of (by show a.1.c12 * (0 * 0) = a.1.c0; rw [hgrade.1]; ring)
          (by show a.1.c12 * (0 * 0 + 1 * 0) = a.1.c1; rw [hgrade.2.1]; ring)
          (by show a.1.c12 * (0 * 1 + 0 * 0) = a.1.c2; rw [hgrade.2.2]; ring)
          (by show a.1.c12 * (0 * 0 + 0 * 0 + 1 * 1 + (-1 : k) * (0 * 0)) = a.1.c12; ring)
    | 3 =>
      have hfilt3 : filtSub (homIota k) 1 3 = ⊥ :=
        le_bot_iff.mp (filtSub_le_grade (homIota k) 1 3)
      have hfib2 : ∀ ξ : (dgaC k).grade 2,
          (Submodule.Quotient.mk ξ : fiberForm (homIota k) 2) = 0 := fun ξ => by
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        refine Submodule.subset_span ⟨1, le_refl 1, by omega, ⟨0, ξ.1.c12⟩, rfl,
          ⟨0, 0, 1, 0⟩, ⟨rfl, rfl⟩, ?_⟩
        exact QCarrier.eq_of (by show ξ.1.c0 = 0 * 0; rw [ξ.2.1]; ring)
          (by show ξ.1.c1 = 0 * 0 + ξ.1.c12 * 0; rw [ξ.2.2.1]; ring)
          (by show ξ.1.c2 = 0 * 1 + 0 * 0; rw [ξ.2.2.2]; ring)
          (by show ξ.1.c12 = 0 * 0 + 0 * 0 + ξ.1.c12 * 1 + (-1 : k) * (0 * 0); ring)
      have : Subsingleton (fiberForm (homIota k) 2) :=
        ⟨fun x y => Quotient.inductionOn₂' x y fun a b => by
          change Submodule.Quotient.mk a = Submodule.Quotient.mk b
          rw [hfib2 a, hfib2 b]⟩
      have : Subsingleton _ := tensor_subsingleton_right (k := k)
        (M := imgGrade (homIota k) 1) (N := fiberForm (homIota k) 2)
      have : Subsingleton (grFilt (homIota k) 1 3) :=
        ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg Submodule.Quotient.mk
          (Subtype.ext (by
            have ha : a.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfilt3]; exact a.2)
            have hb : b.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfilt3]; exact b.2)
            rw [ha, hb]))⟩
      exact subsingleton_bijective _
    | m + 4 =>
      have hfiltM : filtSub (homIota k) 1 (m + 4) = ⊥ :=
        le_bot_iff.mp (filtSub_le_grade (homIota k) 1 (m + 4))
      have : Subsingleton (fiberForm (homIota k) (m + 4 - 1)) :=
        ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg Submodule.Quotient.mk
          (Subtype.ext (by
            have ha : a.1 = 0 := (Submodule.mem_bot k).mp a.2
            have hb : b.1 = 0 := (Submodule.mem_bot k).mp b.2
            rw [ha, hb]))⟩
      have : Subsingleton _ := tensor_subsingleton_right (k := k)
        (M := imgGrade (homIota k) 1) (N := fiberForm (homIota k) (m + 4 - 1))
      have : Subsingleton (grFilt (homIota k) 1 (m + 4)) :=
        ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg Submodule.Quotient.mk
          (Subtype.ext (by
            have ha : a.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfiltM]; exact a.2)
            have hb : b.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfiltM]; exact b.2)
            rw [ha, hb]))⟩
      exact subsingleton_bijective _

lemma homKappa_isBBFibration (tr : TensorRing) : IsBBFibration tr (homKappa k) := by
  rw [isBBFibration_iff_bijective_of_connected (dgaC_connected k)]
  intro n p hp
  have hfilt2 : ∀ m, filtSub (homKappa k) 2 m = ⊥ := fun m => by
    rw [eq_bot_iff, Submodule.span_le]
    rintro _ ⟨r, hr, _, c, hc, _, _, rfl⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    have h0 : (homKappa k).toAlgHom c = 0 :=
      (Submodule.mem_bot k).mp ((homKappa k).map_grade (r' + 2) c hc)
    rw [h0, zero_mul]; exact Submodule.zero_mem _
  match p with
  | 0 => exact bbMapOverField_zero_bijective (dgaC_connected k) (homKappa k) n
  | p' + 2 =>
    have himg : imgGrade (homKappa k) (p' + 2) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨c, hc, rfl⟩
      have h0 : (homKappa k).toAlgHom c = 0 :=
        (Submodule.mem_bot k).mp ((homKappa k).map_grade (p' + 2) c hc)
      change (homKappa k).toAlgHom c ∈ (⊥ : Submodule k (ACarrier k))
      rw [h0]; exact Submodule.zero_mem _
    have hfilt : filtSub (homKappa k) (p' + 2) n = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]; rintro _ ⟨r, hr, _, c, hc, _, _, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      have h0 : (homKappa k).toAlgHom c = 0 :=
        (Submodule.mem_bot k).mp ((homKappa k).map_grade (m + 2) c hc)
      rw [h0, zero_mul]; exact Submodule.zero_mem _
    have : Subsingleton (imgGrade (homKappa k) (p' + 2)) :=
      ⟨fun a b => Subtype.ext (by
        have ha : a.1 = 0 := (Submodule.mem_bot k).mp (by rw [← himg]; exact a.2)
        have hb : b.1 = 0 := (Submodule.mem_bot k).mp (by rw [← himg]; exact b.2)
        rw [ha, hb])⟩
    have : Subsingleton _ := tensor_subsingleton_left (k := k)
      (M := imgGrade (homKappa k) (p' + 2)) (N := fiberForm (homKappa k) (n - (p' + 2)))
    have : Subsingleton (grFilt (homKappa k) (p' + 2) n) :=
      ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg Submodule.Quotient.mk
        (Subtype.ext (by
          have ha : a.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfilt]; exact a.2)
          have hb : b.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfilt]; exact b.2)
          rw [ha, hb]))⟩
    exact subsingleton_bijective _
  | 1 =>
    have hsurj1 : ∀ a ∈ (dgaA k).grade 1, a ∈ imgGrade (homKappa k) 1 := fun a ha =>
      ⟨⟨0, a.c1, a.c2, 0⟩, ⟨rfl, rfl⟩, ACarrier.eq_of ha.symm rfl rfl⟩
    match n with
    | 0 => omega
    | 1 =>
      let e0 : (dgaA k).grade 0 := ⟨⟨1, 0, 0⟩, ⟨rfl, rfl⟩⟩
      let raw1 : filtSub (homKappa k) 1 1 →ₗ[k]
          TensorProduct k (imgGrade (homKappa k) 1) (fiberForm (homKappa k) 0) :=
        { toFun := fun a => TensorProduct.tmul k
            (⟨a.1, hsurj1 a.1 (filtSub_le_grade (homKappa k) 1 1 a.2)⟩ : imgGrade (homKappa k) 1)
            (Submodule.Quotient.mk e0)
          map_add' := fun a b => by
            change TensorProduct.tmul k
              ((⟨a.1, hsurj1 a.1 (filtSub_le_grade (homKappa k) 1 1 a.2)⟩ :
                  imgGrade (homKappa k) 1) +
                ⟨b.1, hsurj1 b.1 (filtSub_le_grade (homKappa k) 1 1 b.2)⟩)
              (Submodule.Quotient.mk e0) = _
            rw [TensorProduct.add_tmul]
          map_smul' := fun c a => by
            change TensorProduct.tmul k
              (c • (⟨a.1, hsurj1 a.1 (filtSub_le_grade (homKappa k) 1 1 a.2)⟩ :
                  imgGrade (homKappa k) 1))
              (Submodule.Quotient.mk e0) = _
            rw [← TensorProduct.smul_tmul']; rfl }
      let inv1 : grFilt (homKappa k) 1 1 →ₗ[k]
          TensorProduct k (imgGrade (homKappa k) 1) (fiberForm (homKappa k) 0) :=
        Submodule.liftQ ((filtSub (homKappa k) 2 1).comap (filtSub (homKappa k) 1 1).subtype) raw1
          (fun a ha => by
            rw [LinearMap.mem_ker]
            have ha0 : a.1 = 0 :=
              (Submodule.mem_bot k).mp (by rw [← hfilt2 1]; exact Submodule.mem_comap.mp ha)
            have hsub : (⟨a.1, hsurj1 a.1 (filtSub_le_grade (homKappa k) 1 1 a.2)⟩ :
                imgGrade (homKappa k) 1) = 0 := Subtype.ext ha0
            dsimp only [raw1, LinearMap.coe_mk, AddHom.coe_mk]
            rw [hsub, TensorProduct.zero_tmul])
      refine Function.bijective_iff_has_inverse.mpr ⟨inv1, ?_, ?_⟩
      · intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul β q =>
          refine Quotient.inductionOn' q fun ξ => ?_
          have hξ : ξ = ξ.1.c0 • e0 :=
            Subtype.ext (ACarrier.eq_of (by show ξ.1.c0 = ξ.1.c0 * 1; ring)
              (by show ξ.1.c1 = ξ.1.c0 * 0; rw [ξ.2.1]; ring)
              (by show ξ.1.c2 = ξ.1.c0 * 0; rw [ξ.2.2]; ring))
          have hβξ : (⟨β.1 * ξ.1, hsurj1 _ (filtSub_le_grade (homKappa k) 1 1
              (bbRawMul (homKappa k) 1 1 (le_refl 1) β ξ).2)⟩ :
              imgGrade (homKappa k) 1) = ξ.1.c0 • β := by
            apply Subtype.ext; conv_lhs => rw [hξ]
            change β.1 * (ξ.1.c0 • (1 : ACarrier k)) = ξ.1.c0 • β.1
            rw [mul_smul_comm, mul_one]
          change TensorProduct.tmul k
              ⟨β.1 * ξ.1, hsurj1 _ (filtSub_le_grade (homKappa k) 1 1
                (bbRawMul (homKappa k) 1 1 (le_refl 1) β ξ).2)⟩
              (Submodule.Quotient.mk e0) =
            TensorProduct.tmul k β (Submodule.Quotient.mk ξ)
          conv_rhs => rw [hξ, Submodule.Quotient.mk_smul]
          rw [hβξ, TensorProduct.smul_tmul]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      · intro y
        refine Quotient.inductionOn' y fun a => ?_
        change Submodule.Quotient.mk (⟨a.1 * 1, _⟩ : filtSub (homKappa k) 1 1) =
          Submodule.Quotient.mk a
        congr 1; exact Subtype.ext (mul_one a.1)
    | 2 =>
      have hfilt2' : filtSub (homKappa k) 1 2 = ⊥ :=
        le_bot_iff.mp (filtSub_le_grade (homKappa k) 1 2)
      have hfib1 : ∀ ξ : (dgaA k).grade 1,
          (Submodule.Quotient.mk ξ : fiberForm (homKappa k) 1) = 0 := fun ξ => by
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        obtain ⟨c, hc, hfc⟩ := hsurj1 ξ.1 ξ.2
        exact Submodule.subset_span ⟨1, le_refl 1, le_refl 1, c, hc, 1, ⟨rfl, rfl⟩,
          by change ξ.1 = (homKappa k).toAlgHom c * 1; rw [mul_one]; exact hfc.symm⟩
      have : Subsingleton (fiberForm (homKappa k) 1) :=
        ⟨fun x y => Quotient.inductionOn₂' x y fun a b => by
          change Submodule.Quotient.mk a = Submodule.Quotient.mk b
          rw [hfib1 a, hfib1 b]⟩
      have : Subsingleton _ := tensor_subsingleton_right (k := k)
        (M := imgGrade (homKappa k) 1) (N := fiberForm (homKappa k) 1)
      have : Subsingleton (grFilt (homKappa k) 1 2) :=
        ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg Submodule.Quotient.mk
          (Subtype.ext (by
            have ha : a.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfilt2']; exact a.2)
            have hb : b.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfilt2']; exact b.2)
            rw [ha, hb]))⟩
      exact subsingleton_bijective _
    | m + 3 =>
      have hfiltM : filtSub (homKappa k) 1 (m + 3) = ⊥ :=
        le_bot_iff.mp (filtSub_le_grade (homKappa k) 1 (m + 3))
      have : Subsingleton (fiberForm (homKappa k) (m + 3 - 1)) :=
        ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg Submodule.Quotient.mk
          (Subtype.ext (by
            have ha : a.1 = 0 := (Submodule.mem_bot k).mp a.2
            have hb : b.1 = 0 := (Submodule.mem_bot k).mp b.2
            rw [ha, hb]))⟩
      have : Subsingleton _ := tensor_subsingleton_right (k := k)
        (M := imgGrade (homKappa k) 1) (N := fiberForm (homKappa k) (m + 3 - 1))
      have : Subsingleton (grFilt (homKappa k) 1 (m + 3)) :=
        ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg Submodule.Quotient.mk
          (Subtype.ext (by
            have ha : a.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfiltM]; exact a.2)
            have hb : b.1 = 0 := (Submodule.mem_bot k).mp (by rw [← hfiltM]; exact b.2)
            rw [ha, hb]))⟩
      exact subsingleton_bijective _

lemma comp_not_isBBFibration (tr : TensorRing) :
    ¬ IsBBFibration tr (homIota k ≫ homKappa k) := by
  rw [isBBFibration_iff_bijective_of_connected (dgaB_connected k)]
  intro h
  have hinj := (h 2 1 (by omega)).1
  let f : dgaB k ⟶ dgaA k := homIota k ≫ homKappa k
  let β : imgGrade f 1 := ⟨⟨0, 1, 0⟩, ⟨⟨0, 1⟩, rfl, rfl⟩⟩
  let ξ : (dgaA k).grade 1 := ⟨⟨0, 0, 1⟩, rfl⟩
  let φ : imgGrade f 1 →ₗ[k] k :=
    { toFun := fun v => v.1.c1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ψRaw : (dgaA k).grade 1 →ₗ[k] k :=
    { toFun := fun v => v.1.c2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ψ : fiberForm f 1 →ₗ[k] k :=
    Submodule.liftQ _ ψRaw (fun v hv => by
      rw [LinearMap.mem_ker]
      have hzero : ∀ z ∈ filtSub f 1 1, z.c2 = 0 := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem _ hmem =>
          rcases hmem with ⟨r, hr1, hr2, b, hb, a, _, rfl⟩
          have hr : r = 1 := by omega
          subst hr
          show b.c0 * a.c2 + 0 * a.c0 = 0
          rw [hb]; ring
        | zero => rfl
        | add u w _ _ hu hw => show u.c2 + w.c2 = 0; rw [hu, hw, add_zero]
        | smul c u _ hu => show c * u.c2 = 0; rw [hu, mul_zero]
      exact hzero v.1 (Submodule.mem_comap.mp hv))
  have ht_ne : TensorProduct.tmul k β (Submodule.Quotient.mk ξ) ≠ 0 :=
    tensor_tmul_ne_zero φ ψ β (Submodule.Quotient.mk ξ) rfl rfl
  have hmap0 : bbMapOverField f 1 2 (by omega)
      (TensorProduct.tmul k β (Submodule.Quotient.mk ξ)) =
      bbMapOverField f 1 2 (by omega) 0 := by
    rw [map_zero]
    change Submodule.Quotient.mk (⟨β.1 * ξ.1, _⟩ : filtSub f 1 2) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change β.1 * ξ.1 ∈ filtSub f 2 2
    have h0 : β.1 * ξ.1 = 0 := ACarrier.eq_of (by show 0 * 0 = 0; ring)
      (by show 0 * 0 + 1 * 0 = 0; ring) (by show 0 * 1 + 0 * 0 = 0; ring)
    rw [h0]
    exact Submodule.zero_mem _
  exact ht_ne (hinj hmap0)

/-! ## Disproof of all four model-structure cases -/

lemma no_fibration_bb (tr : TensorRing) :
    ¬ HasModelStructureWithFibrations k (bbProperty tr k) := by
  rintro ⟨_, _, hF⟩
  have hstab : (bbProperty tr k).IsStableUnderComposition := hF ▸ inferInstance
  exact comp_not_isBBFibration k tr
    (hstab.comp_mem (homIota k) (homKappa k)
      (homIota_isBBFibration k tr) (homKappa_isBBFibration k tr))

lemma no_cofibration_bb (tr : TensorRing) :
    ¬ HasModelStructureWithCofibrations k (bbProperty tr k) := by
  rintro ⟨_, _, hC⟩
  have hstab : (bbProperty tr k).IsStableUnderComposition := hC ▸ inferInstance
  exact comp_not_isBBFibration k tr
    (hstab.comp_mem (homIota k) (homKappa k)
      (homIota_isBBFibration k tr) (homKappa_isBBFibration k tr))

lemma no_fibration_injBB (tr : TensorRing) :
    ¬ HasModelStructureWithFibrations k (injBBProperty tr k) := by
  rintro ⟨instM, hW, hF⟩
  let _ : ModelCategory (DGA k) := instM
  obtain ⟨fac⟩ := (ModelCategory.cm5a (C := DGA k)).nonempty_mapFactorizationData (homAug k)
  have hj_qis : IsQuasiIso fac.i := by
    have hw : weakEquivalences (DGA k) fac.i := fac.hi.2
    rw [hW] at hw; exact hw
  have hp_inj : Function.Injective fac.p.toAlgHom :=
    ((congrFun (congrFun (congrFun hF fac.Z) (dgaK k)) fac.p).mp fac.hp).1
  have hZ1 : ∀ z ∈ fac.Z.grade 1, z = 0 := fun z hz => by
    have hpz : fac.p.toAlgHom z = 0 := (Submodule.mem_bot k).mp (fac.p.map_grade 1 z hz)
    exact hp_inj (hpz.trans (map_zero fac.p.toAlgHom).symm)
  let xB : cocycle (dgaB k) 1 := ⟨⟨0, 1⟩, rfl, LinearMap.mem_ker.mpr rfl⟩
  have hxB_ne : (Submodule.Quotient.mk xB : cohomology (dgaB k) 1) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    rcases h0 with ⟨_, _, hdy⟩
    exact one_ne_zero (congrArg BCarrier.c1 hdy).symm
  have hmap_eq :
      cohomologyMap fac.i 1 (Submodule.Quotient.mk xB) = cohomologyMap fac.i 1 0 := by
    rw [map_zero]
    change Submodule.Quotient.mk (⟨fac.i.toAlgHom xB.1, _⟩ : cocycle fac.Z 1) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change fac.i.toAlgHom xB.1 ∈ coboundary fac.Z 1
    rw [hZ1 (fac.i.toAlgHom xB.1) (fac.i.map_grade 1 xB.1 xB.2.1)]
    exact Submodule.zero_mem _
  exact hxB_ne ((hj_qis 1).1 hmap_eq)

lemma no_cofibration_injBB (tr : TensorRing) :
    ¬ HasModelStructureWithCofibrations k (injBBProperty tr k) := by
  rintro ⟨instM, _, hC⟩
  let _ : ModelCategory (DGA k) := instM
  have hstab : (injBBProperty tr k).IsStableUnderCobaseChange := hC ▸ inferInstance
  let P : DGA k := Limits.pushout (homG k) (homIota k)
  let iD : dgaA k ⟶ P := Limits.pushout.inl (homG k) (homIota k)
  let iC : dgaC k ⟶ P := Limits.pushout.inr (homG k) (homIota k)
  have hiD_bb : IsBBFibration tr iD :=
    (hstab.of_isPushout (IsPushout.of_hasPushout (homG k) (homIota k))
      ⟨homIota_injective k, homIota_isBBFibration k tr⟩).2
  rw [isBBFibration_iff_bijective_of_connected (dgaA_connected k)] at hiD_bb
  have hinj := (hiD_bb 3 1 (by omega)).1
  let X : P.carrier := iD.toAlgHom ⟨0, 1, 0⟩
  let Y : P.carrier := iC.toAlgHom ⟨0, 0, 1, 0⟩
  let Z : P.carrier := iD.toAlgHom ⟨0, 0, 1⟩
  have hX_eq : X = iC.toAlgHom ⟨0, 1, 0, 0⟩ :=
    congrArg (fun f : dgaB k ⟶ P => f.toAlgHom ⟨0, 1⟩)
      (Limits.pushout.condition (f := homG k) (g := homIota k))
  have hX_mem : X ∈ imgGrade iD 1 := ⟨⟨0, 1, 0⟩, rfl, rfl⟩
  have hYZ_mem : Y * Z ∈ P.grade 2 :=
    SetLike.GradedMul.mul_mem
      (iC.map_grade 1 ⟨0, 0, 1, 0⟩ ⟨rfl, rfl⟩)
      (iD.map_grade 1 ⟨0, 0, 1⟩ rfl)
  have hXYZ_zero : X * (Y * Z) = 0 := by
    have hXY : X * Y = -(Y * X) := by
      rw [hX_eq, ← map_mul iC.toAlgHom, ← map_mul iC.toAlgHom, ← map_neg iC.toAlgHom]
      congr 1
      exact QCarrier.eq_of (by show (0 : k) * 0 = -(0 * 0); ring)
        (by show (0 : k) * 0 + 1 * 0 = -(0 * 1 + 0 * 0); ring)
        (by show (0 : k) * 1 + 0 * 0 = -(0 * 0 + 1 * 0); ring)
        (by show (0 : k) * 0 + 0 * 0 + 1 * 1 + (-1 : k) * (0 * 0) =
              -(0 * 0 + 0 * 0 + 0 * 0 + (-1 : k) * (1 * 1)); ring)
    have hXZ : X * Z = 0 := by
      change iD.toAlgHom ⟨0, 1, 0⟩ * iD.toAlgHom ⟨0, 0, 1⟩ = 0
      rw [← map_mul iD.toAlgHom]
      have h0 : (⟨0, 1, 0⟩ : ACarrier k) * ⟨0, 0, 1⟩ = 0 :=
        ACarrier.eq_of (by show 0 * 0 = 0; ring)
          (by show 0 * 0 + 1 * 0 = 0; ring) (by show 0 * 1 + 0 * 0 = 0; ring)
      rw [h0, map_zero]
    rw [← mul_assoc, hXY, neg_mul, mul_assoc, hXZ, mul_zero, neg_zero]
  have hcomm1 : homG k ≫ 𝟙 (dgaA k) = homIota k ≫ homKappa k :=
    dgaHom_ext (AlgHom.ext fun _ => ACarrier.eq_of rfl rfl rfl)
  let w₁ : P ⟶ dgaA k := Limits.pushout.desc (𝟙 (dgaA k)) (homKappa k) hcomm1
  have hw₁_iD : iD ≫ w₁ = 𝟙 (dgaA k) := Limits.pushout.inl_desc _ _ _
  have hcomm2 : homG k ≫ homU2 k = homIota k ≫ homV2 k :=
    dgaHom_ext (AlgHom.ext fun _ => QCarrier.eq_of rfl rfl rfl rfl)
  let w₂ : P ⟶ dgaE k := Limits.pushout.desc (homU2 k) (homV2 k) hcomm2
  have hw₂_iD : iD ≫ w₂ = homU2 k := Limits.pushout.inl_desc _ _ _
  have hw₂_iC : iC ≫ w₂ = homV2 k := Limits.pushout.inr_desc _ _ _
  let φ : imgGrade iD 1 →ₗ[k] k :=
    { toFun := fun v => (w₁.toAlgHom v.1).c1
      map_add' := fun _ _ => by simp [map_add]; rfl
      map_smul' := fun _ _ => by simp [map_smul]; rfl }
  have hφX : φ ⟨X, hX_mem⟩ = 1 := by
    change ((iD ≫ w₁).toAlgHom ⟨0, 1, 0⟩).c1 = 1
    rw [hw₁_iD]; rfl
  let ψRaw : P.grade 2 →ₗ[k] k :=
    { toFun := fun v => (w₂.toAlgHom v.1).c12
      map_add' := fun _ _ => by simp [map_add]; rfl
      map_smul' := fun _ _ => by simp [map_smul]; rfl }
  let ψ : fiberForm iD 2 →ₗ[k] k :=
    Submodule.liftQ _ ψRaw (fun v hv => by
      rw [LinearMap.mem_ker]
      have hzero : ∀ z ∈ filtSub iD 1 2, (w₂.toAlgHom z).c12 = 0 := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem _ hmem =>
          rcases hmem with ⟨r, hr1, hr2, b, hb, a, ha, rfl⟩
          have hr : r = 1 ∨ r = 2 := by omega
          rcases hr with rfl | rfl
          · have hwa : w₂.toAlgHom a ∈ (dgaE k).grade 1 := w₂.map_grade 1 a ha
            have hwb : w₂.toAlgHom (iD.toAlgHom b) = (homU2 k).toAlgHom b :=
              congrArg (fun f : dgaA k ⟶ dgaE k => f.toAlgHom b) hw₂_iD
            rw [map_mul, hwb]
            show b.c0 * (w₂.toAlgHom a).c12 + 0 * (w₂.toAlgHom a).c0 +
              0 * (w₂.toAlgHom a).c2 + (0 : k) * (b.c2 * (w₂.toAlgHom a).c1) = 0
            rw [hb, hwa.1, hwa.2]; ring
          · have hb0 : b = 0 := (Submodule.mem_bot k).mp hb
            rw [hb0, map_zero, zero_mul, map_zero]; rfl
        | zero => rw [map_zero]; rfl
        | add u w _ _ hu hw => rw [map_add]; show _ + _ = 0; rw [hu, hw, add_zero]
        | smul c u _ hu => rw [map_smul]; show c * _ = 0; rw [hu, mul_zero]
      exact hzero v.1 (Submodule.mem_comap.mp hv))
  have hψYZ : ψ (Submodule.Quotient.mk ⟨Y * Z, hYZ_mem⟩) = 1 := by
    change (w₂.toAlgHom (Y * Z)).c12 = 1
    rw [map_mul]
    have hwY : w₂.toAlgHom Y = (homV2 k).toAlgHom ⟨0, 0, 1, 0⟩ :=
      congrArg (fun f : dgaC k ⟶ dgaE k => f.toAlgHom ⟨0, 0, 1, 0⟩) hw₂_iC
    have hwZ : w₂.toAlgHom Z = (homU2 k).toAlgHom ⟨0, 0, 1⟩ :=
      congrArg (fun f : dgaA k ⟶ dgaE k => f.toAlgHom ⟨0, 0, 1⟩) hw₂_iD
    rw [hwY, hwZ]
    show (0 : k) * 0 + 0 * 0 + 1 * 1 + (0 : k) * (0 * 0) = 1
    ring
  let xSub : imgGrade iD 1 := ⟨X, hX_mem⟩
  let yzSub : P.grade 2 := ⟨Y * Z, hYZ_mem⟩
  have ht_ne : TensorProduct.tmul k xSub (Submodule.Quotient.mk yzSub) ≠ 0 :=
    tensor_tmul_ne_zero φ ψ xSub (Submodule.Quotient.mk yzSub) hφX hψYZ
  have hmap0 :
      bbMapOverField iD 1 3 (by omega)
        (TensorProduct.tmul k xSub (Submodule.Quotient.mk yzSub)) =
      bbMapOverField iD 1 3 (by omega) 0 := by
    rw [map_zero]
    change Submodule.Quotient.mk (⟨X * (Y * Z), _⟩ : filtSub iD 1 3) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change X * (Y * Z) ∈ filtSub iD 2 3
    rw [hXYZ_zero]
    exact Submodule.zero_mem _
  exact ht_ne (hinj hmap0)

end CounterexampleDGAs

end OMA.P_mo_186098

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186098.main) := by
  rintro ⟨k, hk, tr, h⟩
  let _ : Field k := hk
  rcases h with h1 | h2 | h3 | h4
  · exact OMA.P_mo_186098.no_fibration_bb k tr h1
  · exact OMA.P_mo_186098.no_fibration_injBB k tr h2
  · exact OMA.P_mo_186098.no_cofibration_bb k tr h3
  · exact OMA.P_mo_186098.no_cofibration_injBB k tr h4
