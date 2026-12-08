import OMAStatements.S_mo_254697
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Disproof of MathOverflow 254697

We disprove the converse question from https://mathoverflow.net/questions/254697.

First, we construct the Koszul-signed tensor product bifunctor on small `ℂ`-dg-categories, prove
that every quasi-isomorphism of unbounded `ℤ`-graded cochain complexes over `ℂ` is a chain
homotopy equivalence and hence preserved by tensor products, deduce that the tensor product of
`ℂ`-dg-categories preserves quasi-equivalences in both arguments, and descend it along the
localization `toHqe : DGCat ⥤ Hqe` to the derived tensor product `derivedTen : Hqe ⥤ Hqe ⥤ Hqe`.

Second, we descend the zeroth cohomology category functor `H^0` along `toHqe` to the homotopy
category of small preadditive categories (with natural isomorphism classes of additive functors as
morphisms), and establish by path induction on `Localization.Construction.LocQuiver` that the empty
dg-category `emptyDGCat` is strictly initial in `Hqe`.

Third, viewing the unital associative `ℂ`-algebras `M_2(ℂ)`, `ℂ`, and `ℂ[ε] / (ε^2)` as
single-object `ℂ`-dg-categories `A`, `B`, `C` concentrated in degree `0`:
* `A` is nonempty (and nonzero, simple of dimension `4`), hence not equivalent to `emptyDGCat` in
  `Hqe`;
* for every nontrivial commutative `ℂ`-algebra `S`, there is no unital ring homomorphism
  `M_2(ℂ) →+* S`, so `[D ⊗^L A, algDGCat S]` is empty when `D` is nonempty and a singleton when
  `D` is empty, matching `[D, emptyDGCat]` naturally in `D : Hqe`; thus both `RHom(A, B)` and
  `RHom(A, C)` are represented by `emptyDGCat`, giving `RHom(A, B) ≃ RHom(A, C)` in `Hqe`;
* `B` and `C` are not equivalent in `Hqe`, because an isomorphism in `Hqe` induces a ring
  isomorphism `ℂ ≃+* ℂ[ε] / (ε^2)`, impossible since `ε ≠ 0` satisfies `ε^2 = 0`.
-/

namespace OMA.P_mo_254697

open CategoryTheory OMA.S_mo_254697

/-! ### Section 1: Koszul signs and degree transport -/

private lemma neg_one_c_ne_zero : (-1 : ℂ) ≠ 0 :=
  neg_ne_zero.mpr one_ne_zero

private lemma koszulSign_zero : koszulSign 0 = 1 :=
  zpow_zero (-1 : ℂ)

private lemma koszulSign_one : koszulSign 1 = -1 :=
  zpow_one (-1 : ℂ)

private lemma koszulSign_neg_one : koszulSign (-1) = -1 := by
  change (-1 : ℂ) ^ (-1 : ℤ) = -1
  rw [zpow_neg_one]
  exact inv_neg_one

private lemma koszulSign_add (p q : ℤ) : koszulSign (p + q) = koszulSign p * koszulSign q :=
  zpow_add₀ neg_one_c_ne_zero p q

private lemma koszulSign_add_one (p : ℤ) : koszulSign (p + 1) = -koszulSign p := by
  rw [koszulSign_add, koszulSign_one, mul_neg_one]

private lemma koszulSign_sub_one (p : ℤ) : koszulSign (p - 1) = -koszulSign p := by
  have h : koszulSign ((p - 1) + 1) = -koszulSign (p - 1) := koszulSign_add_one (p - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

private lemma koszulSign_two_mul (p : ℤ) : koszulSign (2 * p) = 1 := by
  change (-1 : ℂ) ^ (2 * p) = 1
  rw [zpow_mul]
  norm_num

private lemma koszulSign_mul_self (p : ℤ) : koszulSign p * koszulSign p = 1 := by
  rw [← koszulSign_add, ← two_mul, koszulSign_two_mul]

private lemma koszulSign_eq_of_even_sub {p q : ℤ} (k : ℤ) (h : p = q + 2 * k) :
    koszulSign p = koszulSign q := by
  rw [h, koszulSign_add, koszulSign_two_mul, mul_one]

private lemma degCast_rfl (K : CochainVec) {n : ℤ} (x : K.V n) :
    degCast K rfl x = x := rfl

private lemma degCast_trans (K : CochainVec) {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (x : K.V a) :
    degCast K h₂ (degCast K h₁ x) = degCast K (h₁.trans h₂) x := by
  cases h₁; cases h₂; rfl

private lemma degCast_zero (K : CochainVec) {m n : ℤ} (h : m = n) :
    degCast K h 0 = 0 := by
  cases h; rfl

private lemma degCast_add (K : CochainVec) {m n : ℤ} (h : m = n) (x y : K.V m) :
    degCast K h (x + y) = degCast K h x + degCast K h y := by
  cases h; rfl

private lemma degCast_neg (K : CochainVec) {m n : ℤ} (h : m = n) (x : K.V m) :
    degCast K h (-x) = -degCast K h x := by
  cases h; rfl

private lemma degCast_sub (K : CochainVec) {m n : ℤ} (h : m = n) (x y : K.V m) :
    degCast K h (x - y) = degCast K h x - degCast K h y := by
  cases h; rfl

private lemma degCast_smul (K : CochainVec) {m n : ℤ} (h : m = n) (c : ℂ) (x : K.V m) :
    degCast K h (c • x) = c • degCast K h x := by
  cases h; rfl

private lemma degCast_d (K : CochainVec) {m n : ℤ} (h : m = n) (x : K.V m) :
    K.d n (degCast K h x) = degCast K (congrArg (· + 1) h) (K.d m x) := by
  cases h; rfl

private lemma degCast_map {K L : CochainVec} (φ : CochainMap K L) {m n : ℤ} (h : m = n)
    (x : K.V m) :
    φ.f n (degCast K h x) = degCast L h (φ.f m x) := by
  cases h; rfl

private lemma degCast_injective (K : CochainVec) {m n : ℤ} (h : m = n) :
    Function.Injective (degCast K h) := by
  cases h; exact Function.injective_id

private lemma cochainMap_ext {K L : CochainVec} {φ ψ : CochainMap K L}
    (h : ∀ (n : ℤ) (x : K.V n), φ.f n x = ψ.f n x) : φ = ψ := by
  cases φ with
  | mk f₁ c₁ =>
    cases ψ with
    | mk f₂ c₂ =>
      have hf : f₁ = f₂ := funext fun n => LinearMap.ext (h n)
      cases hf
      rfl

private lemma dgFunctor_ext {A B : DGCat} {F G : A ⟶ B}
    (hobj : F.obj = G.obj)
    (hmap : ∀ (x y : A.Obj) (n : ℤ) (v : (A.hom x y).V n),
      (F.map x y).f n v =
        Eq.rec (motive := fun ob _ => (B.hom (ob x) (ob y)).V n)
          ((G.map x y).f n v) hobj.symm) :
    F = G := by
  cases F with
  | mk o₁ m₁ i₁ c₁ =>
    cases G with
    | mk o₂ m₂ i₂ c₂ =>
      dsimp at hobj hmap
      cases hobj
      have hm : m₁ = m₂ := funext fun x => funext fun y => cochainMap_ext (hmap x y)
      cases hm
      rfl

/-! ### Section 2: Tensor product of cochain complexes -/

private def degCastLM (K : CochainVec) {m n : ℤ} (h : m = n) : K.V m →ₗ[ℂ] K.V n where
  toFun := degCast K h
  map_add' := degCast_add K h
  map_smul' c x := degCast_smul K h c x

private instance instToHqeIsLocalization : toHqe.IsLocalization quasiEquiv := by
  unfold toHqe
  infer_instance

private noncomputable def tmulToIncl (K₁ K₂ L₁ L₂ : CochainVec) {n p q p' q' : ℤ}
    (h : p' + q' = n) (α : K₁.V p →ₗ[ℂ] K₂.V p') (β : L₁.V q →ₗ[ℂ] L₂.V q') :
    TensorProduct ℂ (K₁.V p) (L₁.V q) →ₗ[ℂ] TensorSpace K₂ L₂ n :=
  (tensorIncl K₂ L₂ h).comp (TensorProduct.map α β)

private lemma tmulToIncl_tmul (K₁ K₂ L₁ L₂ : CochainVec) {n p q p' q' : ℤ}
    (h : p' + q' = n) (α : K₁.V p →ₗ[ℂ] K₂.V p') (β : L₁.V q →ₗ[ℂ] L₂.V q')
    (u : K₁.V p) (v : L₁.V q) :
    tmulToIncl K₁ K₂ L₁ L₂ h α β (TensorProduct.tmul ℂ u v) =
      tensorIncl K₂ L₂ h (TensorProduct.tmul ℂ (α u) (β v)) := rfl

private lemma tensorIncl_proof_irrel (K L : CochainVec) {n p q : ℤ}
    (h₁ h₂ : p + q = n) (t : TensorProduct ℂ (K.V p) (L.V q)) :
    tensorIncl K L h₁ t = tensorIncl K L h₂ t := rfl

private lemma tensorIncl_degCast_left (K L : CochainVec) {n p p' q : ℤ}
    (hp : p = p') (h : p' + q = n) (u : K.V p) (v : L.V q) :
    tensorIncl K L h (TensorProduct.tmul ℂ (degCast K hp u) v) =
      tensorIncl K L ((congrArg (· + q) hp).trans h) (TensorProduct.tmul ℂ u v) := by
  cases hp; rfl

private lemma tensorIncl_degCast_right (K L : CochainVec) {n p q q' : ℤ}
    (hq : q = q') (h : p + q' = n) (u : K.V p) (v : L.V q) :
    tensorIncl K L h (TensorProduct.tmul ℂ u (degCast L hq v)) =
      tensorIncl K L ((congrArg (p + ·) hq).trans h) (TensorProduct.tmul ℂ u v) := by
  cases hq; rfl

private noncomputable def tensorDiff (K L : CochainVec) (n : ℤ) :
    TensorSpace K L n →ₗ[ℂ] TensorSpace K L (n + 1) :=
  DirectSum.toModule ℂ (Bideg n) (TensorSpace K L (n + 1)) fun s =>
    tmulToIncl K K L L ((add_right_comm s.1.1 1 s.1.2).trans (congrArg (· + 1) s.2))
      (K.d s.1.1) LinearMap.id +
    koszulSign s.1.1 •
      tmulToIncl K K L L ((add_assoc s.1.1 s.1.2 1).symm.trans (congrArg (· + 1) s.2))
        LinearMap.id (L.d s.1.2)

private lemma tensorDiff_incl_tmul (K L : CochainVec) {n p q : ℤ} (h : p + q = n)
    (u : K.V p) (v : L.V q) :
    tensorDiff K L n (tensorIncl K L h (TensorProduct.tmul ℂ u v)) =
      tensorIncl K L ((add_right_comm p 1 q).trans (congrArg (· + 1) h))
        (TensorProduct.tmul ℂ (K.d p u) v) +
      koszulSign p •
        tensorIncl K L ((add_assoc p q 1).symm.trans (congrArg (· + 1) h))
          (TensorProduct.tmul ℂ u (L.d q v)) := by
  unfold tensorDiff tensorIncl
  rw [DirectSum.toModule_lof]
  rfl

private lemma tensorDiff_comp_self (K L : CochainVec) (n : ℤ) (x : TensorSpace K L n) :
    tensorDiff K L (n + 1) (tensorDiff K L n x) = 0 := by
  suffices hlin : (tensorDiff K L (n + 1)).comp (tensorDiff K L n) = 0 from
    DFunLike.congr_fun hlin x
  apply DirectSum.linearMap_ext
  intro ⟨⟨p, q⟩, hpq⟩
  apply TensorProduct.ext'
  intro u v
  change tensorDiff K L (n + 1)
    (tensorDiff K L n (tensorIncl K L hpq (TensorProduct.tmul ℂ u v))) = 0
  rw [tensorDiff_incl_tmul, map_add, map_smul, tensorDiff_incl_tmul, tensorDiff_incl_tmul]
  rw [K.d_comp_d, L.d_comp_d, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    map_zero, map_zero, zero_add, smul_zero, add_zero, koszulSign_add_one]
  have heq :
      tensorIncl K L
        ((add_assoc (p + 1) q 1).symm.trans
          (congrArg (· + 1) ((add_right_comm p 1 q).trans (congrArg (· + 1) hpq))))
        (TensorProduct.tmul ℂ (K.d p u) (L.d q v)) =
      tensorIncl K L
        ((add_right_comm p 1 (q + 1)).trans
          (congrArg (· + 1) ((add_assoc p q 1).symm.trans (congrArg (· + 1) hpq))))
        (TensorProduct.tmul ℂ (K.d p u) (L.d q v)) := rfl
  rw [heq, ← add_smul, neg_add_cancel, zero_smul]

private noncomputable def tensorCochain (K L : CochainVec) : CochainVec where
  V n := TensorSpace K L n
  addGrp _ := inferInstance
  mod _ := inferInstance
  d n := tensorDiff K L n
  d_comp_d n x := tensorDiff_comp_self K L n x

private lemma degCast_tensorIncl (K L : CochainVec) {m n p q : ℤ}
    (hmn : m = n) (hpq : p + q = m) (t : TensorProduct ℂ (K.V p) (L.V q)) :
    degCast (tensorCochain K L) hmn (tensorIncl K L hpq t) =
      tensorIncl K L (hpq.trans hmn) t := by
  cases hmn; rfl

private noncomputable def tensorCochainMapFun {K₁ K₂ L₁ L₂ : CochainVec}
    (φ : CochainMap K₁ K₂) (ψ : CochainMap L₁ L₂) (n : ℤ) :
    TensorSpace K₁ L₁ n →ₗ[ℂ] TensorSpace K₂ L₂ n :=
  DirectSum.toModule ℂ (Bideg n) (TensorSpace K₂ L₂ n) fun s =>
    tmulToIncl K₁ K₂ L₁ L₂ s.2 (φ.f s.1.1) (ψ.f s.1.2)

private lemma tensorCochainMapFun_incl_tmul {K₁ K₂ L₁ L₂ : CochainVec}
    (φ : CochainMap K₁ K₂) (ψ : CochainMap L₁ L₂) {n p q : ℤ} (h : p + q = n)
    (u : K₁.V p) (v : L₁.V q) :
    tensorCochainMapFun φ ψ n (tensorIncl K₁ L₁ h (TensorProduct.tmul ℂ u v)) =
      tensorIncl K₂ L₂ h (TensorProduct.tmul ℂ (φ.f p u) (ψ.f q v)) := by
  unfold tensorCochainMapFun tensorIncl
  rw [DirectSum.toModule_lof]
  rfl

private noncomputable def tensorCochainMap {K₁ K₂ L₁ L₂ : CochainVec}
    (φ : CochainMap K₁ K₂) (ψ : CochainMap L₁ L₂) :
    CochainMap (tensorCochain K₁ L₁) (tensorCochain K₂ L₂) where
  f n := tensorCochainMapFun φ ψ n
  comm n x := by
    let lhs : TensorSpace K₁ L₁ n →ₗ[ℂ] TensorSpace K₂ L₂ (n + 1) :=
      (DirectSum.toModule ℂ (Bideg (n + 1)) (TensorSpace K₂ L₂ (n + 1)) fun s =>
        tmulToIncl K₁ K₂ L₁ L₂ s.2 (φ.f s.1.1) (ψ.f s.1.2)).comp (tensorDiff K₁ L₁ n)
    let rhs : TensorSpace K₁ L₁ n →ₗ[ℂ] TensorSpace K₂ L₂ (n + 1) :=
      (tensorDiff K₂ L₂ n).comp
        (DirectSum.toModule ℂ (Bideg n) (TensorSpace K₂ L₂ n) fun s =>
          tmulToIncl K₁ K₂ L₁ L₂ s.2 (φ.f s.1.1) (ψ.f s.1.2))
    suffices h : lhs = rhs from DFunLike.congr_fun h x
    apply DirectSum.linearMap_ext
    intro ⟨⟨p, q⟩, hpq⟩
    apply TensorProduct.ext'
    intro u v
    change lhs (tensorIncl K₁ L₁ hpq (TensorProduct.tmul ℂ u v)) =
      rhs (tensorIncl K₁ L₁ hpq (TensorProduct.tmul ℂ u v))
    simp only [lhs, rhs, LinearMap.comp_apply, tensorDiff_incl_tmul, map_add, map_smul]
    unfold tensorIncl
    simp only [DirectSum.toModule_lof, tmulToIncl_tmul]
    change tensorIncl K₂ L₂ _ (TensorProduct.tmul ℂ ((φ.f (p + 1)) (K₁.d p u)) ((ψ.f q) v)) +
        koszulSign p •
          tensorIncl K₂ L₂ _ (TensorProduct.tmul ℂ ((φ.f p) u) ((ψ.f (q + 1)) (L₁.d q v))) =
      tensorDiff K₂ L₂ n (tensorIncl K₂ L₂ hpq (TensorProduct.tmul ℂ ((φ.f p) u) ((ψ.f q) v)))
    rw [tensorDiff_incl_tmul, φ.comm, ψ.comm]

private lemma tensorCochainMap_incl_tmul {K₁ K₂ L₁ L₂ : CochainVec}
    (φ : CochainMap K₁ K₂) (ψ : CochainMap L₁ L₂) {n p q : ℤ} (h : p + q = n)
    (u : K₁.V p) (v : L₁.V q) :
    (tensorCochainMap φ ψ).f n (tensorIncl K₁ L₁ h (TensorProduct.tmul ℂ u v)) =
      tensorIncl K₂ L₂ h (TensorProduct.tmul ℂ (φ.f p u) (ψ.f q v)) := by
  exact tensorCochainMapFun_incl_tmul φ ψ h u v

private lemma tensorCochainMap_id (K L : CochainVec) :
    tensorCochainMap (CochainMap.id K) (CochainMap.id L) =
      CochainMap.id (tensorCochain K L) := by
  apply cochainMap_ext
  intro n x
  suffices h : (tensorCochainMap (CochainMap.id K) (CochainMap.id L)).f n = LinearMap.id from
    DFunLike.congr_fun h x
  apply DirectSum.linearMap_ext
  intro ⟨⟨p, q⟩, hpq⟩
  apply TensorProduct.ext'
  intro u v
  exact tensorCochainMap_incl_tmul (CochainMap.id K) (CochainMap.id L) hpq u v

private lemma tensorCochainMap_comp {K₁ K₂ K₃ L₁ L₂ L₃ : CochainVec}
    (φ₂ : CochainMap K₂ K₃) (φ₁ : CochainMap K₁ K₂)
    (ψ₂ : CochainMap L₂ L₃) (ψ₁ : CochainMap L₁ L₂) :
    tensorCochainMap (φ₂.comp φ₁) (ψ₂.comp ψ₁) =
      (tensorCochainMap φ₂ ψ₂).comp (tensorCochainMap φ₁ ψ₁) := by
  apply cochainMap_ext
  intro n x
  suffices h : (tensorCochainMap (φ₂.comp φ₁) (ψ₂.comp ψ₁)).f n =
      ((tensorCochainMap φ₂ ψ₂).f n).comp ((tensorCochainMap φ₁ ψ₁).f n) from
    DFunLike.congr_fun h x
  apply DirectSum.linearMap_ext
  intro ⟨⟨p, q⟩, hpq⟩
  apply TensorProduct.ext'
  intro u v
  change (tensorCochainMap (φ₂.comp φ₁) (ψ₂.comp ψ₁)).f n
      (tensorIncl K₁ L₁ hpq (TensorProduct.tmul ℂ u v)) =
    (tensorCochainMap φ₂ ψ₂).f n
      ((tensorCochainMap φ₁ ψ₁).f n (tensorIncl K₁ L₁ hpq (TensorProduct.tmul ℂ u v)))
  rw [tensorCochainMap_incl_tmul, tensorCochainMap_incl_tmul, tensorCochainMap_incl_tmul]
  rfl

/-! ### Section 3: Quasi-isomorphisms over `ℂ` are chain homotopy equivalences (Künneth) -/

private def ChainHomotopic {K L : CochainVec} (φ ψ : CochainMap K L) : Prop :=
  ∃ h : ∀ n : ℤ, K.V (n + 1) →ₗ[ℂ] L.V n,
    ∀ (m : ℤ) (x : K.V (m + 1)),
      φ.f (m + 1) x - ψ.f (m + 1) x = L.d m (h m x) + h (m + 1) (K.d (m + 1) x)

private lemma chainHomotopic_refl {K L : CochainVec} (φ : CochainMap K L) :
    ChainHomotopic φ φ :=
  ⟨fun _ => 0, fun _ _ => by simp⟩

private lemma chainHomotopic_symm {K L : CochainVec} {φ ψ : CochainMap K L}
    (H : ChainHomotopic φ ψ) : ChainHomotopic ψ φ := by
  rcases H with ⟨h, hh⟩
  refine ⟨fun n => -h n, fun m x => ?_⟩
  simp only [LinearMap.neg_apply, map_neg]
  rw [← neg_add, ← hh m x, neg_sub]

private lemma chainHomotopic_trans {K L : CochainVec} {φ ψ χ : CochainMap K L}
    (H₁ : ChainHomotopic φ ψ) (H₂ : ChainHomotopic ψ χ) : ChainHomotopic φ χ := by
  rcases H₁ with ⟨h₁, hh₁⟩
  rcases H₂ with ⟨h₂, hh₂⟩
  refine ⟨fun n => h₁ n + h₂ n, fun m x => ?_⟩
  have hsub : φ.f (m + 1) x - χ.f (m + 1) x =
      (φ.f (m + 1) x - ψ.f (m + 1) x) + (ψ.f (m + 1) x - χ.f (m + 1) x) := by abel
  rw [hsub, hh₁ m x, hh₂ m x]
  simp only [LinearMap.add_apply, map_add]
  abel

private lemma chainHomotopic_comp_left {K L M : CochainVec} (χ : CochainMap L M)
    {φ ψ : CochainMap K L} (H : ChainHomotopic φ ψ) :
    ChainHomotopic (χ.comp φ) (χ.comp ψ) := by
  rcases H with ⟨h, hh⟩
  refine ⟨fun n => (χ.f n).comp (h n), fun m x => ?_⟩
  change χ.f (m + 1) (φ.f (m + 1) x) - χ.f (m + 1) (ψ.f (m + 1) x) =
    M.d m (χ.f m (h m x)) + χ.f (m + 1) (h (m + 1) (K.d (m + 1) x))
  rw [← map_sub, hh m x, map_add, χ.comm]

private lemma chainHomotopic_comp_right {J K L : CochainVec} {φ ψ : CochainMap K L}
    (H : ChainHomotopic φ ψ) (θ : CochainMap J K) :
    ChainHomotopic (φ.comp θ) (ψ.comp θ) := by
  rcases H with ⟨h, hh⟩
  refine ⟨fun n => (h n).comp (θ.f (n + 1)), fun m x => ?_⟩
  change φ.f (m + 1) (θ.f (m + 1) x) - ψ.f (m + 1) (θ.f (m + 1) x) =
    L.d m (h m (θ.f (m + 1) x)) + h (m + 1) (θ.f (m + 1 + 1) (J.d (m + 1) x))
  rw [hh m (θ.f (m + 1) x), θ.comm]

private def IsChainHomotopyEquiv {K L : CochainVec} (φ : CochainMap K L) : Prop :=
  ∃ ψ : CochainMap L K,
    ChainHomotopic (ψ.comp φ) (CochainMap.id K) ∧
    ChainHomotopic (φ.comp ψ) (CochainMap.id L)

private lemma isQuasiIso_of_isChainHomotopyEquiv {K L : CochainVec} {φ : CochainMap K L}
    (H : IsChainHomotopyEquiv φ) : IsQuasiIso φ := by
  rcases H with ⟨ψ, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩
  refine ⟨?_, ?_⟩
  · intro m x hdx ⟨y, hy⟩
    have hkey := hh₁ m x
    change ψ.f (m + 1) (φ.f (m + 1) x) - x =
      K.d m (h₁ m x) + h₁ (m + 1) (K.d (m + 1) x) at hkey
    rw [hdx, map_zero, add_zero, ← hy, ψ.comm m y] at hkey
    refine ⟨ψ.f m y - h₁ m x, ?_⟩
    rw [map_sub, sub_eq_iff_eq_add.mp hkey, add_sub_cancel_left]
  · intro m z hdz
    have hkey := hh₂ m z
    change φ.f (m + 1) (ψ.f (m + 1) z) - z =
      L.d m (h₂ m z) + h₂ (m + 1) (L.d (m + 1) z) at hkey
    rw [hdz, map_zero, add_zero] at hkey
    refine ⟨ψ.f (m + 1) z, -h₂ m z, ?_, ?_⟩
    · rw [← ψ.comm (m + 1) z, hdz, map_zero]
    · rw [map_neg]
      have hz : φ.f (m + 1) (ψ.f (m + 1) z) = L.d m (h₂ m z) + z := sub_eq_iff_eq_add.mp hkey
      rw [hz]
      abel

private def coboundSub (K : CochainVec) (n : ℤ) : Submodule ℂ (K.V n) :=
  (LinearMap.range (K.d (n - 1))).map (degCastLM K (sub_add_cancel n 1))

private lemma mem_coboundSub_iff (K : CochainVec) (n : ℤ) (x : K.V n) :
    x ∈ coboundSub K n ↔ ∃ w : K.V (n - 1), degCast K (sub_add_cancel n 1) (K.d (n - 1) w) = x := by
  simp only [coboundSub, degCastLM, Submodule.mem_map, LinearMap.mem_range,
    LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩; exact ⟨K.d (n - 1) w, ⟨w, rfl⟩, hw⟩

private lemma coboundSub_le_ker (K : CochainVec) (n : ℤ) :
    coboundSub K n ≤ LinearMap.ker (K.d n) := by
  intro x hx
  rw [mem_coboundSub_iff] at hx
  rcases hx with ⟨w, rfl⟩
  change K.d n (degCast K (sub_add_cancel n 1) (K.d (n - 1) w)) = 0
  rw [degCast_d, K.d_comp_d, degCast_zero]

private def coboundInKer (K : CochainVec) (n : ℤ) :
    Submodule ℂ (LinearMap.ker (K.d n)) :=
  (coboundSub K n).comap (LinearMap.ker (K.d n)).subtype

private def cohComplex (K : CochainVec) : CochainVec where
  V n := (LinearMap.ker (K.d n)) ⧸ coboundInKer K n
  addGrp _ := inferInstance
  mod _ := inferInstance
  d _ := 0
  d_comp_d _ _ := rfl

private def cohMapLinear {K L : CochainVec} (φ : CochainMap K L) (n : ℤ) :
    (LinearMap.ker (K.d n) ⧸ coboundInKer K n) →ₗ[ℂ]
      (LinearMap.ker (L.d n) ⧸ coboundInKer L n) :=
  Submodule.mapQ (coboundInKer K n) (coboundInKer L n)
    (LinearMap.codRestrict (LinearMap.ker (L.d n))
      ((φ.f n).comp (LinearMap.ker (K.d n)).subtype)
      (fun z => by
        change L.d n (φ.f n z.1) = 0
        rw [← φ.comm n z.1, z.2, map_zero]))
    (fun z hz => by
      change φ.f n z.1 ∈ coboundSub L n
      have hz' : z.1 ∈ coboundSub K n := hz
      rw [mem_coboundSub_iff] at hz' ⊢
      rcases hz' with ⟨w, hw⟩
      refine ⟨φ.f (n - 1) w, ?_⟩
      rw [← φ.comm (n - 1) w, ← degCast_map, hw])

private lemma cohMapLinear_mk {K L : CochainVec} (φ : CochainMap K L) (n : ℤ)
    (z : LinearMap.ker (K.d n)) :
    cohMapLinear φ n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨φ.f n z.1, by
        change L.d n (φ.f n z.1) = 0
        rw [← φ.comm n z.1, z.2, map_zero]⟩ :=
  rfl

private def cohMap {K L : CochainVec} (φ : CochainMap K L) :
    CochainMap (cohComplex K) (cohComplex L) where
  f n := cohMapLinear φ n
  comm _ _ := map_zero _

private lemma cohMap_bijective_of_isQuasiIso {K L : CochainVec} {φ : CochainMap K L}
    (hφ : IsQuasiIso φ) (n : ℤ) :
    Function.Bijective ((cohMap φ).f n) := by
  have heq : (n - 1) + 1 = n := sub_add_cancel n 1
  change Function.Bijective (cohMapLinear φ n)
  constructor
  · intro q₁ q₂ hqq
    have hq0 : cohMapLinear φ n (q₁ - q₂) = 0 := by rw [map_sub, hqq, sub_self]
    suffices h0 : q₁ - q₂ = 0 from sub_eq_zero.mp h0
    generalize q₁ - q₂ = q at hq0 ⊢
    revert hq0
    refine Submodule.Quotient.induction_on _ q fun z hqz => ?_
    rw [cohMapLinear_mk, Submodule.Quotient.mk_eq_zero] at hqz
    rw [Submodule.Quotient.mk_eq_zero]
    change φ.f n z.1 ∈ coboundSub L n at hqz
    rw [mem_coboundSub_iff] at hqz
    rcases hqz with ⟨y, hy⟩
    have hdz : K.d ((n - 1) + 1) (degCast K heq.symm z.1) = 0 := by
      rw [degCast_d, z.2, degCast_zero]
    have hy' : L.d (n - 1) y = φ.f ((n - 1) + 1) (degCast K heq.symm z.1) := by
      apply degCast_injective L heq
      rw [hy, degCast_map, degCast_trans, degCast_rfl]
    rcases hφ.1 (n - 1) (degCast K heq.symm z.1) hdz ⟨y, hy'⟩ with ⟨x₀, hx₀⟩
    change z.1 ∈ coboundSub K n
    rw [mem_coboundSub_iff]
    refine ⟨x₀, ?_⟩
    rw [hx₀, degCast_trans, degCast_rfl]
  · intro q
    refine Submodule.Quotient.induction_on _ q fun z => ?_
    have hdz : L.d ((n - 1) + 1) (degCast L heq.symm z.1) = 0 := by
      rw [degCast_d, z.2, degCast_zero]
    rcases hφ.2 (n - 1) (degCast L heq.symm z.1) hdz with ⟨x, y, hdx, hxy⟩
    have hdx' : K.d n (degCast K heq x) = 0 := by
      rw [degCast_d, hdx, degCast_zero]
    refine ⟨Submodule.Quotient.mk ⟨degCast K heq x, hdx'⟩, ?_⟩
    rw [cohMapLinear_mk, Submodule.Quotient.eq]
    exact (show φ.f n (degCast K heq x) - z.1 ∈ coboundSub L n from by
      rw [mem_coboundSub_iff]
      refine ⟨-y, ?_⟩
      rw [map_neg, degCast_neg]
      have hxy' := congrArg (degCast L heq) hxy
      rw [degCast_add, degCast_trans, degCast_rfl, ← degCast_map φ heq x] at hxy'
      rw [← hxy']
      abel)

private noncomputable def complEquiv {M : Type} [AddCommGroup M] [Module ℂ M]
    {P Q : Submodule ℂ M} (h : IsCompl P Q) : (P × Q) ≃ₗ[ℂ] M :=
  LinearEquiv.ofBijective (P.subtype.coprod Q.subtype)
    ⟨fun a b hab => by
      have h1 : a.1.1 - b.1.1 = b.2.1 - a.2.1 := by
        have hsum : a.1.1 + a.2.1 = b.1.1 + b.2.1 := hab
        calc a.1.1 - b.1.1 = (a.1.1 + a.2.1) - b.1.1 - a.2.1 := by abel
          _ = (b.1.1 + b.2.1) - b.1.1 - a.2.1 := by rw [hsum]
          _ = b.2.1 - a.2.1 := by abel
      have hmemP : a.1.1 - b.1.1 ∈ P ⊓ Q :=
        ⟨P.sub_mem a.1.2 b.1.2, h1 ▸ Q.sub_mem b.2.2 a.2.2⟩
      rw [h.inf_eq_bot, Submodule.mem_bot] at hmemP
      have ha1 : a.1 = b.1 := Subtype.ext (sub_eq_zero.mp hmemP)
      have ha2 : a.2 = b.2 := Subtype.ext (sub_eq_zero.mp (h1.symm.trans hmemP)).symm
      exact Prod.ext ha1 ha2,
     fun m => by
      have htop : m ∈ P ⊔ Q := by rw [h.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨p, hp, q, hq, rfl⟩
      exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩⟩

private noncomputable def complProj {M : Type} [AddCommGroup M] [Module ℂ M]
    {P Q : Submodule ℂ M} (h : IsCompl P Q) : M →ₗ[ℂ] P :=
  (LinearMap.fst ℂ P Q).comp (complEquiv h).symm.toLinearMap

private lemma complProj_apply_left {M : Type} [AddCommGroup M] [Module ℂ M]
    {P Q : Submodule ℂ M} (h : IsCompl P Q) (p : P) : complProj h p.1 = p := by
  have he : complEquiv h (p, 0) = p.1 := add_zero p.1
  change ((complEquiv h).symm p.1).1 = p
  rw [← he, (complEquiv h).symm_apply_apply]

private lemma complProj_apply_right {M : Type} [AddCommGroup M] [Module ℂ M]
    {P Q : Submodule ℂ M} (h : IsCompl P Q) (q : Q) : complProj h q.1 = 0 := by
  have he : complEquiv h (0, q) = q.1 := zero_add q.1
  change ((complEquiv h).symm q.1).1 = 0
  rw [← he, (complEquiv h).symm_apply_apply]

private lemma sub_complProj_mem {M : Type} [AddCommGroup M] [Module ℂ M]
    {P Q : Submodule ℂ M} (h : IsCompl P Q) (m : M) : m - (complProj h m).1 ∈ Q := by
  let pq := (complEquiv h).symm m
  have hm : pq.1.1 + pq.2.1 = m := (complEquiv h).apply_symm_apply m
  have hsub : m - pq.1.1 = pq.2.1 := (eq_sub_of_add_eq' hm).symm
  rw [show m - (complProj h m).1 = pq.2.1 from hsub]
  exact pq.2.2

private lemma complProj_add_symm {M : Type} [AddCommGroup M] [Module ℂ M]
    {P Q : Submodule ℂ M} (h : IsCompl P Q) (m : M) :
    (complProj h m).1 + (complProj h.symm m).1 = m := by
  let pq := (complEquiv h).symm m
  have hm : pq.1.1 + pq.2.1 = m := (complEquiv h).apply_symm_apply m
  have h2 : complProj h.symm m = pq.2 := by
    rw [← hm, map_add, complProj_apply_right h.symm pq.1, complProj_apply_left h.symm pq.2,
      zero_add]
  change pq.1.1 + (complProj h.symm m).1 = m
  rw [h2, hm]

/-- Every cochain complex over the field `ℂ` deformation-retracts onto its cohomology complex. -/
private lemma cohComplex_retract (K : CochainVec) :
    ∃ (ι : CochainMap (cohComplex K) K) (π : CochainMap K (cohComplex K)),
      (∀ (n : ℤ) (z : LinearMap.ker (K.d n)),
        π.f n z.1 = Submodule.Quotient.mk z) ∧
      (∀ (n : ℤ) (q : (cohComplex K).V n),
        Submodule.Quotient.mk ⟨ι.f n q, by
          have hc := ι.comm n q
          change ι.f (n + 1) 0 = K.d n (ι.f n q) at hc
          rw [map_zero] at hc
          exact hc.symm⟩ = q) ∧
      ChainHomotopic (ι.comp π) (CochainMap.id K) := by
  have hZcompl : ∀ n : ℤ, ∃ C : Submodule ℂ (K.V n), IsCompl (LinearMap.ker (K.d n)) C :=
    fun n => Submodule.exists_isCompl (LinearMap.ker (K.d n))
  choose C hC using hZcompl
  have hBcompl : ∀ n : ℤ, ∃ H : Submodule ℂ (LinearMap.ker (K.d n)),
      IsCompl (coboundInKer K n) H :=
    fun n => Submodule.exists_isCompl (coboundInKer K n)
  choose H hH using hBcompl
  let pZ : ∀ n : ℤ, K.V n →ₗ[ℂ] LinearMap.ker (K.d n) :=
    fun n => complProj (hC n)
  let pB : ∀ n : ℤ, LinearMap.ker (K.d n) →ₗ[ℂ] coboundInKer K n :=
    fun n => complProj (hH n)
  let pH : ∀ n : ℤ, LinearMap.ker (K.d n) →ₗ[ℂ] H n :=
    fun n => complProj (hH n).symm
  -- Differential restricted to `C n` is a linear equivalence onto `LinearMap.range (K.d n)`.
  have hdC_bij : ∀ n : ℤ, Function.Bijective
      (LinearMap.rangeRestrict ((K.d n).comp (C n).subtype)) := by
    intro n
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hsub : a.1 - b.1 ∈ LinearMap.ker (K.d n) := by
        change K.d n (a.1 - b.1) = 0
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hab
      have hmem : a.1 - b.1 ∈ LinearMap.ker (K.d n) ⊓ C n := ⟨hsub, (C n).sub_mem a.2 b.2⟩
      rw [(hC n).inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
      exact Subtype.ext hmem
    · rintro ⟨_, ⟨x, rfl⟩⟩
      let c : K.V n := x - (pZ n x).1
      have hc : c ∈ C n := sub_complProj_mem (hC n) x
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      change K.d n (x - (pZ n x).1) = K.d n x
      rw [map_sub, (pZ n x).2, sub_zero]
  have hrange_eq : ∀ n : ℤ,
      LinearMap.range ((K.d n).comp (C n).subtype) = LinearMap.range (K.d n) := by
    intro n
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩; exact ⟨c.1, rfl⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨⟨x - (pZ n x).1, sub_complProj_mem (hC n) x⟩, ?_⟩
      change K.d n (x - (pZ n x).1) = K.d n x
      rw [map_sub, (pZ n x).2, sub_zero]
  let dCres : ∀ n : ℤ, C n →ₗ[ℂ] LinearMap.range (K.d n) := fun n =>
    LinearMap.codRestrict (LinearMap.range (K.d n)) ((K.d n).comp (C n).subtype)
      (fun c => ⟨c.1, rfl⟩)
  have hdCres_bij : ∀ n : ℤ, Function.Bijective (dCres n) := by
    intro n
    refine ⟨fun a b hab => (hdC_bij n).1
      (Subtype.ext (show K.d n a.1 = K.d n b.1 from congrArg Subtype.val hab)), ?_⟩
    rintro ⟨_, ⟨x, rfl⟩⟩
    refine ⟨⟨x - (pZ n x).1, sub_complProj_mem (hC n) x⟩, Subtype.ext ?_⟩
    change K.d n (x - (pZ n x).1) = K.d n x
    rw [map_sub, (pZ n x).2, sub_zero]
  let σ : ∀ n : ℤ, LinearMap.range (K.d n) →ₗ[ℂ] K.V n := fun n =>
    (C n).subtype.comp (LinearEquiv.ofBijective (dCres n) (hdCres_bij n)).symm.toLinearMap
  have hσ_d : ∀ (n : ℤ) (r : LinearMap.range (K.d n)), K.d n (σ n r) = r.1 := by
    intro n r
    let e := LinearEquiv.ofBijective (dCres n) (hdCres_bij n)
    exact congrArg Subtype.val (e.apply_symm_apply r)
  have hσ_of_c : ∀ (n : ℤ) (x : K.V n),
      σ n ⟨K.d n x, ⟨x, rfl⟩⟩ = x - (pZ n x).1 := by
    intro n x
    let e := LinearEquiv.ofBijective (dCres n) (hdCres_bij n)
    have hc : x - (pZ n x).1 ∈ C n := sub_complProj_mem (hC n) x
    have happ : e ⟨x - (pZ n x).1, hc⟩ = ⟨K.d n x, ⟨x, rfl⟩⟩ := by
      apply Subtype.ext
      change K.d n (x - (pZ n x).1) = K.d n x
      rw [map_sub, (pZ n x).2, sub_zero]
    change (e.symm ⟨K.d n x, ⟨x, rfl⟩⟩).1 = x - (pZ n x).1
    rw [← happ, e.symm_apply_apply]
  let ι : CochainMap (cohComplex K) K :=
    { f := fun n => Submodule.liftQ (coboundInKer K n)
        ((LinearMap.ker (K.d n)).subtype.comp ((H n).subtype.comp (pH n)))
        (fun z hz => by
          change ((pH n z : H n) : LinearMap.ker (K.d n)).1 = 0
          have h0 : pH n z = 0 :=
            (complProj_apply_right (hH n).symm ⟨z, hz⟩)
          rw [h0]
          rfl)
      comm := fun n q => by
        refine Submodule.Quotient.induction_on _ q fun z => ?_
        change (Submodule.liftQ _ _ _) 0 = K.d n ((pH n z).1.1)
        rw [map_zero, (pH n z).1.2] }
  let π : CochainMap K (cohComplex K) :=
    { f := fun n => (Submodule.mkQ (coboundInKer K n)).comp (pZ n)
      comm := fun n x => by
        change Submodule.Quotient.mk (pZ (n + 1) (K.d n x)) = 0
        have hdk : K.d (n + 1) (K.d n x) = 0 := K.d_comp_d n x
        have hpz : pZ (n + 1) (K.d n x) = ⟨K.d n x, hdk⟩ :=
          complProj_apply_left (hC (n + 1)) ⟨K.d n x, hdk⟩
        rw [hpz, Submodule.Quotient.mk_eq_zero]
        change K.d n x ∈ coboundSub K (n + 1)
        rw [mem_coboundSub_iff]
        refine ⟨degCast K (add_sub_cancel_right n 1).symm x, ?_⟩
        rw [degCast_d, degCast_trans, degCast_rfl] }
  -- Helper linear map `coboundInKer K (n + 1) →ₗ[ℂ] LinearMap.range (K.d n)`.
  let cobToRange : ∀ n : ℤ, coboundInKer K (n + 1) →ₗ[ℂ] LinearMap.range (K.d n) :=
    fun n =>
      { toFun := fun b =>
          ⟨b.1.1, by
            have hb : b.1.1 ∈ coboundSub K (n + 1) := b.2
            rw [mem_coboundSub_iff] at hb
            rcases hb with ⟨w, hw⟩
            refine ⟨degCast K (add_sub_cancel_right n 1) w, ?_⟩
            rw [degCast_d]
            exact hw⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let h : ∀ n : ℤ, K.V (n + 1) →ₗ[ℂ] K.V n :=
    fun n => -(σ n).comp ((cobToRange n).comp ((pB (n + 1)).comp (pZ (n + 1))))
  refine ⟨ι, π, ?_, ?_, ⟨h, ?_⟩⟩
  · intro n z
    change Submodule.Quotient.mk (pZ n z.1) = Submodule.Quotient.mk z
    rw [complProj_apply_left (hC n) z]
  · intro n q
    refine Submodule.Quotient.induction_on _ q fun z => ?_
    rw [Submodule.Quotient.eq]
    have hsplit : (pB n z : LinearMap.ker (K.d n)) + (pH n z : LinearMap.ker (K.d n)) = z :=
      complProj_add_symm (hH n) z
    have hdiff :
        ((pH n z : H n) : LinearMap.ker (K.d n)) - z = -(pB n z : LinearMap.ker (K.d n)) := by
      have : ((pH n z : H n) : LinearMap.ker (K.d n)) = z - (pB n z : LinearMap.ker (K.d n)) :=
        eq_sub_of_add_eq' hsplit
      rw [this, sub_sub_cancel_left]
    change ((pH n z : H n) : LinearMap.ker (K.d n)) - z ∈ coboundInKer K n
    rw [hdiff]
    exact neg_mem (pB n z).2
  · intro m x
    have hsplit : (pB (m + 1) (pZ (m + 1) x) : LinearMap.ker (K.d (m + 1))) +
        (pH (m + 1) (pZ (m + 1) x) : LinearMap.ker (K.d (m + 1))) = pZ (m + 1) x :=
      complProj_add_symm (hH (m + 1)) (pZ (m + 1) x)
    have h1 : K.d m (h m x) =
        -(pB (m + 1) (pZ (m + 1) x)).1.1 := by
      simp only [h, LinearMap.neg_apply, LinearMap.comp_apply, map_neg]
      rw [hσ_d]
      rfl
    have hdk : K.d (m + 1 + 1) (K.d (m + 1) x) = 0 := K.d_comp_d (m + 1) x
    have hdb : (⟨K.d (m + 1) x, hdk⟩ : LinearMap.ker (K.d (m + 1 + 1))) ∈
        coboundInKer K (m + 1 + 1) := by
      change K.d (m + 1) x ∈ coboundSub K (m + 1 + 1)
      rw [mem_coboundSub_iff]
      refine ⟨degCast K (add_sub_cancel_right (m + 1) 1).symm x, ?_⟩
      rw [degCast_d, degCast_trans, degCast_rfl]
    have h2 : h (m + 1) (K.d (m + 1) x) = -(x - (pZ (m + 1) x).1) := by
      simp only [h, LinearMap.neg_apply, LinearMap.comp_apply, neg_inj]
      have hpz : pZ (m + 1 + 1) (K.d (m + 1) x) = ⟨K.d (m + 1) x, hdk⟩ :=
        complProj_apply_left (hC (m + 1 + 1)) ⟨K.d (m + 1) x, hdk⟩
      rw [hpz]
      have hpb : pB (m + 1 + 1) ⟨K.d (m + 1) x, hdk⟩ = ⟨⟨K.d (m + 1) x, hdk⟩, hdb⟩ :=
        complProj_apply_left (hH (m + 1 + 1)) ⟨⟨K.d (m + 1) x, hdk⟩, hdb⟩
      rw [hpb]
      exact hσ_of_c (m + 1) x
    change (pH (m + 1) (pZ (m + 1) x)).1.1 - x = K.d m (h m x) + h (m + 1) (K.d (m + 1) x)
    rw [h1, h2]
    have hval : (pB (m + 1) (pZ (m + 1) x)).1.1 + (pH (m + 1) (pZ (m + 1) x)).1.1 =
        (pZ (m + 1) x).1 := congrArg Subtype.val hsplit
    rw [← hval]
    abel

private lemma isChainHomotopyEquiv_of_isQuasiIso {K L : CochainVec} {φ : CochainMap K L}
    (hφ : IsQuasiIso φ) : IsChainHomotopyEquiv φ := by
  rcases cohComplex_retract K with ⟨ιK, πK, hπK, hιK, hretK⟩
  rcases cohComplex_retract L with ⟨ιL, πL, hπL, hιL, hretL⟩
  let e : ∀ n : ℤ, (cohComplex K).V n ≃ₗ[ℂ] (cohComplex L).V n :=
    fun n => LinearEquiv.ofBijective ((cohMap φ).f n) (cohMap_bijective_of_isQuasiIso hφ n)
  let invCoh : CochainMap (cohComplex L) (cohComplex K) :=
    { f := fun n => (e n).symm.toLinearMap
      comm := fun _ _ => map_zero _ }
  have hfactor : (πL.comp φ).comp ιK = cohMap φ := by
    apply cochainMap_ext
    intro n q
    have hcocK : K.d n (ιK.f n q) = 0 := by
      have hc := ιK.comm n q
      change ιK.f (n + 1) 0 = K.d n (ιK.f n q) at hc
      rw [map_zero] at hc
      exact hc.symm
    have hcocL : L.d n (φ.f n (ιK.f n q)) = 0 := by
      rw [← φ.comm n (ιK.f n q), hcocK, map_zero]
    change πL.f n (φ.f n (ιK.f n q)) = (cohMap φ).f n q
    rw [hπL n ⟨φ.f n (ιK.f n q), hcocL⟩]
    exact (cohMapLinear_mk φ n ⟨ιK.f n q, hcocK⟩).symm.trans
      (congrArg (cohMapLinear φ n) (hιK n q))
  let ψ : CochainMap L K := ιK.comp (invCoh.comp πL)
  refine ⟨ψ, ?_, ?_⟩
  · have hstep1 : ChainHomotopic (ψ.comp φ) ((ψ.comp φ).comp (ιK.comp πK)) := by
      have hsym := chainHomotopic_symm hretK
      exact chainHomotopic_comp_left (ψ.comp φ) hsym
    have heq : (ψ.comp φ).comp (ιK.comp πK) = ιK.comp πK := by
      apply cochainMap_ext
      intro n x
      have hf : πL.f n (φ.f n (ιK.f n (πK.f n x))) = (cohMap φ).f n (πK.f n x) :=
        congrArg (fun M => M.f n (πK.f n x)) hfactor
      change ιK.f n ((e n).symm (πL.f n (φ.f n (ιK.f n (πK.f n x))))) = ιK.f n (πK.f n x)
      rw [hf]; exact congrArg (ιK.f n) ((e n).symm_apply_apply (πK.f n x))
    rw [heq] at hstep1
    exact chainHomotopic_trans hstep1 hretK
  · have hstep1 : ChainHomotopic (φ.comp ψ) ((ιL.comp πL).comp (φ.comp ψ)) :=
      chainHomotopic_comp_right (chainHomotopic_symm hretL) (φ.comp ψ)
    have heq : (ιL.comp πL).comp (φ.comp ψ) = ιL.comp πL := by
      apply cochainMap_ext
      intro n y
      have hf : πL.f n (φ.f n (ιK.f n ((e n).symm (πL.f n y)))) =
          (cohMap φ).f n ((e n).symm (πL.f n y)) :=
        congrArg (fun M => M.f n ((e n).symm (πL.f n y))) hfactor
      change ιL.f n (πL.f n (φ.f n (ιK.f n ((e n).symm (πL.f n y))))) = ιL.f n (πL.f n y)
      rw [hf]
      exact congrArg (ιL.f n) ((e n).apply_symm_apply (πL.f n y))
    rw [heq] at hstep1
    exact chainHomotopic_trans hstep1 hretL

private lemma homotopy_deg_shift {K L : CochainVec} (h : ∀ n : ℤ, K.V (n + 1) →ₗ[ℂ] L.V n)
    {a b c : ℤ} (hab : a = b) (ha : a = c) (hb : b = c)
    (ha' : c + 1 = a + 1) (hb' : c + 1 = b + 1) (w : K.V (c + 1)) :
    degCast L ha (h a (degCast K ha' w)) = degCast L hb (h b (degCast K hb' w)) := by
  subst hab
  rfl

private lemma tensor_chainHomotopic_left {K₁ K₂ : CochainVec} {φ₁ φ₂ : CochainMap K₁ K₂}
    (H : ChainHomotopic φ₁ φ₂) (L : CochainVec) :
    ChainHomotopic (tensorCochainMap φ₁ (CochainMap.id L))
      (tensorCochainMap φ₂ (CochainMap.id L)) := by
  rcases H with ⟨h, hh⟩
  let th : ∀ n : ℤ, TensorSpace K₁ L (n + 1) →ₗ[ℂ] TensorSpace K₂ L n := fun n =>
    DirectSum.toModule ℂ (Bideg (n + 1)) (TensorSpace K₂ L n) fun s =>
      tmulToIncl K₁ K₂ L L
        (by
          have hs := s.2
          omega : (s.1.1 - 1) + s.1.2 = n)
        ((h (s.1.1 - 1)).comp
          (degCastLM K₁ (sub_add_cancel s.1.1 1).symm))
        LinearMap.id
  have hth_tmul : ∀ {n p q : ℤ} (hpq : p + q = n + 1) (u : K₁.V p) (v : L.V q),
      th n (tensorIncl K₁ L hpq (TensorProduct.tmul ℂ u v)) =
        tensorIncl K₂ L (by omega : (p - 1) + q = n)
          (TensorProduct.tmul ℂ (h (p - 1) (degCast K₁ (sub_add_cancel p 1).symm u)) v) := by
    intro n p q hpq u v
    unfold th tensorIncl
    rw [DirectSum.toModule_lof]
    rfl
  refine ⟨th, fun m x => ?_⟩
  let lhs : TensorSpace K₁ L (m + 1) →ₗ[ℂ] TensorSpace K₂ L (m + 1) :=
    (tensorCochainMap φ₁ (CochainMap.id L)).f (m + 1) -
      (tensorCochainMap φ₂ (CochainMap.id L)).f (m + 1)
  let rhs : TensorSpace K₁ L (m + 1) →ₗ[ℂ] TensorSpace K₂ L (m + 1) :=
    (tensorDiff K₂ L m).comp (th m) + (th (m + 1)).comp (tensorDiff K₁ L (m + 1))
  suffices heq : lhs = rhs from DFunLike.congr_fun heq x
  apply DirectSum.linearMap_ext
  intro ⟨⟨p, q⟩, hpq⟩
  apply TensorProduct.ext'
  intro u v
  change lhs (tensorIncl K₁ L hpq (TensorProduct.tmul ℂ u v)) =
    rhs (tensorIncl K₁ L hpq (TensorProduct.tmul ℂ u v))
  change (tensorCochainMap φ₁ (CochainMap.id L)).f (m + 1)
        (tensorIncl K₁ L hpq (TensorProduct.tmul ℂ u v)) -
      (tensorCochainMap φ₂ (CochainMap.id L)).f (m + 1)
        (tensorIncl K₁ L hpq (TensorProduct.tmul ℂ u v)) =
    tensorDiff K₂ L m (th m (tensorIncl K₁ L hpq (TensorProduct.tmul ℂ u v))) +
      th (m + 1) (tensorDiff K₁ L (m + 1) (tensorIncl K₁ L hpq (TensorProduct.tmul ℂ u v)))
  rw [tensorCochainMap_incl_tmul, tensorCochainMap_incl_tmul]
  dsimp only [CochainMap.id, LinearMap.id_apply]
  rw [hth_tmul hpq u v, tensorDiff_incl_tmul, tensorDiff_incl_tmul, map_add, map_smul,
    hth_tmul _ (K₁.d p u) v, hth_tmul _ u (L.d q v)]
  rw [koszulSign_sub_one p]
  have hcancel :
      tensorIncl K₂ L
        ((add_assoc (p - 1) q 1).symm.trans (congrArg (· + 1) (by omega : (p - 1) + q = m)))
        (TensorProduct.tmul ℂ (h (p - 1) (degCast K₁ (sub_add_cancel p 1).symm u)) (L.d q v)) =
      tensorIncl K₂ L (by omega : (p - 1) + (q + 1) = m + 1)
        (TensorProduct.tmul ℂ (h (p - 1) (degCast K₁ (sub_add_cancel p 1).symm u)) (L.d q v)) :=
    rfl
  rw [hcancel]
  -- Simplify the `(dh + hd) u ⊗ v` terms.
  have heqp : (p - 1) + 1 = p := sub_add_cancel p 1
  have hkey := hh (p - 1) (degCast K₁ heqp.symm u)
  rw [degCast_map, degCast_map, degCast_d] at hkey
  have hkey' := congrArg (degCast K₂ heqp) hkey
  rw [degCast_sub, degCast_trans, degCast_rfl, degCast_trans, degCast_rfl, degCast_add] at hkey'
  have ht1 :
      tensorIncl K₂ L
        ((add_right_comm (p - 1) 1 q).trans (congrArg (· + 1) (by omega : (p - 1) + q = m)))
        (TensorProduct.tmul ℂ (K₂.d (p - 1) (h (p - 1) (degCast K₁ heqp.symm u))) v) =
      tensorIncl K₂ L hpq
        (TensorProduct.tmul ℂ
          (degCast K₂ heqp (K₂.d (p - 1) (h (p - 1) (degCast K₁ heqp.symm u)))) v) := by
    rw [tensorIncl_degCast_left]
  have hdu :
      degCast K₂ (add_sub_cancel_right p 1)
        (h (p + 1 - 1) (degCast K₁ (sub_add_cancel (p + 1) 1).symm (K₁.d p u))) =
      degCast K₂ heqp
        (h (p - 1 + 1) (degCast K₁ (congrArg (· + 1) heqp.symm) (K₁.d p u))) :=
    homotopy_deg_shift h (by omega) (add_sub_cancel_right p 1) heqp
      (sub_add_cancel (p + 1) 1).symm (congrArg (· + 1) heqp.symm) (K₁.d p u)
  have ht2 :
      tensorIncl K₂ L (by omega : (p + 1 - 1) + q = m + 1)
        (TensorProduct.tmul ℂ
          (h (p + 1 - 1) (degCast K₁ (sub_add_cancel (p + 1) 1).symm (K₁.d p u))) v) =
      tensorIncl K₂ L hpq
        (TensorProduct.tmul ℂ
          (degCast K₂ heqp
            (h (p - 1 + 1) (degCast K₁ (congrArg (· + 1) heqp.symm) (K₁.d p u)))) v) := by
    rw [← hdu, tensorIncl_degCast_left]
  have hsubL :
      tensorIncl K₂ L hpq (TensorProduct.tmul ℂ (φ₁.f p u) v) -
        tensorIncl K₂ L hpq (TensorProduct.tmul ℂ (φ₂.f p u) v) =
      tensorIncl K₂ L hpq (TensorProduct.tmul ℂ (φ₁.f p u - φ₂.f p u) v) := by
    rw [TensorProduct.sub_tmul, map_sub]
  rw [ht1, ht2]; refine hsubL.trans ?_; rw [hkey', TensorProduct.add_tmul, map_add]
  set A₁ := tensorIncl K₂ L hpq
    (TensorProduct.tmul ℂ (degCast K₂ heqp (K₂.d (p - 1) (h (p - 1) (degCast K₁ heqp.symm u)))) v)
  set A₂ := tensorIncl K₂ L hpq
    (TensorProduct.tmul ℂ
      (degCast K₂ heqp (h (p - 1 + 1) (degCast K₁ (congrArg (· + 1) heqp.symm) (K₁.d p u)))) v)
  set X := tensorIncl K₂ L (by omega : (p - 1) + (q + 1) = m + 1)
    (TensorProduct.tmul ℂ (h (p - 1) (degCast K₁ (sub_add_cancel p 1).symm u)) (L.d q v))
  have hX : (-koszulSign p) • X + koszulSign p • X = 0 := by
    rw [← add_smul, neg_add_cancel, zero_smul]
  calc A₁ + A₂ = (A₁ + A₂) + ((-koszulSign p) • X + koszulSign p • X) := by rw [hX, add_zero]
    _ = (A₁ + (-koszulSign p) • X) + (A₂ + koszulSign p • X) := by abel

private lemma tensor_chainHomotopic_right (K : CochainVec) {L₁ L₂ : CochainVec}
    {ψ₁ ψ₂ : CochainMap L₁ L₂} (H : ChainHomotopic ψ₁ ψ₂) :
    ChainHomotopic (tensorCochainMap (CochainMap.id K) ψ₁)
      (tensorCochainMap (CochainMap.id K) ψ₂) := by
  rcases H with ⟨h, hh⟩
  let th : ∀ n : ℤ, TensorSpace K L₁ (n + 1) →ₗ[ℂ] TensorSpace K L₂ n := fun n =>
    DirectSum.toModule ℂ (Bideg (n + 1)) (TensorSpace K L₂ n) fun s =>
      koszulSign s.1.1 •
        tmulToIncl K K L₁ L₂ (by have := s.2; omega : s.1.1 + (s.1.2 - 1) = n)
          LinearMap.id
          ((h (s.1.2 - 1)).comp
            (degCastLM L₁ (sub_add_cancel s.1.2 1).symm))
  have hth_tmul : ∀ {n p q : ℤ} (hpq : p + q = n + 1) (u : K.V p) (v : L₁.V q),
      th n (tensorIncl K L₁ hpq (TensorProduct.tmul ℂ u v)) =
        koszulSign p •
          tensorIncl K L₂ (by omega : p + (q - 1) = n)
            (TensorProduct.tmul ℂ u (h (q - 1) (degCast L₁ (sub_add_cancel q 1).symm v))) := by
    intro n p q hpq u v
    unfold th tensorIncl
    rw [DirectSum.toModule_lof]
    rfl
  refine ⟨th, fun m x => ?_⟩
  let lhs : TensorSpace K L₁ (m + 1) →ₗ[ℂ] TensorSpace K L₂ (m + 1) :=
    (tensorCochainMap (CochainMap.id K) ψ₁).f (m + 1) -
      (tensorCochainMap (CochainMap.id K) ψ₂).f (m + 1)
  let rhs : TensorSpace K L₁ (m + 1) →ₗ[ℂ] TensorSpace K L₂ (m + 1) :=
    (tensorDiff K L₂ m).comp (th m) + (th (m + 1)).comp (tensorDiff K L₁ (m + 1))
  suffices heq : lhs = rhs from DFunLike.congr_fun heq x
  apply DirectSum.linearMap_ext
  intro ⟨⟨p, q⟩, hpq⟩
  apply TensorProduct.ext'
  intro u v
  change lhs (tensorIncl K L₁ hpq (TensorProduct.tmul ℂ u v)) =
    rhs (tensorIncl K L₁ hpq (TensorProduct.tmul ℂ u v))
  change (tensorCochainMap (CochainMap.id K) ψ₁).f (m + 1)
        (tensorIncl K L₁ hpq (TensorProduct.tmul ℂ u v)) -
      (tensorCochainMap (CochainMap.id K) ψ₂).f (m + 1)
        (tensorIncl K L₁ hpq (TensorProduct.tmul ℂ u v)) =
    tensorDiff K L₂ m (th m (tensorIncl K L₁ hpq (TensorProduct.tmul ℂ u v))) +
      th (m + 1) (tensorDiff K L₁ (m + 1) (tensorIncl K L₁ hpq (TensorProduct.tmul ℂ u v)))
  rw [tensorCochainMap_incl_tmul, tensorCochainMap_incl_tmul]
  dsimp only [CochainMap.id, LinearMap.id_apply]
  rw [hth_tmul hpq u v, map_smul, tensorDiff_incl_tmul, smul_add, smul_smul,
    koszulSign_mul_self, one_smul, tensorDiff_incl_tmul, map_add, map_smul,
    hth_tmul _ (K.d p u) v, hth_tmul _ u (L₁.d q v), smul_smul,
    koszulSign_mul_self, one_smul, koszulSign_add_one p]
  have hcancel :
      tensorIncl K L₂
        ((add_right_comm p 1 (q - 1)).trans (congrArg (· + 1) (by omega : p + (q - 1) = m)))
        (TensorProduct.tmul ℂ (K.d p u) (h (q - 1) (degCast L₁ (sub_add_cancel q 1).symm v))) =
      tensorIncl K L₂ (by omega : (p + 1) + (q - 1) = m + 1)
        (TensorProduct.tmul ℂ (K.d p u) (h (q - 1) (degCast L₁ (sub_add_cancel q 1).symm v))) :=
    rfl
  rw [hcancel]
  have heqq : (q - 1) + 1 = q := sub_add_cancel q 1
  have hkey := hh (q - 1) (degCast L₁ heqq.symm v)
  rw [degCast_map, degCast_map, degCast_d] at hkey
  have hkey' := congrArg (degCast L₂ heqq) hkey
  rw [degCast_sub, degCast_trans, degCast_rfl, degCast_trans, degCast_rfl, degCast_add] at hkey'
  have ht1 :
      tensorIncl K L₂
        ((add_assoc p (q - 1) 1).symm.trans (congrArg (· + 1) (by omega : p + (q - 1) = m)))
        (TensorProduct.tmul ℂ u (L₂.d (q - 1) (h (q - 1) (degCast L₁ heqq.symm v)))) =
      tensorIncl K L₂ hpq
        (TensorProduct.tmul ℂ u
          (degCast L₂ heqq (L₂.d (q - 1) (h (q - 1) (degCast L₁ heqq.symm v))))) := by
    rw [tensorIncl_degCast_right]
  have hdv :
      degCast L₂ (add_sub_cancel_right q 1)
        (h (q + 1 - 1) (degCast L₁ (sub_add_cancel (q + 1) 1).symm (L₁.d q v))) =
      degCast L₂ heqq
        (h (q - 1 + 1) (degCast L₁ (congrArg (· + 1) heqq.symm) (L₁.d q v))) :=
    homotopy_deg_shift h (by omega) (add_sub_cancel_right q 1) heqq
      (sub_add_cancel (q + 1) 1).symm (congrArg (· + 1) heqq.symm) (L₁.d q v)
  have ht2 :
      tensorIncl K L₂ (by omega : p + (q + 1 - 1) = m + 1)
        (TensorProduct.tmul ℂ u
          (h (q + 1 - 1) (degCast L₁ (sub_add_cancel (q + 1) 1).symm (L₁.d q v)))) =
      tensorIncl K L₂ hpq
        (TensorProduct.tmul ℂ u
          (degCast L₂ heqq
            (h (q - 1 + 1) (degCast L₁ (congrArg (· + 1) heqq.symm) (L₁.d q v))))) := by
    rw [← hdv, tensorIncl_degCast_right]
  have hsubR :
      tensorIncl K L₂ hpq (TensorProduct.tmul ℂ u (ψ₁.f q v)) -
        tensorIncl K L₂ hpq (TensorProduct.tmul ℂ u (ψ₂.f q v)) =
      tensorIncl K L₂ hpq (TensorProduct.tmul ℂ u (ψ₁.f q v - ψ₂.f q v)) := by
    rw [TensorProduct.tmul_sub, map_sub]
  rw [ht1, ht2]; refine hsubR.trans ?_; rw [hkey', TensorProduct.tmul_add, map_add]
  set B₁ := tensorIncl K L₂ hpq
    (TensorProduct.tmul ℂ u (degCast L₂ heqq (L₂.d (q - 1) (h (q - 1) (degCast L₁ heqq.symm v)))))
  set B₂ := tensorIncl K L₂ hpq
    (TensorProduct.tmul ℂ u
      (degCast L₂ heqq (h (q - 1 + 1) (degCast L₁ (congrArg (· + 1) heqq.symm) (L₁.d q v)))))
  set Y := tensorIncl K L₂ (by omega : (p + 1) + (q - 1) = m + 1)
    (TensorProduct.tmul ℂ (K.d p u) (h (q - 1) (degCast L₁ (sub_add_cancel q 1).symm v)))
  have hY : koszulSign p • Y + (-koszulSign p) • Y = 0 := by
    rw [← add_smul, add_neg_cancel, zero_smul]
  calc B₁ + B₂ = (B₁ + B₂) + (koszulSign p • Y + (-koszulSign p) • Y) := by rw [hY, add_zero]
    _ = (koszulSign p • Y + B₁) + ((-koszulSign p) • Y + B₂) := by abel

private lemma tensorCochainMap_isQuasiIso {K₁ K₂ L₁ L₂ : CochainVec}
    {φ : CochainMap K₁ K₂} {ψ : CochainMap L₁ L₂}
    (hφ : IsQuasiIso φ) (hψ : IsQuasiIso ψ) :
    IsQuasiIso (tensorCochainMap φ ψ) := by
  rcases isChainHomotopyEquiv_of_isQuasiIso hφ with ⟨φ', hφ₁, hφ₂⟩
  rcases isChainHomotopyEquiv_of_isQuasiIso hψ with ⟨ψ', hψ₁, hψ₂⟩
  apply isQuasiIso_of_isChainHomotopyEquiv
  refine ⟨tensorCochainMap φ' ψ', ?_, ?_⟩
  · rw [← tensorCochainMap_comp]
    have hdecomp : tensorCochainMap (φ'.comp φ) (ψ'.comp ψ) =
        (tensorCochainMap (φ'.comp φ) (CochainMap.id L₁)).comp
          (tensorCochainMap (CochainMap.id K₁) (ψ'.comp ψ)) := by
      rw [← tensorCochainMap_comp]
      rfl
    rw [hdecomp]
    have hA : ChainHomotopic
        ((tensorCochainMap (φ'.comp φ) (CochainMap.id L₁)).comp
          (tensorCochainMap (CochainMap.id K₁) (ψ'.comp ψ)))
        ((tensorCochainMap (CochainMap.id K₁) (CochainMap.id L₁)).comp
          (tensorCochainMap (CochainMap.id K₁) (ψ'.comp ψ))) :=
      chainHomotopic_comp_right (tensor_chainHomotopic_left hφ₁ L₁) _
    rw [tensorCochainMap_id] at hA
    have hB : ChainHomotopic
        ((CochainMap.id (tensorCochain K₁ L₁)).comp
          (tensorCochainMap (CochainMap.id K₁) (ψ'.comp ψ)))
        (tensorCochainMap (CochainMap.id K₁) (CochainMap.id L₁)) :=
      tensor_chainHomotopic_right K₁ hψ₁
    rw [tensorCochainMap_id] at hB
    exact chainHomotopic_trans hA hB
  · rw [← tensorCochainMap_comp]
    have hdecomp : tensorCochainMap (φ.comp φ') (ψ.comp ψ') =
        (tensorCochainMap (φ.comp φ') (CochainMap.id L₂)).comp
          (tensorCochainMap (CochainMap.id K₂) (ψ.comp ψ')) := by
      rw [← tensorCochainMap_comp]
      rfl
    rw [hdecomp]
    have hA : ChainHomotopic
        ((tensorCochainMap (φ.comp φ') (CochainMap.id L₂)).comp
          (tensorCochainMap (CochainMap.id K₂) (ψ.comp ψ')))
        ((tensorCochainMap (CochainMap.id K₂) (CochainMap.id L₂)).comp
          (tensorCochainMap (CochainMap.id K₂) (ψ.comp ψ'))) :=
      chainHomotopic_comp_right (tensor_chainHomotopic_left hφ₂ L₂) _
    rw [tensorCochainMap_id] at hA
    have hB : ChainHomotopic
        ((CochainMap.id (tensorCochain K₂ L₂)).comp
          (tensorCochainMap (CochainMap.id K₂) (ψ.comp ψ')))
        (tensorCochainMap (CochainMap.id K₂) (CochainMap.id L₂)) :=
      tensor_chainHomotopic_right K₂ hψ₂
    rw [tensorCochainMap_id] at hB
    exact chainHomotopic_trans hA hB

/-! ### Section 4: Tensor product bifunctor on `DGCat` and descent to `Hqe` -/

private noncomputable def tmulMap2 {M₁ M₂ M₃ N₁ N₂ N₃ : Type}
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
    [Module ℂ M₁] [Module ℂ M₂] [Module ℂ M₃]
    [Module ℂ N₁] [Module ℂ N₂] [Module ℂ N₃]
    (α : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (β : N₁ →ₗ[ℂ] N₂ →ₗ[ℂ] N₃) :
    TensorProduct ℂ M₁ N₁ →ₗ[ℂ] TensorProduct ℂ M₂ N₂ →ₗ[ℂ] TensorProduct ℂ M₃ N₃ :=
  TensorProduct.lift
    { toFun := fun m₁ =>
        { toFun := fun n₁ => TensorProduct.map (α m₁) (β n₁)
          map_add' := fun n₁ n₁' => by
            apply TensorProduct.ext'; intro m₂ n₂
            simp [TensorProduct.tmul_add]
          map_smul' := fun c n₁ => by
            apply TensorProduct.ext'; intro m₂ n₂
            simp [TensorProduct.tmul_smul] }
      map_add' := fun m₁ m₁' => by
        ext n₁ : 1; apply TensorProduct.ext'; intro m₂ n₂
        simp [TensorProduct.add_tmul]
      map_smul' := fun c m₁ => by
        ext n₁ : 1; apply TensorProduct.ext'; intro m₂ n₂
        simp [TensorProduct.smul_tmul'] }

private noncomputable def tensorComp (A B : DGCat) {x y z : A.Obj × B.Obj} (p q : ℤ) :
    TensorSpace (A.hom y.1 z.1) (B.hom y.2 z.2) p →ₗ[ℂ]
      TensorSpace (A.hom x.1 y.1) (B.hom x.2 y.2) q →ₗ[ℂ]
        TensorSpace (A.hom x.1 z.1) (B.hom x.2 z.2) (p + q) :=
  DirectSum.toModule ℂ (Bideg p) _ fun s₁ =>
    LinearMap.flip
      (DirectSum.toModule ℂ (Bideg q) _ fun s₂ =>
        LinearMap.flip
          (koszulSign (s₁.1.2 * s₂.1.1) •
            (LinearMap.compr₂
              (tmulMap2 (A.comp s₁.1.1 s₂.1.1) (B.comp s₁.1.2 s₂.1.2))
              (tensorIncl (A.hom x.1 z.1) (B.hom x.2 z.2)
                ((add_add_add_comm s₁.1.1 s₁.1.2 s₂.1.1 s₂.1.2).symm.trans
                  (congrArg₂ (· + ·) s₁.2 s₂.2))))))

private lemma tensorComp_incl_tmul (A B : DGCat) {x y z : A.Obj × B.Obj}
    {p q p₁ q₁ p₂ q₂ : ℤ} (h₁ : p₁ + q₁ = p) (h₂ : p₂ + q₂ = q)
    (g₁ : (A.hom y.1 z.1).V p₁) (g₂ : (B.hom y.2 z.2).V q₁)
    (f₁ : (A.hom x.1 y.1).V p₂) (f₂ : (B.hom x.2 y.2).V q₂) :
    tensorComp A B p q
      (tensorIncl _ _ h₁ (TensorProduct.tmul ℂ g₁ g₂))
      (tensorIncl _ _ h₂ (TensorProduct.tmul ℂ f₁ f₂)) =
      koszulSign (q₁ * p₂) •
        tensorIncl _ _
          ((add_add_add_comm p₁ q₁ p₂ q₂).symm.trans (congrArg₂ (· + ·) h₁ h₂))
          (TensorProduct.tmul ℂ (A.comp p₁ p₂ g₁ f₁) (B.comp q₁ q₂ g₂ f₂)) := by
  unfold tensorComp tensorIncl
  simp only [DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.smul_apply,
    LinearMap.compr₂_apply]
  rfl

private noncomputable def tensorDGCat (A B : DGCat) : DGCat where
  Obj := A.Obj × B.Obj
  hom x y := tensorCochain (A.hom x.1 y.1) (B.hom x.2 y.2)
  id x := tensorIncl (A.hom x.1 x.1) (B.hom x.2 x.2) (zero_add 0)
    (TensorProduct.tmul ℂ (A.id x.1) (B.id x.2))
  d_id x := by
    change tensorDiff _ _ 0 (tensorIncl _ _ (zero_add 0) _) = 0
    rw [tensorDiff_incl_tmul, A.d_id, B.d_id, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      map_zero, map_zero, smul_zero, add_zero]
  comp p q := tensorComp A B p q
  d_comp {x y z} p q g f := by
    let lhs : TensorSpace (A.hom y.1 z.1) (B.hom y.2 z.2) p →ₗ[ℂ]
        TensorSpace (A.hom x.1 y.1) (B.hom x.2 y.2) q →ₗ[ℂ]
          TensorSpace (A.hom x.1 z.1) (B.hom x.2 z.2) (p + q + 1) :=
      LinearMap.compr₂ (tensorComp A B p q) (tensorDiff _ _ (p + q))
    let cast1 : TensorSpace (A.hom x.1 z.1) (B.hom x.2 z.2) (p + 1 + q) →ₗ[ℂ]
        TensorSpace (A.hom x.1 z.1) (B.hom x.2 z.2) (p + q + 1) :=
      degCastLM (tensorCochain _ _) (add_right_comm p 1 q)
    let cast2 : TensorSpace (A.hom x.1 z.1) (B.hom x.2 z.2) (p + (q + 1)) →ₗ[ℂ]
        TensorSpace (A.hom x.1 z.1) (B.hom x.2 z.2) (p + q + 1) :=
      degCastLM (tensorCochain _ _) (add_assoc p q 1).symm
    let rhs : TensorSpace (A.hom y.1 z.1) (B.hom y.2 z.2) p →ₗ[ℂ]
        TensorSpace (A.hom x.1 y.1) (B.hom x.2 y.2) q →ₗ[ℂ]
          TensorSpace (A.hom x.1 z.1) (B.hom x.2 z.2) (p + q + 1) :=
      (LinearMap.compr₂ (tensorComp A B (p + 1) q) cast1).comp (tensorDiff _ _ p) +
        koszulSign p • LinearMap.flip
          ((LinearMap.compr₂ (tensorComp A B p (q + 1)).flip cast2).comp (tensorDiff _ _ q))
    suffices heq : lhs = rhs from DFunLike.congr_fun (DFunLike.congr_fun heq g) f
    apply DirectSum.linearMap_ext; intro ⟨⟨p₁, q₁⟩, h₁⟩
    apply TensorProduct.ext'; intro g₁ g₂
    apply DirectSum.linearMap_ext; intro ⟨⟨p₂, q₂⟩, h₂⟩
    apply TensorProduct.ext'; intro f₁ f₂
    change lhs (tensorIncl _ _ h₁ (TensorProduct.tmul ℂ g₁ g₂))
        (tensorIncl _ _ h₂ (TensorProduct.tmul ℂ f₁ f₂)) =
      rhs (tensorIncl _ _ h₁ (TensorProduct.tmul ℂ g₁ g₂))
        (tensorIncl _ _ h₂ (TensorProduct.tmul ℂ f₁ f₂))
    dsimp only [lhs, rhs, cast1, cast2, degCastLM, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.compr₂_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [tensorComp_incl_tmul, map_smul, tensorDiff_incl_tmul,
      A.d_comp, B.d_comp,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_add, map_smul,
      tensorIncl_degCast_left, tensorIncl_degCast_right]
    simp only [smul_add, smul_smul]
    have htc := @tensorComp_incl_tmul A B x y z
    have hRHS :
        degCast (tensorCochain (A.hom x.1 z.1) (B.hom x.2 z.2)) (add_right_comm p 1 q)
          (tensorComp A B (x := x) (y := y) (z := z) (p + 1) q
            (tensorDiff (A.hom y.1 z.1) (B.hom y.2 z.2) p
              (tensorIncl _ _ h₁ (TensorProduct.tmul ℂ g₁ g₂)))
            (tensorIncl _ _ h₂ (TensorProduct.tmul ℂ f₁ f₂))) +
        koszulSign p •
          degCast (tensorCochain (A.hom x.1 z.1) (B.hom x.2 z.2)) (add_assoc p q 1).symm
            (tensorComp A B (x := x) (y := y) (z := z) p (q + 1)
              (tensorIncl _ _ h₁ (TensorProduct.tmul ℂ g₁ g₂))
              (tensorDiff (A.hom x.1 y.1) (B.hom x.2 y.2) q
                (tensorIncl _ _ h₂ (TensorProduct.tmul ℂ f₁ f₂)))) =
        koszulSign (q₁ * p₂) •
          tensorIncl _ _
            (((add_add_add_comm (p₁ + 1) q₁ p₂ q₂).symm.trans
              (congrArg₂ (· + ·) ((add_right_comm p₁ 1 q₁).trans (congrArg (· + 1) h₁)) h₂)).trans
              (add_right_comm p 1 q))
            (TensorProduct.tmul ℂ (A.comp (p₁ + 1) p₂ ((A.hom y.1 z.1).d p₁ g₁) f₁)
              (B.comp q₁ q₂ g₂ f₂)) +
        (koszulSign p₁ * koszulSign ((q₁ + 1) * p₂)) •
          tensorIncl _ _
            (((add_add_add_comm p₁ (q₁ + 1) p₂ q₂).symm.trans
              (congrArg₂ (· + ·) ((add_assoc p₁ q₁ 1).symm.trans (congrArg (· + 1) h₁)) h₂)).trans
              (add_right_comm p 1 q))
            (TensorProduct.tmul ℂ (A.comp p₁ p₂ g₁ f₁)
              (B.comp (q₁ + 1) q₂ ((B.hom y.2 z.2).d q₁ g₂) f₂)) +
        ((koszulSign p * koszulSign (q₁ * (p₂ + 1))) •
          tensorIncl _ _
            (((add_add_add_comm p₁ q₁ (p₂ + 1) q₂).symm.trans
              (congrArg₂ (· + ·) h₁ ((add_right_comm p₂ 1 q₂).trans (congrArg (· + 1) h₂)))).trans
              (add_assoc p q 1).symm)
            (TensorProduct.tmul ℂ (A.comp p₁ (p₂ + 1) g₁ ((A.hom x.1 y.1).d p₂ f₁))
              (B.comp q₁ q₂ g₂ f₂)) +
        (koszulSign p * (koszulSign p₂ * koszulSign (q₁ * p₂))) •
          tensorIncl _ _
            (((add_add_add_comm p₁ q₁ p₂ (q₂ + 1)).symm.trans
              (congrArg₂ (· + ·) h₁ ((add_assoc p₂ q₂ 1).symm.trans (congrArg (· + 1) h₂)))).trans
              (add_assoc p q 1).symm)
            (TensorProduct.tmul ℂ (A.comp p₁ p₂ g₁ f₁)
              (B.comp q₁ (q₂ + 1) g₂ ((B.hom x.2 y.2).d q₂ f₂)))) := by
      rw [tensorDiff_incl_tmul, tensorDiff_incl_tmul,
        map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        map_add, map_smul, htc, htc, htc, htc]
      let Kxz := tensorCochain (A.hom x.1 z.1) (B.hom x.2 z.2)
      have hdc_lin : ∀ {m n : ℤ} (hm : m = n) (c₁ c₂ c₃ : ℂ) (v₁ v₂ : Kxz.V m),
          degCast Kxz hm (c₁ • v₁ + c₂ • (c₃ • v₂)) =
            c₁ • degCast Kxz hm v₁ + (c₂ * c₃) • degCast Kxz hm v₂ := by
        intro _ _ hm c₁ c₂ c₃ v₁ v₂; cases hm; rw [smul_smul]; rfl
      refine (congrArg₂ (· + ·)
        (hdc_lin (add_right_comm p 1 q) _ _ _ _ _)
        (congrArg (koszulSign p • ·) (hdc_lin (add_assoc p q 1).symm _ _ _ _ _))).trans ?_
      rw [degCast_tensorIncl, degCast_tensorIncl, degCast_tensorIncl, degCast_tensorIncl]
      refine congrArg₂ (· + ·) rfl ?_
      refine (smul_add (koszulSign p) _ _).trans ?_
      exact congrArg₂ (· + ·) (smul_smul _ _ _) (smul_smul _ _ _)
    refine Eq.trans ?_ hRHS.symm
    have hs1 : koszulSign (q₁ * p₂) * koszulSign p₁ =
        koszulSign p * koszulSign (q₁ * (p₂ + 1)) := by
      rw [← koszulSign_add, ← koszulSign_add]
      exact koszulSign_eq_of_even_sub (-q₁) (by rw [← h₁]; ring)
    have hs2 : koszulSign (q₁ * p₂) * koszulSign (p₁ + p₂) =
        koszulSign p₁ * koszulSign ((q₁ + 1) * p₂) := by
      rw [← koszulSign_add, ← koszulSign_add]
      exact congrArg koszulSign (by ring)
    have hs3 : koszulSign (q₁ * p₂) * (koszulSign (p₁ + p₂) * koszulSign q₁) =
        koszulSign p * (koszulSign p₂ * koszulSign (q₁ * p₂)) := by
      rw [← koszulSign_add, ← koszulSign_add, ← koszulSign_add, ← koszulSign_add]
      exact congrArg koszulSign (by rw [← h₁]; ring)
    rw [hs1, hs2, hs3]
    have hi1 := tensorIncl_proof_irrel (A.hom x.1 z.1) (B.hom x.2 z.2)
      (n := p + q + 1) (p := p₁ + 1 + p₂) (q := q₁ + q₂)
    have hi2 := tensorIncl_proof_irrel (A.hom x.1 z.1) (B.hom x.2 z.2)
      (n := p + q + 1) (p := p₁ + (p₂ + 1)) (q := q₁ + q₂)
    have hi3 := tensorIncl_proof_irrel (A.hom x.1 z.1) (B.hom x.2 z.2)
      (n := p + q + 1) (p := p₁ + p₂) (q := q₁ + 1 + q₂)
    have hi4 := tensorIncl_proof_irrel (A.hom x.1 z.1) (B.hom x.2 z.2)
      (n := p + q + 1) (p := p₁ + p₂) (q := q₁ + (q₂ + 1))
    rw [hi1 _ (by omega), hi2 _ (by omega), hi3 _ (by omega), hi4 _ (by omega)]
    abel
  comp_assoc {w x y z} r p q h g f := by
    let castA : TensorSpace (A.hom w.1 z.1) (B.hom w.2 z.2) (r + p + q) →ₗ[ℂ]
        TensorSpace (A.hom w.1 z.1) (B.hom w.2 z.2) (r + (p + q)) :=
      degCastLM (tensorCochain _ _) (add_assoc r p q)
    let lhs : TensorSpace (A.hom y.1 z.1) (B.hom y.2 z.2) r →ₗ[ℂ]
        TensorSpace (A.hom x.1 y.1) (B.hom x.2 y.2) p →ₗ[ℂ]
          TensorSpace (A.hom w.1 x.1) (B.hom w.2 x.2) q →ₗ[ℂ]
            TensorSpace (A.hom w.1 z.1) (B.hom w.2 z.2) (r + (p + q)) :=
      LinearMap.compr₂ (tensorComp A B r p) (LinearMap.compr₂ (tensorComp A B (r + p) q) castA)
    let rhs : TensorSpace (A.hom y.1 z.1) (B.hom y.2 z.2) r →ₗ[ℂ]
        TensorSpace (A.hom x.1 y.1) (B.hom x.2 y.2) p →ₗ[ℂ]
          TensorSpace (A.hom w.1 x.1) (B.hom w.2 x.2) q →ₗ[ℂ]
            TensorSpace (A.hom w.1 z.1) (B.hom w.2 z.2) (r + (p + q)) :=
      { toFun := fun hh => LinearMap.compr₂ (tensorComp A B p q) (tensorComp A B r (p + q) hh)
        map_add' := fun h₁ h₂ => by ext gp fq; simp
        map_smul' := fun c h₁ => by ext gp fq; simp }
    suffices heq : lhs = rhs from
      DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun heq h) g) f
    apply DirectSum.linearMap_ext; intro ⟨⟨r₁, r₂⟩, hr⟩
    apply TensorProduct.ext'; intro h₁ h₂
    apply DirectSum.linearMap_ext; intro ⟨⟨p₁, p₂⟩, hp⟩
    apply TensorProduct.ext'; intro g₁ g₂
    apply DirectSum.linearMap_ext; intro ⟨⟨q₁, q₂⟩, hq⟩
    apply TensorProduct.ext'; intro f₁ f₂
    change castA (tensorComp A B (r + p) q
        (tensorComp A B r p (tensorIncl _ _ hr (TensorProduct.tmul ℂ h₁ h₂))
          (tensorIncl _ _ hp (TensorProduct.tmul ℂ g₁ g₂)))
        (tensorIncl _ _ hq (TensorProduct.tmul ℂ f₁ f₂))) =
      tensorComp A B r (p + q) (tensorIncl _ _ hr (TensorProduct.tmul ℂ h₁ h₂))
        (tensorComp A B p q (tensorIncl _ _ hp (TensorProduct.tmul ℂ g₁ g₂))
          (tensorIncl _ _ hq (TensorProduct.tmul ℂ f₁ f₂)))
    change degCast (tensorCochain (A.hom w.1 z.1) (B.hom w.2 z.2)) (add_assoc r p q)
      (tensorComp A B (r + p) q
        (tensorComp A B r p (tensorIncl _ _ hr (TensorProduct.tmul ℂ h₁ h₂))
          (tensorIncl _ _ hp (TensorProduct.tmul ℂ g₁ g₂)))
        (tensorIncl _ _ hq (TensorProduct.tmul ℂ f₁ f₂))) = _
    rw [tensorComp_incl_tmul, map_smul, LinearMap.smul_apply, tensorComp_incl_tmul,
      tensorComp_incl_tmul, map_smul, tensorComp_incl_tmul]
    simp only [smul_smul]
    have hdc := degCast_smul (tensorCochain (A.hom w.1 z.1) (B.hom w.2 z.2)) (add_assoc r p q)
    refine (hdc _ _).trans ?_
    rw [degCast_tensorIncl, ← A.comp_assoc, ← B.comp_assoc,
      tensorIncl_degCast_left, tensorIncl_degCast_right]
    have hsign : koszulSign (r₂ * p₁) * koszulSign ((r₂ + p₂) * q₁) =
        koszulSign (p₂ * q₁) * koszulSign (r₂ * (p₁ + q₁)) := by
      rw [← koszulSign_add, ← koszulSign_add]
      exact congrArg koszulSign (by ring)
    rw [hsign]
    rfl
  id_comp {x y} q f := by
    let castL : TensorSpace (A.hom x.1 y.1) (B.hom x.2 y.2) (0 + q) →ₗ[ℂ]
        TensorSpace (A.hom x.1 y.1) (B.hom x.2 y.2) q :=
      degCastLM (tensorCochain _ _) (zero_add q)
    let lhs := castL.comp (tensorComp A B 0 q
      (tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ (A.id y.1) (B.id y.2))))
    suffices heq : lhs = LinearMap.id from DFunLike.congr_fun heq f
    apply DirectSum.linearMap_ext; intro ⟨⟨q₁, q₂⟩, hq⟩
    apply TensorProduct.ext'; intro f₁ f₂
    change degCast (tensorCochain _ _) (zero_add q)
      (tensorComp A B 0 q (tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ (A.id y.1) (B.id y.2)))
        (tensorIncl _ _ hq (TensorProduct.tmul ℂ f₁ f₂))) =
      tensorIncl _ _ hq (TensorProduct.tmul ℂ f₁ f₂)
    rw [tensorComp_incl_tmul, zero_mul, koszulSign_zero, one_smul, degCast_tensorIncl]
    conv_rhs => rw [← A.id_comp q₁ f₁, ← B.id_comp q₂ f₂]
    rw [tensorIncl_degCast_left, tensorIncl_degCast_right]
  comp_id {x y} p g := by
    let castR : TensorSpace (A.hom x.1 y.1) (B.hom x.2 y.2) (p + 0) →ₗ[ℂ]
        TensorSpace (A.hom x.1 y.1) (B.hom x.2 y.2) p :=
      degCastLM (tensorCochain _ _) (add_zero p)
    let lhs := castR.comp ((tensorComp A B p 0).flip
      (tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ (A.id x.1) (B.id x.2))))
    suffices heq : lhs = LinearMap.id from DFunLike.congr_fun heq g
    apply DirectSum.linearMap_ext; intro ⟨⟨p₁, p₂⟩, hp⟩
    apply TensorProduct.ext'; intro g₁ g₂
    change degCast (tensorCochain _ _) (add_zero p)
      (tensorComp A B p 0 (tensorIncl _ _ hp (TensorProduct.tmul ℂ g₁ g₂))
        (tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ (A.id x.1) (B.id x.2)))) =
      tensorIncl _ _ hp (TensorProduct.tmul ℂ g₁ g₂)
    rw [tensorComp_incl_tmul, mul_zero, koszulSign_zero, one_smul, degCast_tensorIncl]
    conv_rhs => rw [← A.comp_id p₁ g₁, ← B.comp_id p₂ g₂]
    rw [tensorIncl_degCast_left, tensorIncl_degCast_right]

private noncomputable def tensorDGFunctor {A₁ A₂ B₁ B₂ : DGCat}
    (F : A₁ ⟶ A₂) (G : B₁ ⟶ B₂) : tensorDGCat A₁ B₁ ⟶ tensorDGCat A₂ B₂ where
  obj x := (F.obj x.1, G.obj x.2)
  map x y := tensorCochainMap (F.map x.1 y.1) (G.map x.2 y.2)
  map_id x := by
    change (tensorCochainMap (F.map x.1 x.1) (G.map x.2 x.2)).f 0
      (tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ (A₁.id x.1) (B₁.id x.2))) = _
    rw [tensorCochainMap_incl_tmul, F.map_id, G.map_id]
    rfl
  map_comp {x y z} p q g f := by
    let lhs : TensorSpace (A₁.hom y.1 z.1) (B₁.hom y.2 z.2) p →ₗ[ℂ]
        TensorSpace (A₁.hom x.1 y.1) (B₁.hom x.2 y.2) q →ₗ[ℂ]
          TensorSpace (A₂.hom (F.obj x.1) (F.obj z.1)) (B₂.hom (G.obj x.2) (G.obj z.2)) (p + q) :=
      LinearMap.compr₂ (tensorComp A₁ B₁ p q)
        ((tensorCochainMap (F.map x.1 z.1) (G.map x.2 z.2)).f (p + q))
    let rhs' : TensorSpace (A₁.hom y.1 z.1) (B₁.hom y.2 z.2) p →ₗ[ℂ]
        TensorSpace (A₁.hom x.1 y.1) (B₁.hom x.2 y.2) q →ₗ[ℂ]
          TensorSpace (A₂.hom (F.obj x.1) (F.obj z.1)) (B₂.hom (G.obj x.2) (G.obj z.2)) (p + q) :=
      { toFun := fun gp =>
          (tensorComp A₂ B₂ (x := (F.obj x.1, G.obj x.2)) (y := (F.obj y.1, G.obj y.2))
            (z := (F.obj z.1, G.obj z.2)) p q
            ((tensorCochainMap (F.map y.1 z.1) (G.map y.2 z.2)).f p gp)).comp
            ((tensorCochainMap (F.map x.1 y.1) (G.map x.2 y.2)).f q)
        map_add' := fun a b => LinearMap.ext fun fq => by
          let gMap := tensorCochainMapFun (F.map y.1 z.1) (G.map y.2 z.2) p
          let fMap := tensorCochainMapFun (F.map x.1 y.1) (G.map x.2 y.2) q
          let tc := tensorComp A₂ B₂ (x := (F.obj x.1, G.obj x.2)) (y := (F.obj y.1, G.obj y.2))
            (z := (F.obj z.1, G.obj z.2)) p q
          change tc (gMap (a + b)) (fMap fq) = tc (gMap a) (fMap fq) + tc (gMap b) (fMap fq)
          rw [map_add gMap, map_add tc, LinearMap.add_apply]
        map_smul' := fun c a => LinearMap.ext fun fq => by
          let gMap := tensorCochainMapFun (F.map y.1 z.1) (G.map y.2 z.2) p
          let fMap := tensorCochainMapFun (F.map x.1 y.1) (G.map x.2 y.2) q
          let tc := tensorComp A₂ B₂ (x := (F.obj x.1, G.obj x.2)) (y := (F.obj y.1, G.obj y.2))
            (z := (F.obj z.1, G.obj z.2)) p q
          change tc (gMap (c • a)) (fMap fq) = c • tc (gMap a) (fMap fq)
          rw [map_smul gMap, map_smul tc, LinearMap.smul_apply] }
    suffices heq : lhs = rhs' from DFunLike.congr_fun (DFunLike.congr_fun heq g) f
    apply DirectSum.linearMap_ext; intro ⟨⟨p₁, q₁⟩, h₁⟩
    apply TensorProduct.ext'; intro g₁ g₂
    apply DirectSum.linearMap_ext; intro ⟨⟨p₂, q₂⟩, h₂⟩
    apply TensorProduct.ext'; intro f₁ f₂
    change tensorCochainMapFun (F.map x.1 z.1) (G.map x.2 z.2) (p + q)
        (tensorComp A₁ B₁ (x := x) (y := y) (z := z) p q
          (tensorIncl (A₁.hom y.1 z.1) (B₁.hom y.2 z.2) h₁ (TensorProduct.tmul ℂ g₁ g₂))
          (tensorIncl (A₁.hom x.1 y.1) (B₁.hom x.2 y.2) h₂ (TensorProduct.tmul ℂ f₁ f₂))) =
      tensorComp A₂ B₂ (x := (F.obj x.1, G.obj x.2)) (y := (F.obj y.1, G.obj y.2))
        (z := (F.obj z.1, G.obj z.2)) p q
        (tensorCochainMapFun (F.map y.1 z.1) (G.map y.2 z.2) p
          (tensorIncl (A₁.hom y.1 z.1) (B₁.hom y.2 z.2) h₁ (TensorProduct.tmul ℂ g₁ g₂)))
        (tensorCochainMapFun (F.map x.1 y.1) (G.map x.2 y.2) q
          (tensorIncl (A₁.hom x.1 y.1) (B₁.hom x.2 y.2) h₂ (TensorProduct.tmul ℂ f₁ f₂)))
    rw [@tensorComp_incl_tmul A₁ B₁ x y z p q p₁ q₁ p₂ q₂ h₁ h₂, map_smul,
      tensorCochainMapFun_incl_tmul, tensorCochainMapFun_incl_tmul,
      tensorCochainMapFun_incl_tmul,
      @tensorComp_incl_tmul A₂ B₂ (F.obj x.1, G.obj x.2) (F.obj y.1, G.obj y.2)
        (F.obj z.1, G.obj z.2) p q p₁ q₁ p₂ q₂ h₁ h₂,
      F.map_comp, G.map_comp]

private lemma tensorDGFunctor_id (A B : DGCat) :
    tensorDGFunctor (𝟙 A) (𝟙 B) = 𝟙 (tensorDGCat A B) := by
  refine dgFunctor_ext rfl ?_
  intro x y n v
  have h := tensorCochainMap_id (A.hom x.1 y.1) (B.hom x.2 y.2)
  exact congrArg (fun M => M.f n v) h

private lemma tensorDGFunctor_comp {A₁ A₂ A₃ B₁ B₂ B₃ : DGCat}
    (F₁ : A₁ ⟶ A₂) (F₂ : A₂ ⟶ A₃) (G₁ : B₁ ⟶ B₂) (G₂ : B₂ ⟶ B₃) :
    tensorDGFunctor (F₁ ≫ F₂) (G₁ ≫ G₂) =
      tensorDGFunctor F₁ G₁ ≫ tensorDGFunctor F₂ G₂ := by
  refine dgFunctor_ext rfl ?_
  intro x y n v
  have h := tensorCochainMap_comp
    (F₂.map (F₁.obj x.1) (F₁.obj y.1)) (F₁.map x.1 y.1)
    (G₂.map (G₁.obj x.2) (G₁.obj y.2)) (G₁.map x.2 y.2)
  exact congrArg (fun M => M.f n v) h

private noncomputable def tensorBifunctor : DGCat ⥤ DGCat ⥤ DGCat where
  obj A :=
    { obj := fun B => tensorDGCat A B
      map := fun G => tensorDGFunctor (𝟙 A) G
      map_id := fun B => tensorDGFunctor_id A B
      map_comp := fun G₁ G₂ => by
        rw [← tensorDGFunctor_comp, Category.id_comp] }
  map F :=
    { app := fun B => tensorDGFunctor F (𝟙 B)
      naturality := fun B₁ B₂ G => by
        dsimp
        rw [← tensorDGFunctor_comp, ← tensorDGFunctor_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id A := NatTrans.ext (funext fun B => tensorDGFunctor_id A B)
  map_comp F₁ F₂ := NatTrans.ext (funext fun B => by
    change tensorDGFunctor (F₁ ≫ F₂) (𝟙 B) =
      tensorDGFunctor F₁ (𝟙 B) ≫ tensorDGFunctor F₂ (𝟙 B)
    rw [← tensorDGFunctor_comp, Category.id_comp])

private lemma tensorDGFunctor_preserves_quasiEquiv {A₁ A₂ B₁ B₂ : DGCat}
    (F : A₁ ⟶ A₂) (G : B₁ ⟶ B₂)
    (hF : IsQuasiEquivalence F) (hG : IsQuasiEquivalence G) :
    IsQuasiEquivalence (tensorDGFunctor F G) := by
  refine ⟨fun x y => tensorCochainMap_isQuasiIso (hF.1 x.1 y.1) (hG.1 x.2 y.2), ?_⟩
  rintro ⟨y₁, y₂⟩
  rcases hF.2 y₁ with ⟨x₁, u₁, v₁, hdu₁, hdv₁, ⟨h₁, hh₁⟩, ⟨k₁, hk₁⟩⟩
  rcases hG.2 y₂ with ⟨x₂, u₂, v₂, hdu₂, hdv₂, ⟨h₂, hh₂⟩, ⟨k₂, hk₂⟩⟩
  have hcob : ∀ (P : A₂.Obj) (Q : B₂.Obj)
      (a : (A₂.hom P P).V 0) (b : (B₂.hom Q Q).V 0)
      (ha : (A₂.hom P P).d 0 a = 0) (hb : (B₂.hom Q Q).d 0 b = 0)
      (w₁ : (A₂.hom P P).V (-1))
      (hw₁ : degCast (A₂.hom P P) (neg_add_cancel 1) ((A₂.hom P P).d (-1) w₁) = a - A₂.id P)
      (w₂ : (B₂.hom Q Q).V (-1))
      (hw₂ : degCast (B₂.hom Q Q) (neg_add_cancel 1) ((B₂.hom Q Q).d (-1) w₂) = b - B₂.id Q),
      CochainHomotopic0 (tensorDGCat A₂ B₂) (x := (P, Q)) (y := (P, Q))
        (tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ a b))
        ((tensorDGCat A₂ B₂).id (P, Q)) := by
    intro P Q a b _ hb w₁ hw₁ w₂ hw₂
    refine ⟨tensorIncl _ _ (add_zero (-1)) (TensorProduct.tmul ℂ w₁ b) +
      tensorIncl _ _ (zero_add (-1)) (TensorProduct.tmul ℂ (A₂.id P) w₂), ?_⟩
    change degCast (tensorCochain (A₂.hom P P) (B₂.hom Q Q)) (neg_add_cancel 1)
      (tensorDiff (A₂.hom P P) (B₂.hom Q Q) (-1)
        (tensorIncl _ _ (add_zero (-1)) (TensorProduct.tmul ℂ w₁ b) +
          tensorIncl _ _ (zero_add (-1)) (TensorProduct.tmul ℂ (A₂.id P) w₂))) = _
    have hsumd :
        tensorDiff (A₂.hom P P) (B₂.hom Q Q) (-1)
          (tensorIncl _ _ (add_zero (-1)) (TensorProduct.tmul ℂ w₁ b) +
            tensorIncl _ _ (zero_add (-1)) (TensorProduct.tmul ℂ (A₂.id P) w₂)) =
        tensorIncl _ _ ((add_right_comm (-1) 1 0).trans (congrArg (· + 1) (add_zero (-1))))
          (TensorProduct.tmul ℂ ((A₂.hom P P).d (-1) w₁) b) +
        tensorIncl _ _ ((add_assoc 0 (-1) 1).symm.trans (congrArg (· + 1) (zero_add (-1))))
          (TensorProduct.tmul ℂ (A₂.id P) ((B₂.hom Q Q).d (-1) w₂)) := by
      rw [map_add, tensorDiff_incl_tmul, tensorDiff_incl_tmul, hb, A₂.d_id,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero,
        smul_zero, add_zero, zero_add, koszulSign_zero, one_smul]
    rw [hsumd]
    refine (degCast_add (tensorCochain (A₂.hom P P) (B₂.hom Q Q)) (neg_add_cancel 1) _ _).trans ?_
    rw [degCast_tensorIncl, degCast_tensorIncl]
    have ht1 :
        tensorIncl (A₂.hom P P) (B₂.hom Q Q) (zero_add 0)
          (TensorProduct.tmul ℂ
            (degCast (A₂.hom P P) (neg_add_cancel 1) ((A₂.hom P P).d (-1) w₁)) b) =
        tensorIncl (A₂.hom P P) (B₂.hom Q Q)
          (((add_right_comm (-1) 1 0).trans (congrArg (· + 1) (add_zero (-1)))).trans
            (neg_add_cancel 1))
          (TensorProduct.tmul ℂ ((A₂.hom P P).d (-1) w₁) b) := by
      rw [tensorIncl_degCast_left]
    have ht2 :
        tensorIncl (A₂.hom P P) (B₂.hom Q Q) (zero_add 0)
          (TensorProduct.tmul ℂ (A₂.id P)
            (degCast (B₂.hom Q Q) (neg_add_cancel 1) ((B₂.hom Q Q).d (-1) w₂))) =
        tensorIncl (A₂.hom P P) (B₂.hom Q Q)
          (((add_assoc 0 (-1) 1).symm.trans (congrArg (· + 1) (zero_add (-1)))).trans
            (neg_add_cancel 1))
          (TensorProduct.tmul ℂ (A₂.id P) ((B₂.hom Q Q).d (-1) w₂)) := by
      rw [tensorIncl_degCast_right]
    rw [← ht1, ← ht2, hw₁, hw₂, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      map_sub, map_sub]
    change _ = _ - tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ (A₂.id P) (B₂.id Q))
    abel
  have hdcomp : ∀ {X Y : A₂.Obj} (α : (A₂.hom Y X).V 0) (β : (A₂.hom X Y).V 0),
      (A₂.hom Y X).d 0 α = 0 → (A₂.hom X Y).d 0 β = 0 →
      (A₂.hom X X).d 0 (degCast (A₂.hom X X) (zero_add 0) (A₂.comp 0 0 α β)) = 0 := by
    intro X Y α β hα hβ
    rw [degCast_d, A₂.d_comp, hα, hβ]
    simp only [map_zero, LinearMap.zero_apply, degCast_zero, smul_zero, add_zero]
  have hdcompB : ∀ {X Y : B₂.Obj} (α : (B₂.hom Y X).V 0) (β : (B₂.hom X Y).V 0),
      (B₂.hom Y X).d 0 α = 0 → (B₂.hom X Y).d 0 β = 0 →
      (B₂.hom X X).d 0 (degCast (B₂.hom X X) (zero_add 0) (B₂.comp 0 0 α β)) = 0 := by
    intro X Y α β hα hβ
    rw [degCast_d, B₂.d_comp, hα, hβ]
    simp only [map_zero, LinearMap.zero_apply, degCast_zero, smul_zero, add_zero]
  refine ⟨(x₁, x₂),
    tensorIncl (A₂.hom (F.obj x₁) y₁) (B₂.hom (G.obj x₂) y₂) (zero_add 0)
      (TensorProduct.tmul ℂ u₁ u₂),
    tensorIncl (A₂.hom y₁ (F.obj x₁)) (B₂.hom y₂ (G.obj x₂)) (zero_add 0)
      (TensorProduct.tmul ℂ v₁ v₂),
    ?_, ?_, ?_, ?_⟩
  · refine (tensorDiff_incl_tmul (A₂.hom (F.obj x₁) y₁) (B₂.hom (G.obj x₂) y₂)
        (zero_add 0) u₁ u₂).trans ?_
    rw [hdu₁, hdu₂, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      map_zero, map_zero, smul_zero, add_zero]; rfl
  · refine (tensorDiff_incl_tmul (A₂.hom y₁ (F.obj x₁)) (B₂.hom y₂ (G.obj x₂))
        (zero_add 0) v₁ v₂).trans ?_
    rw [hdv₁, hdv₂, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      map_zero, map_zero, smul_zero, add_zero]; rfl
  · have hvu :
        degCast (tensorCochain (A₂.hom (F.obj x₁) (F.obj x₁)) (B₂.hom (G.obj x₂) (G.obj x₂)))
          (zero_add 0)
          (tensorComp A₂ B₂ (x := (F.obj x₁, G.obj x₂)) (y := (y₁, y₂))
            (z := (F.obj x₁, G.obj x₂)) 0 0
            (tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ v₁ v₂))
            (tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ u₁ u₂))) =
        tensorIncl (A₂.hom (F.obj x₁) (F.obj x₁)) (B₂.hom (G.obj x₂) (G.obj x₂)) (zero_add 0)
          (TensorProduct.tmul ℂ
            (degCast (A₂.hom _ _) (zero_add 0) (A₂.comp 0 0 v₁ u₁))
            (degCast (B₂.hom _ _) (zero_add 0) (B₂.comp 0 0 v₂ u₂))) := by
      rw [tensorComp_incl_tmul, zero_mul, koszulSign_zero, one_smul, degCast_tensorIncl]
      symm
      rw [tensorIncl_degCast_left, tensorIncl_degCast_right]
    exact hvu.symm ▸ hcob (F.obj x₁) (G.obj x₂) _ _ (hdcomp v₁ u₁ hdv₁ hdu₁)
      (hdcompB v₂ u₂ hdv₂ hdu₂) h₁ hh₁ h₂ hh₂
  · have huv :
        degCast (tensorCochain (A₂.hom y₁ y₁) (B₂.hom y₂ y₂)) (zero_add 0)
          (tensorComp A₂ B₂ (x := (y₁, y₂)) (y := (F.obj x₁, G.obj x₂))
            (z := (y₁, y₂)) 0 0
            (tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ u₁ u₂))
            (tensorIncl _ _ (zero_add 0) (TensorProduct.tmul ℂ v₁ v₂))) =
        tensorIncl (A₂.hom y₁ y₁) (B₂.hom y₂ y₂) (zero_add 0)
          (TensorProduct.tmul ℂ
            (degCast (A₂.hom _ _) (zero_add 0) (A₂.comp 0 0 u₁ v₁))
            (degCast (B₂.hom _ _) (zero_add 0) (B₂.comp 0 0 u₂ v₂))) := by
      rw [tensorComp_incl_tmul, zero_mul, koszulSign_zero, one_smul, degCast_tensorIncl]
      symm
      rw [tensorIncl_degCast_left, tensorIncl_degCast_right]
    exact huv.symm ▸ hcob y₁ y₂ _ _ (hdcomp u₁ v₁ hdu₁ hdv₁)
      (hdcompB u₂ v₂ hdu₂ hdv₂) k₁ hk₁ k₂ hk₂

private lemma quasiEquiv_id (A : DGCat) : IsQuasiEquivalence (𝟙 A) := by
  refine ⟨fun x y => ⟨?_, ?_⟩, fun y => ?_⟩
  · intro m v _ ⟨w, hw⟩; exact ⟨w, hw⟩
  · intro m z hdz
    refine ⟨z, 0, hdz, ?_⟩
    exact (congrArg (fun w => z + w) ((A.hom x y).d m).map_zero).trans (add_zero z)
  · refine ⟨y, A.id y, A.id y, A.d_id y, A.d_id y, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · change degCast (A.hom y y) (neg_add_cancel 1) ((A.hom y y).d (-1) 0) =
        degCast (A.hom y y) (zero_add 0) (A.comp 0 0 (A.id y) (A.id y)) - A.id y
      rw [map_zero, degCast_zero, A.id_comp, sub_self]
    · change degCast (A.hom y y) (neg_add_cancel 1) ((A.hom y y).d (-1) 0) =
        degCast (A.hom y y) (zero_add 0) (A.comp 0 0 (A.id y) (A.id y)) - A.id y
      rw [map_zero, degCast_zero, A.id_comp, sub_self]

private lemma tensorRight_inverts (C : DGCat) :
    quasiEquiv.IsInvertedBy (tensorBifunctor.obj C ⋙ toHqe) := by
  intro A₁ A₂ G hG
  change IsIso (toHqe.map (tensorDGFunctor (𝟙 C) G))
  exact Localization.inverts toHqe quasiEquiv _
    (tensorDGFunctor_preserves_quasiEquiv (𝟙 C) G (quasiEquiv_id C) hG)

private noncomputable def tensorStep1Obj (C : DGCat) : Hqe ⥤ Hqe :=
  Localization.lift (tensorBifunctor.obj C ⋙ toHqe) (tensorRight_inverts C) toHqe

private noncomputable instance instLiftingTensorStep1Obj (C : DGCat) :
    Localization.Lifting toHqe quasiEquiv (tensorBifunctor.obj C ⋙ toHqe) (tensorStep1Obj C) := by
  unfold tensorStep1Obj
  infer_instance

private noncomputable def tensorStep1 : DGCat ⥤ (Hqe ⥤ Hqe) where
  obj C := tensorStep1Obj C
  map {C₁ C₂} F :=
    Localization.liftNatTrans toHqe quasiEquiv
      (tensorBifunctor.obj C₁ ⋙ toHqe) (tensorBifunctor.obj C₂ ⋙ toHqe)
      (tensorStep1Obj C₁) (tensorStep1Obj C₂)
      (Functor.whiskerRight (tensorBifunctor.map F) toHqe)
  map_id C := by
    apply Localization.natTrans_ext toHqe quasiEquiv
    intro A
    rw [Localization.liftNatTrans_app]
    have hid : (Functor.whiskerRight (tensorBifunctor.map (𝟙 C)) toHqe).app A =
        𝟙 ((tensorBifunctor.obj C ⋙ toHqe).obj A) := by
      change toHqe.map ((tensorBifunctor.map (𝟙 C)).app A) = _
      rw [tensorBifunctor.map_id, NatTrans.id_app, toHqe.map_id]
      rfl
    rw [hid, Category.id_comp, Iso.hom_inv_id_app]
    rfl
  map_comp {C₁ C₂ C₃} F₁ F₂ := by
    apply Localization.natTrans_ext toHqe quasiEquiv
    intro A
    simp only [Localization.liftNatTrans_app, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]

private lemma tensorStep1_inverts : quasiEquiv.IsInvertedBy tensorStep1 := by
  intro C₁ C₂ F hF
  have hall : ∀ X : Hqe, IsIso ((tensorStep1.map F).app X) := by
    intro X
    rcases (Localization.essSurj toHqe quasiEquiv).mem_essImage X with ⟨A, ⟨heA⟩⟩
    have hA : IsIso ((tensorStep1.map F).app (toHqe.obj A)) := by
      have happ := Localization.liftNatTrans_app toHqe quasiEquiv
        (tensorBifunctor.obj C₁ ⋙ toHqe) (tensorBifunctor.obj C₂ ⋙ toHqe)
        (tensorStep1Obj C₁) (tensorStep1Obj C₂)
        (Functor.whiskerRight (tensorBifunctor.map F) toHqe) A
      have hdef : (tensorStep1.map F).app (toHqe.obj A) =
          (Localization.liftNatTrans toHqe quasiEquiv
            (tensorBifunctor.obj C₁ ⋙ toHqe) (tensorBifunctor.obj C₂ ⋙ toHqe)
            (tensorStep1Obj C₁) (tensorStep1Obj C₂)
            (Functor.whiskerRight (tensorBifunctor.map F) toHqe)).app (toHqe.obj A) := rfl
      rw [hdef, happ]
      have h1 : IsIso ((Localization.Lifting.iso toHqe quasiEquiv
          (tensorBifunctor.obj C₁ ⋙ toHqe) (tensorStep1Obj C₁)).hom.app A) := inferInstance
      have h2 : IsIso ((Functor.whiskerRight (tensorBifunctor.map F) toHqe).app A) :=
        Localization.inverts toHqe quasiEquiv _
          (tensorDGFunctor_preserves_quasiEquiv F (𝟙 A) hF (quasiEquiv_id A))
      have h3 : IsIso ((Localization.Lifting.iso toHqe quasiEquiv
          (tensorBifunctor.obj C₂ ⋙ toHqe) (tensorStep1Obj C₂)).inv.app A) := inferInstance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3)
    have hnat : (tensorStep1.map F).app X =
        (tensorStep1.obj C₁).map heA.inv ≫ (tensorStep1.map F).app (toHqe.obj A) ≫
          (tensorStep1.obj C₂).map heA.hom := by
      rw [← (tensorStep1.map F).naturality heA.hom, ← Category.assoc,
        ← (tensorStep1.obj C₁).map_comp, heA.inv_hom_id, (tensorStep1.obj C₁).map_id,
        Category.id_comp]
    rw [hnat]
    infer_instance
  exact NatIso.isIso_of_isIso_app (tensorStep1.map F)

private noncomputable def derivedTen : Hqe ⥤ Hqe ⥤ Hqe :=
  Localization.lift tensorStep1 tensorStep1_inverts toHqe

private lemma derivedTen_isDerived : IsDerivedTensorProduct derivedTen := by
  let β : toHqe ⋙ derivedTen ≅ tensorStep1 :=
    Localization.fac tensorStep1 tensorStep1_inverts toHqe
  let α : ∀ C : DGCat, toHqe ⋙ tensorStep1.obj C ≅ tensorBifunctor.obj C ⋙ toHqe :=
    fun C => Localization.fac (tensorBifunctor.obj C ⋙ toHqe) (tensorRight_inverts C) toHqe
  have hcomp_eq : ∀ {A₁ A₂ B₁ B₂ : DGCat} (F : A₁ ⟶ A₂) (G : B₁ ⟶ B₂),
      (tensorBifunctor.map F).app B₁ ≫ (tensorBifunctor.obj A₂).map G =
        tensorDGFunctor F G := by
    intro A₁ A₂ B₁ B₂ F G
    change tensorDGFunctor F (𝟙 B₁) ≫ tensorDGFunctor (𝟙 A₂) G = tensorDGFunctor F G
    rw [← tensorDGFunctor_comp, Category.comp_id, Category.id_comp]
  refine ⟨{
    ten := tensorBifunctor
    objEquiv := fun _ _ => Equiv.refl _
    homEquiv := fun _ _ _ _ _ => LinearEquiv.refl ℂ _
    hom_d := fun A B x y {_ _ _} h u v =>
      tensorDiff_incl_tmul (A.hom x.1 y.1) (B.hom x.2 y.2) h u v
    hom_id := fun _ _ _ => rfl
    hom_comp := fun A B _ _ _ {_ _ _ _ _ _} h₁ h₂ g₁ g₂ f₁ f₂ =>
      tensorComp_incl_tmul A B h₁ h₂ g₁ g₂ f₁ f₂
    map_obj := fun _ _ _ => rfl
    map_tmul := fun {A₁ A₂ B₁ B₂} F G x y {n p q} h u v => by
      have hLHS :
          ((((tensorBifunctor.map F).app B₁ ≫ (tensorBifunctor.obj A₂).map G).map x y).f n)
            (tensorIncl (A₁.hom x.1 y.1) (B₁.hom x.2 y.2) h (TensorProduct.tmul ℂ u v)) =
          tensorCochainMapFun (F.map x.1 y.1) (G.map x.2 y.2) n
            (tensorIncl (A₁.hom x.1 y.1) (B₁.hom x.2 y.2) h (TensorProduct.tmul ℂ u v)) := by
        have hfn : ∀ (H : tensorDGCat A₁ B₁ ⟶ tensorDGCat A₂ B₂),
            H = tensorDGFunctor F G →
            ∀ (ho : H.obj = (tensorDGFunctor F G).obj),
            (H.map x y).f n
              (tensorIncl (A₁.hom x.1 y.1) (B₁.hom x.2 y.2) h (TensorProduct.tmul ℂ u v)) =
            Eq.rec (motive := fun ob _ => ((tensorDGCat A₂ B₂).hom (ob x) (ob y)).V n)
              (((tensorDGFunctor F G).map x y).f n
                (tensorIncl (A₁.hom x.1 y.1) (B₁.hom x.2 y.2) h (TensorProduct.tmul ℂ u v)))
              ho.symm := by
          intro H hH ho; subst hH; rfl
        exact hfn _ (hcomp_eq F G) rfl
      exact hLHS.trans (tensorCochainMapFun_incl_tmul (F.map x.1 y.1) (G.map x.2 y.2) h u v)
    preserves_quasiEquiv := fun {_ _ _ _} F G hF hG => by
      rw [hcomp_eq]
      exact tensorDGFunctor_preserves_quasiEquiv F G hF hG
    hqeIso := fun C A => (β.app C).app (toHqe.obj A) ≪≫ (α C).app A
    hqeIso_natural := fun {C₁ C₂ A₁ A₂} F G => by
      dsimp
      have hβ : (derivedTen.map (toHqe.map F)).app (toHqe.obj A₁) ≫
          (β.hom.app C₂).app (toHqe.obj A₁) =
          (β.hom.app C₁).app (toHqe.obj A₁) ≫ (tensorStep1.map F).app (toHqe.obj A₁) :=
        congrArg (fun η => η.app (toHqe.obj A₁)) (β.hom.naturality F)
      have hβG : (derivedTen.obj (toHqe.obj C₂)).map (toHqe.map G) ≫
          (β.hom.app C₂).app (toHqe.obj A₂) =
          (β.hom.app C₂).app (toHqe.obj A₁) ≫ (tensorStep1.obj C₂).map (toHqe.map G) :=
        (β.hom.app C₂).naturality (toHqe.map G)
      have hαG : (tensorStep1.obj C₂).map (toHqe.map G) ≫ (α C₂).hom.app A₂ =
          (α C₂).hom.app A₁ ≫ toHqe.map ((tensorBifunctor.obj C₂).map G) :=
        (α C₂).hom.naturality G
      have hstep : (tensorStep1.map F).app (toHqe.obj A₁) ≫ (α C₂).hom.app A₁ =
          (α C₁).hom.app A₁ ≫ toHqe.map ((tensorBifunctor.map F).app A₁) := by
        have happ := Localization.liftNatTrans_app toHqe quasiEquiv
          (tensorBifunctor.obj C₁ ⋙ toHqe) (tensorBifunctor.obj C₂ ⋙ toHqe)
          (tensorStep1Obj C₁) (tensorStep1Obj C₂)
          (Functor.whiskerRight (tensorBifunctor.map F) toHqe) A₁
        have hdef : (tensorStep1.map F).app (toHqe.obj A₁) =
            (Localization.liftNatTrans toHqe quasiEquiv
              (tensorBifunctor.obj C₁ ⋙ toHqe) (tensorBifunctor.obj C₂ ⋙ toHqe)
              (tensorStep1Obj C₁) (tensorStep1Obj C₂)
              (Functor.whiskerRight (tensorBifunctor.map F) toHqe)).app (toHqe.obj A₁) := rfl
        rw [hdef, happ]
        let j₁ := (Localization.Lifting.iso toHqe quasiEquiv
          (tensorBifunctor.obj C₁ ⋙ toHqe) (tensorStep1Obj C₁)).hom.app A₁
        let j₂ := (Functor.whiskerRight (tensorBifunctor.map F) toHqe).app A₁
        let j₃ := (Localization.Lifting.iso toHqe quasiEquiv
          (tensorBifunctor.obj C₂ ⋙ toHqe) (tensorStep1Obj C₂)).inv.app A₁
        have hcan : j₃ ≫ (α C₂).hom.app A₁ = 𝟙 _ := (α C₂).inv_hom_id_app A₁
        have ha1 : (j₁ ≫ j₂ ≫ j₃) ≫ (α C₂).hom.app A₁ =
            j₁ ≫ j₂ ≫ (j₃ ≫ (α C₂).hom.app A₁) :=
          (Category.assoc j₁ (j₂ ≫ j₃) _).trans (congrArg (j₁ ≫ ·) (Category.assoc j₂ j₃ _))
        exact ha1.trans ((congrArg (fun w => j₁ ≫ j₂ ≫ w) hcan).trans
          (congrArg (j₁ ≫ ·) (Category.comp_id j₂)))
      rw [Category.assoc, ← Category.assoc ((derivedTen.obj (toHqe.obj C₂)).map (toHqe.map G)),
        hβG, Category.assoc, hαG, ← Category.assoc, hβ, Category.assoc,
        ← Category.assoc ((tensorStep1.map F).app (toHqe.obj A₁)), hstep,
        Category.assoc, ← toHqe.map_comp, Category.assoc]
  }⟩

/-! ### Section 5: Homotopy category of preadditive categories and `H^0` on `Hqe` -/

private structure SmallPreaddCat where
  Obj : Type
  Hom : Obj → Obj → Type
  addGrp : ∀ x y : Obj, AddCommGroup (Hom x y)
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  comp_add : ∀ {x y z : Obj} (g : Hom y z) (f₁ f₂ : Hom x y),
    comp g (f₁ + f₂) = comp g f₁ + comp g f₂
  add_comp : ∀ {x y z : Obj} (g₁ g₂ : Hom y z) (f : Hom x y),
    comp (g₁ + g₂) f = comp g₁ f + comp g₂ f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (g : Hom x y), comp g (id x) = g

private instance instPreaddHomAddCommGroup (P : SmallPreaddCat) (x y : P.Obj) :
    AddCommGroup (P.Hom x y) :=
  P.addGrp x y

private lemma preadd_comp_zero (P : SmallPreaddCat) {x y z : P.Obj} (g : P.Hom y z) :
    P.comp (x := x) g 0 = 0 := by
  have h := P.comp_add (x := x) g 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma preadd_zero_comp (P : SmallPreaddCat) {x y z : P.Obj} (f : P.Hom x y) :
    P.comp (z := z) 0 f = 0 := by
  have h := P.add_comp (z := z) 0 0 f
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private structure PreaddEnd (P : SmallPreaddCat) (x : P.Obj) where
  val : P.Hom x x

private instance instRingPreaddEnd (P : SmallPreaddCat) (x : P.Obj) : Ring (PreaddEnd P x) where
  zero := ⟨0⟩
  one := ⟨P.id x⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  mul a b := ⟨P.comp a.val b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg PreaddEnd.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg PreaddEnd.mk (zero_add a.val)
  add_zero a := congrArg PreaddEnd.mk (add_zero a.val)
  add_comm a b := congrArg PreaddEnd.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg PreaddEnd.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg PreaddEnd.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg PreaddEnd.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg PreaddEnd.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg PreaddEnd.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg PreaddEnd.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg PreaddEnd.mk (SubNegMonoid.zsmul_neg' n a.val)
  one_mul a := congrArg PreaddEnd.mk (P.id_comp a.val)
  mul_one a := congrArg PreaddEnd.mk (P.comp_id a.val)
  mul_assoc a b c := congrArg PreaddEnd.mk (P.comp_assoc a.val b.val c.val)
  left_distrib a b c := congrArg PreaddEnd.mk (P.comp_add a.val b.val c.val)
  right_distrib a b c := congrArg PreaddEnd.mk (P.add_comp a.val b.val c.val)
  zero_mul a := congrArg PreaddEnd.mk (preadd_zero_comp P a.val)
  mul_zero a := congrArg PreaddEnd.mk (preadd_comp_zero P a.val)

private structure PreaddFun (P Q : SmallPreaddCat) where
  obj : P.Obj → Q.Obj
  map : ∀ {x y : P.Obj}, P.Hom x y → Q.Hom (obj x) (obj y)
  map_add : ∀ {x y : P.Obj} (f₁ f₂ : P.Hom x y), map (f₁ + f₂) = map f₁ + map f₂
  map_id : ∀ x : P.Obj, map (P.id x) = Q.id (obj x)
  map_comp : ∀ {x y z : P.Obj} (g : P.Hom y z) (f : P.Hom x y),
    map (P.comp g f) = Q.comp (map g) (map f)

private def PreaddFun.id (P : SmallPreaddCat) : PreaddFun P P where
  obj x := x
  map f := f
  map_add _ _ := rfl
  map_id _ := rfl
  map_comp _ _ := rfl

private def PreaddFun.comp {P Q R : SmallPreaddCat} (F : PreaddFun P Q) (G : PreaddFun Q R) :
    PreaddFun P R where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  map_add f₁ f₂ := (congrArg G.map (F.map_add f₁ f₂)).trans (G.map_add _ _)
  map_id x := (congrArg G.map (F.map_id x)).trans (G.map_id (F.obj x))
  map_comp g f := (congrArg G.map (F.map_comp g f)).trans (G.map_comp _ _)

private def PreaddNatIso {P Q : SmallPreaddCat} (F G : PreaddFun P Q) : Prop :=
  ∃ (η : ∀ x : P.Obj, Q.Hom (F.obj x) (G.obj x))
    (θ : ∀ x : P.Obj, Q.Hom (G.obj x) (F.obj x)),
    (∀ x : P.Obj, Q.comp (θ x) (η x) = Q.id (F.obj x)) ∧
    (∀ x : P.Obj, Q.comp (η x) (θ x) = Q.id (G.obj x)) ∧
    (∀ {x y : P.Obj} (f : P.Hom x y), Q.comp (η y) (F.map f) = Q.comp (G.map f) (η x))

private lemma preaddNatIso_refl {P Q : SmallPreaddCat} (F : PreaddFun P Q) :
    PreaddNatIso F F :=
  ⟨fun x => Q.id (F.obj x), fun x => Q.id (F.obj x),
    fun _ => Q.id_comp _, fun _ => Q.id_comp _,
    fun _ => (Q.id_comp _).trans (Q.comp_id _).symm⟩

private lemma preaddNatIso_symm {P Q : SmallPreaddCat} {F G : PreaddFun P Q}
    (h : PreaddNatIso F G) : PreaddNatIso G F := by
  rcases h with ⟨η, θ, hθη, hηθ, hnat⟩
  refine ⟨θ, η, hηθ, hθη, fun {x y} f => ?_⟩
  calc
    Q.comp (θ y) (G.map f)
        = Q.comp (θ y) (Q.comp (G.map f) (Q.id (G.obj x))) := by rw [Q.comp_id]
    _ = Q.comp (θ y) (Q.comp (G.map f) (Q.comp (η x) (θ x))) := by rw [hηθ x]
    _ = Q.comp (θ y) (Q.comp (Q.comp (G.map f) (η x)) (θ x)) := by rw [Q.comp_assoc]
    _ = Q.comp (θ y) (Q.comp (Q.comp (η y) (F.map f)) (θ x)) := by rw [← hnat f]
    _ = Q.comp (θ y) (Q.comp (η y) (Q.comp (F.map f) (θ x))) := by rw [Q.comp_assoc (η y)]
    _ = Q.comp (Q.comp (θ y) (η y)) (Q.comp (F.map f) (θ x)) := by rw [← Q.comp_assoc]
    _ = Q.comp (F.map f) (θ x) := by rw [hθη y, Q.id_comp]

private lemma preaddNatIso_trans {P Q : SmallPreaddCat} {F G H : PreaddFun P Q}
    (h₁ : PreaddNatIso F G) (h₂ : PreaddNatIso G H) : PreaddNatIso F H := by
  rcases h₁ with ⟨η₁, θ₁, hθ₁, hη₁, hnat₁⟩
  rcases h₂ with ⟨η₂, θ₂, hθ₂, hη₂, hnat₂⟩
  refine ⟨fun x => Q.comp (η₂ x) (η₁ x), fun x => Q.comp (θ₁ x) (θ₂ x),
    fun x => ?_, fun x => ?_, fun {x y} f => ?_⟩
  · rw [Q.comp_assoc, ← Q.comp_assoc (θ₂ x), hθ₂ x, Q.id_comp, hθ₁ x]
  · rw [Q.comp_assoc, ← Q.comp_assoc (η₁ x), hη₁ x, Q.id_comp, hη₂ x]
  · rw [Q.comp_assoc, hnat₁ f, ← Q.comp_assoc, hnat₂ f, Q.comp_assoc]

private lemma preaddNatIso_comp {P Q R : SmallPreaddCat}
    {F₁ F₂ : PreaddFun P Q} {G₁ G₂ : PreaddFun Q R}
    (hF : PreaddNatIso F₁ F₂) (hG : PreaddNatIso G₁ G₂) :
    PreaddNatIso (F₁.comp G₁) (F₂.comp G₂) := by
  rcases hF with ⟨η, θ, hθη, hηθ, hnatF⟩
  rcases hG with ⟨μ, ν, hνμ, hμν, hnatG⟩
  refine ⟨fun x => R.comp (μ (F₂.obj x)) (G₁.map (η x)),
    fun x => R.comp (G₁.map (θ x)) (ν (F₂.obj x)),
    fun x => ?_, fun x => ?_, fun {x y} f => ?_⟩
  · calc R.comp (R.comp (G₁.map (θ x)) (ν (F₂.obj x))) (R.comp (μ (F₂.obj x)) (G₁.map (η x)))
        = R.comp (G₁.map (θ x)) (R.comp (R.comp (ν (F₂.obj x)) (μ (F₂.obj x))) (G₁.map (η x))) := by
            simp only [R.comp_assoc]
      _ = R.comp (G₁.map (θ x)) (G₁.map (η x)) := by rw [hνμ, R.id_comp]
      _ = R.id (G₁.obj (F₁.obj x)) := by rw [← G₁.map_comp, hθη x, G₁.map_id]
  · calc R.comp (R.comp (μ (F₂.obj x)) (G₁.map (η x))) (R.comp (G₁.map (θ x)) (ν (F₂.obj x)))
        = R.comp (μ (F₂.obj x)) (R.comp (R.comp (G₁.map (η x)) (G₁.map (θ x))) (ν (F₂.obj x))) := by
            simp only [R.comp_assoc]
      _ = R.comp (μ (F₂.obj x)) (ν (F₂.obj x)) := by
            rw [← G₁.map_comp, hηθ x, G₁.map_id, R.id_comp]
      _ = R.id (G₂.obj (F₂.obj x)) := hμν _
  · change R.comp (R.comp (μ (F₂.obj y)) (G₁.map (η y))) (G₁.map (F₁.map f)) =
      R.comp (G₂.map (F₂.map f)) (R.comp (μ (F₂.obj x)) (G₁.map (η x)))
    rw [R.comp_assoc, ← G₁.map_comp, hnatF f, G₁.map_comp, ← R.comp_assoc,
      hnatG (F₂.map f), R.comp_assoc]

private def preaddFunSetoid (P Q : SmallPreaddCat) : Setoid (PreaddFun P Q) where
  r := PreaddNatIso
  iseqv := ⟨preaddNatIso_refl, preaddNatIso_symm, preaddNatIso_trans⟩

private structure PreaddCatHo where
  cat : SmallPreaddCat

private instance instCategoryPreaddCatHo : Category PreaddCatHo where
  Hom P Q := Quotient (preaddFunSetoid P.cat Q.cat)
  id P := Quotient.mk _ (PreaddFun.id P.cat)
  comp {P _ R} := Quotient.lift₂
    (fun F G => Quotient.mk (preaddFunSetoid P.cat R.cat) (F.comp G))
    (fun _ _ _ _ hF hG => Quotient.sound (preaddNatIso_comp hF hG))
  id_comp f := Quotient.inductionOn f fun _ => rfl
  comp_id f := Quotient.inductionOn f fun _ => rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ => rfl

private lemma comp0_cocycle (A : DGCat) {x y z : A.Obj}
    (g : LinearMap.ker ((A.hom y z).d 0)) (f : LinearMap.ker ((A.hom x y).d 0)) :
    degCast (A.hom x z) (zero_add 0) (A.comp 0 0 g.1 f.1) ∈ LinearMap.ker ((A.hom x z).d 0) := by
  have hg : (A.hom y z).d 0 g.1 = 0 := g.2
  have hf : (A.hom x y).d 0 f.1 = 0 := f.2
  change (A.hom x z).d 0 (degCast (A.hom x z) (zero_add 0) (A.comp 0 0 g.1 f.1)) = 0
  rw [degCast_d, A.d_comp, hg, hf]
  simp only [map_zero, LinearMap.zero_apply, degCast_zero, smul_zero, add_zero]

private lemma comp0_degCast_left (A : DGCat) {x y z : A.Obj} {p : ℤ} (hp : p = 0)
    (hres : p + 0 = 0) (a : (A.hom y z).V p) (b : (A.hom x y).V 0) :
    degCast (A.hom x z) hres (A.comp p 0 a b) =
      degCast (A.hom x z) (zero_add 0) (A.comp 0 0 (degCast (A.hom y z) hp a) b) := by
  cases hp; rfl

private lemma comp0_degCast_right (A : DGCat) {x y z : A.Obj} {q : ℤ} (hq : q = 0)
    (hres : 0 + q = 0) (a : (A.hom y z).V 0) (b : (A.hom x y).V q) :
    degCast (A.hom x z) hres (A.comp 0 q a b) =
      degCast (A.hom x z) (zero_add 0) (A.comp 0 0 a (degCast (A.hom x y) hq b)) := by
  cases hq; rfl

private abbrev H0Hom (A : DGCat) (x y : A.Obj) : Type :=
  LinearMap.ker ((A.hom x y).d 0) ⧸ coboundInKer (A.hom x y) 0

private noncomputable def h0Comp (A : DGCat) {x y z : A.Obj}
    (qg : H0Hom A y z) (qf : H0Hom A x y) : H0Hom A x z :=
  Quotient.liftOn₂ qg qf
    (fun g f => (Submodule.Quotient.mk ⟨degCast (A.hom x z) (zero_add 0) (A.comp 0 0 g.1 f.1),
      comp0_cocycle A g f⟩ : H0Hom A x z))
    (fun g₁ f₁ g₂ f₂ hg hf => by
      rw [Submodule.Quotient.eq]
      have hg' : g₁.1 - g₂.1 ∈ coboundSub (A.hom y z) 0 := by
        have hq : (Submodule.Quotient.mk g₁ : H0Hom A y z) = Submodule.Quotient.mk g₂ :=
          Quotient.sound hg
        exact (Submodule.Quotient.eq (coboundInKer (A.hom y z) 0)).mp hq
      have hf' : f₁.1 - f₂.1 ∈ coboundSub (A.hom x y) 0 := by
        have hq : (Submodule.Quotient.mk f₁ : H0Hom A x y) = Submodule.Quotient.mk f₂ :=
          Quotient.sound hf
        exact (Submodule.Quotient.eq (coboundInKer (A.hom x y) 0)).mp hq
      rw [mem_coboundSub_iff] at hg' hf'
      rcases hg' with ⟨wg, hwg⟩
      rcases hf' with ⟨wf, hwf⟩
      have hf1 : (A.hom x y).d 0 f₁.1 = 0 := f₁.2
      have hg2 : (A.hom y z).d 0 g₂.1 = 0 := g₂.2
      change degCast (A.hom x z) (zero_add 0) (A.comp 0 0 g₁.1 f₁.1) -
        degCast (A.hom x z) (zero_add 0) (A.comp 0 0 g₂.1 f₂.1) ∈ coboundSub (A.hom x z) 0
      rw [mem_coboundSub_iff]
      refine ⟨degCast (A.hom x z) (add_zero (0 - 1)) (A.comp (0 - 1) 0 wg f₁.1) +
          degCast (A.hom x z) (zero_add (0 - 1)) (A.comp 0 (0 - 1) g₂.1 wf), ?_⟩
      rw [map_add, degCast_add, degCast_d, degCast_d, A.d_comp, A.d_comp, hf1, hg2]
      simp only [map_zero, LinearMap.zero_apply, degCast_zero, smul_zero, add_zero, zero_add,
        koszulSign_zero, one_smul, degCast_trans]
      rw [comp0_degCast_left A (sub_add_cancel 0 1),
        comp0_degCast_right A (sub_add_cancel 0 1),
        hwg, hwf]
      simp only [map_sub, LinearMap.sub_apply, degCast_sub]
      abel)

private noncomputable def h0Cat (A : DGCat) : SmallPreaddCat where
  Obj := A.Obj
  Hom x y := H0Hom A x y
  addGrp _ _ := inferInstance
  id x := Submodule.Quotient.mk ⟨A.id x, A.d_id x⟩
  comp qg qf := h0Comp A qg qf
  comp_add g f₁ f₂ := by
    refine Submodule.Quotient.induction_on _ g fun g' => ?_
    refine Submodule.Quotient.induction_on _ f₁ fun f₁' => ?_
    refine Submodule.Quotient.induction_on _ f₂ fun f₂' => ?_
    refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_) :
      (Submodule.Quotient.mk _ : H0Hom A _ _) = Submodule.Quotient.mk _)
    change degCast (A.hom _ _) (zero_add 0) (A.comp 0 0 g'.1 (f₁'.1 + f₂'.1)) =
      degCast (A.hom _ _) (zero_add 0) (A.comp 0 0 g'.1 f₁'.1) +
        degCast (A.hom _ _) (zero_add 0) (A.comp 0 0 g'.1 f₂'.1)
    rw [(A.comp 0 0 g'.1).map_add, degCast_add]
  add_comp g₁ g₂ f := by
    refine Submodule.Quotient.induction_on _ g₁ fun g₁' => ?_
    refine Submodule.Quotient.induction_on _ g₂ fun g₂' => ?_
    refine Submodule.Quotient.induction_on _ f fun f' => ?_
    refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_) :
      (Submodule.Quotient.mk _ : H0Hom A _ _) = Submodule.Quotient.mk _)
    change degCast (A.hom _ _) (zero_add 0) (A.comp 0 0 (g₁'.1 + g₂'.1) f'.1) =
      degCast (A.hom _ _) (zero_add 0) (A.comp 0 0 g₁'.1 f'.1) +
        degCast (A.hom _ _) (zero_add 0) (A.comp 0 0 g₂'.1 f'.1)
    rw [(A.comp 0 0).map_add, LinearMap.add_apply, degCast_add]
  comp_assoc h g f := by
    refine Submodule.Quotient.induction_on _ h fun h' => ?_
    refine Submodule.Quotient.induction_on _ g fun g' => ?_
    refine Submodule.Quotient.induction_on _ f fun f' => ?_
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    exact A.comp_assoc 0 0 0 h'.1 g'.1 f'.1
  id_comp f := by
    refine Submodule.Quotient.induction_on _ f fun f' => ?_
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk f'
    congr 1
    apply Subtype.ext
    exact A.id_comp 0 f'.1
  comp_id g := by
    refine Submodule.Quotient.induction_on _ g fun g' => ?_
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk g'
    congr 1
    apply Subtype.ext
    exact A.comp_id 0 g'.1

private noncomputable def h0PreaddFun {A B : DGCat} (F : A ⟶ B) :
    PreaddFun (h0Cat A) (h0Cat B) where
  obj := F.obj
  map {x y} := cohMapLinear (F.map x y) 0
  map_add f₁ f₂ := map_add (cohMapLinear (F.map _ _) 0) f₁ f₂
  map_id x := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    exact Subtype.ext (F.map_id x)
  map_comp {x y z} g f := by
    refine Submodule.Quotient.induction_on _ g fun g' => ?_
    refine Submodule.Quotient.induction_on _ f fun f' => ?_
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    exact (degCast_map (F.map x z) (zero_add 0) (A.comp 0 0 g'.1 f'.1)).trans
      (congrArg (degCast (B.hom (F.obj x) (F.obj z)) (zero_add 0))
        (F.map_comp 0 0 g'.1 f'.1))

private noncomputable def h0Functor : DGCat ⥤ PreaddCatHo where
  obj A := ⟨h0Cat A⟩
  map F := Quotient.mk _ (h0PreaddFun F)
  map_id A := by
    apply Quotient.sound
    refine ⟨fun x => (h0Cat A).id x, fun x => (h0Cat A).id x,
      fun _ => (h0Cat A).id_comp _, fun _ => (h0Cat A).id_comp _,
      fun f => ?_⟩
    have hidf : (h0PreaddFun (𝟙 A)).map f = f :=
      Submodule.Quotient.induction_on _ f fun _ => rfl
    exact ((h0Cat A).id_comp _).trans (hidf.trans ((h0Cat A).comp_id f).symm)
  map_comp {_ _ Z} F G := by
    apply Quotient.sound
    refine ⟨fun x => (h0Cat Z).id (G.obj (F.obj x)), fun x => (h0Cat Z).id (G.obj (F.obj x)),
      fun _ => (h0Cat Z).id_comp _, fun _ => (h0Cat Z).id_comp _,
      fun f => ?_⟩
    have hcf : (h0PreaddFun (F ≫ G)).map f = (h0PreaddFun G).map ((h0PreaddFun F).map f) :=
      Submodule.Quotient.induction_on _ f fun _ => rfl
    exact ((h0Cat Z).id_comp _).trans (hcf.trans ((h0Cat Z).comp_id _).symm)

private lemma preaddFun_isIso_of_ff_essSurj {PA PB : SmallPreaddCat} (PF : PreaddFun PA PB)
    (hbij : ∀ x y : PA.Obj, Function.Bijective (fun f : PA.Hom x y => PF.map f))
    (hess : ∀ y : PB.Obj,
      ∃ (x : PA.Obj) (ε : PB.Hom (PF.obj x) y) (δ : PB.Hom y (PF.obj x)),
        PB.comp δ ε = PB.id (PF.obj x) ∧ PB.comp ε δ = PB.id y) :
    IsIso (C := PreaddCatHo) (X := ⟨PA⟩) (Y := ⟨PB⟩) (Quotient.mk _ PF) := by
  let eHom : ∀ x y : PA.Obj, PA.Hom x y ≃ PB.Hom (PF.obj x) (PF.obj y) :=
    fun x y => Equiv.ofBijective (fun f => PF.map f) (hbij x y)
  have heHom : ∀ {x y : PA.Obj} (w : PB.Hom (PF.obj x) (PF.obj y)),
      PF.map ((eHom x y).symm w) = w := fun w => (eHom _ _).apply_symm_apply w
  choose gObj ε δ hδε hεδ using hess
  let G : PreaddFun PB PA :=
    { obj := gObj
      map := fun {y₁ y₂} β => (eHom (gObj y₁) (gObj y₂)).symm (PB.comp (δ y₂) (PB.comp β (ε y₁)))
      map_add := fun {y₁ y₂} β₁ β₂ => (eHom (gObj y₁) (gObj y₂)).injective (by
        change PF.map _ = PF.map _
        rw [heHom, PF.map_add, heHom, heHom, PB.add_comp, PB.comp_add])
      map_id := fun y => (eHom (gObj y) (gObj y)).injective (by
        change PF.map _ = PF.map _
        rw [heHom, PF.map_id, PB.id_comp, hδε y])
      map_comp := fun {y₁ y₂ y₃} β₂ β₁ => (eHom (gObj y₁) (gObj y₃)).injective (by
        change PF.map _ = PF.map _
        rw [heHom, PF.map_comp, heHom, heHom]
        calc PB.comp (δ y₃) (PB.comp (PB.comp β₂ β₁) (ε y₁))
            = PB.comp (δ y₃) (PB.comp β₂ (PB.comp β₁ (ε y₁))) := by rw [PB.comp_assoc]
          _ = PB.comp (δ y₃) (PB.comp β₂ (PB.comp (PB.id y₂) (PB.comp β₁ (ε y₁)))) := by
                rw [PB.id_comp]
          _ = PB.comp (δ y₃) (PB.comp β₂ (PB.comp (PB.comp (ε y₂) (δ y₂))
                (PB.comp β₁ (ε y₁)))) := by rw [hεδ y₂]
          _ = PB.comp (PB.comp (δ y₃) (PB.comp β₂ (ε y₂)))
                (PB.comp (δ y₂) (PB.comp β₁ (ε y₁))) := by
                simp only [PB.comp_assoc]) }
  refine ⟨⟨(Quotient.mk _ G : (⟨PB⟩ : PreaddCatHo) ⟶ ⟨PA⟩), ?_, ?_⟩⟩
  · apply Quotient.sound
    refine ⟨fun x => (eHom (gObj (PF.obj x)) x).symm (ε (PF.obj x)),
      fun x => (eHom x (gObj (PF.obj x))).symm (δ (PF.obj x)),
      fun x => (eHom _ _).injective ?_,
      fun x => (eHom _ _).injective ?_,
      fun {x₁ x₂} f => (eHom _ _).injective ?_⟩
    · dsimp only
      refine (PF.map_comp _ _).trans (Eq.trans ?_ (PF.map_id _).symm)
      exact (congrArg₂ PB.comp (heHom _) (heHom _)).trans (hδε (PF.obj x))
    · dsimp only
      refine (PF.map_comp _ _).trans (Eq.trans ?_ (PF.map_id _).symm)
      exact (congrArg₂ PB.comp (heHom _) (heHom _)).trans (hεδ (PF.obj x))
    · dsimp only
      refine (PF.map_comp _ _).trans (Eq.trans ?_ (PF.map_comp _ _).symm)
      refine (congrArg₂ PB.comp (heHom _) (heHom _)).trans ?_
      refine Eq.trans ?_ (congrArg (PB.comp (PF.map f)) (heHom _).symm)
      exact (PB.comp_assoc _ _ _).symm.trans
        ((congrArg (fun w => PB.comp w _) (hεδ (PF.obj x₂))).trans (PB.id_comp _))
  · apply Quotient.sound
    refine ⟨ε, δ, hδε, hεδ, fun {y₁ y₂} β => ?_⟩
    change PB.comp (ε y₂) (PF.map ((eHom _ _).symm _)) = PB.comp β (ε y₁)
    rw [heHom, ← PB.comp_assoc, hεδ y₂, PB.id_comp]

private lemma h0Functor_inverts : quasiEquiv.IsInvertedBy h0Functor := by
  intro A B F hF
  refine preaddFun_isIso_of_ff_essSurj (h0PreaddFun F)
    (fun x y => cohMap_bijective_of_isQuasiIso (hF.1 x y) 0) ?_
  intro y
  rcases hF.2 y with ⟨x, u, v, hdu, hdv, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩
  refine ⟨x, Submodule.Quotient.mk ⟨u, hdu⟩, Submodule.Quotient.mk ⟨v, hdv⟩, ?_, ?_⟩
  · exact (Submodule.Quotient.eq (coboundInKer (B.hom (F.obj x) (F.obj x)) 0)).mpr
      ((mem_coboundSub_iff _ 0 _).mpr ⟨h₁, hh₁⟩)
  · exact (Submodule.Quotient.eq (coboundInKer (B.hom y y) 0)).mpr
      ((mem_coboundSub_iff _ 0 _).mpr ⟨h₂, hh₂⟩)

private noncomputable def h0Ho : Hqe ⥤ PreaddCatHo :=
  Localization.lift h0Functor h0Functor_inverts toHqe

private noncomputable def h0HoFac : toHqe ⋙ h0Ho ≅ h0Functor :=
  Localization.fac h0Functor h0Functor_inverts toHqe

private lemma no_hqe_hom_of_nonempty_isEmpty {A B : DGCat}
    (hA : Nonempty A.Obj) (hB : IsEmpty B.Obj) :
    IsEmpty (toHqe.obj A ⟶ toHqe.obj B) := by
  refine ⟨fun φ => ?_⟩
  rcases hA with ⟨a₀⟩
  let ψ : (⟨h0Cat A⟩ : PreaddCatHo) ⟶ ⟨h0Cat B⟩ :=
    (h0HoFac.inv.app A) ≫ h0Ho.map φ ≫ (h0HoFac.hom.app B)
  rcases Quotient.exists_rep ψ with ⟨F, _⟩
  exact hB.false (F.obj a₀)

/-! ### Section 6: Strict initiality of `emptyDGCat` in `Hqe` -/

private def emptyTo (X : DGCat) : emptyDGCat ⟶ X where
  obj e := e.elim
  map e := e.elim
  map_id e := e.elim
  map_comp {e} := e.elim

private lemma emptyTo_unique {X : DGCat} (F : emptyDGCat ⟶ X) : F = emptyTo X :=
  dgFunctor_ext (funext fun e => PEmpty.elim e) (fun e => PEmpty.elim e)

private lemma emptyTo_quasiEquiv_of_isEmpty (X : DGCat) (hX : IsEmpty X.Obj) :
    IsQuasiEquivalence (emptyTo X) :=
  ⟨fun e => e.elim, fun y => (hX.false y).elim⟩

private lemma emptyDGCat_hqe_path_eq :
    ∀ (Z : Localization.Construction.LocQuiver quasiEquiv)
      (p : @Quiver.Path (Localization.Construction.LocQuiver quasiEquiv) _
        { obj := emptyDGCat } Z),
      (Quot.mk _ p : toHqe.obj emptyDGCat ⟶ toHqe.obj Z.obj) =
        toHqe.map (emptyTo Z.obj)
  | _, Quiver.Path.nil => by
      have hid : emptyTo emptyDGCat = 𝟙 emptyDGCat := (emptyTo_unique (𝟙 emptyDGCat)).symm
      rw [hid, toHqe.map_id]
      rfl
  | Z₂, @Quiver.Path.cons _ _ _ Z₁ _ p (Sum.inl f) => by
      have hsplit : (Quot.mk _ (p.cons (Sum.inl f)) :
          toHqe.obj emptyDGCat ⟶ toHqe.obj Z₂.obj) =
          (Quot.mk _ p : toHqe.obj emptyDGCat ⟶ toHqe.obj Z₁.obj) ≫ toHqe.map f := rfl
      refine hsplit.trans ?_
      rw [emptyDGCat_hqe_path_eq Z₁ p, ← toHqe.map_comp,
        emptyTo_unique (emptyTo Z₁.obj ≫ f)]
  | Z₂, @Quiver.Path.cons _ _ _ Z₁ _ p (Sum.inr s) => by
      have hsplit : (Quot.mk _ (p.cons (Sum.inr s)) :
          toHqe.obj emptyDGCat ⟶ toHqe.obj Z₂.obj) =
          (Quot.mk _ p : toHqe.obj emptyDGCat ⟶ toHqe.obj Z₁.obj) ≫
            (Localization.Construction.wIso s.1 s.2).inv := rfl
      have hsub : emptyTo Z₂.obj ≫ s.1 = emptyTo Z₁.obj := emptyTo_unique _
      refine hsplit.trans ?_
      rw [emptyDGCat_hqe_path_eq Z₁ p, ← hsub, toHqe.map_comp]
      let ws := Localization.Construction.wIso s.1 s.2
      refine (Category.assoc (toHqe.map (emptyTo Z₂.obj)) ws.hom ws.inv).trans ?_
      exact (congrArg (toHqe.map (emptyTo Z₂.obj) ≫ ·) ws.hom_inv_id).trans
        (Category.comp_id _)

private lemma emptyDGCat_hqe_hom_eq (X : DGCat) (φ : toHqe.obj emptyDGCat ⟶ toHqe.obj X) :
    φ = toHqe.map (emptyTo X) := by
  refine Quot.inductionOn φ fun p => ?_
  exact emptyDGCat_hqe_path_eq { obj := X } p

private lemma emptyDGCat_hqe_subsingleton (Y : Hqe) :
    Subsingleton (toHqe.obj emptyDGCat ⟶ Y) := by
  rcases (Localization.essSurj toHqe quasiEquiv).mem_essImage Y with ⟨X, ⟨e⟩⟩
  refine ⟨fun f₁ f₂ => ?_⟩
  have h : f₁ ≫ e.inv = f₂ ≫ e.inv :=
    (emptyDGCat_hqe_hom_eq X (f₁ ≫ e.inv)).trans (emptyDGCat_hqe_hom_eq X (f₂ ≫ e.inv)).symm
  exact (cancel_mono e.inv).mp h

private lemma emptyDGCat_hqe_nonempty (Y : Hqe) :
    Nonempty (toHqe.obj emptyDGCat ⟶ Y) := by
  rcases (Localization.essSurj toHqe quasiEquiv).mem_essImage Y with ⟨X, ⟨e⟩⟩
  exact ⟨toHqe.map (emptyTo X) ≫ e.hom⟩

/-! ### Section 7: Single-object algebra dg-categories and the counterexample -/

private structure AlgDeg (R : Type) (n : ℤ) where
  val : n = 0 → R

private lemma algDeg_ext {R : Type} {n : ℤ} {a b : AlgDeg R n}
    (h : ∀ hn : n = 0, a.val hn = b.val hn) : a = b := by
  cases a; cases b; exact congrArg AlgDeg.mk (funext h)

private instance instAlgDegAddCommGroup (R : Type) [Ring R] (n : ℤ) :
    AddCommGroup (AlgDeg R n) where
  zero := ⟨fun _ => 0⟩
  add a b := ⟨fun h => a.val h + b.val h⟩
  neg a := ⟨fun h => -a.val h⟩
  sub a b := ⟨fun h => a.val h - b.val h⟩
  nsmul k a := ⟨fun h => k • a.val h⟩
  zsmul k a := ⟨fun h => k • a.val h⟩
  add_assoc a b c := algDeg_ext fun h => add_assoc (a.val h) (b.val h) (c.val h)
  zero_add a := algDeg_ext fun h => zero_add (a.val h)
  add_zero a := algDeg_ext fun h => add_zero (a.val h)
  add_comm a b := algDeg_ext fun h => add_comm (a.val h) (b.val h)
  neg_add_cancel a := algDeg_ext fun h => neg_add_cancel (a.val h)
  sub_eq_add_neg a b := algDeg_ext fun h => sub_eq_add_neg (a.val h) (b.val h)
  nsmul_zero a := algDeg_ext fun h => zero_nsmul (a.val h)
  nsmul_succ k a := algDeg_ext fun h => succ_nsmul (a.val h) k
  zsmul_zero' a := algDeg_ext fun h => zero_zsmul (a.val h)
  zsmul_succ' k a := algDeg_ext fun h => SubNegMonoid.zsmul_succ' k (a.val h)
  zsmul_neg' k a := algDeg_ext fun h => SubNegMonoid.zsmul_neg' k (a.val h)

private instance instAlgDegModule (R : Type) [Ring R] [Algebra ℂ R] (n : ℤ) :
    Module ℂ (AlgDeg R n) where
  smul c a := ⟨fun h => c • a.val h⟩
  one_smul a := algDeg_ext fun h => one_smul ℂ (a.val h)
  mul_smul c₁ c₂ a := algDeg_ext fun h => mul_smul c₁ c₂ (a.val h)
  smul_zero c := algDeg_ext fun _ => smul_zero c
  smul_add c a b := algDeg_ext fun h => smul_add c (a.val h) (b.val h)
  add_smul c₁ c₂ a := algDeg_ext fun h => add_smul c₁ c₂ (a.val h)
  zero_smul a := algDeg_ext fun h => zero_smul ℂ (a.val h)

private def algCochain (R : Type) [Ring R] [Algebra ℂ R] : CochainVec where
  V n := AlgDeg R n
  addGrp n := instAlgDegAddCommGroup R n
  mod n := instAlgDegModule R n
  d _ := 0
  d_comp_d _ _ := rfl

private lemma degCast_algDeg_val (R : Type) [Ring R] [Algebra ℂ R] {m n : ℤ}
    (hmn : m = n) (a : AlgDeg R m) (hn : n = 0) :
    (degCast (algCochain R) hmn a).val hn = a.val (hmn.trans hn) := by
  cases hmn; rfl

private def algCompMap (R : Type) [Ring R] [Algebra ℂ R] (p q : ℤ) :
    AlgDeg R p →ₗ[ℂ] AlgDeg R q →ₗ[ℂ] AlgDeg R (p + q) where
  toFun g :=
    { toFun := fun f =>
        ⟨fun _ => if hp : p = 0 then if hq : q = 0 then g.val hp * f.val hq else 0 else 0⟩
      map_add' := fun f₁ f₂ => algDeg_ext fun _ => by
        change (if hp : p = 0 then if hq : q = 0 then g.val hp * (f₁.val hq + f₂.val hq)
            else 0 else 0) =
          (if hp : p = 0 then if hq : q = 0 then g.val hp * f₁.val hq else 0 else 0) +
            (if hp : p = 0 then if hq : q = 0 then g.val hp * f₂.val hq else 0 else 0)
        by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [hp, hq, mul_add]
      map_smul' := fun c f => algDeg_ext fun _ => by
        change (if hp : p = 0 then if hq : q = 0 then g.val hp * (c • f.val hq)
            else 0 else 0) =
          c • (if hp : p = 0 then if hq : q = 0 then g.val hp * f.val hq else 0 else 0)
        by_cases hp : p = 0 <;> by_cases hq : q = 0
        · simp only [dif_pos hp, dif_pos hq]; exact mul_smul_comm c _ _
        · simp only [dif_pos hp, dif_neg hq]; exact (smul_zero c).symm
        · simp only [dif_neg hp]; exact (smul_zero c).symm
        · simp only [dif_neg hp]; exact (smul_zero c).symm }
  map_add' g₁ g₂ := LinearMap.ext fun f => algDeg_ext fun _ => by
    change (if hp : p = 0 then if hq : q = 0 then (g₁.val hp + g₂.val hp) * f.val hq
        else 0 else 0) =
      (if hp : p = 0 then if hq : q = 0 then g₁.val hp * f.val hq else 0 else 0) +
        (if hp : p = 0 then if hq : q = 0 then g₂.val hp * f.val hq else 0 else 0)
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [hp, hq, add_mul]
  map_smul' c g := LinearMap.ext fun f => algDeg_ext fun _ => by
    change (if hp : p = 0 then if hq : q = 0 then (c • g.val hp) * f.val hq
        else 0 else 0) =
      c • (if hp : p = 0 then if hq : q = 0 then g.val hp * f.val hq else 0 else 0)
    by_cases hp : p = 0 <;> by_cases hq : q = 0
    · simp only [dif_pos hp, dif_pos hq]; exact smul_mul_assoc c _ _
    · simp only [dif_pos hp, dif_neg hq]; exact (smul_zero c).symm
    · simp only [dif_neg hp]; exact (smul_zero c).symm
    · simp only [dif_neg hp]; exact (smul_zero c).symm

private noncomputable def algDGCat (R : Type) [Ring R] [Algebra ℂ R] : DGCat where
  Obj := PUnit
  hom _ _ := algCochain R
  id _ := ⟨fun _ => 1⟩
  d_id _ := rfl
  comp p q := algCompMap R p q
  d_comp p q g f := by
    have hz1 : degCast (algCochain R) (add_right_comm p 1 q) (algCompMap R (p + 1) q 0 f) = 0 := by
      have h0 : algCompMap R (p + 1) q 0 f = 0 := by rw [map_zero]; rfl
      rw [h0]; exact degCast_zero (algCochain R) _
    have hz2 : degCast (algCochain R) (add_assoc p q 1).symm (algCompMap R p (q + 1) g 0) = 0 := by
      have h0 : algCompMap R p (q + 1) g 0 = 0 := map_zero _
      rw [h0]; exact degCast_zero (algCochain R) _
    exact (show (0 : (algCochain R).V (p + q + 1)) = _ from
      ((congrArg₂ (· + ·) hz1 (congrArg (koszulSign p • ·) hz2)).trans
        (by rw [smul_zero, add_zero])).symm)
  comp_assoc r p q h g f := algDeg_ext fun hsum => by
    refine (degCast_algDeg_val R (add_assoc r p q) _ hsum).trans ?_
    change (if hrp : r + p = 0 then if hq : q = 0 then
        (if hr : r = 0 then if hp : p = 0 then h.val hr * g.val hp else 0 else 0) * f.val hq
        else 0 else 0) =
      (if hr : r = 0 then if hpq : p + q = 0 then
        h.val hr * (if hp : p = 0 then if hq : q = 0 then g.val hp * f.val hq else 0 else 0)
        else 0 else 0)
    by_cases hr : r = 0 <;> by_cases hp : p = 0 <;> by_cases hq : q = 0
    · subst hr; subst hp; subst hq; simp only [dif_pos, mul_assoc]
    · split_ifs <;> simp only [mul_zero]
    · split_ifs with h1 _ h2
      · exact False.elim (hp (by omega))
      · exact False.elim (hp (by omega))
      · exact False.elim (hp (by omega))
      · rfl
    · split_ifs with h1 _ h2
      · exact False.elim (hp (by omega))
      · rfl
      · exact (mul_zero (h.val hr)).symm
      · rfl
    · subst hp; subst hq
      have h1 : r + 0 ≠ 0 := by rwa [add_zero]
      simp only [dif_neg h1, dif_neg hr]
    · by_cases hrp : r + p = 0
      · simp only [dif_pos hrp, dif_neg hq, dif_neg hr]
      · simp only [dif_neg hrp, dif_neg hr]
    · by_cases hrp : r + p = 0
      · simp only [dif_pos hrp, dif_pos hq, dif_neg hr, zero_mul]
      · simp only [dif_neg hrp, dif_neg hr]
    · by_cases hrp : r + p = 0
      · simp only [dif_pos hrp, dif_neg hq, dif_neg hr]
      · simp only [dif_neg hrp, dif_neg hr]
  id_comp q f := algDeg_ext fun hq => by
    refine (degCast_algDeg_val R (zero_add q) _ hq).trans ?_
    change (if h0 : (0 : ℤ) = 0 then if hq' : q = 0 then 1 * f.val hq' else 0 else 0) = f.val hq
    simp [hq]
  comp_id p g := algDeg_ext fun hp => by
    refine (degCast_algDeg_val R (add_zero p) _ hp).trans ?_
    change (if hp' : p = 0 then if h0 : (0 : ℤ) = 0 then g.val hp' * 1 else 0 else 0) = g.val hp
    simp [hp]

private def algUnit (R : Type) [Ring R] [Algebra ℂ R] : (h0Cat (algDGCat R)).Obj :=
  PUnit.unit

private noncomputable def h0EndAlgEquiv (R : Type) [Ring R] [Algebra ℂ R] :
    PreaddEnd (h0Cat (algDGCat R)) (algUnit R) ≃+* R := by
  have hcob : ∀ x : (algCochain R).V 0, x ∈ coboundSub (algCochain R) 0 → x.val rfl = 0 := by
    intro x hx
    rw [mem_coboundSub_iff] at hx
    rcases hx with ⟨_, rfl⟩
    rfl
  let evalZ : LinearMap.ker ((algCochain R).d 0) →+ R :=
    { toFun := fun z => z.1.val rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine
    { toFun := fun a => Quotient.liftOn a.val evalZ fun z₁ z₂ hz => by
        have hq : (Submodule.Quotient.mk z₁ : H0Hom (algDGCat R) PUnit.unit PUnit.unit) =
            Submodule.Quotient.mk z₂ := Quotient.sound hz
        have hmem : z₁.1 - z₂.1 ∈ coboundSub (algCochain R) 0 :=
          (Submodule.Quotient.eq (coboundInKer (algCochain R) 0)).mp hq
        exact sub_eq_zero.mp (hcob (z₁.1 - z₂.1) hmem)
      invFun := fun r => ⟨Submodule.Quotient.mk ⟨⟨fun _ => r⟩, rfl⟩⟩
      left_inv := fun ⟨q⟩ => congrArg PreaddEnd.mk
        (Submodule.Quotient.induction_on _ q fun z =>
          congrArg Submodule.Quotient.mk (Subtype.ext (algDeg_ext fun h => by cases h; rfl)))
      right_inv := fun _ => rfl
      map_mul' := fun ⟨q₁⟩ ⟨q₂⟩ =>
        Submodule.Quotient.induction_on _ q₁ fun z₁ =>
          Submodule.Quotient.induction_on _ q₂ fun z₂ => by
            change (if h1 : (0 : ℤ) = 0 then if h2 : (0 : ℤ) = 0 then
              z₁.1.val h1 * z₂.1.val h2 else 0 else 0) = z₁.1.val rfl * z₂.1.val rfl
            simp
      map_add' := fun ⟨q₁⟩ ⟨q₂⟩ =>
        Submodule.Quotient.induction_on _ q₁ fun _ =>
          Submodule.Quotient.induction_on _ q₂ fun _ => rfl }

private def preaddFunEndRingHom {P Q : SmallPreaddCat} (F : PreaddFun P Q) (x : P.Obj) :
    PreaddEnd P x →+* PreaddEnd Q (F.obj x) where
  toFun a := ⟨F.map a.val⟩
  map_one' := congrArg PreaddEnd.mk (F.map_id x)
  map_mul' a b := congrArg PreaddEnd.mk (F.map_comp a.val b.val)
  map_zero' := congrArg PreaddEnd.mk (by
    have h : F.map (0 : P.Hom x x) + 0 = F.map (0 : P.Hom x x) + F.map (0 : P.Hom x x) := by
      rw [add_zero, ← F.map_add, zero_add]
    exact (add_left_cancel h).symm)
  map_add' a b := congrArg PreaddEnd.mk (F.map_add a.val b.val)

private lemma ringHom_of_hqe_hom {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (φ : toHqe.obj (algDGCat R) ⟶ toHqe.obj (algDGCat S)) :
    Nonempty (R →+* S) := by
  let ψ : (⟨h0Cat (algDGCat R)⟩ : PreaddCatHo) ⟶ ⟨h0Cat (algDGCat S)⟩ :=
    h0HoFac.inv.app (algDGCat R) ≫ h0Ho.map φ ≫ h0HoFac.hom.app (algDGCat S)
  rcases Quotient.exists_rep ψ with ⟨F, _⟩
  let fEnd : PreaddEnd (h0Cat (algDGCat R)) (algUnit R) →+*
      PreaddEnd (h0Cat (algDGCat S)) (algUnit S) :=
    preaddFunEndRingHom F (algUnit R)
  exact ⟨(h0EndAlgEquiv S).toRingHom.comp (fEnd.comp (h0EndAlgEquiv R).symm.toRingHom)⟩

private lemma ringEquiv_of_hqeEquiv {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (h : HqeEquiv (algDGCat R) (algDGCat S)) :
    Nonempty (R ≃+* S) := by
  rcases h with ⟨e⟩
  let eHo : (⟨h0Cat (algDGCat R)⟩ : PreaddCatHo) ≅ ⟨h0Cat (algDGCat S)⟩ :=
    (h0HoFac.app (algDGCat R)).symm ≪≫ h0Ho.mapIso e ≪≫ h0HoFac.app (algDGCat S)
  rcases Quotient.exists_rep eHo.hom with ⟨F, hF⟩
  rcases Quotient.exists_rep eHo.inv with ⟨G, hG⟩
  have hFG : PreaddNatIso (F.comp G) (PreaddFun.id (h0Cat (algDGCat R))) := by
    have heq : (Quotient.mk (preaddFunSetoid (h0Cat (algDGCat R)) (h0Cat (algDGCat R)))
        (F.comp G)) = Quotient.mk _ (PreaddFun.id (h0Cat (algDGCat R))) := by
      have hc := eHo.hom_inv_id
      rw [← hF, ← hG] at hc
      exact hc
    exact Quotient.exact heq
  have hGF : PreaddNatIso (G.comp F) (PreaddFun.id (h0Cat (algDGCat S))) := by
    have heq : (Quotient.mk (preaddFunSetoid (h0Cat (algDGCat S)) (h0Cat (algDGCat S)))
        (G.comp F)) = Quotient.mk _ (PreaddFun.id (h0Cat (algDGCat S))) := by
      have hc := eHo.inv_hom_id
      rw [← hG, ← hF] at hc
      exact hc
    exact Quotient.exact heq
  have hgen : ∀ {PA PB : SmallPreaddCat} (Φ : PreaddFun PA PB) (Ψ : PreaddFun PB PA)
      (uA : PA.Obj), Ψ.obj (Φ.obj uA) = uA →
      PreaddNatIso (Φ.comp Ψ) (PreaddFun.id PA) →
      PreaddNatIso (Ψ.comp Φ) (PreaddFun.id PB) →
      Function.Bijective (preaddFunEndRingHom Φ uA) := by
    intro PA PB Φ Ψ uA hu ⟨η, θ, _, hηθ, hnat₁⟩ ⟨μ, ν, hνμ, _, hnat₂⟩
    let uB : PB.Obj := Φ.obj uA
    refine ⟨?_, ?_⟩
    · rintro ⟨a₁⟩ ⟨a₂⟩ ha
      apply congrArg PreaddEnd.mk
      have hGa : (Φ.comp Ψ).map a₁ = (Φ.comp Ψ).map a₂ :=
        congrArg Ψ.map (congrArg PreaddEnd.val ha)
      have hrec : ∀ a : PA.Hom uA uA,
          a = PA.comp (PA.comp (η uA) ((Φ.comp Ψ).map a)) (θ uA) := by
        intro a
        have hn : PA.comp (η uA) ((Φ.comp Ψ).map a) = PA.comp a (η uA) := hnat₁ a
        exact ((congrArg (fun w => PA.comp w (θ uA)) hn).trans
          ((PA.comp_assoc a (η uA) (θ uA)).trans
            ((congrArg (PA.comp a) (hηθ uA)).trans (PA.comp_id a)))).symm
      rw [hrec a₁, hrec a₂, hGa]
    · rintro ⟨b⟩
      have hEq : (Ψ.comp Φ).obj uB = uB := congrArg Φ.obj hu
      have hsurj : ∀ {v : PB.Obj} (hv : v = uB) (endMap : PB.Hom uB uB → PB.Hom v uB)
          (m : PB.Hom v uB) (n : PB.Hom uB v),
          PB.comp n m = PB.id v →
          (∀ f : PB.Hom uB uB, endMap f = PB.comp f m) →
          ∀ (endRaw : PB.Hom uB uB → PB.Hom v v),
          (∀ f : PB.Hom uB uB, endMap f = PB.comp m (endRaw f)) →
          ∃ c : PB.Hom uB uB,
            Eq.rec (motive := fun w _ => PB.Hom w w) (endRaw c) hv = b := by
        intro _ hv endMap m n hnm hnat endRaw hraw
        subst hv
        let c : PB.Hom uB uB := PB.comp m (PB.comp b n)
        refine ⟨c, ?_⟩
        calc endRaw c
            = PB.comp (PB.comp n m) (endRaw c) := by rw [hnm, PB.id_comp]
          _ = PB.comp n (PB.comp m (endRaw c)) := by rw [PB.comp_assoc]
          _ = PB.comp n (PB.comp c m) := by rw [← hraw c, hnat c]
          _ = b := by
                dsimp only [c]
                rw [PB.comp_assoc, ← PB.comp_assoc n m, hnm, PB.id_comp,
                  PB.comp_assoc, hnm, PB.comp_id]
      rcases hsurj hEq (fun f => PB.comp (μ uB) ((Ψ.comp Φ).map f)) (μ uB) (ν uB)
        (hνμ uB) (fun f => hnat₂ f) (fun f => (Ψ.comp Φ).map f) (fun _ => rfl) with ⟨c, hc⟩
      refine ⟨⟨Eq.rec (motive := fun w _ => PA.Hom w w) (Ψ.map c) hu⟩,
        congrArg PreaddEnd.mk ?_⟩
      have hcast : ∀ {w₁ w₂ : PA.Obj} (hw : w₁ = w₂) (z : PA.Hom w₁ w₁),
          Φ.map (Eq.rec (motive := fun w _ => PA.Hom w w) z hw) =
            Eq.rec (motive := fun w _ => PB.Hom w w) (Φ.map z) (congrArg Φ.obj hw) := by
        intro _ _ hw _; subst hw; rfl
      exact (hcast hu (Ψ.map c)).trans hc
  let fEnd : PreaddEnd (h0Cat (algDGCat R)) (algUnit R) →+*
      PreaddEnd (h0Cat (algDGCat S)) (algUnit S) :=
    preaddFunEndRingHom F (algUnit R)
  have hbij : Function.Bijective fEnd := hgen F G (algUnit R) rfl hFG hGF
  exact ⟨(h0EndAlgEquiv R).symm.trans ((RingEquiv.ofBijective fEnd hbij).trans (h0EndAlgEquiv S))⟩

private lemma no_ringHom_matrix2_comm (S : Type) [CommRing S] [Nontrivial S] :
    IsEmpty (Matrix (Fin 2) (Fin 2) ℂ →+* S) := by
  refine ⟨fun φ => ?_⟩
  let e00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let e01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  let e11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 1 then 1 else 0
  have hm1 : e00 * e01 = e01 := by
    ext i j; rcases i with ⟨_ | _ | i, hi⟩ <;> try omega
    all_goals rcases j with ⟨_ | _ | j, hj⟩ <;> try omega
    all_goals simp [e00, e01, Matrix.mul_apply]
  have hm2 : e01 * e00 = 0 := by
    ext i j; rcases i with ⟨_ | _ | i, hi⟩ <;> try omega
    all_goals rcases j with ⟨_ | _ | j, hj⟩ <;> try omega
    all_goals simp [e00, e01, Matrix.mul_apply]
  have hm3 : e01 * e10 = e00 := by
    ext i j; rcases i with ⟨_ | _ | i, hi⟩ <;> try omega
    all_goals rcases j with ⟨_ | _ | j, hj⟩ <;> try omega
    all_goals simp [e00, e01, e10, Matrix.mul_apply]
  have hm4 : e10 * e01 = e11 := by
    ext i j; rcases i with ⟨_ | _ | i, hi⟩ <;> try omega
    all_goals rcases j with ⟨_ | _ | j, hj⟩ <;> try omega
    all_goals simp [e01, e10, e11, Matrix.mul_apply]
  have hsum : e00 + e11 = 1 := by
    ext i j; rcases i with ⟨_ | _ | i, hi⟩ <;> try omega
    all_goals rcases j with ⟨_ | _ | j, hj⟩ <;> try omega
    all_goals simp [e00, e11]
  have hφ01 : φ e01 = 0 := by
    calc
      φ e01 = φ (e00 * e01) := by rw [hm1]
      _ = φ e00 * φ e01 := φ.map_mul e00 e01
      _ = φ e01 * φ e00 := mul_comm _ _
      _ = φ (e01 * e00) := (φ.map_mul e01 e00).symm
      _ = 0 := by rw [hm2, φ.map_zero]
  have hφ00 : φ e00 = 0 := by rw [← hm3, φ.map_mul, hφ01, zero_mul]
  have hφ11 : φ e11 = 0 := by rw [← hm4, φ.map_mul, hφ01, mul_zero]
  have h10 : (1 : S) = 0 := by
    rw [← φ.map_one, ← hsum, φ.map_add, hφ00, hφ11, add_zero]
  exact one_ne_zero h10

private def castPairHomL (T : DGCat) {p₁ p₂ q₁ q₂ : T.Obj}
    (h₁ : p₁ = q₁) (h₂ : p₂ = q₂) (n : ℤ) :
    (T.hom p₁ p₂).V n →ₗ[ℂ] (T.hom q₁ q₂).V n where
  toFun u := by subst h₁; subst h₂; exact u
  map_add' _ _ := by subst h₁; subst h₂; rfl
  map_smul' _ _ := by subst h₁; subst h₂; rfl

private noncomputable def sliceRightTmul (T A : DGCat) (t₀ : T.Obj) {a₁ a₂ : A.Obj}
    {x₁ x₂ : T.Obj × A.Obj} (hx₁ : (t₀, a₁) = x₁) (hx₂ : (t₀, a₂) = x₂) (n : ℤ) :
    (A.hom a₁ a₂).V n →ₗ[ℂ] TensorProduct ℂ ((T.hom x₁.1 x₂.1).V 0) ((A.hom x₁.2 x₂.2).V n) where
  toFun u := TensorProduct.tmul ℂ
    (castPairHomL T (congrArg Prod.fst hx₁) (congrArg Prod.fst hx₂) 0 (T.id t₀))
    (castPairHomL A (congrArg Prod.snd hx₁) (congrArg Prod.snd hx₂) n u)
  map_add' _ _ := by rw [map_add, TensorProduct.tmul_add]
  map_smul' _ _ := by dsimp only [RingHom.id_apply]; rw [map_smul, TensorProduct.tmul_smul]

/-- Right-slice dg-functor `A ⟶ T ⊗ A` at a chosen object `t₀ : T.Obj`. -/
private noncomputable def rightSliceFunctor {Lten : Hqe ⥤ Hqe ⥤ Hqe}
    (W : DerivedTensorProduct Lten) (T : DGCat) (t₀ : T.Obj) (A : DGCat) :
    A ⟶ (W.ten.obj T).obj A where
  obj a := (W.objEquiv T A).symm (t₀, a)
  map a₁ a₂ :=
    { f := fun n =>
        let z₁ := (W.objEquiv T A).symm (t₀, a₁)
        let z₂ := (W.objEquiv T A).symm (t₀, a₂)
        ((W.homEquiv T A z₁ z₂ n).symm.toLinearMap).comp
          ((tensorIncl (T.hom (W.objEquiv T A z₁).1 (W.objEquiv T A z₂).1)
              (A.hom (W.objEquiv T A z₁).2 (W.objEquiv T A z₂).2) (zero_add n)).comp
            (sliceRightTmul T A t₀
              ((W.objEquiv T A).apply_symm_apply (t₀, a₁)).symm
              ((W.objEquiv T A).apply_symm_apply (t₀, a₂)).symm n))
      comm := fun n u => by
        let z₁ := (W.objEquiv T A).symm (t₀, a₁)
        let z₂ := (W.objEquiv T A).symm (t₀, a₂)
        apply (W.homEquiv T A z₁ z₂ (n + 1)).injective
        refine ((W.homEquiv T A z₁ z₂ (n + 1)).apply_symm_apply _).trans ?_
        refine Eq.trans ?_ (W.hom_d T A z₁ z₂ (zero_add n) _ _).symm
        have hdcast : ∀ (X : DGCat) {r₁ r₂ s₁ s₂ : X.Obj} (e₁ : r₁ = s₁) (e₂ : r₂ = s₂)
            (k : ℤ) (w : (X.hom r₁ r₂).V k),
            (X.hom s₁ s₂).d k (castPairHomL X e₁ e₂ k w) =
              castPairHomL X e₁ e₂ (k + 1) ((X.hom r₁ r₂).d k w) := by
          intro X _ _ _ _ e₁ e₂ _ _; subst e₁; subst e₂; rfl
        dsimp only [LinearMap.comp_apply, sliceRightTmul, LinearMap.coe_mk, AddHom.coe_mk]
        symm
        rw [hdcast, hdcast, T.d_id t₀, map_zero, TensorProduct.zero_tmul, map_zero, zero_add,
          koszulSign_zero, one_smul] }
  map_id a := by
    let z := (W.objEquiv T A).symm (t₀, a)
    apply (W.homEquiv T A z z 0).injective
    change (W.homEquiv T A z z 0) ((W.homEquiv T A z z 0).symm _) =
      (W.homEquiv T A z z 0) (((W.ten.obj T).obj A).id z)
    rw [(W.homEquiv T A z z 0).apply_symm_apply, W.hom_id]
    dsimp only [LinearMap.comp_apply, sliceRightTmul, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    have hidcast : ∀ (X : DGCat) {r s : X.Obj} (e : r = s),
        castPairHomL X e e 0 (X.id r) = X.id s := by
      intro X _ _ e; subst e; rfl
    exact congrArg₂ (TensorProduct.tmul ℂ) (hidcast T _) (hidcast A _)
  map_comp {a₁ a₂ a₃} p q g f := by
    let z₁ := (W.objEquiv T A).symm (t₀, a₁)
    let z₂ := (W.objEquiv T A).symm (t₀, a₂)
    let z₃ := (W.objEquiv T A).symm (t₀, a₃)
    apply (W.homEquiv T A z₁ z₃ (p + q)).injective
    refine ((W.homEquiv T A z₁ z₃ (p + q)).apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (W.hom_comp T A z₁ z₂ z₃ (zero_add p) (zero_add q) _ _ _ _).symm
    have hccast : ∀ (X : DGCat) {r₁ r₂ r₃ s₁ s₂ s₃ : X.Obj}
        (e₁ : r₁ = s₁) (e₂ : r₂ = s₂) (e₃ : r₃ = s₃) (k₁ k₂ : ℤ)
        (w₂ : (X.hom r₂ r₃).V k₁) (w₁ : (X.hom r₁ r₂).V k₂),
        X.comp k₁ k₂ (castPairHomL X e₂ e₃ k₁ w₂) (castPairHomL X e₁ e₂ k₂ w₁) =
          castPairHomL X e₁ e₃ (k₁ + k₂) (X.comp k₁ k₂ w₂ w₁) := by
      intro X _ _ _ _ _ _ e₁ e₂ e₃ _ _ _ _; subst e₁; subst e₂; subst e₃; rfl
    have hdccast : ∀ (X : DGCat) {r₁ r₂ s₁ s₂ : X.Obj} (e₁ : r₁ = s₁) (e₂ : r₂ = s₂)
        {k₁ k₂ : ℤ} (hk : k₁ = k₂) (w : (X.hom r₁ r₂).V k₁),
        castPairHomL X e₁ e₂ k₂ (degCast (X.hom r₁ r₂) hk w) =
          degCast (X.hom s₁ s₂) hk (castPairHomL X e₁ e₂ k₁ w) := by
      intro X _ _ _ _ e₁ e₂ _ _ hk _; subst e₁; subst e₂; cases hk; rfl
    dsimp only [LinearMap.comp_apply, sliceRightTmul, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    rw [hccast, hccast, mul_zero, koszulSign_zero, one_smul]
    have hid : T.comp 0 0 (T.id t₀) (T.id t₀) =
        degCast (T.hom t₀ t₀) (zero_add 0).symm (T.id t₀) := by
      apply degCast_injective (T.hom t₀ t₀) (zero_add 0)
      rw [T.id_comp, degCast_trans, degCast_rfl]
    rw [hid, hdccast, tensorIncl_degCast_left]

private lemma mat2_derivedInternalHom_empty (S : Type) [CommRing S] [Nontrivial S] [Algebra ℂ S] :
    IsDerivedInternalHom derivedTen
      (algDGCat (Matrix (Fin 2) (Fin 2) ℂ)) (algDGCat S) emptyDGCat := by
  let A : DGCat := algDGCat (Matrix (Fin 2) (Fin 2) ℂ)
  let B : DGCat := algDGCat S
  rcases derivedTen_isDerived with ⟨W⟩
  have hcase : ∀ C : Hqe,
      Nonempty (((derivedTen.obj C).obj (toHqe.obj A) ⟶ toHqe.obj B) ≃
        (C ⟶ toHqe.obj emptyDGCat)) := by
    intro C
    rcases (Localization.essSurj toHqe quasiEquiv).mem_essImage C with ⟨T, ⟨eT⟩⟩
    by_cases hT : IsEmpty T.Obj
    · have hTe : IsIso (toHqe.map (emptyTo T)) :=
        Localization.inverts toHqe quasiEquiv _ (emptyTo_quasiEquiv_of_isEmpty T hT)
      let isoC : toHqe.obj emptyDGCat ≅ C := asIso (toHqe.map (emptyTo T)) ≪≫ eT
      have hTA : IsEmpty ((W.ten.obj T).obj A).Obj :=
        ⟨fun z => hT.false (W.objEquiv T A z).1⟩
      have hTAe : IsIso (toHqe.map (emptyTo ((W.ten.obj T).obj A))) :=
        Localization.inverts toHqe quasiEquiv _
          (emptyTo_quasiEquiv_of_isEmpty ((W.ten.obj T).obj A) hTA)
      let isoCA : toHqe.obj emptyDGCat ≅ (derivedTen.obj C).obj (toHqe.obj A) :=
        asIso (toHqe.map (emptyTo ((W.ten.obj T).obj A))) ≪≫ (W.hqeIso T A).symm ≪≫
          ((derivedTen.mapIso eT).app (toHqe.obj A))
      have hsubL : Subsingleton ((derivedTen.obj C).obj (toHqe.obj A) ⟶ toHqe.obj B) :=
        ⟨fun g₁ g₂ => (cancel_epi isoCA.hom).mp
          ((emptyDGCat_hqe_subsingleton _).elim (isoCA.hom ≫ g₁) (isoCA.hom ≫ g₂))⟩
      have hsubR : Subsingleton (C ⟶ toHqe.obj emptyDGCat) :=
        ⟨fun g₁ g₂ => (cancel_epi isoC.hom).mp
          ((emptyDGCat_hqe_subsingleton _).elim (isoC.hom ≫ g₁) (isoC.hom ≫ g₂))⟩
      rcases emptyDGCat_hqe_nonempty (toHqe.obj B) with ⟨uB⟩
      let g₀ : (derivedTen.obj C).obj (toHqe.obj A) ⟶ toHqe.obj B := isoCA.inv ≫ uB
      let h₀ : C ⟶ toHqe.obj emptyDGCat := isoC.inv
      exact ⟨{
        toFun := fun _ => h₀
        invFun := fun _ => g₀
        left_inv := fun g => hsubL.elim g₀ g
        right_inv := fun h => hsubR.elim h₀ h }⟩
    · have hne : Nonempty T.Obj := not_isEmpty_iff.mp hT
      rcases hne with ⟨t₀⟩
      have hempL : IsEmpty ((derivedTen.obj C).obj (toHqe.obj A) ⟶ toHqe.obj B) := by
        refine ⟨fun g => ?_⟩
        let φ : toHqe.obj A ⟶ toHqe.obj B :=
          toHqe.map (rightSliceFunctor W T t₀ A) ≫ (W.hqeIso T A).inv ≫
            (derivedTen.map eT.hom).app (toHqe.obj A) ≫ g
        rcases ringHom_of_hqe_hom φ with ⟨ρ⟩
        exact (no_ringHom_matrix2_comm S).false ρ
      have hempR : IsEmpty (C ⟶ toHqe.obj emptyDGCat) := by
        refine ⟨fun h => ?_⟩
        exact (no_hqe_hom_of_nonempty_isEmpty ⟨t₀⟩ PEmpty.instIsEmpty).false (eT.hom ≫ h)
      exact ⟨@Equiv.equivOfIsEmpty _ _ hempL hempR⟩
  let eqv := fun C => Classical.choice (hcase C)
  have hsub_to_empty : ∀ C : Hqe, Subsingleton (C ⟶ toHqe.obj emptyDGCat) := by
    intro C
    refine ⟨fun h₁ h₂ => ?_⟩
    rcases (Localization.essSurj toHqe quasiEquiv).mem_essImage C with ⟨T, ⟨eT⟩⟩
    by_cases hT : IsEmpty T.Obj
    · have : IsIso (toHqe.map (emptyTo T)) :=
        Localization.inverts toHqe quasiEquiv _ (emptyTo_quasiEquiv_of_isEmpty T hT)
      let isoC : toHqe.obj emptyDGCat ≅ C := asIso (toHqe.map (emptyTo T)) ≪≫ eT
      have := emptyDGCat_hqe_subsingleton (toHqe.obj emptyDGCat)
      exact (cancel_epi isoC.hom).mp (Subsingleton.elim (isoC.hom ≫ h₁) (isoC.hom ≫ h₂))
    · exact False.elim
        ((no_hqe_hom_of_nonempty_isEmpty (not_isEmpty_iff.mp hT) PEmpty.instIsEmpty).false
          (eT.hom ≫ h₁))
  exact ⟨{
    homEquiv := eqv
    natural := fun {C₁ _} f g => (hsub_to_empty C₁).elim _ _ }⟩

/-- The `2`-dimensional commutative `ℂ`-algebra `ℂ[ε] / (ε^2)` of dual numbers. -/
private structure DualC where
  re : ℂ
  du : ℂ

private lemma dualC_ext {x y : DualC} (h₁ : x.re = y.re) (h₂ : x.du = y.du) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

private noncomputable instance instCommRingDualC : CommRing DualC where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.du + y.du⟩
  neg x := ⟨-x.re, -x.du⟩
  sub x y := ⟨x.re - y.re, x.du - y.du⟩
  mul x y := ⟨x.re * y.re, x.re * y.du + x.du * y.re⟩
  nsmul n x := ⟨n • x.re, n • x.du⟩
  zsmul n x := ⟨n • x.re, n • x.du⟩
  add_assoc _ _ _ := dualC_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := dualC_ext (zero_add _) (zero_add _)
  add_zero _ := dualC_ext (add_zero _) (add_zero _)
  add_comm _ _ := dualC_ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := dualC_ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := dualC_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := dualC_ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := dualC_ext (succ_nsmul x.re n) (succ_nsmul x.du n)
  zsmul_zero' _ := dualC_ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := dualC_ext (SubNegMonoid.zsmul_succ' n x.re) (SubNegMonoid.zsmul_succ' n x.du)
  zsmul_neg' n x := dualC_ext (SubNegMonoid.zsmul_neg' n x.re) (SubNegMonoid.zsmul_neg' n x.du)
  mul_assoc x y z := dualC_ext (mul_assoc x.re y.re z.re)
    (show (x.re * y.re) * z.du + (x.re * y.du + x.du * y.re) * z.re =
      x.re * (y.re * z.du + y.du * z.re) + x.du * (y.re * z.re) by ring)
  one_mul x := dualC_ext (one_mul x.re) (show 1 * x.du + 0 * x.re = x.du by ring)
  mul_one x := dualC_ext (mul_one x.re) (show x.re * 0 + x.du * 1 = x.du by ring)
  zero_mul x := dualC_ext (zero_mul x.re) (show 0 * x.du + 0 * x.re = 0 by ring)
  mul_zero x := dualC_ext (mul_zero x.re) (show x.re * 0 + x.du * 0 = 0 by ring)
  left_distrib x y z := dualC_ext (mul_add x.re y.re z.re)
    (show x.re * (y.du + z.du) + x.du * (y.re + z.re) =
      (x.re * y.du + x.du * y.re) + (x.re * z.du + x.du * z.re) by ring)
  right_distrib x y z := dualC_ext (add_mul x.re y.re z.re)
    (show (x.re + y.re) * z.du + (x.du + y.du) * z.re =
      (x.re * z.du + x.du * z.re) + (y.re * z.du + y.du * z.re) by ring)
  mul_comm x y := dualC_ext (mul_comm x.re y.re)
    (show x.re * y.du + x.du * y.re = y.re * x.du + y.du * x.re by ring)

private instance instNontrivialDualC : Nontrivial DualC :=
  ⟨⟨⟨1, 0⟩, ⟨0, 0⟩, fun h => one_ne_zero (congrArg DualC.re h)⟩⟩

private noncomputable instance instModuleDualC : Module ℂ DualC where
  smul c x := ⟨c * x.re, c * x.du⟩
  one_smul x := dualC_ext (one_mul x.re) (one_mul x.du)
  mul_smul a b x := dualC_ext (mul_assoc a b x.re) (mul_assoc a b x.du)
  smul_zero c := dualC_ext (mul_zero c) (mul_zero c)
  smul_add c x y := dualC_ext (mul_add c x.re y.re) (mul_add c x.du y.du)
  add_smul a b x := dualC_ext (add_mul a b x.re) (add_mul a b x.du)
  zero_smul x := dualC_ext (zero_mul x.re) (zero_mul x.du)

private noncomputable instance instAlgebraDualC : Algebra ℂ DualC :=
  Algebra.ofModule
    (fun c x y => dualC_ext (show (c * x.re) * y.re = c * (x.re * y.re) by ring)
      (show (c * x.re) * y.du + (c * x.du) * y.re = c * (x.re * y.du + x.du * y.re) by ring))
    (fun c x y => dualC_ext (show x.re * (c * y.re) = c * (x.re * y.re) by ring)
      (show x.re * (c * y.du) + x.du * (c * y.re) = c * (x.re * y.du + x.du * y.re) by ring))

private lemma not_ringEquiv_complex_dualC : ¬ Nonempty (ℂ ≃+* DualC) := by
  rintro ⟨e⟩
  let eps : DualC := ⟨0, 1⟩
  have heps_ne : eps ≠ 0 := fun h => one_ne_zero (congrArg DualC.du h)
  have heps_sq : eps * eps = 0 := dualC_ext (mul_zero 0) (by change (0 : ℂ) * 1 + 1 * 0 = 0; ring)
  have hsq : e.symm eps * e.symm eps = 0 := by
    rw [← e.symm.map_mul, heps_sq, e.symm.map_zero]
  have hzero : e.symm eps = 0 := (mul_self_eq_zero.mp hsq)
  exact heps_ne (e.symm.injective (hzero.trans e.symm.map_zero.symm))

protected theorem main_false : ¬ (type_of% @OMA.S_mo_254697.main) := by
  intro hmain
  let catA : DGCat := algDGCat (Matrix (Fin 2) (Fin 2) ℂ)
  let catB : DGCat := algDGCat ℂ
  let catC : DGCat := algDGCat DualC
  have hA_ne : ¬ HqeEquiv catA emptyDGCat := by
    rintro ⟨e⟩
    exact (no_hqe_hom_of_nonempty_isEmpty ⟨PUnit.unit⟩ PEmpty.instIsEmpty).false e.hom
  have hRHomAB : IsDerivedInternalHom derivedTen catA catB emptyDGCat :=
    mat2_derivedInternalHom_empty ℂ
  have hRHomAC : IsDerivedInternalHom derivedTen catA catC emptyDGCat :=
    mat2_derivedInternalHom_empty DualC
  have hRHomEq : HqeEquiv emptyDGCat emptyDGCat := ⟨Iso.refl _⟩
  have hBC : HqeEquiv catB catC :=
    hmain derivedTen derivedTen_isDerived catA catB catC emptyDGCat emptyDGCat
      hA_ne hRHomAB hRHomAC hRHomEq
  exact not_ringEquiv_complex_dualC (ringEquiv_of_hqeEquiv hBC)

end OMA.P_mo_254697

/-- Disproof of MathOverflow 254697: for `A = M_2(ℂ)`, `B = ℂ`, and `C = ℂ[ε] / (ε^2)` viewed as
single-object `ℂ`-dg-categories concentrated in degree `0`, `A` is not equivalent to the empty
dg-category in `Hqe`, both `RHom(A, B)` and `RHom(A, C)` are represented in `Hqe` by the empty
dg-category (so `RHom(A, B) ≃ RHom(A, C)` in `Hqe`), yet `B` and `C` are not equivalent in `Hqe`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254697.main) :=
  OMA.P_mo_254697.main_false
