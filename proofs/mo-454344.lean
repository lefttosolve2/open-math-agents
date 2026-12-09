import OMAStatements.S_mo_454344
import Mathlib

/-! ### Disproof in `D(R4)` for `R4 = F_2[x, y]/(x^2, y^2)` -/

namespace MO454344Proof

open CategoryTheory Limits MonoidalCategory CochainComplex OMA.S_mo_454344

/-! #### Section 1: The commutative ring `R4 = F_2[x, y]/(x^2, y^2)` -/

structure R4 where
  c0 : ZMod 2
  c1 : ZMod 2
  c2 : ZMod 2
  c3 : ZMod 2
  deriving DecidableEq

namespace R4

lemma ext {a b : R4} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; simp_all

instance : Zero R4 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One R4 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add R4 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
instance : Neg R4 := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
instance : Sub R4 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩
instance : Mul R4 := ⟨fun a b =>
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c2 * b.c0,
   a.c0 * b.c3 + a.c3 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1⟩⟩

@[simp] lemma zero_c0 : (0 : R4).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : R4).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : R4).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : R4).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : R4).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : R4).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : R4).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : R4).c3 = 0 := rfl
@[simp] lemma add_c0 (a b : R4) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : R4) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma add_c2 (a b : R4) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma add_c3 (a b : R4) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma neg_c0 (a : R4) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : R4) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : R4) : (-a).c2 = -a.c2 := rfl
@[simp] lemma neg_c3 (a : R4) : (-a).c3 = -a.c3 := rfl
@[simp] lemma sub_c0 (a b : R4) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : R4) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : R4) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma sub_c3 (a b : R4) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] lemma mul_c0 (a b : R4) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma mul_c1 (a b : R4) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma mul_c2 (a b : R4) : (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 := rfl
@[simp] lemma mul_c3 (a b : R4) :
    (a * b).c3 = a.c0 * b.c3 + a.c3 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1 := rfl

instance : CommRing R4 where
  add_assoc a b c := by apply R4.ext <;> simp [add_assoc]
  zero_add a := by apply R4.ext <;> simp
  add_zero a := by apply R4.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply R4.ext <;> exact neg_add_cancel _
  add_comm a b := by apply R4.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply R4.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply R4.ext <;> simp <;> ring
  one_mul a := by apply R4.ext <;> simp
  mul_one a := by apply R4.ext <;> simp
  left_distrib a b c := by apply R4.ext <;> simp <;> ring
  right_distrib a b c := by apply R4.ext <;> simp <;> ring
  zero_mul a := by apply R4.ext <;> simp
  mul_zero a := by apply R4.ext <;> simp
  mul_comm a b := by apply R4.ext <;> simp <;> ring

def toR4 : ZMod 2 →+* R4 where
  toFun s := ⟨s, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by apply R4.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply R4.ext <;> simp

instance : Algebra (ZMod 2) R4 := RingHom.toAlgebra toR4

@[simp] lemma algebraMap_c0 (s : ZMod 2) : (algebraMap (ZMod 2) R4 s).c0 = s := rfl
@[simp] lemma algebraMap_c1 (s : ZMod 2) : (algebraMap (ZMod 2) R4 s).c1 = 0 := rfl
@[simp] lemma algebraMap_c2 (s : ZMod 2) : (algebraMap (ZMod 2) R4 s).c2 = 0 := rfl
@[simp] lemma algebraMap_c3 (s : ZMod 2) : (algebraMap (ZMod 2) R4 s).c3 = 0 := rfl

def xR : R4 := ⟨0, 1, 0, 0⟩
def yR : R4 := ⟨0, 0, 1, 0⟩
def xyR : R4 := ⟨0, 0, 0, 1⟩

lemma one_add_one_eq_zero : (1 : R4) + 1 = 0 := by decide
lemma xR_mul_xyR : xR * xyR = 0 := by decide
lemma yR_mul_xyR : yR * xyR = 0 := by decide
lemma xyR_ne_zero : xyR ≠ 0 := by decide

lemma mod_add_self {M : Type*} [AddCommGroup M] [Module R4 M] (m : M) : m + m = 0 := by
  calc m + m = (1 : R4) • m + (1 : R4) • m := by simp
    _ = ((1 : R4) + 1) • m := (add_smul 1 1 m).symm
    _ = (0 : R4) • m := by rw [one_add_one_eq_zero]
    _ = 0 := zero_smul R4 m

lemma mod_neg_eq {M : Type*} [AddCommGroup M] [Module R4 M] (m : M) : -m = m :=
  neg_eq_iff_add_eq_zero.mpr (mod_add_self m)

lemma hom_neg_eq {M N : ModuleCat.{0} R4} (f : M ⟶ N) : -f = f := by
  ext x
  exact mod_neg_eq (f x)

lemma hom_add_self {M N : ModuleCat.{0} R4} (f : M ⟶ N) : f + f = 0 := by
  ext x
  exact mod_add_self (f x)

lemma ch_hom_neg_eq {K L : CochainComplex (ModuleCat.{0} R4) ℤ} (f : K ⟶ L) : -f = f := by
  apply HomologicalComplex.hom_ext
  intro n
  exact hom_neg_eq (f.f n)

lemma zsmul_negOnePow_hom {M N : ModuleCat.{0} R4} (k : ℤ) (f : M ⟶ N) :
    (k.negOnePow : ℤˣ) • f = f := by
  rcases Int.units_eq_one_or k.negOnePow with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, hom_neg_eq]

lemma unit_smul_comp {M N P : ModuleCat.{0} R4} (u : ℤˣ) (f : M ⟶ N) (g : N ⟶ P) :
    (u • f) ≫ g = f ≫ g := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, hom_neg_eq]

lemma comp_unit_smul {M N P : ModuleCat.{0} R4} (u : ℤˣ) (f : M ⟶ N) (g : N ⟶ P) :
    f ≫ (u • g) = f ≫ g := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, hom_neg_eq]

def equivFin4 : R4 ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun a i := match i with | 0 => a.c0 | 1 => a.c1 | 2 => a.c2 | 3 => a.c3
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv a := by cases a; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' s a := by
    ext i
    fin_cases i <;> simp [Algebra.smul_def]

end R4

lemma apply_comp {M N P : ModuleCat.{0} R4} (f : M ⟶ N) (g : N ⟶ P) (x : M) :
    (f ≫ g) x = g (f x) := rfl

lemma apply_id {M : ModuleCat.{0} R4} (x : M) : (𝟙 M : M ⟶ M) x = x := rfl

lemma apply_zero {M N : ModuleCat.{0} R4} (x : M) : (0 : M ⟶ N) x = 0 := rfl

lemma apply_add {M N : ModuleCat.{0} R4} (f g : M ⟶ N) (x : M) : (f + g) x = f x + g x := rfl

lemma apply_sum {M N : ModuleCat.{0} R4} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, apply_add, ih]

lemma isZero_of_id_eq_zero {C : Type*} [Category* C] [HasZeroMorphisms C] {X : C}
    (h : (𝟙 X : X ⟶ X) = 0) : IsZero X :=
  ⟨fun Y => ⟨⟨⟨0⟩, fun f => by change f = 0; rw [← Category.id_comp f, h, zero_comp]⟩⟩,
   fun Y => ⟨⟨⟨0⟩, fun f => by change f = 0; rw [← Category.comp_id f, h, comp_zero]⟩⟩⟩

/-! #### Section 2: `ZMod 2`-dimension invariant on `ModuleCat.{0} R4` -/

local instance z2Mod (M : ModuleCat.{0} R4) : Module (ZMod 2) M :=
  Module.compHom M R4.toR4

noncomputable def z2Finrank (M : ModuleCat.{0} R4) : ℕ :=
  Module.finrank (ZMod 2) M

noncomputable def moduleCatIsoToZ2Equiv {M N : ModuleCat.{0} R4} (e : M ≅ N) :
    M ≃ₗ[ZMod 2] N where
  toFun x := e.hom x
  invFun y := e.inv y
  left_inv x := by
    dsimp only
    rw [← apply_comp, e.hom_inv_id, apply_id]
  right_inv y := by
    dsimp only
    rw [← apply_comp, e.inv_hom_id, apply_id]
  map_add' x y := map_add e.hom.hom x y
  map_smul' s x := map_smul e.hom.hom (R4.toR4 s) x

lemma z2Finrank_eq_of_iso {M N : ModuleCat.{0} R4} (e : M ≅ N) :
    z2Finrank M = z2Finrank N :=
  (moduleCatIsoToZ2Equiv e).finrank_eq

lemma z2Finrank_eq_zero_of_isZero {M : ModuleCat.{0} R4} (h : IsZero M) :
    z2Finrank M = 0 := by
  have _ : Subsingleton M := by
    constructor
    intro a b
    have h0 : (𝟙 M : M ⟶ M) = 0 := h.eq_of_src _ _
    have ha : a = 0 := by rw [← apply_id a, h0, apply_zero]
    have hb : b = 0 := by rw [← apply_id b, h0, apply_zero]
    rw [ha, hb]
  exact Module.finrank_zero_of_subsingleton

lemma even_z2Finrank_biprod_self (M : ModuleCat.{0} R4) :
    Even (z2Finrank (M ⊞ M : ModuleCat.{0} R4)) := by
  let fstM : (M ⊞ M : ModuleCat.{0} R4) ⟶ M := biprod.fst
  let sndM : (M ⊞ M : ModuleCat.{0} R4) ⟶ M := biprod.snd
  let inlM : M ⟶ (M ⊞ M : ModuleCat.{0} R4) := biprod.inl
  let inrM : M ⟶ (M ⊞ M : ModuleCat.{0} R4) := biprod.inr
  let e : (M ⊞ M : ModuleCat.{0} R4) ≃ₗ[ZMod 2] (M × M) :=
    { toFun := fun x => (fstM x, sndM x)
      invFun := fun p => inlM p.1 + inrM p.2
      left_inv := fun x => by
        change (fstM ≫ inlM) x + (sndM ≫ inrM) x = x
        rw [← apply_add, biprod.total, apply_id]
      right_inv := fun p => by
        ext
        · change fstM (inlM p.1 + inrM p.2) = p.1
          rw [map_add, ← apply_comp, ← apply_comp, biprod.inl_fst, biprod.inr_fst,
            apply_id, apply_zero, add_zero]
        · change sndM (inlM p.1 + inrM p.2) = p.2
          rw [map_add, ← apply_comp, ← apply_comp, biprod.inl_snd, biprod.inr_snd,
            apply_zero, apply_id, zero_add]
      map_add' := fun x y => by ext <;> exact map_add _ x y
      map_smul' := fun s x => by
        ext
        · exact map_smul fstM.hom (R4.toR4 s) x
        · exact map_smul sndM.hom (R4.toR4 s) x }
  by_cases hM : Module.Finite (ZMod 2) M
  · rw [z2Finrank, e.finrank_eq, Module.finrank_prod]
    exact ⟨Module.finrank (ZMod 2) M, rfl⟩
  · have hMM : ¬ Module.Finite (ZMod 2) (M × M) := fun h =>
      hM (Module.Finite.of_surjective (LinearMap.fst (ZMod 2) M M) Prod.fst_surjective)
    have hB : ¬ Module.Finite (ZMod 2) (M ⊞ M : ModuleCat.{0} R4) := fun h =>
      hMM (Module.Finite.equiv e)
    rw [z2Finrank, Module.finrank_of_not_finite hB]
    exact ⟨0, rfl⟩

/-- Explicit projection `(∐ F) ⟶ F s` for a finite coproduct in a preadditive category. -/
noncomputable def sigmaProj {C : Type*} [Category* C] [Preadditive C] {m : ℕ}
    (F : Fin m → C) [HasCoproduct F] (s : Fin m) : (∐ F) ⟶ F s :=
  Sigma.desc fun r => if h : r = s then eqToHom (by rw [h]) else 0

lemma sigma_ι_proj_self {C : Type*} [Category* C] [Preadditive C] {m : ℕ}
    (F : Fin m → C) [HasCoproduct F] (s : Fin m) :
    Sigma.ι F s ≫ sigmaProj F s = 𝟙 (F s) := by
  simp [sigmaProj]

lemma sigma_ι_proj_ne {C : Type*} [Category* C] [Preadditive C] {m : ℕ}
    (F : Fin m → C) [HasCoproduct F] {r s : Fin m} (h : r ≠ s) :
    Sigma.ι F r ≫ sigmaProj F s = 0 := by
  simp [sigmaProj, h]

lemma sigma_total {C : Type*} [Category* C] [Preadditive C] {m : ℕ}
    (F : Fin m → C) [HasCoproduct F] :
    (∑ r : Fin m, sigmaProj F r ≫ Sigma.ι F r) = 𝟙 (∐ F) := by
  apply Sigma.hom_ext
  intro s
  rw [Preadditive.comp_sum, Category.comp_id]
  rw [Finset.sum_eq_single s]
  · rw [← Category.assoc, sigma_ι_proj_self, Category.id_comp]
  · intro r _ hrs
    rw [← Category.assoc, sigma_ι_proj_ne F hrs.symm, zero_comp]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- For any finite family of cochain complexes `F : Fin m → Ch`, the homology of `∐ F`
is `ZMod 2`-linearly equivalent to the product `∀ r : Fin m, (F r).homology n`. -/
noncomputable def homologySigmaEquiv {m : ℕ}
    (F : Fin m → CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R4)
      (ComplexShape.up ℤ) n).obj (∐ F)) ≃ₗ[ZMod 2]
      (∀ r : Fin m, (HomologicalComplex.homologyFunctor (ModuleCat.{0} R4)
        (ComplexShape.up ℤ) n).obj (F r)) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ) n
  refine
    { toFun := fun x r => (H.map (sigmaProj F r)) x
      invFun := fun v => ∑ r : Fin m, (H.map (Sigma.ι F r)) (v r)
      left_inv := fun x => ?_
      right_inv := fun v => ?_
      map_add' := fun x y => by ext r; exact map_add (H.map (sigmaProj F r)).hom x y
      map_smul' := fun s x => by ext r; exact map_smul (H.map (sigmaProj F r)).hom (R4.toR4 s) x }
  · have htot : (∑ r : Fin m, H.map (sigmaProj F r) ≫ H.map (Sigma.ι F r)) = 𝟙 (H.obj (∐ F)) := by
      rw [← H.map_id, ← sigma_total F, Functor.map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (H.map_comp _ _).symm
    change ∑ r : Fin m, (H.map (sigmaProj F r) ≫ H.map (Sigma.ι F r)) x = x
    rw [← apply_sum (Finset.univ) (fun r => H.map (sigmaProj F r) ≫ H.map (Sigma.ι F r)) x,
      htot, apply_id]
  · ext s
    change (H.map (sigmaProj F s)) (∑ r : Fin m, (H.map (Sigma.ι F r)) (v r)) = v s
    rw [map_sum]
    rw [Finset.sum_eq_single s]
    · rw [← apply_comp (H.map (Sigma.ι F s)) (H.map (sigmaProj F s)) (v s),
        ← H.map_comp, sigma_ι_proj_self, H.map_id, apply_id]
    · intro r _ hrs
      rw [← apply_comp (H.map (Sigma.ι F r)) (H.map (sigmaProj F s)) (v r),
        ← H.map_comp, sigma_ι_proj_ne F hrs, H.map_zero, apply_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs

lemma z2Finrank_homology_sigma_of_finite {m : ℕ}
    (F : Fin m → CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ)
    (hfin : Module.Finite (ZMod 2) ((∐ F).homology n)) :
    z2Finrank ((∐ F).homology n) = ∑ r : Fin m, z2Finrank ((F r).homology n) := by
  let e := homologySigmaEquiv F n
  have hfin' : Module.Finite (ZMod 2)
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ) n).obj (∐ F)) :=
    hfin
  have hpi : Module.Finite (ZMod 2)
      (∀ r : Fin m,
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ) n).obj (F r)) :=
    Module.Finite.equiv e
  have _ : ∀ r : Fin m, Module.Finite (ZMod 2)
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ) n).obj (F r)) :=
    fun r =>
      Module.Finite.of_surjective
        (LinearMap.proj (R := ZMod 2)
          (φ := fun r : Fin m =>
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ) n).obj
              (F r)) : Type)) r)
        (Function.surjective_eval r)
  change Module.finrank (ZMod 2)
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ) n).obj (∐ F)) = _
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  rfl

lemma homology_summand_eq_zero_of_isZero {m : ℕ}
    (F : Fin m → CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ)
    (h0 : IsZero ((∐ F).homology n)) (r : Fin m) :
    IsZero ((F r).homology n) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ) n
  have hid : (𝟙 (H.obj (F r)) : H.obj (F r) ⟶ H.obj (F r)) = 0 := by
    calc 𝟙 (H.obj (F r)) = H.map (Sigma.ι F r) ≫ H.map (sigmaProj F r) := by
          rw [← H.map_comp, sigma_ι_proj_self, H.map_id]
      _ = H.map (Sigma.ι F r) ≫ (0 : H.obj (∐ F) ⟶ H.obj (F r)) := by
          congr 1; exact h0.eq_of_src _ _
      _ = 0 := comp_zero
  exact isZero_of_id_eq_zero hid

lemma homology_iso_of_derivedEquiv {A B : CochainComplex (ModuleCat.{0} R4) ℤ}
    (h : IsDerivedEquiv A B) (n : ℤ) : Nonempty (A.homology n ≅ B.homology n) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} R4)
  rcases h with ⟨e⟩
  exact ⟨((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R4) n).symm.app A) ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{0} R4) n).mapIso e ≪≫
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R4) n).app B)⟩

/-! #### Section 3: The counterexample complex `X0` and unit map `f0 : 𝟙_ ⟶ X0` -/

def X0Obj (n : ℤ) : ModuleCat.{0} R4 :=
  if n = -1 then ModuleCat.of R4 (Fin 2 → R4)
  else if n = 0 then ModuleCat.of R4 R4
  else ModuleCat.of R4 PUnit

def X0Diff : (Fin 2 → R4) →ₗ[R4] R4 where
  toFun v := R4.xR * v 0 + R4.yR * v 1
  map_add' u v := by simp [mul_add]; ring
  map_smul' r v := by simp [smul_eq_mul]; ring

noncomputable def X0 : CochainComplex (ModuleCat.{0} R4) ℤ where
  X := X0Obj
  d i j :=
    if hi : i = -1 then
      if hj : j = 0 then
        (eqToIso (by rw [hi]; rfl : X0Obj i = ModuleCat.of R4 (Fin 2 → R4))).hom ≫
          ModuleCat.ofHom X0Diff ≫
          (eqToIso (by rw [hj]; rfl : X0Obj j = ModuleCat.of R4 R4)).inv
      else 0
    else 0
  shape i j h := by
    have h' : i + 1 ≠ j := h
    split_ifs with hi hj
    · omega
    · rfl
    · rfl
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    by_cases hi : i = -1
    · have hj : j = 0 := by omega
      have hk : k = 1 := by omega
      subst hi; subst hj; subst hk
      simp
    · simp [hi]

lemma X0_X_neg_one : X0.X (-1) = ModuleCat.of R4 (Fin 2 → R4) := rfl
lemma X0_X_zero : X0.X 0 = ModuleCat.of R4 R4 := rfl

lemma X0_d_neg_one_zero : X0.d (-1) 0 = ModuleCat.ofHom X0Diff := by
  change (eqToIso rfl).hom ≫ ModuleCat.ofHom X0Diff ≫ (eqToIso rfl).inv = ModuleCat.ofHom X0Diff
  simp

lemma X0_d_eq_zero {i j : ℤ} (h : i ≠ -1 ∨ j ≠ 0) : X0.d i j = 0 := by
  dsimp [X0]
  split_ifs
  · omega
  · rfl
  · rfl

lemma X0_X_isZero {n : ℤ} (h1 : n ≠ -1) (h0 : n ≠ 0) : IsZero (X0.X n) := by
  change IsZero (X0Obj n)
  dsimp [X0Obj]
  rw [if_neg h1, if_neg h0]
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R4 PUnit)

def punitIsoFin0 : ModuleCat.of R4 PUnit ≅ ModuleCat.of R4 (Fin 0 → R4) where
  hom := 0
  inv := 0
  hom_inv_id := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun (x : PUnit) => Subsingleton.elim _ _
  inv_hom_id := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun (v : Fin 0 → R4) => funext fun i => Fin.elim0 i

lemma isBoundedFiniteFree_X0 : IsBoundedFiniteFree X0 := by
  refine ⟨⟨-1, 0, fun n hn => X0_X_isZero (by omega) (by omega)⟩, fun n => ?_⟩
  by_cases h1 : n = -1
  · subst h1
    exact ⟨2, ⟨Iso.refl _⟩⟩
  · by_cases h0 : n = 0
    · subst h0
      exact ⟨1, ⟨(LinearEquiv.funUnique (Fin 1) R4 R4).symm.toModuleIso⟩⟩
    · refine ⟨0, ⟨eqToIso (by change X0Obj n = _; dsimp [X0Obj]; rw [if_neg h1, if_neg h0]) ≪≫
        punitIsoFin0⟩⟩

lemma unit_d_eq_zero (i j : ℤ) :
    (𝟙_ (CochainComplex (ModuleCat.{0} R4) ℤ)).d i j = 0 :=
  HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} R4)) i j

noncomputable def f0 : 𝟙_ (CochainComplex (ModuleCat.{0} R4) ℤ) ⟶ X0 where
  f n :=
    if hn : n = 0 then
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (𝟙_ (ModuleCat.{0} R4)) n hn).hom ≫
        (eqToIso (by rw [hn]; exact X0_X_zero : X0.X n = ModuleCat.of R4 R4)).inv
    else 0
  comm' i j _ := by
    rw [unit_d_eq_zero, zero_comp]
    by_cases hi : i = 0
    · subst hi
      rw [dif_pos rfl, X0_d_eq_zero (Or.inl (by omega)), comp_zero]
    · rw [dif_neg hi, zero_comp]

lemma f0_f_zero :
    f0.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} R4))).hom := by
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} R4))).hom ≫
    eqToHom rfl = _
  rw [eqToHom_refl, Category.comp_id]

/-! #### Section 4: Concrete tensoring `- ⊗ X0` and its exact sequence -/

noncomputable def tensorX0 (L : CochainComplex (ModuleCat.{0} R4) ℤ) :
    CochainComplex (ModuleCat.{0} R4) ℤ where
  X n := ModuleCat.of R4 (L.X (n + 1) × L.X (n + 1) × L.X n)
  d i j :=
    if hij : i + 1 = j then
      ModuleCat.ofHom
        ({ toFun := fun p =>
            (L.d (i + 1) (j + 1) p.1,
             L.d (i + 1) (j + 1) p.2.1,
             R4.xR • ((eqToHom (congrArg L.X hij)) p.1) +
               R4.yR • ((eqToHom (congrArg L.X hij)) p.2.1) +
               L.d i j p.2.2)
           map_add' := fun p q => by
             ext
             · exact map_add (L.d (i + 1) (j + 1)).hom p.1 q.1
             · exact map_add (L.d (i + 1) (j + 1)).hom p.2.1 q.2.1
             · simp only [Prod.snd_add, Prod.fst_add, map_add, smul_add]
               abel
           map_smul' := fun r p => by
             ext
             · exact map_smul (L.d (i + 1) (j + 1)).hom r p.1
             · exact map_smul (L.d (i + 1) (j + 1)).hom r p.2.1
             · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply, smul_add,
                 smul_smul, mul_comm r] } :
          (L.X (i + 1) × L.X (i + 1) × L.X i) →ₗ[R4] (L.X (j + 1) × L.X (j + 1) × L.X j))
    else 0
  shape i j h := by
    have h' : i + 1 ≠ j := h
    rw [dif_neg h']
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    subst hij'; subst hjk'
    rw [dif_pos rfl, dif_pos rfl]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun p => ?_
    have hd1 : L.d (i + 1 + 1) (i + 1 + 1 + 1) (L.d (i + 1) (i + 1 + 1) p.1) = 0 := by
      rw [← apply_comp, L.d_comp_d, apply_zero]
    have hd2 : L.d (i + 1 + 1) (i + 1 + 1 + 1) (L.d (i + 1) (i + 1 + 1) p.2.1) = 0 := by
      rw [← apply_comp, L.d_comp_d, apply_zero]
    have hd3 : L.d (i + 1) (i + 1 + 1) (L.d i (i + 1) p.2.2) = 0 := by
      rw [← apply_comp, L.d_comp_d, apply_zero]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.coe_mk,
      AddHom.coe_mk, ModuleCat.hom_zero, LinearMap.zero_apply, eqToHom_refl, ModuleCat.hom_id,
      LinearMap.id_apply, Prod.mk_eq_zero, hd1, hd2, true_and]
    simp only [map_add, map_smul, hd3, add_zero]
    exact R4.mod_add_self _

lemma tensorX0_d_succ_apply (L : CochainComplex (ModuleCat.{0} R4) ℤ) (i : ℤ)
    (p : L.X (i + 1) × L.X (i + 1) × L.X i) :
    (tensorX0 L).d i (i + 1) p =
      (L.d (i + 1) (i + 1 + 1) p.1,
       L.d (i + 1) (i + 1 + 1) p.2.1,
       R4.xR • p.1 + R4.yR • p.2.1 + L.d i (i + 1) p.2.2) := by
  have hd : (tensorX0 L).d i (i + 1) =
      ModuleCat.ofHom
        ({ toFun := fun q =>
            (L.d (i + 1) (i + 1 + 1) q.1,
             L.d (i + 1) (i + 1 + 1) q.2.1,
             R4.xR • q.1 + R4.yR • q.2.1 + L.d i (i + 1) q.2.2)
           map_add' := fun a b => by
             ext
             · exact map_add (L.d (i + 1) (i + 1 + 1)).hom a.1 b.1
             · exact map_add (L.d (i + 1) (i + 1 + 1)).hom a.2.1 b.2.1
             · simp only [Prod.snd_add, Prod.fst_add, smul_add, map_add]; abel
           map_smul' := fun r a => by
             ext
             · exact map_smul (L.d (i + 1) (i + 1 + 1)).hom r a.1
             · exact map_smul (L.d (i + 1) (i + 1 + 1)).hom r a.2.1
             · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply, smul_add,
                 smul_smul, mul_comm r] } :
          (L.X (i + 1) × L.X (i + 1) × L.X i) →ₗ[R4]
            (L.X (i + 1 + 1) × L.X (i + 1 + 1) × L.X (i + 1))) := by
    dsimp [tensorX0]
    rw [dif_pos rfl]
  rw [hd]
  rfl

noncomputable def tensorX0Map {L₁ L₂ : CochainComplex (ModuleCat.{0} R4) ℤ} (g : L₁ ⟶ L₂) :
    tensorX0 L₁ ⟶ tensorX0 L₂ where
  f n := ModuleCat.ofHom
    ({ toFun := fun p => (g.f (n + 1) p.1, g.f (n + 1) p.2.1, g.f n p.2.2)
       map_add' := fun p q => by ext <;> simp
       map_smul' := fun r p => by ext <;> simp } :
      (L₁.X (n + 1) × L₁.X (n + 1) × L₁.X n) →ₗ[R4] (L₂.X (n + 1) × L₂.X (n + 1) × L₂.X n))
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst hij'
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun p => ?_
    let p' : L₁.X (i + 1) × L₁.X (i + 1) × L₁.X i := p
    have c1 : L₂.d (i + 1) (i + 1 + 1) (g.f (i + 1) p'.1) =
        g.f (i + 1 + 1) (L₁.d (i + 1) (i + 1 + 1) p'.1) := by
      rw [← apply_comp, ← apply_comp, g.comm]
    have c2 : L₂.d (i + 1) (i + 1 + 1) (g.f (i + 1) p'.2.1) =
        g.f (i + 1 + 1) (L₁.d (i + 1) (i + 1 + 1) p'.2.1) := by
      rw [← apply_comp, ← apply_comp, g.comm]
    have c3 : L₂.d i (i + 1) (g.f i p'.2.2) = g.f (i + 1) (L₁.d i (i + 1) p'.2.2) := by
      rw [← apply_comp, ← apply_comp, g.comm]
    have hL1 : (tensorX0 L₁).d i (i + 1) p' =
        (L₁.d (i + 1) (i + 1 + 1) p'.1, L₁.d (i + 1) (i + 1 + 1) p'.2.1,
         R4.xR • p'.1 + R4.yR • p'.2.1 + L₁.d i (i + 1) p'.2.2) :=
      tensorX0_d_succ_apply L₁ i p'
    have hL2 : (tensorX0 L₂).d i (i + 1) (g.f (i + 1) p'.1, g.f (i + 1) p'.2.1, g.f i p'.2.2) =
        (L₂.d (i + 1) (i + 1 + 1) (g.f (i + 1) p'.1),
         L₂.d (i + 1) (i + 1 + 1) (g.f (i + 1) p'.2.1),
         R4.xR • g.f (i + 1) p'.1 + R4.yR • g.f (i + 1) p'.2.1 + L₂.d i (i + 1) (g.f i p'.2.2)) :=
      tensorX0_d_succ_apply L₂ i (g.f (i + 1) p'.1, g.f (i + 1) p'.2.1, g.f i p'.2.2)
    change (tensorX0 L₂).d i (i + 1) (g.f (i + 1) p'.1, g.f (i + 1) p'.2.1, g.f i p'.2.2) =
      (g.f (i + 1 + 1) ((tensorX0 L₁).d i (i + 1) p').1,
        g.f (i + 1 + 1) ((tensorX0 L₁).d i (i + 1) p').2.1,
        g.f (i + 1) ((tensorX0 L₁).d i (i + 1) p').2.2)
    rw [hL1, hL2]
    dsimp only
    rw [c1, c2, c3, map_add, map_add, map_smul, map_smul]

/-- Bilinear lift `L.X (n + 1) ⊗ (Fin 2 → R4) ⟶ (tensorX0 L).X n`. -/
noncomputable def tensorX0HomNeg1 (L : CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ) :
    L.X (n + 1) ⊗ X0.X (-1) ⟶ (tensorX0 L).X n :=
  ModuleCat.ofHom
    (TensorProduct.lift
      ({ toFun := fun (l : L.X (n + 1)) =>
          ({ toFun := fun (v : Fin 2 → R4) => (v 0 • l, v 1 • l, (0 : L.X n))
             map_add' := fun u v => by
               ext
               · exact add_smul (u 0) (v 0) l
               · exact add_smul (u 1) (v 1) l
               · simp
             map_smul' := fun r v => by
               ext
               · change (r * v 0) • l = r • (v 0 • l); rw [mul_smul]
               · change (r * v 1) • l = r • (v 1 • l); rw [mul_smul]
               · simp } : (Fin 2 → R4) →ₗ[R4] (L.X (n + 1) × L.X (n + 1) × L.X n))
         map_add' := fun l₁ l₂ => LinearMap.ext fun v => by
           ext
           · exact smul_add (v 0) l₁ l₂
           · exact smul_add (v 1) l₁ l₂
           · simp
         map_smul' := fun r l => LinearMap.ext fun v => by
           ext
           · change v 0 • (r • l) = r • (v 0 • l); rw [smul_comm]
           · change v 1 • (r • l) = r • (v 1 • l); rw [smul_comm]
           · simp } :
        (L.X (n + 1) : Type) →ₗ[R4]
          ((Fin 2 → R4) →ₗ[R4] (L.X (n + 1) × L.X (n + 1) × L.X n))))

/-- Bilinear lift `L.X n ⊗ R4 ⟶ (tensorX0 L).X n`. -/
noncomputable def tensorX0HomZero (L : CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ) :
    L.X n ⊗ X0.X 0 ⟶ (tensorX0 L).X n :=
  ModuleCat.ofHom
    (TensorProduct.lift
      ({ toFun := fun (l : L.X n) =>
          ({ toFun := fun (r : R4) => ((0 : L.X (n + 1)), (0 : L.X (n + 1)), r • l)
             map_add' := fun r₁ r₂ => by
               ext
               · simp
               · simp
               · exact add_smul r₁ r₂ l
             map_smul' := fun s r => by
               ext
               · simp
               · simp
               · change (s * r) • l = s • (r • l); rw [mul_smul] } :
            R4 →ₗ[R4] (L.X (n + 1) × L.X (n + 1) × L.X n))
         map_add' := fun l₁ l₂ => LinearMap.ext fun r => by
           ext
           · simp
           · simp
           · exact smul_add r l₁ l₂
         map_smul' := fun s l => LinearMap.ext fun r => by
           ext
           · simp
           · simp
           · change r • (s • l) = s • (r • l); rw [smul_comm] } :
        (L.X n : Type) →ₗ[R4] (R4 →ₗ[R4] (L.X (n + 1) × L.X (n + 1) × L.X n))))

noncomputable def tensorX0XComp (L : CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ)
    (i₁ i₂ : ℤ) (h : i₁ + i₂ = n) : L.X i₁ ⊗ X0.X i₂ ⟶ (tensorX0 L).X n :=
  if h1 : i₂ = -1 then
    (eqToHom (congrArg L.X (by omega : i₁ = n + 1)) ⊗ₘ eqToHom (congrArg X0.X h1)) ≫
      tensorX0HomNeg1 L n
  else if h0 : i₂ = 0 then
    (eqToHom (congrArg L.X (by omega : i₁ = n)) ⊗ₘ eqToHom (congrArg X0.X h0)) ≫
      tensorX0HomZero L n
  else 0

noncomputable def tensorX0XIsoHom (L : CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ) :
    (L ⊗ X0).X n ⟶ (tensorX0 L).X n :=
  HomologicalComplex.mapBifunctorDesc (tensorX0XComp L n)

def e0X0 : X0.X (-1) := (![1, 0] : Fin 2 → R4)
def e1X0 : X0.X (-1) := (![0, 1] : Fin 2 → R4)
def u0X0 : X0.X 0 := (1 : R4)

noncomputable def tensorX0XIsoInv (L : CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ) :
    (tensorX0 L).X n ⟶ (L ⊗ X0).X n :=
  ModuleCat.ofHom
    ({ toFun := fun p =>
        HomologicalComplex.ιTensorObj L X0 (n + 1) (-1) n (by omega)
          (p.1 ⊗ₜ[R4] e0X0 + p.2.1 ⊗ₜ[R4] e1X0) +
        HomologicalComplex.ιTensorObj L X0 n 0 n (by omega)
          (p.2.2 ⊗ₜ[R4] u0X0)
       map_add' := fun p q => by
         change HomologicalComplex.ιTensorObj L X0 (n + 1) (-1) n (by omega)
             ((p.1 + q.1) ⊗ₜ[R4] e0X0 + (p.2.1 + q.2.1) ⊗ₜ[R4] e1X0) +
           HomologicalComplex.ιTensorObj L X0 n 0 n (by omega) ((p.2.2 + q.2.2) ⊗ₜ[R4] u0X0) = _
         rw [TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.add_tmul]
         rw [show p.1 ⊗ₜ[R4] e0X0 + q.1 ⊗ₜ[R4] e0X0 + (p.2.1 ⊗ₜ[R4] e1X0 + q.2.1 ⊗ₜ[R4] e1X0) =
             (p.1 ⊗ₜ[R4] e0X0 + p.2.1 ⊗ₜ[R4] e1X0) + (q.1 ⊗ₜ[R4] e0X0 + q.2.1 ⊗ₜ[R4] e1X0) by abel]
         simp only [map_add]
         abel
       map_smul' := fun r p => by
         change HomologicalComplex.ιTensorObj L X0 (n + 1) (-1) n (by omega)
             ((r • p.1) ⊗ₜ[R4] e0X0 + (r • p.2.1) ⊗ₜ[R4] e1X0) +
           HomologicalComplex.ιTensorObj L X0 n 0 n (by omega) ((r • p.2.2) ⊗ₜ[R4] u0X0) =
           r • (HomologicalComplex.ιTensorObj L X0 (n + 1) (-1) n (by omega)
             (p.1 ⊗ₜ[R4] e0X0 + p.2.1 ⊗ₜ[R4] e1X0) +
             HomologicalComplex.ιTensorObj L X0 n 0 n (by omega) (p.2.2 ⊗ₜ[R4] u0X0))
         rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
           ← smul_add, map_smul, map_smul, ← smul_add] } :
      (L.X (n + 1) × L.X (n + 1) × L.X n) →ₗ[R4] ((L ⊗ X0).X n : Type))

lemma tensorX0XIsoHom_ι_neg1 (L : CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ) :
    HomologicalComplex.ιTensorObj L X0 (n + 1) (-1) n (by omega) ≫ tensorX0XIsoHom L n =
      tensorX0HomNeg1 L n := by
  dsimp [tensorX0XIsoHom]
  rw [HomologicalComplex.ι_mapBifunctorDesc]
  dsimp [tensorX0XComp]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

lemma tensorX0XIsoHom_ι_zero (L : CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ) :
    HomologicalComplex.ιTensorObj L X0 n 0 n (by omega) ≫ tensorX0XIsoHom L n =
      tensorX0HomZero L n := by
  dsimp [tensorX0XIsoHom]
  rw [HomologicalComplex.ι_mapBifunctorDesc]
  dsimp [tensorX0XComp]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Componentwise isomorphism `(L ⊗ X0).X n ≅ (tensorX0 L).X n`. -/
noncomputable def tensorX0XIso (L : CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ) :
    (L ⊗ X0).X n ≅ (tensorX0 L).X n where
  hom := tensorX0XIsoHom L n
  inv := tensorX0XIsoInv L n
  hom_inv_id := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i₁ i₂ hi
    have hi' : i₁ + i₂ = n := hi
    change HomologicalComplex.ιTensorObj L X0 i₁ i₂ n hi ≫
        tensorX0XIsoHom L n ≫ tensorX0XIsoInv L n =
      HomologicalComplex.ιTensorObj L X0 i₁ i₂ n hi ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc]
    by_cases h1 : i₂ = -1
    · subst h1
      have hp1 : i₁ = n + 1 := by omega
      subst hp1
      rw [tensorX0XIsoHom_ι_neg1]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro l (v : Fin 2 → R4)
      change tensorX0XIsoInv L n (v 0 • l, v 1 • l, 0) =
        HomologicalComplex.ιTensorObj L X0 (n + 1) (-1) n hi (l ⊗ₜ[R4] v)
      change HomologicalComplex.ιTensorObj L X0 (n + 1) (-1) n (by omega)
          ((v 0 • l) ⊗ₜ[R4] e0X0 + (v 1 • l) ⊗ₜ[R4] e1X0) +
        HomologicalComplex.ιTensorObj L X0 n 0 n (by omega) ((0 : L.X n) ⊗ₜ[R4] u0X0) = _
      rw [TensorProduct.zero_tmul, map_zero, add_zero]
      congr 1
      have hv : v = v 0 • (![1, 0] : Fin 2 → R4) + v 1 • (![0, 1] : Fin 2 → R4) := by
        funext i; fin_cases i <;> simp
      change (v 0 • l) ⊗ₜ[R4] (![1, 0] : Fin 2 → R4) + (v 1 • l) ⊗ₜ[R4] (![0, 1] : Fin 2 → R4) =
        l ⊗ₜ[R4] v
      conv_rhs => rw [hv]
      rw [TensorProduct.tmul_add (R := R4), TensorProduct.smul_tmul (R := R4),
        TensorProduct.smul_tmul (R := R4)]
    · by_cases h0 : i₂ = 0
      · subst h0
        have hp1 : i₁ = n := by omega
        subst hp1
        rw [tensorX0XIsoHom_ι_zero]
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro l (v : R4)
        change HomologicalComplex.ιTensorObj L X0 (i₁ + 1) (-1) i₁ (by omega)
            ((0 : L.X (i₁ + 1)) ⊗ₜ[R4] e0X0 + (0 : L.X (i₁ + 1)) ⊗ₜ[R4] e1X0) +
          HomologicalComplex.ιTensorObj L X0 i₁ 0 i₁ (by omega) ((v • l) ⊗ₜ[R4] u0X0) =
          HomologicalComplex.ιTensorObj L X0 i₁ 0 i₁ hi (l ⊗ₜ[R4] v)
        rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero, map_zero, zero_add]
        congr 1
        change (v • l) ⊗ₜ[R4] (1 : R4) = l ⊗ₜ[R4] v
        rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      · dsimp [tensorX0XIsoHom]
        rw [HomologicalComplex.ι_mapBifunctorDesc]
        dsimp [tensorX0XComp]
        rw [dif_neg h1, dif_neg h0, zero_comp]
        have hz : IsZero (L.X i₁ ⊗ X0.X i₂) :=
          ((curriedTensor (ModuleCat.{0} R4)).obj (L.X i₁)).map_isZero (X0_X_isZero h1 h0)
        exact hz.eq_of_src _ _
  inv_hom_id := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun p => ?_
    change tensorX0XIsoHom L n
      (HomologicalComplex.ιTensorObj L X0 (n + 1) (-1) n (by omega)
          (p.1 ⊗ₜ[R4] e0X0 + p.2.1 ⊗ₜ[R4] e1X0) +
        HomologicalComplex.ιTensorObj L X0 n 0 n (by omega) (p.2.2 ⊗ₜ[R4] u0X0)) = p
    rw [map_add, ← apply_comp (HomologicalComplex.ιTensorObj L X0 (n + 1) (-1) n (by omega))
        (tensorX0XIsoHom L n),
      ← apply_comp (HomologicalComplex.ιTensorObj L X0 n 0 n (by omega)) (tensorX0XIsoHom L n),
      tensorX0XIsoHom_ι_neg1, tensorX0XIsoHom_ι_zero]
    rw [map_add]
    change ((![1, 0] : Fin 2 → R4) 0 • p.1, (![1, 0] : Fin 2 → R4) 1 • p.1, (0 : L.X n)) +
        ((![0, 1] : Fin 2 → R4) 0 • p.2.1, (![0, 1] : Fin 2 → R4) 1 • p.2.1, (0 : L.X n)) +
        ((0 : L.X (n + 1)), (0 : L.X (n + 1)), (1 : R4) • p.2.2) = p
    rcases p with ⟨p1, p2, p3⟩
    simp

/-- Full cochain complex isomorphism `L ⊗ X0 ≅ tensorX0 L`. -/
noncomputable def tensorX0Iso (L : CochainComplex (ModuleCat.{0} R4) ℤ) :
    L ⊗ X0 ≅ tensorX0 L :=
  HomologicalComplex.Hom.isoOfComponents (tensorX0XIso L) fun i j hij => by
    have hij' : i + 1 = j := hij
    subst hij'
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i₁ i₂ hi
    have hi' : i₁ + i₂ = i := hi
    change HomologicalComplex.ιTensorObj L X0 i₁ i₂ i hi ≫ tensorX0XIsoHom L i ≫
        (tensorX0 L).d i (i + 1) =
      HomologicalComplex.ιTensorObj L X0 i₁ i₂ i hi ≫
        (HomologicalComplex.mapBifunctor L X0 (curriedTensor (ModuleCat.{0} R4))
          (ComplexShape.up ℤ)).d i (i + 1) ≫
        tensorX0XIsoHom L (i + 1)
    symm
    by_cases h1 : i₂ = -1
    · subst h1
      have hp1 : i₁ = i + 1 := by omega
      subst hp1
      rw [← Category.assoc (HomologicalComplex.ιTensorObj _ _ _ _ _ _),
        HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
        HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
        Preadditive.add_comp]
      rw [HomologicalComplex.mapBifunctor.d₁_eq L X0 (curriedTensor _) (ComplexShape.up ℤ)
        (show (ComplexShape.up ℤ).Rel (i + 1) (i + 1 + 1) from rfl) (-1) (i + 1)
        (by change i + 1 + 1 + -1 = i + 1; omega)]
      rw [HomologicalComplex.mapBifunctor.d₂_eq L X0 (curriedTensor _) (ComplexShape.up ℤ)
        (i + 1) (show (ComplexShape.up ℤ).Rel (-1) 0 from by change (-1 : ℤ) + 1 = 0; omega) (i + 1)
        (by change i + 1 + 0 = i + 1; omega)]
      simp only [R4.unit_smul_comp, Category.assoc,
        tensorX0XIsoHom_ι_neg1, tensorX0XIsoHom_ι_zero, X0_d_neg_one_zero]
      rw [← Category.assoc, tensorX0XIsoHom_ι_neg1]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro l (v : Fin 2 → R4)
      have hdx := tensorX0_d_succ_apply L i (v 0 • l, v 1 • l, 0)
      change (v 0 • L.d (i + 1) (i + 1 + 1) l, v 1 • L.d (i + 1) (i + 1 + 1) l, 0) +
        (0, 0, (R4.xR * v 0 + R4.yR * v 1) • l) =
        (tensorX0 L).d i (i + 1) (v 0 • l, v 1 • l, 0)
      rw [hdx]
      simp [map_smul, add_smul, mul_smul]
      exact Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))
    · by_cases h0 : i₂ = 0
      · subst h0
        have hp1 : i₁ = i := by omega
        subst hp1
        rw [← Category.assoc (HomologicalComplex.ιTensorObj _ _ _ _ _ _),
          HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
          HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
          Preadditive.add_comp]
        rw [HomologicalComplex.mapBifunctor.d₁_eq L X0 (curriedTensor _) (ComplexShape.up ℤ)
          (show (ComplexShape.up ℤ).Rel i₁ (i₁ + 1) from rfl) 0 (i₁ + 1)
          (by change i₁ + 1 + 0 = i₁ + 1; omega)]
        rw [HomologicalComplex.mapBifunctor.d₂_eq L X0 (curriedTensor _) (ComplexShape.up ℤ)
          i₁ (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (i₁ + 1)
          (by change i₁ + 1 = i₁ + 1; omega)]
        rw [X0_d_eq_zero (Or.inl (by omega))]
        simp only [R4.unit_smul_comp,
          CategoryTheory.Functor.map_zero, zero_comp, add_zero, Category.assoc,
          tensorX0XIsoHom_ι_zero]
        rw [← Category.assoc, tensorX0XIsoHom_ι_zero]
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro l (r : R4)
        have hdx := tensorX0_d_succ_apply L i₁ (0, 0, r • l)
        change (0, 0, r • L.d i₁ (i₁ + 1) l) =
          (tensorX0 L).d i₁ (i₁ + 1) (0, 0, r • l)
        rw [hdx]
        simp [map_smul]
      · have hz : IsZero (L.X i₁ ⊗ X0.X i₂) :=
          ((curriedTensor (ModuleCat.{0} R4)).obj (L.X i₁)).map_isZero (X0_X_isZero h1 h0)
        exact hz.eq_of_src _ _

lemma tensorX0Iso_naturality {L₁ L₂ : CochainComplex (ModuleCat.{0} R4) ℤ} (g : L₁ ⟶ L₂) :
    (g ⊗ₘ 𝟙 X0) ≫ (tensorX0Iso L₂).hom = (tensorX0Iso L₁).hom ≫ tensorX0Map g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ hi
  have hi' : i₁ + i₂ = n := hi
  change HomologicalComplex.ιMapBifunctor L₁ X0 (curriedTensor (ModuleCat.{0} R4))
      (ComplexShape.up ℤ) i₁ i₂ n hi ≫
      (HomologicalComplex.mapBifunctorMap g (𝟙 X0) (curriedTensor (ModuleCat.{0} R4))
        (ComplexShape.up ℤ)).f n ≫
      tensorX0XIsoHom L₂ n =
    HomologicalComplex.ιTensorObj L₁ X0 i₁ i₂ n hi ≫ tensorX0XIsoHom L₁ n ≫
      (tensorX0Map g).f n
  by_cases h1 : i₂ = -1
  · subst h1
    have hp1 : i₁ = n + 1 := by omega
    subst hp1
    rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.id_f,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      tensorX0XIsoHom_ι_neg1, ← Category.assoc, tensorX0XIsoHom_ι_neg1]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro l (v : Fin 2 → R4)
    change (v 0 • g.f (n + 1) l, v 1 • g.f (n + 1) l, 0) =
      (g.f (n + 1) (v 0 • l), g.f (n + 1) (v 1 • l), g.f n 0)
    simp [map_smul]
  · by_cases h0 : i₂ = 0
    · subst h0
      have hp1 : i₁ = n := by omega
      subst hp1
      rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.id_f,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
        tensorX0XIsoHom_ι_zero, ← Category.assoc, tensorX0XIsoHom_ι_zero]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro l (r : R4)
      change (0, 0, r • g.f i₁ l) =
        (g.f (i₁ + 1) 0, g.f (i₁ + 1) 0, g.f i₁ (r • l))
      simp [map_smul]
    · have hz : IsZero (L₁.X i₁ ⊗ X0.X i₂) :=
        ((curriedTensor (ModuleCat.{0} R4)).obj (L₁.X i₁)).map_isZero (X0_X_isZero h1 h0)
      exact hz.eq_of_src _ _

/-! #### Section 5: Exactness of `tensorX0`, `Y0 ≃ₕ S1 ⊞ S1`, and `tensorHomotopyLeft` -/

noncomputable def shift1 (L : CochainComplex (ModuleCat.{0} R4) ℤ) :
    CochainComplex (ModuleCat.{0} R4) ℤ where
  X n := L.X (n + 1)
  d i j := L.d (i + 1) (j + 1)
  shape i j h := L.shape (i + 1) (j + 1) (by
    change i + 1 ≠ j at h
    change i + 1 + 1 ≠ j + 1
    omega)
  d_comp_d' i j k _ _ := L.d_comp_d (i + 1) (j + 1) (k + 1)

noncomputable def shift1Map {L₁ L₂ : CochainComplex (ModuleCat.{0} R4) ℤ} (g : L₁ ⟶ L₂) :
    shift1 L₁ ⟶ shift1 L₂ where
  f n := g.f (n + 1)
  comm' i j _ := g.comm (i + 1) (j + 1)

lemma quasiIso_shift1Map {L₁ L₂ : CochainComplex (ModuleCat.{0} R4) ℤ} (g : L₁ ⟶ L₂)
    [QuasiIso g] : QuasiIso (shift1Map g) := by
  refine ⟨fun n => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
  have hq : ShortComplex.QuasiIso
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R4) (ComplexShape.up ℤ)
        (m + 1) (m + 1 + 1) (m + 1 + 1 + 1)).map g) :=
    (quasiIsoAt_iff' g (m + 1) (m + 1 + 1) (m + 1 + 1 + 1)
      ((ComplexShape.up ℤ).prev_eq' rfl) ((ComplexShape.up ℤ).next_eq' rfl)).mp inferInstance
  rw [quasiIsoAt_iff' (shift1Map g) m (m + 1) (m + 1 + 1)
    ((ComplexShape.up ℤ).prev_eq' rfl) ((ComplexShape.up ℤ).next_eq' rfl)]
  exact hq

lemma quasiIso_biprod_map {A₁ A₂ B₁ B₂ : CochainComplex (ModuleCat.{0} R4) ℤ}
    (g₁ : A₁ ⟶ A₂) (g₂ : B₁ ⟶ B₂) [QuasiIso g₁] [QuasiIso g₂] :
    QuasiIso (biprod.map g₁ g₂) := by
  refine ⟨fun n => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ) n
  have _ : IsIso (H.map g₁) :=
    (quasiIsoAt_iff_isIso_homologyMap g₁ n).mp inferInstance
  have _ : IsIso (H.map g₂) :=
    (quasiIsoAt_iff_isIso_homologyMap g₂ n).mp inferInstance
  let invH : H.obj (A₂ ⊞ B₂) ⟶ H.obj (A₁ ⊞ B₁) :=
    H.map (biprod.fst : A₂ ⊞ B₂ ⟶ A₂) ≫ inv (H.map g₁) ≫ H.map (biprod.inl : A₁ ⟶ A₁ ⊞ B₁) +
    H.map (biprod.snd : A₂ ⊞ B₂ ⟶ B₂) ≫ inv (H.map g₂) ≫ H.map (biprod.inr : B₁ ⟶ A₁ ⊞ B₁)
  refine ⟨⟨invH, ?_, ?_⟩⟩
  · change H.map (biprod.map g₁ g₂) ≫ invH = 𝟙 (H.obj (A₁ ⊞ B₁))
    dsimp [invH]
    rw [Preadditive.comp_add]
    have h1 : H.map (biprod.map g₁ g₂) ≫ H.map (biprod.fst : A₂ ⊞ B₂ ⟶ A₂) ≫
        inv (H.map g₁) ≫ H.map (biprod.inl : A₁ ⟶ A₁ ⊞ B₁) =
        H.map ((biprod.fst : A₁ ⊞ B₁ ⟶ A₁) ≫ (biprod.inl : A₁ ⟶ A₁ ⊞ B₁)) := by
      rw [← Category.assoc, ← H.map_comp, biprod.map_fst, H.map_comp, Category.assoc,
        IsIso.hom_inv_id_assoc, ← H.map_comp]
    have h2 : H.map (biprod.map g₁ g₂) ≫ H.map (biprod.snd : A₂ ⊞ B₂ ⟶ B₂) ≫
        inv (H.map g₂) ≫ H.map (biprod.inr : B₁ ⟶ A₁ ⊞ B₁) =
        H.map ((biprod.snd : A₁ ⊞ B₁ ⟶ B₁) ≫ (biprod.inr : B₁ ⟶ A₁ ⊞ B₁)) := by
      rw [← Category.assoc, ← H.map_comp, biprod.map_snd, H.map_comp, Category.assoc,
        IsIso.hom_inv_id_assoc, ← H.map_comp]
    rw [h1, h2, ← H.map_add, biprod.total, H.map_id]
  · change invH ≫ H.map (biprod.map g₁ g₂) = 𝟙 (H.obj (A₂ ⊞ B₂))
    dsimp [invH]
    rw [Preadditive.add_comp]
    have h1 : (H.map (biprod.fst : A₂ ⊞ B₂ ⟶ A₂) ≫ inv (H.map g₁) ≫
        H.map (biprod.inl : A₁ ⟶ A₁ ⊞ B₁)) ≫ H.map (biprod.map g₁ g₂) =
        H.map ((biprod.fst : A₂ ⊞ B₂ ⟶ A₂) ≫ (biprod.inl : A₂ ⟶ A₂ ⊞ B₂)) := by
      rw [Category.assoc, Category.assoc, ← H.map_comp, biprod.inl_map, H.map_comp,
        IsIso.inv_hom_id_assoc, ← H.map_comp]
    have h2 : (H.map (biprod.snd : A₂ ⊞ B₂ ⟶ B₂) ≫ inv (H.map g₂) ≫
        H.map (biprod.inr : B₁ ⟶ A₁ ⊞ B₁)) ≫ H.map (biprod.map g₁ g₂) =
        H.map ((biprod.snd : A₂ ⊞ B₂ ⟶ B₂) ≫ (biprod.inr : B₂ ⟶ A₂ ⊞ B₂)) := by
      rw [Category.assoc, Category.assoc, ← H.map_comp, biprod.inr_map, H.map_comp,
        IsIso.inv_hom_id_assoc, ← H.map_comp]
    rw [h1, h2, ← H.map_add, biprod.total, H.map_id]

noncomputable def tensorX0Inl (L : CochainComplex (ModuleCat.{0} R4) ℤ) :
    L ⟶ tensorX0 L where
  f n := ModuleCat.ofHom
    ({ toFun := fun c => ((0 : L.X (n + 1)), (0 : L.X (n + 1)), c)
       map_add' := fun c₁ c₂ => by ext <;> simp
       map_smul' := fun r c => by ext <;> simp } :
      (L.X n : Type) →ₗ[R4] (L.X (n + 1) × L.X (n + 1) × L.X n))
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst hij'
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun c => ?_
    dsimp [tensorX0]
    rw [dif_pos rfl]
    change (L.d (i + 1) (i + 1 + 1) 0, L.d (i + 1) (i + 1 + 1) 0,
        R4.xR • (0 : L.X (i + 1)) + R4.yR • (0 : L.X (i + 1)) + L.d i (i + 1) c) =
      (0, 0, L.d i (i + 1) c)
    simp

noncomputable def tensorX0Proj (L : CochainComplex (ModuleCat.{0} R4) ℤ) :
    tensorX0 L ⟶ shift1 L ⊞ shift1 L where
  f n := ModuleCat.ofHom
    ({ toFun := fun p =>
        ((biprod.inl : shift1 L ⟶ shift1 L ⊞ shift1 L).f n) p.1 +
        ((biprod.inr : shift1 L ⟶ shift1 L ⊞ shift1 L).f n) p.2.1
       map_add' := fun p q => by
         let inl_n : L.X (n + 1) ⟶ (shift1 L ⊞ shift1 L).X n :=
           (biprod.inl : shift1 L ⟶ shift1 L ⊞ shift1 L).f n
         let inr_n : L.X (n + 1) ⟶ (shift1 L ⊞ shift1 L).X n :=
           (biprod.inr : shift1 L ⟶ shift1 L ⊞ shift1 L).f n
         change inl_n (p.1 + q.1) + inr_n (p.2.1 + q.2.1) =
           (inl_n p.1 + inr_n p.2.1) + (inl_n q.1 + inr_n q.2.1)
         simp only [map_add]
         abel
       map_smul' := fun r p => by
         let inl_n : L.X (n + 1) ⟶ (shift1 L ⊞ shift1 L).X n :=
           (biprod.inl : shift1 L ⟶ shift1 L ⊞ shift1 L).f n
         let inr_n : L.X (n + 1) ⟶ (shift1 L ⊞ shift1 L).X n :=
           (biprod.inr : shift1 L ⟶ shift1 L ⊞ shift1 L).f n
         change inl_n (r • p.1) + inr_n (r • p.2.1) = r • (inl_n p.1 + inr_n p.2.1)
         rw [map_smul, map_smul, ← smul_add] } :
      (L.X (n + 1) × L.X (n + 1) × L.X n) →ₗ[R4] ((shift1 L ⊞ shift1 L).X n : Type))
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst hij'
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun p => ?_
    let inl_i : L.X (i + 1) ⟶ (shift1 L ⊞ shift1 L).X i :=
      (biprod.inl : shift1 L ⟶ shift1 L ⊞ shift1 L).f i
    let inr_i : L.X (i + 1) ⟶ (shift1 L ⊞ shift1 L).X i :=
      (biprod.inr : shift1 L ⟶ shift1 L ⊞ shift1 L).f i
    let inl_j : L.X (i + 1 + 1) ⟶ (shift1 L ⊞ shift1 L).X (i + 1) :=
      (biprod.inl : shift1 L ⟶ shift1 L ⊞ shift1 L).f (i + 1)
    let inr_j : L.X (i + 1 + 1) ⟶ (shift1 L ⊞ shift1 L).X (i + 1) :=
      (biprod.inr : shift1 L ⟶ shift1 L ⊞ shift1 L).f (i + 1)
    have c1 : (shift1 L ⊞ shift1 L).d i (i + 1) (inl_i p.1) =
        inl_j (L.d (i + 1) (i + 1 + 1) p.1) := by
      rw [← apply_comp inl_i, ← apply_comp (L.d (i + 1) (i + 1 + 1)) inl_j]
      exact congrArg (fun φ => φ p.1) ((biprod.inl : shift1 L ⟶ shift1 L ⊞ shift1 L).comm i (i + 1))
    have c2 : (shift1 L ⊞ shift1 L).d i (i + 1) (inr_i p.2.1) =
        inr_j (L.d (i + 1) (i + 1 + 1) p.2.1) := by
      rw [← apply_comp inr_i, ← apply_comp (L.d (i + 1) (i + 1 + 1)) inr_j]
      exact congrArg (fun φ => φ p.2.1)
        ((biprod.inr : shift1 L ⟶ shift1 L ⊞ shift1 L).comm i (i + 1))
    dsimp [tensorX0]
    rw [dif_pos rfl]
    change (shift1 L ⊞ shift1 L).d i (i + 1) (inl_i p.1 + inr_i p.2.1) =
      inl_j (L.d (i + 1) (i + 1 + 1) p.1) + inr_j (L.d (i + 1) (i + 1 + 1) p.2.1)
    rw [map_add, c1, c2]

noncomputable def tensorX0SES (L : CochainComplex (ModuleCat.{0} R4) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R4) ℤ) :=
  ShortComplex.mk (tensorX0Inl L) (tensorX0Proj L) (by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun c => ?_
    change ((biprod.inl : shift1 L ⟶ shift1 L ⊞ shift1 L).f n) 0 +
      ((biprod.inr : shift1 L ⟶ shift1 L ⊞ shift1 L).f n) 0 = 0
    simp)

lemma tensorX0SES_shortExact (L : CochainComplex (ModuleCat.{0} R4) ℤ) :
    (tensorX0SES L).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have _ : Mono ((tensorX0SES L).map (HomologicalComplex.eval _ _ n)).f := by
    rw [ModuleCat.mono_iff_injective]
    intro c₁ c₂ h
    exact congrArg (fun p => p.2.2) h
  have _ : Epi ((tensorX0SES L).map (HomologicalComplex.eval _ _ n)).g := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    let f1 : (shift1 L ⊞ shift1 L).X n ⟶ L.X (n + 1) :=
      (biprod.fst : shift1 L ⊞ shift1 L ⟶ shift1 L).f n
    let f2 : (shift1 L ⊞ shift1 L).X n ⟶ L.X (n + 1) :=
      (biprod.snd : shift1 L ⊞ shift1 L ⟶ shift1 L).f n
    refine ⟨(f1 y, f2 y, 0), ?_⟩
    let inl_n : L.X (n + 1) ⟶ (shift1 L ⊞ shift1 L).X n :=
      (biprod.inl : shift1 L ⟶ shift1 L ⊞ shift1 L).f n
    let inr_n : L.X (n + 1) ⟶ (shift1 L ⊞ shift1 L).X n :=
      (biprod.inr : shift1 L ⟶ shift1 L ⊞ shift1 L).f n
    have htot : (f1 ≫ inl_n) + (f2 ≫ inr_n) = 𝟙 _ :=
      congrArg (fun φ : shift1 L ⊞ shift1 L ⟶ shift1 L ⊞ shift1 L => φ.f n)
        (biprod.total (X := shift1 L) (Y := shift1 L))
    change (f1 ≫ inl_n) y + (f2 ≫ inr_n) y = y
    rw [← apply_add (f1 ≫ inl_n) (f2 ≫ inr_n) y, htot]
    rfl
  have hex : ((tensorX0SES L).map (HomologicalComplex.eval _ _ n)).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro p hp
    have hp' : ((biprod.inl : shift1 L ⟶ shift1 L ⊞ shift1 L).f n) p.1 +
        ((biprod.inr : shift1 L ⟶ shift1 L ⊞ shift1 L).f n) p.2.1 = 0 := hp
    have hfst := congrArg ((biprod.fst : shift1 L ⊞ shift1 L ⟶ shift1 L).f n) hp'
    have hsnd := congrArg ((biprod.snd : shift1 L ⊞ shift1 L ⟶ shift1 L).f n) hp'
    let inl_n : L.X (n + 1) ⟶ (shift1 L ⊞ shift1 L).X n :=
      (biprod.inl : shift1 L ⟶ shift1 L ⊞ shift1 L).f n
    let inr_n : L.X (n + 1) ⟶ (shift1 L ⊞ shift1 L).X n :=
      (biprod.inr : shift1 L ⟶ shift1 L ⊞ shift1 L).f n
    let fst_n : (shift1 L ⊞ shift1 L).X n ⟶ L.X (n + 1) :=
      (biprod.fst : shift1 L ⊞ shift1 L ⟶ shift1 L).f n
    let snd_n : (shift1 L ⊞ shift1 L).X n ⟶ L.X (n + 1) :=
      (biprod.snd : shift1 L ⊞ shift1 L ⟶ shift1 L).f n
    have hif : inl_n ≫ fst_n = 𝟙 _ :=
      congrArg (fun φ => φ.f n) (biprod.inl_fst (X := shift1 L) (Y := shift1 L))
    have hrf : inr_n ≫ fst_n = 0 :=
      congrArg (fun φ => φ.f n) (biprod.inr_fst (X := shift1 L) (Y := shift1 L))
    have his : inl_n ≫ snd_n = 0 :=
      congrArg (fun φ => φ.f n) (biprod.inl_snd (X := shift1 L) (Y := shift1 L))
    have hrs : inr_n ≫ snd_n = 𝟙 _ :=
      congrArg (fun φ => φ.f n) (biprod.inr_snd (X := shift1 L) (Y := shift1 L))
    change fst_n (inl_n p.1 + inr_n p.2.1) = fst_n 0 at hfst
    change snd_n (inl_n p.1 + inr_n p.2.1) = snd_n 0 at hsnd
    rw [map_add, map_zero, ← apply_comp inl_n fst_n, ← apply_comp inr_n fst_n,
      hif, hrf, apply_id, apply_zero, add_zero] at hfst
    rw [map_add, map_zero, ← apply_comp inl_n snd_n, ← apply_comp inr_n snd_n,
      his, hrs, apply_zero, apply_id, zero_add] at hsnd
    refine ⟨p.2.2, ?_⟩
    exact Prod.ext hfst.symm (Prod.ext hsnd.symm rfl)
  exact ShortComplex.ShortExact.mk hex

lemma isIso_Q_map_tensorX0Map {L₁ L₂ : CochainComplex (ModuleCat.{0} R4) ℤ} (g : L₁ ⟶ L₂)
    (hg : let _ := HasDerivedCategory.standard (ModuleCat.{0} R4)
          IsIso ((DerivedCategory.Q (C := ModuleCat.{0} R4)).map g)) :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} R4)
    IsIso ((DerivedCategory.Q (C := ModuleCat.{0} R4)).map (tensorX0Map g)) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} R4)
  have hqg : QuasiIso g :=
    (HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso g).mp hg
  have _ : QuasiIso g := hqg
  have hqs : QuasiIso (shift1Map g) := quasiIso_shift1Map g
  have _ : QuasiIso (shift1Map g) := hqs
  have hqb : QuasiIso (biprod.map (shift1Map g) (shift1Map g)) :=
    quasiIso_biprod_map (shift1Map g) (shift1Map g)
  have hqd1 : QuasiIso (mappingCone.descShortComplex (tensorX0SES L₁)) :=
    mappingCone.quasiIso_descShortComplex (tensorX0SES_shortExact L₁)
  have hqd2 : QuasiIso (mappingCone.descShortComplex (tensorX0SES L₂)) :=
    mappingCone.quasiIso_descShortComplex (tensorX0SES_shortExact L₂)
  have hcomm1 : tensorX0Inl L₁ ≫ tensorX0Map g = g ≫ tensorX0Inl L₂ := by
    apply HomologicalComplex.hom_ext; intro n; apply ModuleCat.hom_ext
    refine LinearMap.ext fun c => ?_
    change (g.f (n + 1) 0, g.f (n + 1) 0, g.f n c) = (0, 0, g.f n c)
    simp
  have hcomm2 : tensorX0Proj L₁ ≫ biprod.map (shift1Map g) (shift1Map g) =
      tensorX0Map g ≫ tensorX0Proj L₂ := by
    apply HomologicalComplex.hom_ext; intro n; apply ModuleCat.hom_ext
    refine LinearMap.ext fun p => ?_
    let inl1 : L₁.X (n + 1) ⟶ (shift1 L₁ ⊞ shift1 L₁).X n :=
      (biprod.inl : shift1 L₁ ⟶ shift1 L₁ ⊞ shift1 L₁).f n
    let inr1 : L₁.X (n + 1) ⟶ (shift1 L₁ ⊞ shift1 L₁).X n :=
      (biprod.inr : shift1 L₁ ⟶ shift1 L₁ ⊞ shift1 L₁).f n
    let bm : (shift1 L₁ ⊞ shift1 L₁).X n ⟶ (shift1 L₂ ⊞ shift1 L₂).X n :=
      (biprod.map (shift1Map g) (shift1Map g)).f n
    have h1 : inl1 ≫ bm = g.f (n + 1) ≫ (biprod.inl : shift1 L₂ ⟶ shift1 L₂ ⊞ shift1 L₂).f n :=
      congrArg (fun φ => φ.f n) (biprod.inl_map (shift1Map g) (shift1Map g))
    have h2 : inr1 ≫ bm = g.f (n + 1) ≫ (biprod.inr : shift1 L₂ ⟶ shift1 L₂ ⊞ shift1 L₂).f n :=
      congrArg (fun φ => φ.f n) (biprod.inr_map (shift1Map g) (shift1Map g))
    change bm (inl1 p.1 + inr1 p.2.1) =
      ((biprod.inl : shift1 L₂ ⟶ shift1 L₂ ⊞ shift1 L₂).f n) (g.f (n + 1) p.1) +
      ((biprod.inr : shift1 L₂ ⟶ shift1 L₂ ⊞ shift1 L₂).f n) (g.f (n + 1) p.2.1)
    rw [map_add, ← apply_comp inl1 bm, ← apply_comp inr1 bm, h1, h2]
    rfl
  let bm : (tensorX0SES L₁).X₃ ⟶ (tensorX0SES L₂).X₃ := biprod.map (shift1Map g) (shift1Map g)
  let mcMap := mappingCone.map (tensorX0SES L₁).f (tensorX0SES L₂).f g (tensorX0Map g) hcomm1
  have hcone_comm : mcMap ≫ mappingCone.descShortComplex (tensorX0SES L₂) =
      mappingCone.descShortComplex (tensorX0SES L₁) ≫ bm :=
    mappingCone.map_descShortComplex (tensorX0SES L₁) (tensorX0SES L₂)
      ⟨g, tensorX0Map g, bm, hcomm1.symm, hcomm2.symm⟩
  let Q := DerivedCategory.Q (C := ModuleCat.{0} R4)
  have hI1 : IsIso (Q.map (mappingCone.descShortComplex (tensorX0SES L₁))) :=
    (HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso _).mpr hqd1
  have hI2 : IsIso (Q.map (mappingCone.descShortComplex (tensorX0SES L₂))) :=
    (HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso _).mpr hqd2
  have hI3 : IsIso (Q.map bm) :=
    (HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso _).mpr hqb
  have hQcone : Q.map mcMap =
      Q.map (mappingCone.descShortComplex (tensorX0SES L₁)) ≫
      Q.map bm ≫
      @inv _ _ _ _ (Q.map (mappingCone.descShortComplex (tensorX0SES L₂))) hI2 := by
    have hcommQ : Q.map mcMap ≫ Q.map (mappingCone.descShortComplex (tensorX0SES L₂)) =
        Q.map (mappingCone.descShortComplex (tensorX0SES L₁)) ≫ Q.map bm := by
      rw [← Q.map_comp, ← Q.map_comp, hcone_comm]
    calc Q.map mcMap = Q.map mcMap ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = Q.map mcMap ≫ (Q.map (mappingCone.descShortComplex (tensorX0SES L₂)) ≫
            @inv _ _ _ _ (Q.map (mappingCone.descShortComplex (tensorX0SES L₂))) hI2) := by
          rw [@IsIso.hom_inv_id _ _ _ _ _ hI2]
      _ = (Q.map mcMap ≫ Q.map (mappingCone.descShortComplex (tensorX0SES L₂))) ≫
            @inv _ _ _ _ (Q.map (mappingCone.descShortComplex (tensorX0SES L₂))) hI2 := by
          rw [← Category.assoc]
      _ = _ := by rw [hcommQ, Category.assoc]
  have hImc : IsIso (Q.map mcMap) := by
    rw [hQcone]
    have hI2inv : IsIso (@inv _ _ _ _ (Q.map
        (mappingCone.descShortComplex (tensorX0SES L₂))) hI2) := @IsIso.inv_isIso _ _ _ _ _ hI2
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hI1 (@IsIso.comp_isIso _ _ _ _ _ _ _ hI3 hI2inv)
  let tMap := Q.mapTriangle.map
    (mappingCone.triangleMap (tensorX0SES L₁).f (tensorX0SES L₂).f g (tensorX0Map g) hcomm1)
  exact Pretriangulated.isIso₂_of_isIso₁₃ tMap
    (DerivedCategory.mappingCone_triangle_distinguished (tensorX0SES L₁).f)
    (DerivedCategory.mappingCone_triangle_distinguished (tensorX0SES L₂).f)
    hg hImc

lemma id_tensor_f0_comp_tensorX0Iso (L : CochainComplex (ModuleCat.{0} R4) ℤ) :
    (𝟙 L ⊗ₘ f0) ≫ (tensorX0Iso L).hom = (ρ_ L).hom ≫ tensorX0Inl L := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ hi
  have hi' : i₁ + i₂ = n := hi
  by_cases h0 : i₂ = 0
  · subst h0
    have hp1 : i₁ = n := by omega
    subst hp1
    change HomologicalComplex.ιMapBifunctor L (𝟙_ _) (curriedTensor (ModuleCat.{0} R4))
        (ComplexShape.up ℤ) i₁ 0 i₁ hi ≫
        (HomologicalComplex.mapBifunctorMap (𝟙 L) f0 (curriedTensor (ModuleCat.{0} R4))
          (ComplexShape.up ℤ)).f i₁ ≫ tensorX0XIsoHom L i₁ =
      HomologicalComplex.ιTensorObj L (𝟙_ _) i₁ 0 i₁ hi ≫ (ρ_ L).hom.f i₁ ≫ (tensorX0Inl L).f i₁
    rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.id_f,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.assoc, tensorX0XIsoHom_ι_zero]
    have hρ : HomologicalComplex.ιTensorObj L (𝟙_ _) i₁ 0 i₁ hi ≫ (ρ_ L).hom.f i₁ =
        (L.X i₁ ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (ModuleCat.{0} R4))).hom) ≫ (ρ_ (L.X i₁)).hom := by
      have hinv := HomologicalComplex.rightUnitor'_inv L i₁
      have hcomp : (ρ_ L).inv.f i₁ ≫ (ρ_ L).hom.f i₁ = 𝟙 (L.X i₁) :=
        congrArg (fun φ => φ.f i₁) (ρ_ L).inv_hom_id
      have hinv' : (ρ_ L).inv.f i₁ = (ρ_ (L.X i₁)).inv ≫
          (L.X i₁ ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (𝟙_ (ModuleCat.{0} R4))).inv) ≫
          HomologicalComplex.ιTensorObj L (𝟙_ _) i₁ 0 i₁ hi := hinv
      rw [hinv', Category.assoc, Category.assoc] at hcomp
      rw [Iso.inv_comp_eq, Category.comp_id] at hcomp
      have hcomp2 := congrArg (fun φ =>
        (L.X i₁ ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (ModuleCat.{0} R4))).hom) ≫ φ) hcomp
      rw [← Category.assoc (L.X i₁ ◁ _), ← MonoidalCategory.whiskerLeft_comp,
        Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp] at hcomp2
      exact hcomp2
    rw [← Category.assoc, hρ, Category.assoc, f0_f_zero]
    change (L.X i₁ ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (𝟙_ (ModuleCat.{0} R4))).hom) ≫ tensorX0HomZero L i₁ = _
    congr 1
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro l (r : R4)
    change ((0 : L.X (i₁ + 1)), (0 : L.X (i₁ + 1)), r • l) =
      ((0 : L.X (i₁ + 1)), (0 : L.X (i₁ + 1)), (ρ_ (L.X i₁)).hom (l ⊗ₜ[R4] r))
    congr 2
  · have hz : IsZero (L.X i₁ ⊗ (𝟙_ (CochainComplex (ModuleCat.{0} R4) ℤ)).X i₂) :=
      ((curriedTensor (ModuleCat.{0} R4)).obj (L.X i₁)).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} R4)) i₂ h0)
    exact hz.eq_of_src _ _

/-! #### Section 5B: `Y0 = mappingCone f0 ≃ₕ S1 ⊞ S1` and `tensorHomotopyLeft` -/

noncomputable def S1 : CochainComplex (ModuleCat.{0} R4) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} R4) (ComplexShape.up ℤ) (-1)).obj
    (ModuleCat.of R4 R4)

noncomputable def Ys : CochainComplex (ModuleCat.{0} R4) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} R4) (ComplexShape.up ℤ) (-1)).obj
    (ModuleCat.of R4 (Fin 2 → R4))

noncomputable def qs : X0 ⟶ Ys where
  f n :=
    if hn : n = -1 then
      (eqToIso (by rw [hn]; exact X0_X_neg_one : X0.X n = ModuleCat.of R4 (Fin 2 → R4))).hom ≫
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (-1)
        (ModuleCat.of R4 (Fin 2 → R4)) n hn).inv
    else 0
  comm' i j hij := by
    have hd : Ys.d i j = 0 :=
      HomologicalComplex.single_obj_d (ComplexShape.up ℤ) (-1) (ModuleCat.of R4 (Fin 2 → R4)) i j
    rw [hd, comp_zero]
    by_cases hj : j = -1
    · subst hj
      have hi : i ≠ -1 := by
        have hij' : i + 1 = -1 := hij
        omega
      rw [X0_d_eq_zero (Or.inl hi), zero_comp]
    · rw [dif_neg hj, comp_zero]

noncomputable def inv0 : X0.X 0 ⟶ (𝟙_ (CochainComplex (ModuleCat.{0} R4) ℤ)).X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} R4))).inv

noncomputable def homYs : Ys.X (-1) ⟶ X0.X (-1) :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1)
    (ModuleCat.of R4 (Fin 2 → R4))).hom

noncomputable def invYs : X0.X (-1) ⟶ Ys.X (-1) :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1)
    (ModuleCat.of R4 (Fin 2 → R4))).inv

lemma homYs_comp_invYs : homYs ≫ invYs = 𝟙 (Ys.X (-1)) :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1)
    (ModuleCat.of R4 (Fin 2 → R4))).hom_inv_id

lemma invYs_comp_homYs : invYs ≫ homYs = 𝟙 (X0.X (-1)) :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1)
    (ModuleCat.of R4 (Fin 2 → R4))).inv_hom_id

lemma qs_f_neg_one : qs.f (-1) = invYs := by
  change eqToHom rfl ≫ invYs = invYs
  rw [eqToHom_refl, Category.id_comp]

lemma f0_comp_qs : f0 ≫ qs = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  change f0.f n ≫ qs.f n = 0
  dsimp [f0, qs]
  split_ifs with h0 h1
  · omega
  · simp
  · simp
  · simp

noncomputable def pY : mappingCone f0 ⟶ Ys :=
  mappingCone.desc f0 0 qs (by rw [f0_comp_qs, HomComplex.δ_zero, HomComplex.Cochain.ofHom_zero])

lemma f0_zero_inv : inv0 ≫ f0.f 0 = 𝟙 (X0.X 0) := by
  rw [f0_f_zero]
  exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (𝟙_ (ModuleCat.{0} R4))).inv_hom_id

lemma f0_zero_hom_inv :
    f0.f 0 ≫ inv0 = 𝟙 ((𝟙_ (CochainComplex (ModuleCat.{0} R4) ℤ)).X 0) := by
  rw [f0_f_zero]
  exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (𝟙_ (ModuleCat.{0} R4))).hom_inv_id

noncomputable def iYNeg1 : Ys.X (-1) ⟶ (mappingCone f0).X (-1) :=
  homYs ≫ (X0.d (-1) 0 ≫ inv0 ≫ (mappingCone.inl f0).v 0 (-1) (by omega) +
    (mappingCone.inr f0).f (-1))

noncomputable def iY : Ys ⟶ mappingCone f0 where
  f n :=
    if hn : n = -1 then
      (eqToIso (congrArg Ys.X hn)).hom ≫ iYNeg1 ≫
        (eqToIso (congrArg (mappingCone f0).X hn.symm)).hom
    else 0
  comm' i j hij := by
    have hd : Ys.d i j = 0 :=
      HomologicalComplex.single_obj_d (ComplexShape.up ℤ) (-1) (ModuleCat.of R4 (Fin 2 → R4)) i j
    rw [hd, zero_comp]
    by_cases hi : i = -1
    · subst hi
      have hj : j = 0 := by
        have hij' : (-1 : ℤ) + 1 = j := hij
        omega
      subst hj
      rw [dif_pos rfl]
      simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
      dsimp only [iYNeg1]
      rw [Category.assoc, Preadditive.add_comp, Category.assoc, Category.assoc]
      have hstep : (mappingCone.inl f0).v 0 (-1) (by omega) ≫ (mappingCone f0).d (-1) 0 =
          f0.f 0 ≫ (mappingCone.inr f0).f 0 := by
        rw [mappingCone.inl_v_d f0 0 (-1) 1 (by omega) (by omega), unit_d_eq_zero,
          zero_comp, sub_zero]
      rw [hstep, ← Category.assoc inv0, f0_zero_inv, Category.id_comp,
        mappingCone.inr_f_d f0 (-1) 0, R4.hom_add_self, comp_zero]
    · rw [dif_neg hi, zero_comp]

lemma iY_f_neg_one : iY.f (-1) = iYNeg1 := by
  change (if hn : (-1 : ℤ) = -1 then
    (eqToIso (congrArg Ys.X hn)).hom ≫ iYNeg1 ≫
      (eqToIso (congrArg (mappingCone f0).X hn.symm)).hom
    else 0) = iYNeg1
  rw [dif_pos rfl]
  exact (Category.id_comp _).trans (Category.comp_id _)

lemma iY_comp_pY : iY ≫ pY = 𝟙 Ys := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = -1
  · subst hn
    change iY.f (-1) ≫ pY.f (-1) = 𝟙 (Ys.X (-1))
    rw [iY_f_neg_one]
    dsimp only [iYNeg1, pY]
    rw [Category.assoc, Preadditive.add_comp, Category.assoc, Category.assoc,
      mappingCone.inl_v_desc_f f0 0 qs _ 0 (-1) (by omega), HomComplex.Cochain.zero_v,
      comp_zero, comp_zero, zero_add, mappingCone.inr_f_desc_f, qs_f_neg_one, homYs_comp_invYs]
  · have hz : IsZero (Ys.X n) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1)
        (ModuleCat.of R4 (Fin 2 → R4)) n hn
    exact hz.eq_of_src _ _

noncomputable def homotopyEquivY0Ys : HomotopyEquiv (mappingCone f0) Ys where
  hom := pY
  inv := iY
  homotopyInvHomId := Homotopy.ofEq iY_comp_pY
  homotopyHomInvId :=
    { hom := fun i j =>
        if hi : i = 0 then
          if hj : j = -1 then
            (eqToIso (congrArg (mappingCone f0).X hi)).hom ≫
            (mappingCone.snd f0).v 0 0 (add_zero 0) ≫
            inv0 ≫
            (mappingCone.inl f0).v 0 (-1) (by omega) ≫
            (eqToIso (congrArg (mappingCone f0).X hj.symm)).hom
          else 0
        else 0
      zero := fun i j h => by
        have h' : j + 1 ≠ i := h
        split_ifs with hi hj
        · omega
        · rfl
        · rfl
      comm := fun n => by
        by_cases h0 : n = 0
        · subst h0
          rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
            prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from by change (-1:ℤ)+1=0; omega)]
          simp only [show (1 : ℤ) ≠ 0 by omega, ↓reduceDIte, comp_zero, zero_add,
            eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
          have hp0 : (pY ≫ iY).f 0 = 0 := by
            change pY.f 0 ≫ iY.f 0 = 0
            dsimp [iY]; simp
          rw [hp0]
          have hinld : (mappingCone.inl f0).v 0 (-1) (by omega) ≫ (mappingCone f0).d (-1) 0 =
              f0.f 0 ≫ (mappingCone.inr f0).f 0 := by
            rw [mappingCone.inl_v_d f0 0 (-1) 1 (by omega) (by omega), unit_d_eq_zero,
              zero_comp, sub_zero]
          have hstep : inv0 ≫
              ((mappingCone.inl f0).v 0 (-1) (by omega) ≫ (mappingCone f0).d (-1) 0) =
              (mappingCone.inr f0).f 0 := by
            rw [hinld, ← Category.assoc, f0_zero_inv, Category.id_comp]
          simp only [Category.assoc]
          rw [hstep]
          have hid := mappingCone.id_X f0 0 1 rfl
          have hfst0 : (mappingCone.fst f0).1.v 0 1 rfl = 0 := by
            have hz : IsZero ((𝟙_ (CochainComplex (ModuleCat.{0} R4) ℤ)).X 1) :=
              HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
                (𝟙_ (ModuleCat.{0} R4)) 1 (by omega)
            exact hz.eq_of_tgt _ _
          rw [hfst0, zero_comp, zero_add] at hid
          rw [hid, HomologicalComplex.id_f, R4.hom_add_self]
        · by_cases h1 : n = -1
          · subst h1
            rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from by change (-1:ℤ)+1=0; omega),
              prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) from by change (-2:ℤ)+1=-1; omega)]
            simp only [show (-1 : ℤ) ≠ 0 by omega, ↓reduceDIte, zero_comp, add_zero,
              eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
            rw [mappingCone.ext_from_iff f0 0 (-1) (by omega)]
            constructor
            · rw [Preadditive.comp_add, HomologicalComplex.comp_f, HomologicalComplex.id_f,
                Category.comp_id, ← Category.assoc]
              dsimp [pY]
              rw [mappingCone.inl_v_desc_f f0 0 qs _ 0 (-1) (by omega),
                HomComplex.Cochain.zero_v, zero_comp]
              rw [← Category.assoc, mappingCone.inl_v_d f0 0 (-1) 1 (by omega) (by omega)]
              rw [unit_d_eq_zero, zero_comp, sub_zero, Category.assoc,
                ← Category.assoc ((mappingCone.inr f0).f 0),
                mappingCone.inr_f_snd_v, Category.id_comp, ← Category.assoc,
                f0_zero_hom_inv, Category.id_comp, R4.hom_add_self]
            · rw [Preadditive.comp_add, HomologicalComplex.comp_f, HomologicalComplex.id_f,
                Category.comp_id, ← Category.assoc]
              dsimp [pY]
              rw [mappingCone.inr_f_desc_f, qs_f_neg_one, iY_f_neg_one]
              dsimp only [iYNeg1]
              rw [← Category.assoc, invYs_comp_homYs, Category.id_comp]
              rw [← Category.assoc ((mappingCone.inr f0).f (-1)), mappingCone.inr_f_d f0 (-1) 0,
                Category.assoc, ← Category.assoc ((mappingCone.inr f0).f 0),
                mappingCone.inr_f_snd_v, Category.id_comp]
          · have hz : IsZero ((mappingCone f0).X n) := by
              rw [mappingCone.isZero_X_iff]
              exact ⟨HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ (n + 1)
                (by omega), X0_X_isZero h1 h0⟩
            exact hz.eq_of_src _ _ }

/-- In char 2, `L ⊗ -` preserves chain homotopies with zero sign overhead. -/
noncomputable def tensorHomotopyLeft (L : CochainComplex (ModuleCat.{0} R4) ℤ)
    {K₁ K₂ : CochainComplex (ModuleCat.{0} R4) ℤ} {g₁ g₂ : K₁ ⟶ K₂}
    (h : Homotopy g₁ g₂) : Homotopy (𝟙 L ⊗ₘ g₁) (𝟙 L ⊗ₘ g₂) where
  hom n m :=
    HomologicalComplex.mapBifunctorDesc fun i₁ i₂ _ =>
      if hm : i₁ + (i₂ - 1) = m then
        (𝟙 (L.X i₁) ⊗ₘ h.hom i₂ (i₂ - 1)) ≫
          HomologicalComplex.ιTensorObj L K₂ i₁ (i₂ - 1) m hm
      else 0
  zero i j hij := by
    have hij' : j + 1 ≠ i := hij
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i₁ i₂ hi
    have hi' : i₁ + i₂ = i := hi
    rw [HomologicalComplex.ι_mapBifunctorDesc, comp_zero, dif_neg (by omega)]
  comm n := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from by change (n-1)+1=n; omega)]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i₁ i₂ hi
    have hi' : i₁ + i₂ = n := hi
    rw [Preadditive.comp_add, Preadditive.comp_add]
    change HomologicalComplex.ιMapBifunctor L K₁ (curriedTensor (ModuleCat.{0} R4))
        (ComplexShape.up ℤ) i₁ i₂ n hi ≫
        (HomologicalComplex.mapBifunctorMap (𝟙 L) g₁ (curriedTensor (ModuleCat.{0} R4))
          (ComplexShape.up ℤ)).f n =
      HomologicalComplex.ιTensorObj L K₁ i₁ i₂ n hi ≫
        (HomologicalComplex.mapBifunctor L K₁ (curriedTensor (ModuleCat.{0} R4))
          (ComplexShape.up ℤ)).d n (n + 1) ≫
        HomologicalComplex.mapBifunctorDesc _ +
      HomologicalComplex.ιTensorObj L K₁ i₁ i₂ n hi ≫
        HomologicalComplex.mapBifunctorDesc _ ≫
        (HomologicalComplex.mapBifunctor L K₂ (curriedTensor (ModuleCat.{0} R4))
          (ComplexShape.up ℤ)).d (n - 1) n +
      HomologicalComplex.ιMapBifunctor L K₁ (curriedTensor (ModuleCat.{0} R4))
        (ComplexShape.up ℤ) i₁ i₂ n hi ≫
        (HomologicalComplex.mapBifunctorMap (𝟙 L) g₂ (curriedTensor (ModuleCat.{0} R4))
          (ComplexShape.up ℤ)).f n
    rw [HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.ι_mapBifunctorMap]
    rw [← Category.assoc (HomologicalComplex.ιTensorObj L K₁ i₁ i₂ n hi),
      HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
      Preadditive.add_comp]
    rw [HomologicalComplex.mapBifunctor.d₁_eq L K₁ (curriedTensor _) (ComplexShape.up ℤ)
      (show (ComplexShape.up ℤ).Rel i₁ (i₁ + 1) from rfl) i₂ (n + 1)
      (by change i₁ + 1 + i₂ = n + 1; omega)]
    rw [HomologicalComplex.mapBifunctor.d₂_eq L K₁ (curriedTensor _) (ComplexShape.up ℤ)
      i₁ (show (ComplexShape.up ℤ).Rel i₂ (i₂ + 1) from rfl) (n + 1)
      (by change i₁ + (i₂ + 1) = n + 1; omega)]
    simp only [R4.unit_smul_comp, Category.assoc,
      HomologicalComplex.ι_mapBifunctorDesc]
    rw [dif_pos (by omega : (i₁ + 1) + (i₂ - 1) = n),
      dif_pos (by omega : i₁ + (i₂ + 1 - 1) = n)]
    rw [← Category.assoc (HomologicalComplex.ιTensorObj L K₁ i₁ i₂ n hi),
      HomologicalComplex.ι_mapBifunctorDesc, dif_pos (by omega : i₁ + (i₂ - 1) = n - 1),
      Category.assoc, HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
      Preadditive.comp_add]
    rw [HomologicalComplex.mapBifunctor.d₁_eq L K₂ (curriedTensor _) (ComplexShape.up ℤ)
      (show (ComplexShape.up ℤ).Rel i₁ (i₁ + 1) from rfl) (i₂ - 1) n
      (by change i₁ + 1 + (i₂ - 1) = n; omega)]
    rw [HomologicalComplex.mapBifunctor.d₂_eq L K₂ (curriedTensor _) (ComplexShape.up ℤ)
      i₁ (show (ComplexShape.up ℤ).Rel (i₂ - 1) i₂ from by change (i₂ - 1) + 1 = i₂; omega) n
      (by change i₁ + i₂ = n; omega)]
    simp only [R4.comp_unit_smul]
    have hcancel1 :
        ((curriedTensor (ModuleCat.{0} R4)).map (L.d i₁ (i₁ + 1))).app (K₁.X i₂) ≫
          (𝟙 (L.X (i₁ + 1)) ⊗ₘ h.hom i₂ (i₂ - 1)) ≫
          HomologicalComplex.ιTensorObj L K₂ (i₁ + 1) (i₂ - 1) n (by omega) =
        (L.d i₁ (i₁ + 1) ⊗ₘ h.hom i₂ (i₂ - 1)) ≫
          HomologicalComplex.ιTensorObj L K₂ (i₁ + 1) (i₂ - 1) n (by omega) := by
      rw [← Category.assoc]
      congr 1
      change (L.d i₁ (i₁ + 1) ▷ K₁.X i₂) ≫ (𝟙 (L.X (i₁ + 1)) ⊗ₘ h.hom i₂ (i₂ - 1)) = _
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
    have hcancel2 :
        (𝟙 (L.X i₁) ⊗ₘ h.hom i₂ (i₂ - 1)) ≫
          ((curriedTensor (ModuleCat.{0} R4)).map (L.d i₁ (i₁ + 1))).app (K₂.X (i₂ - 1)) ≫
          HomologicalComplex.ιMapBifunctor L K₂ (curriedTensor (ModuleCat.{0} R4))
            (ComplexShape.up ℤ) (i₁ + 1) (i₂ - 1) n
            (by change (i₁ + 1) + (i₂ - 1) = n; omega) =
        (L.d i₁ (i₁ + 1) ⊗ₘ h.hom i₂ (i₂ - 1)) ≫
          HomologicalComplex.ιTensorObj L K₂ (i₁ + 1) (i₂ - 1) n (by omega) := by
      rw [← Category.assoc]
      congr 1
      change (𝟙 (L.X i₁) ⊗ₘ h.hom i₂ (i₂ - 1)) ≫ (L.d i₁ (i₁ + 1) ▷ K₂.X (i₂ - 1)) = _
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    have hdnext_helper :
        ∀ (j : ℤ) (hji : j = i₂) (hj : (ComplexShape.up ℤ).π (ComplexShape.up ℤ)
            (ComplexShape.up ℤ) (i₁, j) = n),
          ((curriedTensor (ModuleCat.{0} R4)).obj (L.X i₁)).map (K₁.d i₂ (i₂ + 1)) ≫
            (𝟙 (L.X i₁) ⊗ₘ h.hom (i₂ + 1) j) ≫
            HomologicalComplex.ιTensorObj L K₂ i₁ j n hj =
          (𝟙 (L.X i₁) ⊗ₘ (K₁.d i₂ (i₂ + 1) ≫ h.hom (i₂ + 1) i₂)) ≫
            HomologicalComplex.ιTensorObj L K₂ i₁ i₂ n hi := by
      intro j hji hj
      subst hji
      rw [← Category.assoc]
      congr 1
      change L.X i₁ ◁ K₁.d j (j + 1) ≫ (𝟙 (L.X i₁) ⊗ₘ h.hom (j + 1) j) = _
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp]
    have hdnext_term := hdnext_helper (i₂ + 1 - 1) (by omega)
      (by change i₁ + (i₂ + 1 - 1) = n; omega)
    have hprevd_term :
        (𝟙 (L.X i₁) ⊗ₘ h.hom i₂ (i₂ - 1)) ≫
          ((curriedTensor (ModuleCat.{0} R4)).obj (L.X i₁)).map (K₂.d (i₂ - 1) i₂) ≫
          HomologicalComplex.ιMapBifunctor L K₂ (curriedTensor (ModuleCat.{0} R4))
            (ComplexShape.up ℤ) i₁ i₂ n (by change i₁ + i₂ = n; omega) =
        (𝟙 (L.X i₁) ⊗ₘ (h.hom i₂ (i₂ - 1) ≫ K₂.d (i₂ - 1) i₂)) ≫
          HomologicalComplex.ιTensorObj L K₂ i₁ i₂ n hi := by
      rw [← Category.assoc]
      congr 1
      change (𝟙 (L.X i₁) ⊗ₘ h.hom i₂ (i₂ - 1)) ≫ (L.X i₁ ◁ K₂.d (i₂ - 1) i₂) = _
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp]
    rw [hcancel1, hcancel2, hdnext_term, hprevd_term]
    set T := (L.d i₁ (i₁ + 1) ⊗ₘ h.hom i₂ (i₂ - 1)) ≫
      HomologicalComplex.ιTensorObj L K₂ (i₁ + 1) (i₂ - 1) n (by omega)
    set A := (𝟙 (L.X i₁) ⊗ₘ (K₁.d i₂ (i₂ + 1) ≫ h.hom (i₂ + 1) i₂)) ≫
      HomologicalComplex.ιTensorObj L K₂ i₁ i₂ n hi
    set B := (𝟙 (L.X i₁) ⊗ₘ (h.hom i₂ (i₂ - 1) ≫ K₂.d (i₂ - 1) i₂)) ≫
      HomologicalComplex.ιTensorObj L K₂ i₁ i₂ n hi
    have hsum : (T + A) + (T + B) = A + B := by
      calc (T + A) + (T + B) = (T + T) + (A + B) := by abel
        _ = 0 + (A + B) := by rw [R4.hom_add_self]
        _ = A + B := zero_add _
    rw [hsum]
    have hci := h.comm i₂
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i₂ (i₂ + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i₂ - 1) i₂ from by change (i₂ - 1) + 1 = i₂; omega)]
      at hci
    dsimp [A, B]
    change (𝟙 (L.X i₁) ▷ K₁.X i₂ ≫ L.X i₁ ◁ g₁.f i₂) ≫
        HomologicalComplex.ιTensorObj L K₂ i₁ i₂ n hi =
      ((𝟙 (L.X i₁) ⊗ₘ (K₁.d i₂ (i₂ + 1) ≫ h.hom (i₂ + 1) i₂)) ≫
          HomologicalComplex.ιTensorObj L K₂ i₁ i₂ n hi +
        (𝟙 (L.X i₁) ⊗ₘ (h.hom i₂ (i₂ - 1) ≫ K₂.d (i₂ - 1) i₂)) ≫
          HomologicalComplex.ιTensorObj L K₂ i₁ i₂ n hi) +
      (𝟙 (L.X i₁) ▷ K₁.X i₂ ≫ L.X i₁ ◁ g₂.f i₂ ≫
        HomologicalComplex.ιTensorObj L K₂ i₁ i₂ n hi)
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp,
      ← Preadditive.add_comp, ← Preadditive.add_comp]
    congr 1
    change (((curriedTensor (ModuleCat.{0} R4)).obj (L.X i₁)).map (g₁.f i₂)) = _
    rw [hci, CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_add]
    change L.X i₁ ◁ (K₁.d i₂ (i₂ + 1) ≫ h.hom (i₂ + 1) i₂) +
        L.X i₁ ◁ (h.hom i₂ (i₂ - 1) ≫ K₂.d (i₂ - 1) i₂) + L.X i₁ ◁ g₂.f i₂ = _
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom]

noncomputable def tensorHomotopyEquivLeft (L : CochainComplex (ModuleCat.{0} R4) ℤ)
    {K₁ K₂ : CochainComplex (ModuleCat.{0} R4) ℤ} (e : HomotopyEquiv K₁ K₂) :
    HomotopyEquiv (L ⊗ K₁) (L ⊗ K₂) where
  hom := 𝟙 L ⊗ₘ e.hom
  inv := 𝟙 L ⊗ₘ e.inv
  homotopyHomInvId :=
    (Homotopy.ofEq (by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp])).trans
      ((tensorHomotopyLeft L e.homotopyHomInvId).trans
        (Homotopy.ofEq (by rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight])))
  homotopyInvHomId :=
    (Homotopy.ofEq (by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp])).trans
      ((tensorHomotopyLeft L e.homotopyInvHomId).trans
        (Homotopy.ofEq (by rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight])))

lemma whiskerLeft_add_ch (L : CochainComplex (ModuleCat.{0} R4) ℤ)
    {A B : CochainComplex (ModuleCat.{0} R4) ℤ} (f g : A ⟶ B) :
    (L ◁ (f + g)) = (L ◁ f) + (L ◁ g) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ hi
  change HomologicalComplex.ιMapBifunctor L A (curriedTensor (ModuleCat.{0} R4))
      (ComplexShape.up ℤ) i₁ i₂ n hi ≫
      (HomologicalComplex.mapBifunctorMap (𝟙 L) (f + g) (curriedTensor (ModuleCat.{0} R4))
        (ComplexShape.up ℤ)).f n =
    HomologicalComplex.ιMapBifunctor L A (curriedTensor (ModuleCat.{0} R4))
      (ComplexShape.up ℤ) i₁ i₂ n hi ≫
      ((HomologicalComplex.mapBifunctorMap (𝟙 L) f (curriedTensor (ModuleCat.{0} R4))
        (ComplexShape.up ℤ)).f n +
       (HomologicalComplex.mapBifunctorMap (𝟙 L) g (curriedTensor (ModuleCat.{0} R4))
        (ComplexShape.up ℤ)).f n)
  rw [Preadditive.comp_add, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]
  change ((curriedTensor (ModuleCat.{0} R4)).obj (L.X i₁)).map (f.f i₂ + g.f i₂) ≫ _ = _
  rw [CategoryTheory.Functor.map_add, Preadditive.add_comp]

lemma whiskerLeft_zero_ch (L : CochainComplex (ModuleCat.{0} R4) ℤ)
    {A B : CochainComplex (ModuleCat.{0} R4) ℤ} :
    (L ◁ (0 : A ⟶ B)) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ hi
  change HomologicalComplex.ιMapBifunctor L A (curriedTensor (ModuleCat.{0} R4))
      (ComplexShape.up ℤ) i₁ i₂ n hi ≫
      (HomologicalComplex.mapBifunctorMap (𝟙 L) (0 : A ⟶ B) (curriedTensor (ModuleCat.{0} R4))
        (ComplexShape.up ℤ)).f n = _
  simp [HomologicalComplex.ι_mapBifunctorMap]

noncomputable def tensorBiprodIso (L A B : CochainComplex (ModuleCat.{0} R4) ℤ) :
    L ⊗ (A ⊞ B) ≅ (L ⊗ A) ⊞ (L ⊗ B) where
  hom := biprod.lift (𝟙 L ⊗ₘ biprod.fst) (𝟙 L ⊗ₘ biprod.snd)
  inv := biprod.desc (𝟙 L ⊗ₘ biprod.inl) (𝟙 L ⊗ₘ biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
      MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← whiskerLeft_add_ch, biprod.total, MonoidalCategory.whiskerLeft_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
          biprod.inl_fst, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
          ← MonoidalCategory.whiskerLeft_comp, biprod.inl_fst, MonoidalCategory.whiskerLeft_id]
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
          biprod.inl_snd, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
          ← MonoidalCategory.whiskerLeft_comp, biprod.inl_snd, whiskerLeft_zero_ch]
    · apply biprod.hom_ext
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
          biprod.inr_fst, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
          ← MonoidalCategory.whiskerLeft_comp, biprod.inr_fst, whiskerLeft_zero_ch]
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
          biprod.inr_snd, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
          ← MonoidalCategory.whiskerLeft_comp, biprod.inr_snd, MonoidalCategory.whiskerLeft_id]

noncomputable def YsIsoS1Biprod : Ys ≅ S1 ⊞ S1 := by
  let p0 : (Fin 2 → R4) →ₗ[R4] R4 :=
    { toFun := fun v => v 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p1 : (Fin 2 → R4) →ₗ[R4] R4 :=
    { toFun := fun v => v 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let i0 : R4 →ₗ[R4] (Fin 2 → R4) :=
    { toFun := fun r => ![r, 0]
      map_add' := fun a b => funext fun i => by fin_cases i <;> simp
      map_smul' := fun s a => funext fun i => by fin_cases i <;> simp }
  let i1 : R4 →ₗ[R4] (Fin 2 → R4) :=
    { toFun := fun r => ![0, r]
      map_add' := fun a b => funext fun i => by fin_cases i <;> simp
      map_smul' := fun s a => funext fun i => by fin_cases i <;> simp }
  let e : ModuleCat.of R4 (Fin 2 → R4) ≅ ModuleCat.of R4 R4 ⊞ ModuleCat.of R4 R4 :=
    { hom := biprod.lift (ModuleCat.ofHom p0) (ModuleCat.ofHom p1)
      inv := biprod.desc (ModuleCat.ofHom i0) (ModuleCat.ofHom i1)
      hom_inv_id := by
        rw [biprod.lift_desc]
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun v => funext fun i => ?_
        fin_cases i <;> simp [p0, p1, i0, i1]
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
              biprod.inl_fst]
            apply ModuleCat.hom_ext; exact LinearMap.ext fun r => rfl
          · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
              biprod.inl_snd]
            apply ModuleCat.hom_ext; exact LinearMap.ext fun r => rfl
        · apply biprod.hom_ext
          · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
              biprod.inr_fst]
            apply ModuleCat.hom_ext; exact LinearMap.ext fun r => rfl
          · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
              biprod.inr_snd]
            apply ModuleCat.hom_ext; exact LinearMap.ext fun r => rfl }
  let S := HomologicalComplex.single (ModuleCat.{0} R4) (ComplexShape.up ℤ) (-1)
  let iso2 : S.obj (ModuleCat.of R4 R4 ⊞ ModuleCat.of R4 R4) ≅
      S.obj (ModuleCat.of R4 R4) ⊞ S.obj (ModuleCat.of R4 R4) :=
    { hom := biprod.lift (S.map biprod.fst) (S.map biprod.snd)
      inv := biprod.desc (S.map biprod.inl) (S.map biprod.inr)
      hom_inv_id := by
        rw [biprod.lift_desc, ← S.map_comp, ← S.map_comp, ← S.map_add, biprod.total, S.map_id]
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
              biprod.inl_fst, ← S.map_comp, biprod.inl_fst, S.map_id]
          · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
              biprod.inl_snd, ← S.map_comp, biprod.inl_snd, S.map_zero]
        · apply biprod.hom_ext
          · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
              biprod.inr_fst, ← S.map_comp, biprod.inr_fst, S.map_zero]
          · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
              biprod.inr_snd, ← S.map_comp, biprod.inr_snd, S.map_id] }
  exact S.mapIso e ≪≫ iso2

noncomputable def homology_iso_of_homotopyEquiv {K₁ K₂ : CochainComplex (ModuleCat.{0} R4) ℤ}
    (e : HomotopyEquiv K₁ K₂) (n : ℤ) : K₁.homology n ≅ K₂.homology n where
  hom := HomologicalComplex.homologyMap e.hom n
  inv := HomologicalComplex.homologyMap e.inv n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp,
      e.homotopyHomInvId.homologyMap_eq n, HomologicalComplex.homologyMap_id]
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp,
      e.homotopyInvHomId.homologyMap_eq n, HomologicalComplex.homologyMap_id]

lemma even_z2Finrank_of_pos_j (i j : ℕ) :
    Even (z2Finrank ((tensorPow X0 i ⊗ tensorPow (mappingCone f0) (j + 1)).homology (-2))) := by
  let e0 : HomotopyEquiv (mappingCone f0) (S1 ⊞ S1) :=
    homotopyEquivY0Ys.trans (HomotopyEquiv.ofIso YsIsoS1Biprod)
  let e1 := tensorHomotopyEquivLeft (tensorPow (mappingCone f0) j) e0
  let e2 := tensorHomotopyEquivLeft (tensorPow X0 i) e1
  let Z := tensorPow X0 i ⊗ (tensorPow (mappingCone f0) j ⊗ S1)
  let isoBiprod :
      tensorPow X0 i ⊗ (tensorPow (mappingCone f0) j ⊗ (S1 ⊞ S1)) ≅ Z ⊞ Z :=
    ((curriedTensor _).obj (tensorPow X0 i)).mapIso
      (tensorBiprodIso (tensorPow (mappingCone f0) j) S1 S1) ≪≫
      tensorBiprodIso (tensorPow X0 i) _ _
  let e3 : HomotopyEquiv (tensorPow X0 i ⊗ tensorPow (mappingCone f0) (j + 1)) (Z ⊞ Z) :=
    e2.trans (HomotopyEquiv.ofIso isoBiprod)
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ) (-2)
  let isoHB : H.obj (Z ⊞ Z) ≅ (H.obj Z ⊞ H.obj Z : ModuleCat.{0} R4) :=
    { hom := biprod.lift (H.map biprod.fst) (H.map biprod.snd)
      inv := biprod.desc (H.map biprod.inl) (H.map biprod.inr)
      hom_inv_id := by
        rw [biprod.lift_desc, ← H.map_comp, ← H.map_comp, ← H.map_add, biprod.total, H.map_id]
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
              biprod.inl_fst, ← H.map_comp, biprod.inl_fst, H.map_id]
          · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
              biprod.inl_snd, ← H.map_comp, biprod.inl_snd, H.map_zero]
        · apply biprod.hom_ext
          · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
              biprod.inr_fst, ← H.map_comp, biprod.inr_fst, H.map_zero]
          · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
              biprod.inr_snd, ← H.map_comp, biprod.inr_snd, H.map_id] }
  let isoH : (tensorPow X0 i ⊗ tensorPow (mappingCone f0) (j + 1)).homology (-2) ≅
      (Z.homology (-2) ⊞ Z.homology (-2) : ModuleCat.{0} R4) :=
    homology_iso_of_homotopyEquiv e3 (-2) ≪≫ isoHB
  rw [z2Finrank_eq_of_iso isoH]
  exact even_z2Finrank_biprod_self (Z.homology (-2))

/-! #### Section 6: Concrete tensor powers `cPow k`, truncation `Ck k`, and `P_3 ≃ Ck 3` -/

def cPow0Obj (n : ℤ) : ModuleCat.{0} R4 :=
  if n = 0 then ModuleCat.of R4 R4 else ModuleCat.of R4 PUnit

noncomputable def cPow0 : CochainComplex (ModuleCat.{0} R4) ℤ where
  X := cPow0Obj
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

lemma cPow0_X_isZero {n : ℤ} (h : n ≠ 0) : IsZero (cPow0.X n) := by
  change IsZero (cPow0Obj n)
  dsimp [cPow0Obj]
  rw [if_neg h]
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R4 PUnit)

noncomputable def unitIsoCPow0 :
    𝟙_ (CochainComplex (ModuleCat.{0} R4) ℤ) ≅ cPow0 where
  hom :=
    { f := fun n =>
        if hn : n = 0 then
          (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
            (𝟙_ (ModuleCat.{0} R4)) n hn).hom ≫
            (eqToIso (by change cPow0Obj n = ModuleCat.of R4 R4
                         dsimp [cPow0Obj]; rw [if_pos hn])).inv
        else 0
      comm' := fun i j _ => by
        rw [unit_d_eq_zero, zero_comp]
        change _ ≫ (0 : cPow0.X i ⟶ cPow0.X j) = 0
        rw [comp_zero] }
  inv :=
    { f := fun n =>
        if hn : n = 0 then
          (eqToIso (by change cPow0Obj n = ModuleCat.of R4 R4
                       dsimp [cPow0Obj]; rw [if_pos hn])).hom ≫
            (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
              (𝟙_ (ModuleCat.{0} R4)) n hn).inv
        else 0
      comm' := fun i j _ => by
        rw [unit_d_eq_zero, comp_zero]
        change 0 = (0 : cPow0.X i ⟶ cPow0.X j) ≫ _
        rw [zero_comp] }
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn : n = 0
    · subst hn
      change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (ModuleCat.{0} R4))).hom ≫ eqToHom rfl) ≫
        (eqToHom rfl ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (ModuleCat.{0} R4))).inv) = _
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (𝟙_ (ModuleCat.{0} R4))).hom_inv_id
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (𝟙_ (ModuleCat.{0} R4)) n hn).eq_of_src _ _
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn : n = 0
    · subst hn
      change (eqToHom rfl ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (ModuleCat.{0} R4))).inv) ≫
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (ModuleCat.{0} R4))).hom ≫ eqToHom rfl) = _
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (𝟙_ (ModuleCat.{0} R4))).inv_hom_id
    · exact (cPow0_X_isZero hn).eq_of_src _ _

noncomputable def cPow : ℕ → CochainComplex (ModuleCat.{0} R4) ℤ
  | 0 => cPow0
  | k + 1 => tensorX0 (cPow k)

lemma tensorX0Map_comp {L₁ L₂ L₃ : CochainComplex (ModuleCat.{0} R4) ℤ}
    (g₁ : L₁ ⟶ L₂) (g₂ : L₂ ⟶ L₃) :
    tensorX0Map (g₁ ≫ g₂) = tensorX0Map g₁ ≫ tensorX0Map g₂ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun p => rfl

lemma tensorX0Inl_naturality {L₁ L₂ : CochainComplex (ModuleCat.{0} R4) ℤ} (g : L₁ ⟶ L₂) :
    tensorX0Inl L₁ ≫ tensorX0Map g = g ≫ tensorX0Inl L₂ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun c => ?_
  change (g.f (n + 1) 0, g.f (n + 1) 0, g.f n c) = (0, 0, g.f n c)
  simp

noncomputable def tensorRightIso {A B C : CochainComplex (ModuleCat.{0} R4) ℤ} (e : A ≅ B) :
    A ⊗ C ≅ B ⊗ C where
  hom := e.hom ⊗ₘ 𝟙 C
  inv := e.inv ⊗ₘ 𝟙 C
  hom_inv_id := by
    rw [tensorHom_comp_tensorHom, e.hom_inv_id, Category.id_comp, tensorHom_id, id_whiskerRight]
  inv_hom_id := by
    rw [tensorHom_comp_tensorHom, e.inv_hom_id, Category.id_comp, tensorHom_id, id_whiskerRight]

noncomputable def powIso : (k : ℕ) → tensorPow X0 k ≅ cPow k
  | 0 => unitIsoCPow0
  | k + 1 => tensorRightIso (powIso k) ≪≫ tensorX0Iso (cPow k)

lemma isZero_subsingleton {M : ModuleCat.{0} R4} (h : IsZero M) : Subsingleton M := by
  constructor
  intro a b
  have h0 : (𝟙 M : M ⟶ M) = 0 := h.eq_of_src _ _
  have ha : a = 0 := by rw [← apply_id a, h0, apply_zero]
  have hb : b = 0 := by rw [← apply_id b, h0, apply_zero]
  rw [ha, hb]

lemma isZero_prod3 {A B C : ModuleCat.{0} R4}
    (hA : IsZero A) (hB : IsZero B) (hC : IsZero C) :
    IsZero (ModuleCat.of R4 (A × B × C)) := by
  have _ : Subsingleton A := isZero_subsingleton hA
  have _ : Subsingleton B := isZero_subsingleton hB
  have _ : Subsingleton C := isZero_subsingleton hC
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R4 (A × B × C))

lemma cPow_X_isZero_lt (k : ℕ) : ∀ {n : ℤ}, n < -(k : ℤ) → IsZero ((cPow k).X n) := by
  induction k with
  | zero =>
    intro n hn
    exact cPow0_X_isZero (by omega)
  | succ k ih =>
    intro n hn
    change IsZero (ModuleCat.of R4 ((cPow k).X (n + 1) × (cPow k).X (n + 1) × (cPow k).X n))
    exact isZero_prod3 (ih (by push_cast at hn; omega)) (ih (by push_cast at hn; omega))
      (ih (by push_cast at hn; omega))

lemma cPow_X_isZero_gt (k : ℕ) : ∀ {n : ℤ}, 0 < n → IsZero ((cPow k).X n) := by
  induction k with
  | zero =>
    intro n hn
    exact cPow0_X_isZero (by omega)
  | succ k ih =>
    intro n hn
    change IsZero (ModuleCat.of R4 ((cPow k).X (n + 1) × (cPow k).X (n + 1) × (cPow k).X n))
    exact isZero_prod3 (ih (by omega)) (ih (by omega)) (ih hn)

def truncAboveObj (a : ℤ) (K : CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ) :
    ModuleCat.{0} R4 :=
  if a < n then K.X n else ModuleCat.of R4 PUnit

lemma truncAboveObj_pos {a n : ℤ} {K : CochainComplex (ModuleCat.{0} R4) ℤ} (h : a < n) :
    truncAboveObj a K n = K.X n := by
  dsimp [truncAboveObj]; rw [if_pos h]

lemma truncAboveObj_neg {a n : ℤ} {K : CochainComplex (ModuleCat.{0} R4) ℤ} (h : ¬ a < n) :
    truncAboveObj a K n = ModuleCat.of R4 PUnit := by
  dsimp [truncAboveObj]; rw [if_neg h]

noncomputable def truncAbove (a : ℤ) (K : CochainComplex (ModuleCat.{0} R4) ℤ) :
    CochainComplex (ModuleCat.{0} R4) ℤ where
  X := truncAboveObj a K
  d i j :=
    if hi : a < i then
      if hj : a < j then
        (eqToIso (truncAboveObj_pos hi)).hom ≫ K.d i j ≫ (eqToIso (truncAboveObj_pos hj)).inv
      else 0
    else 0
  shape i j h := by
    split_ifs with hi hj
    · rw [K.shape i j h, zero_comp, comp_zero]
    · rfl
    · rfl
  d_comp_d' i j k _ _ := by
    split_ifs with hi hj hk
    · simp only [Category.assoc]
      rw [← Category.assoc ((eqToIso (truncAboveObj_pos hj)).inv),
        Iso.inv_hom_id, Category.id_comp, ← Category.assoc (K.d i j), K.d_comp_d,
        zero_comp, comp_zero]
    all_goals simp

lemma truncAbove_X_isZero {a n : ℤ} (K : CochainComplex (ModuleCat.{0} R4) ℤ) (h : ¬ a < n) :
    IsZero ((truncAbove a K).X n) := by
  change IsZero (truncAboveObj a K n)
  rw [truncAboveObj_neg h]
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R4 PUnit)

lemma truncAbove_X_pos {a n : ℤ} (K : CochainComplex (ModuleCat.{0} R4) ℤ) (h : a < n) :
    (truncAbove a K).X n = K.X n := truncAboveObj_pos h

lemma truncAbove_d_pos {a i j : ℤ} (K : CochainComplex (ModuleCat.{0} R4) ℤ)
    (hi : a < i) (hj : a < j) :
    (truncAbove a K).d i j =
      (eqToIso (truncAbove_X_pos K hi)).hom ≫ K.d i j ≫
        (eqToIso (truncAbove_X_pos K hj)).inv := by
  dsimp only [truncAbove]
  rw [dif_pos hi, dif_pos hj]

lemma truncAbove_d_neg_left {a i j : ℤ} (K : CochainComplex (ModuleCat.{0} R4) ℤ)
    (hi : ¬ a < i) : (truncAbove a K).d i j = 0 := by
  dsimp only [truncAbove]
  rw [dif_neg hi]
  rfl

lemma truncAbove_d_neg_right {a i j : ℤ} (K : CochainComplex (ModuleCat.{0} R4) ℤ)
    (hj : ¬ a < j) : (truncAbove a K).d i j = 0 := by
  dsimp only [truncAbove]
  split_ifs <;> rfl

noncomputable def truncIncl (a : ℤ) (K : CochainComplex (ModuleCat.{0} R4) ℤ) :
    truncAbove a K ⟶ K where
  f n := if hn : a < n then (eqToIso (truncAbove_X_pos K hn)).hom else 0
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    by_cases hi : a < i
    · have hj : a < j := by omega
      rw [truncAbove_d_pos K hi hj, dif_pos hi, dif_pos hj, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    · rw [truncAbove_d_neg_left K hi, dif_neg hi, zero_comp, zero_comp]

lemma truncIncl_f_pos {a n : ℤ} (K : CochainComplex (ModuleCat.{0} R4) ℤ) (hn : a < n) :
    (truncIncl a K).f n = (eqToIso (truncAbove_X_pos K hn)).hom := by
  change (if hn' : a < n then _ else 0) = _
  rw [dif_pos hn]

noncomputable def truncLift {a : ℤ} {L K : CochainComplex (ModuleCat.{0} R4) ℤ}
    (g : L ⟶ K) (hg : ∀ n : ℤ, ¬ a < n → g.f n = 0) : L ⟶ truncAbove a K where
  f n := if hn : a < n then g.f n ≫ (eqToIso (truncAbove_X_pos K hn)).inv else 0
  comm' i j hij := by
    by_cases hj : a < j
    · by_cases hi : a < i
      · rw [truncAbove_d_pos K hi hj, dif_pos hi, dif_pos hj, Category.assoc,
          ← Category.assoc (eqToIso _).inv, Iso.inv_hom_id, Category.id_comp,
          ← Category.assoc, g.comm, Category.assoc]
      · rw [truncAbove_d_neg_left K hi, dif_neg hi, dif_pos hj, zero_comp, ← Category.assoc,
          ← g.comm, hg i hi, zero_comp, zero_comp]
    · rw [truncAbove_d_neg_right K hj, dif_neg hj, comp_zero, comp_zero]

lemma truncLift_comp_truncIncl {a : ℤ} {L K : CochainComplex (ModuleCat.{0} R4) ℤ}
    (g : L ⟶ K) (hg : ∀ n : ℤ, ¬ a < n → g.f n = 0) :
    truncLift g hg ≫ truncIncl a K = g := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : a < n
  · change (if hn' : a < n then g.f n ≫ (eqToIso (truncAbove_X_pos K hn')).inv else 0) ≫
        (if hn' : a < n then (eqToIso (truncAbove_X_pos K hn')).hom else 0) = g.f n
    rw [dif_pos hn, dif_pos hn, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change (if hn' : a < n then g.f n ≫ (eqToIso (truncAbove_X_pos K hn')).inv else 0) ≫
        (if hn' : a < n then (eqToIso (truncAbove_X_pos K hn')).hom else 0) = g.f n
    rw [dif_neg hn, zero_comp, hg n hn]

lemma truncIncl_cancel {a : ℤ} {L K : CochainComplex (ModuleCat.{0} R4) ℤ}
    {g₁ g₂ : L ⟶ truncAbove a K}
    (h : g₁ ≫ truncIncl a K = g₂ ≫ truncIncl a K) : g₁ = g₂ := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : a < n
  · have hfn : g₁.f n ≫ (truncIncl a K).f n = g₂.f n ≫ (truncIncl a K).f n :=
      congrArg (fun φ => φ.f n) h
    rw [truncIncl_f_pos K hn] at hfn
    exact (cancel_mono (eqToIso (truncAbove_X_pos K hn)).hom).mp hfn
  · exact (truncAbove_X_isZero K hn).eq_of_tgt _ _

noncomputable abbrev Ck (k : ℕ) : CochainComplex (ModuleCat.{0} R4) ℤ :=
  truncAbove (-(k : ℤ)) (cPow k)

/-- Exact sequence `0 → Ck (k+1) → cPow (k+1) ⊞ tensorX0 (Ck (k+1)) → Ck (k+2) → 0`. -/
noncomputable def SConcrete (k : ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R4) ℤ) :=
  let m := k + 1
  let incM : Ck m ⟶ cPow m := truncIncl (-(m : ℤ)) (cPow m)
  let fS : Ck m ⟶ cPow m ⊞ tensorX0 (Ck m) :=
    biprod.lift incM (tensorX0Inl (Ck m))
  let inlM : cPow m ⟶ cPow (m + 1) := tensorX0Inl (cPow m)
  let mapM : tensorX0 (Ck m) ⟶ cPow (m + 1) := tensorX0Map incM
  let g1 : cPow m ⟶ Ck (m + 1) :=
    truncLift inlM fun n hn => by
      exact (cPow_X_isZero_lt m (by push_cast at hn ⊢; omega)).eq_of_src _ _
  let g2 : tensorX0 (Ck m) ⟶ Ck (m + 1) :=
    truncLift mapM fun n hn => by
      have hz : IsZero ((tensorX0 (Ck m)).X n) :=
        isZero_prod3
          (truncAbove_X_isZero (cPow m) (by push_cast at hn ⊢; omega))
          (truncAbove_X_isZero (cPow m) (by push_cast at hn ⊢; omega))
          (truncAbove_X_isZero (cPow m) (by push_cast at hn ⊢; omega))
      exact hz.eq_of_src _ _
  let gS : cPow m ⊞ tensorX0 (Ck m) ⟶ Ck (m + 1) := biprod.desc g1 g2
  ShortComplex.mk fS gS (by
    apply truncIncl_cancel
    rw [Category.assoc, zero_comp]
    dsimp [fS, gS, g1, g2]
    rw [biprod.lift_desc_assoc, Preadditive.add_comp, Category.assoc, Category.assoc,
      truncLift_comp_truncIncl, truncLift_comp_truncIncl]
    change incM ≫ tensorX0Inl (cPow m) + tensorX0Inl (Ck m) ≫ tensorX0Map incM = 0
    rw [tensorX0Inl_naturality incM]
    apply HomologicalComplex.hom_ext
    intro n
    exact R4.hom_add_self _)

lemma SConcrete_shortExact (k : ℕ) : (SConcrete k).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let m := k + 1
  let Sn := (SConcrete k).map (HomologicalComplex.eval (ModuleCat.{0} R4) (ComplexShape.up ℤ) n)
  let inlN : (cPow m).X n ⟶ Sn.X₂ :=
    (biprod.inl : cPow m ⟶ cPow m ⊞ tensorX0 (Ck m)).f n
  let inrN : (tensorX0 (Ck m)).X n ⟶ Sn.X₂ :=
    (biprod.inr : tensorX0 (Ck m) ⟶ cPow m ⊞ tensorX0 (Ck m)).f n
  let fstN : Sn.X₂ ⟶ (cPow m).X n :=
    (biprod.fst : cPow m ⊞ tensorX0 (Ck m) ⟶ cPow m).f n
  let sndN : Sn.X₂ ⟶ (tensorX0 (Ck m)).X n :=
    (biprod.snd : cPow m ⊞ tensorX0 (Ck m) ⟶ tensorX0 (Ck m)).f n
  have htot : fstN ≫ inlN + sndN ≫ inrN = 𝟙 Sn.X₂ :=
    congrArg (fun φ => φ.f n) (biprod.total (X := cPow m) (Y := tensorX0 (Ck m)))
  have hif : inlN ≫ fstN = 𝟙 _ :=
    congrArg (fun φ => φ.f n) (biprod.inl_fst (X := cPow m) (Y := tensorX0 (Ck m)))
  have hrf : inrN ≫ fstN = 0 :=
    congrArg (fun φ => φ.f n) (biprod.inr_fst (X := cPow m) (Y := tensorX0 (Ck m)))
  have his : inlN ≫ sndN = 0 :=
    congrArg (fun φ => φ.f n) (biprod.inl_snd (X := cPow m) (Y := tensorX0 (Ck m)))
  have hrs : inrN ≫ sndN = 𝟙 _ :=
    congrArg (fun φ => φ.f n) (biprod.inr_snd (X := cPow m) (Y := tensorX0 (Ck m)))
  have hfn_fst : Sn.f ≫ fstN = (truncIncl (-(m : ℤ)) (cPow m)).f n :=
    congrArg (fun φ : Ck m ⟶ cPow m => φ.f n)
      (biprod.lift_fst (truncIncl (-(m : ℤ)) (cPow m)) (tensorX0Inl (Ck m)))
  have hfn_snd : Sn.f ≫ sndN = (tensorX0Inl (Ck m)).f n :=
    congrArg (fun φ : Ck m ⟶ tensorX0 (Ck m) => φ.f n)
      (biprod.lift_snd (truncIncl (-(m : ℤ)) (cPow m)) (tensorX0Inl (Ck m)))
  have hgn_inl : inlN ≫ Sn.g ≫ (truncIncl (-(↑(m + 1) : ℤ)) (cPow (m + 1))).f n =
      (tensorX0Inl (cPow m)).f n := by
    have h1 : (biprod.inl : cPow m ⟶ _) ≫ (SConcrete k).g ≫
        truncIncl (-(↑(m + 1) : ℤ)) (cPow (m + 1)) =
        (tensorX0Inl (cPow m) : cPow m ⟶ cPow (m + 1)) := by
      dsimp only [SConcrete]
      rw [biprod.inl_desc_assoc]
      exact truncLift_comp_truncIncl (tensorX0Inl (cPow m) : cPow m ⟶ cPow (m + 1)) _
    exact congrArg (fun φ : cPow m ⟶ cPow (m + 1) => φ.f n) h1
  have hgn_inr : inrN ≫ Sn.g ≫ (truncIncl (-(↑(m + 1) : ℤ)) (cPow (m + 1))).f n =
      (tensorX0Map (truncIncl (-(m : ℤ)) (cPow m))).f n := by
    have h1 : (biprod.inr : tensorX0 (Ck m) ⟶ _) ≫ (SConcrete k).g ≫
        truncIncl (-(↑(m + 1) : ℤ)) (cPow (m + 1)) =
        (tensorX0Map (truncIncl (-(m : ℤ)) (cPow m)) : tensorX0 (Ck m) ⟶ cPow (m + 1)) := by
      dsimp only [SConcrete]
      rw [biprod.inr_desc_assoc]
      exact truncLift_comp_truncIncl
        (tensorX0Map (truncIncl (-(m : ℤ)) (cPow m)) : tensorX0 (Ck m) ⟶ cPow (m + 1)) _
    exact congrArg (fun φ : tensorX0 (Ck m) ⟶ cPow (m + 1) => φ.f n) h1
  have hdecomp : ∀ z : Sn.X₂, z = inlN (fstN z) + inrN (sndN z) := fun z => by
    change z = (fstN ≫ inlN) z + (sndN ≫ inrN) z
    rw [← apply_add, htot, apply_id]
  by_cases hlow : n ≤ -(↑(m + 1) : ℤ)
  · have hZ1 : IsZero Sn.X₁ := truncAbove_X_isZero (cPow m) (by push_cast at hlow ⊢; omega)
    have hZ3 : IsZero Sn.X₃ := truncAbove_X_isZero (cPow (m + 1)) (by omega)
    have hZa : IsZero ((cPow m).X n) := cPow_X_isZero_lt m (by push_cast at hlow ⊢; omega)
    have hZb : IsZero ((tensorX0 (Ck m)).X n) :=
      isZero_prod3
        (truncAbove_X_isZero (cPow m) (by push_cast at hlow ⊢; omega))
        (truncAbove_X_isZero (cPow m) (by push_cast at hlow ⊢; omega))
        (truncAbove_X_isZero (cPow m) (by push_cast at hlow ⊢; omega))
    have hZ2 : IsZero Sn.X₂ := by
      apply isZero_of_id_eq_zero
      rw [← htot, hZa.eq_of_tgt fstN 0, hZb.eq_of_tgt sndN 0, zero_comp, zero_comp, add_zero]
    have _ : Subsingleton Sn.X₁ := isZero_subsingleton hZ1
    have _ : Subsingleton Sn.X₂ := isZero_subsingleton hZ2
    have _ : Subsingleton Sn.X₃ := isZero_subsingleton hZ3
    have _ : Mono Sn.f := by
      rw [ModuleCat.mono_iff_injective]; intro a b _; exact Subsingleton.elim a b
    have _ : Epi Sn.g := by
      rw [ModuleCat.epi_iff_surjective]; intro y; exact ⟨0, Subsingleton.elim _ y⟩
    have hex : Sn.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]; intro x _; exact ⟨0, Subsingleton.elim _ x⟩
    exact ShortComplex.ShortExact.mk hex
  · have hgt2 : -(↑(m + 1) : ℤ) < n := by omega
    let e3 : Sn.X₃ ≅ (cPow (m + 1)).X n := eqToIso (truncAbove_X_pos (cPow (m + 1)) hgt2)
    have he3 : (truncIncl (-(↑(m + 1) : ℤ)) (cPow (m + 1))).f n = e3.hom :=
      truncIncl_f_pos (cPow (m + 1)) hgt2
    have hgn_inl' : inlN ≫ Sn.g ≫ e3.hom = (tensorX0Inl (cPow m)).f n := by
      rw [← he3]; exact hgn_inl
    have hgn_inr' : inrN ≫ Sn.g ≫ e3.hom =
        (tensorX0Map (truncIncl (-(m : ℤ)) (cPow m))).f n := by
      rw [← he3]; exact hgn_inr
    have hgt_succ : -(m : ℤ) < n + 1 := by push_cast at hgt2 ⊢; omega
    let e1s : (Ck m).X (n + 1) ≅ (cPow m).X (n + 1) :=
      eqToIso (truncAbove_X_pos (cPow m) hgt_succ)
    have he1s : (truncIncl (-(m : ℤ)) (cPow m)).f (n + 1) = e1s.hom :=
      truncIncl_f_pos (cPow m) hgt_succ
    have h_g_lin : ∀ x : Sn.X₂, e3.hom (Sn.g x) =
        (tensorX0Inl (cPow m)).f n (fstN x) +
        (tensorX0Map (truncIncl (-(m : ℤ)) (cPow m))).f n (sndN x) := by
      intro x
      conv_lhs => rw [hdecomp x]
      rw [map_add, map_add, ← apply_comp Sn.g e3.hom, ← apply_comp Sn.g e3.hom,
        ← apply_comp inlN (Sn.g ≫ e3.hom), ← apply_comp inrN (Sn.g ≫ e3.hom),
        hgn_inl', hgn_inr']
      rfl
    by_cases hmid : n = -(m : ℤ)
    · have hZ1 : IsZero Sn.X₁ := truncAbove_X_isZero (cPow m) (by omega)
      have _ : Subsingleton Sn.X₁ := isZero_subsingleton hZ1
      have _ : Mono Sn.f := by
        rw [ModuleCat.mono_iff_injective]; intro a b _; exact Subsingleton.elim a b
      have hsub0 : Subsingleton ((Ck m).X n) := isZero_subsingleton hZ1
      have h_g_eval : ∀ x : Sn.X₂, e3.hom (Sn.g x) =
          (e1s.hom (sndN x).1, e1s.hom (sndN x).2.1, fstN x) := by
        intro x
        rw [h_g_lin x]
        change (0, 0, fstN x) +
          ((truncIncl (-(m : ℤ)) (cPow m)).f (n + 1) (sndN x).1,
           (truncIncl (-(m : ℤ)) (cPow m)).f (n + 1) (sndN x).2.1,
           (truncIncl (-(m : ℤ)) (cPow m)).f n (sndN x).2.2) = _
        have hz0 : (sndN x).2.2 = 0 := Subsingleton.elim _ _
        rw [he1s, hz0, map_zero]
        exact Prod.ext (zero_add _) (Prod.ext (zero_add _) (add_zero _))
      have _ : Epi Sn.g := by
        rw [ModuleCat.epi_iff_surjective]
        intro y
        let p : (cPow m).X (n + 1) × (cPow m).X (n + 1) × (cPow m).X n := e3.hom y
        let tup : (tensorX0 (Ck m)).X n := (e1s.inv p.1, e1s.inv p.2.1, 0)
        let x : Sn.X₂ := inlN p.2.2 + inrN tup
        refine ⟨x, ?_⟩
        apply (ModuleCat.mono_iff_injective e3.hom).mp inferInstance
        rw [h_g_eval]
        have hfx : fstN x = p.2.2 := by
          dsimp [x]
          rw [map_add, ← apply_comp inlN fstN, ← apply_comp inrN fstN, hif, hrf,
            apply_id, apply_zero, add_zero]
        have hsx : sndN x = tup := by
          dsimp [x]
          rw [map_add, ← apply_comp inlN sndN, ← apply_comp inrN sndN, his, hrs,
            apply_zero, apply_id, zero_add]
        rw [hfx, hsx]
        dsimp only [tup]
        rw [← apply_comp e1s.inv e1s.hom, e1s.inv_hom_id, apply_id,
          ← apply_comp e1s.inv e1s.hom, e1s.inv_hom_id, apply_id]
        rfl
      have hex : Sn.Exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have h0 : e3.hom (Sn.g x) = 0 := by rw [hx, map_zero]
        rw [h_g_eval] at h0
        have hf0 : fstN x = 0 := congrArg (fun q => q.2.2) h0
        have hs1 : (sndN x).1 = 0 := by
          apply (ModuleCat.mono_iff_injective e1s.hom).mp inferInstance
          rw [map_zero]
          exact congrArg (fun q => q.1) h0
        have hs2 : (sndN x).2.1 = 0 := by
          apply (ModuleCat.mono_iff_injective e1s.hom).mp inferInstance
          rw [map_zero]
          exact congrArg (fun q => q.2.1) h0
        have hs3 : (sndN x).2.2 = 0 := Subsingleton.elim _ _
        have hs0 : sndN x = 0 := Prod.ext hs1 (Prod.ext hs2 hs3)
        refine ⟨0, ?_⟩
        rw [map_zero, hdecomp x, hf0, hs0, map_zero, map_zero, add_zero]
      exact ShortComplex.ShortExact.mk hex
    · have hgt1 : -(m : ℤ) < n := by push_cast at hgt2 ⊢; omega
      let e1 : (Ck m).X n ≅ (cPow m).X n := eqToIso (truncAbove_X_pos (cPow m) hgt1)
      have he1 : (truncIncl (-(m : ℤ)) (cPow m)).f n = e1.hom :=
        truncIncl_f_pos (cPow m) hgt1
      have _ : Mono Sn.f := by
        rw [ModuleCat.mono_iff_injective]
        intro a b hab
        have h1 : fstN (Sn.f a) = fstN (Sn.f b) := congrArg fstN hab
        rw [← apply_comp Sn.f fstN, ← apply_comp Sn.f fstN, hfn_fst, he1] at h1
        exact (ModuleCat.mono_iff_injective e1.hom).mp inferInstance h1
      have h_g_eval : ∀ x : Sn.X₂, e3.hom (Sn.g x) =
          (e1s.hom (sndN x).1, e1s.hom (sndN x).2.1, fstN x + e1.hom (sndN x).2.2) := by
        intro x
        rw [h_g_lin x]
        change (0, 0, fstN x) +
          ((truncIncl (-(m : ℤ)) (cPow m)).f (n + 1) (sndN x).1,
           (truncIncl (-(m : ℤ)) (cPow m)).f (n + 1) (sndN x).2.1,
           (truncIncl (-(m : ℤ)) (cPow m)).f n (sndN x).2.2) = _
        rw [he1s, he1]
        exact Prod.ext (zero_add _) (Prod.ext (zero_add _) rfl)
      have _ : Epi Sn.g := by
        rw [ModuleCat.epi_iff_surjective]
        intro y
        let p : (cPow m).X (n + 1) × (cPow m).X (n + 1) × (cPow m).X n := e3.hom y
        let tup : (tensorX0 (Ck m)).X n := (e1s.inv p.1, e1s.inv p.2.1, e1.inv p.2.2)
        let x : Sn.X₂ := inrN tup
        refine ⟨x, ?_⟩
        apply (ModuleCat.mono_iff_injective e3.hom).mp inferInstance
        rw [h_g_eval]
        have hfx : fstN x = 0 := by
          dsimp [x]; rw [← apply_comp inrN fstN, hrf, apply_zero]
        have hsx : sndN x = tup := by
          dsimp [x]; rw [← apply_comp inrN sndN, hrs, apply_id]
        rw [hfx, hsx, zero_add]
        dsimp only [tup]
        rw [← apply_comp e1s.inv e1s.hom, e1s.inv_hom_id, apply_id,
          ← apply_comp e1s.inv e1s.hom, e1s.inv_hom_id, apply_id,
          ← apply_comp e1.inv e1.hom, e1.inv_hom_id, apply_id]
        rfl
      have hex : Sn.Exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have h0 : e3.hom (Sn.g x) = 0 := by rw [hx, map_zero]
        rw [h_g_eval] at h0
        have hs1 : (sndN x).1 = 0 := by
          apply (ModuleCat.mono_iff_injective e1s.hom).mp inferInstance
          rw [map_zero]; exact congrArg (fun q => q.1) h0
        have hs2 : (sndN x).2.1 = 0 := by
          apply (ModuleCat.mono_iff_injective e1s.hom).mp inferInstance
          rw [map_zero]; exact congrArg (fun q => q.2.1) h0
        have hsum0 : fstN x + e1.hom (sndN x).2.2 = 0 := congrArg (fun q => q.2.2) h0
        have hfst_eq : fstN x = e1.hom (sndN x).2.2 := by
          have h1 := congrArg (fun t => t + e1.hom (sndN x).2.2) hsum0
          dsimp only at h1
          rw [add_assoc, R4.mod_add_self, add_zero, zero_add] at h1
          exact h1
        let a : Sn.X₁ := (sndN x).2.2
        refine ⟨a, ?_⟩
        have hfx : fstN (Sn.f a) = fstN x := by
          rw [← apply_comp Sn.f fstN, hfn_fst, he1, hfst_eq]
          rfl
        have hsx : sndN (Sn.f a) = sndN x := by
          rw [← apply_comp Sn.f sndN, hfn_snd]
          exact Prod.ext hs1.symm (Prod.ext hs2.symm rfl)
        conv_lhs => rw [hdecomp (Sn.f a)]
        conv_rhs => rw [hdecomp x]
        rw [hfx, hsx]
      exact ShortComplex.ShortExact.mk hex

lemma puncturedCube_qiso_Ck :
    ∀ k : ℕ, ∃ ψ : (puncturedCubeData X0 f0 k).1 ⟶ Ck (k + 1),
      (let _ := HasDerivedCategory.standard (ModuleCat.{0} R4)
       IsIso ((DerivedCategory.Q (C := ModuleCat.{0} R4)).map ψ)) ∧
      ψ ≫ truncIncl (-(↑(k + 1) : ℤ)) (cPow (k + 1)) =
        (puncturedCubeData X0 f0 k).2 ≫ (powIso (k + 1)).hom := by
  intro k
  induction k with
  | zero =>
    let inl0 : cPow0 ⟶ cPow 1 := tensorX0Inl cPow0
    let ψ0 : cPow0 ⟶ Ck 1 :=
      truncLift inl0 fun n hn => by
        exact (cPow0_X_isZero (by omega)).eq_of_src _ _
    have hψ0_iso : IsIso ψ0 := by
      have hdeg : ∀ n : ℤ, IsIso (ψ0.f n) := by
        intro n
        by_cases h0 : n = 0
        · subst h0
          have hgt : -(1 : ℤ) < 0 := by omega
          let e1 : (Ck 1).X 0 ≅ (cPow 1).X 0 := eqToIso (truncAboveObj_pos hgt)
          have hinv : ∃ g : (Ck 1).X 0 ⟶ cPow0.X 0, ψ0.f 0 ≫ g = 𝟙 _ ∧ g ≫ ψ0.f 0 = 𝟙 _ := by
            let pr : (cPow 1).X 0 ⟶ cPow0.X 0 :=
              ModuleCat.ofHom
                ({ toFun := fun p => p.2.2
                   map_add' := fun _ _ => rfl
                   map_smul' := fun _ _ => rfl } :
                  (cPow0.X 1 × cPow0.X 1 × cPow0.X 0) →ₗ[R4] cPow0.X 0)
            have hψ0f : ψ0.f 0 = inl0.f 0 ≫ e1.inv := by
              change (if hn : -(1 : ℤ) < 0 then inl0.f 0 ≫ (eqToIso _).inv else 0) = _
              rw [dif_pos hgt]
            refine ⟨e1.hom ≫ pr, ?_, ?_⟩
            · rw [hψ0f, Category.assoc, ← Category.assoc e1.inv, e1.inv_hom_id,
                Category.id_comp]
              apply ModuleCat.hom_ext
              exact LinearMap.ext fun r => rfl
            · rw [hψ0f, ← Category.assoc, Category.assoc e1.hom]
              have hcomp : pr ≫ inl0.f 0 = 𝟙 ((cPow 1).X 0) := by
                apply ModuleCat.hom_ext
                refine LinearMap.ext fun p => ?_
                have _ : Subsingleton ((cPow 0).X (0 + 1)) :=
                  isZero_subsingleton (cPow0_X_isZero (by omega))
                exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)
              rw [hcomp, Category.comp_id, e1.hom_inv_id]
          rcases hinv with ⟨g, h1, h2⟩
          exact ⟨⟨g, h1, h2⟩⟩
        · have hz1 : IsZero (cPow0.X n) := cPow0_X_isZero h0
          have hz2 : IsZero ((Ck 1).X n) := by
            by_cases hgt : -(1 : ℤ) < n
            · have hpos : 0 < n := by omega
              let e1 : (Ck 1).X n ≅ (cPow 1).X n := eqToIso (truncAbove_X_pos (cPow 1) hgt)
              exact IsZero.of_iso (cPow_X_isZero_gt 1 hpos) e1
            · exact truncAbove_X_isZero (cPow 1) hgt
          exact ⟨⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩⟩
      exact HomologicalComplex.Hom.isIso_of_components ψ0
    let ψ : (puncturedCubeData X0 f0 0).1 ⟶ Ck 1 := unitIsoCPow0.hom ≫ ψ0
    refine ⟨ψ, ?_, ?_⟩
    · let _ := HasDerivedCategory.standard (ModuleCat.{0} R4)
      exact ((DerivedCategory.Q (C := ModuleCat.{0} R4)).mapIso
        (unitIsoCPow0 ≪≫ @asIso _ _ _ _ ψ0 hψ0_iso)).isIso_hom
    · dsimp [ψ, ψ0, puncturedCubeData, powIso, tensorRightIso]
      rw [Category.assoc, truncLift_comp_truncIncl]
      change unitIsoCPow0.hom ≫ tensorX0Inl cPow0 =
        ((ρ_ (𝟙_ _)).inv ≫ (𝟙 (𝟙_ _) ⊗ₘ f0)) ≫
          ((unitIsoCPow0.hom ⊗ₘ 𝟙 X0) ≫ (tensorX0Iso cPow0).hom)
      have hnat : (𝟙 (𝟙_ _) ⊗ₘ f0) ≫ (unitIsoCPow0.hom ⊗ₘ 𝟙 X0) =
          (unitIsoCPow0.hom ⊗ₘ 𝟙 (𝟙_ _)) ≫ (𝟙 cPow0 ⊗ₘ f0) := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id, Category.comp_id, Category.id_comp]
      rw [Category.assoc, ← Category.assoc (𝟙 _ ⊗ₘ f0), hnat, Category.assoc,
        id_tensor_f0_comp_tensorX0Iso, ← Category.assoc, ← Category.assoc]
      have hρ : ((ρ_ (𝟙_ (CochainComplex (ModuleCat.{0} R4) ℤ))).inv ≫
          (unitIsoCPow0.hom ⊗ₘ 𝟙 (𝟙_ _))) ≫ (ρ_ cPow0).hom = unitIsoCPow0.hom := by
        rw [Category.assoc, tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]
      rw [hρ]
  | succ k ih =>
    rcases ih with ⟨ψk, hQψk, hcompat⟩
    let _ := HasDerivedCategory.standard (ModuleCat.{0} R4)
    let Q := DerivedCategory.Q (C := ModuleCat.{0} R4)
    let Pk := (puncturedCubeData X0 f0 k).1
    let uk := (puncturedCubeData X0 f0 k).2
    let φk : Pk ⊗ 𝟙_ _ ⟶ (tensorPow X0 (k + 1) ⊗ 𝟙_ _) ⊞ (Pk ⊗ X0) :=
      biprod.lift (uk ⊗ₘ 𝟙 _) (-(𝟙 Pk ⊗ₘ f0))
    let βk : (tensorPow X0 (k + 1) ⊗ 𝟙_ _) ⊞ (Pk ⊗ X0) ⟶ tensorPow X0 (k + 1) ⊗ X0 :=
      biprod.desc (𝟙 _ ⊗ₘ f0) (uk ⊗ₘ 𝟙 X0)
    let τ1 : Pk ⊗ 𝟙_ _ ⟶ (SConcrete k).X₁ := (ρ_ Pk).hom ≫ ψk
    let τ2a : tensorPow X0 (k + 1) ⊗ 𝟙_ _ ⟶ cPow (k + 1) :=
      (ρ_ (tensorPow X0 (k + 1))).hom ≫ (powIso (k + 1)).hom
    let τ2b : Pk ⊗ X0 ⟶ tensorX0 (Ck (k + 1)) := (tensorX0Iso Pk).hom ≫ tensorX0Map ψk
    let τ2 : (tensorPow X0 (k + 1) ⊗ 𝟙_ _) ⊞ (Pk ⊗ X0) ⟶ (SConcrete k).X₂ :=
      biprod.map τ2a τ2b
    have hsq : φk ≫ τ2 = τ1 ≫ (SConcrete k).f := by
      apply biprod.hom_ext
      · dsimp [φk, τ1, τ2, τ2a, SConcrete]
        rw [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, Category.assoc,
          biprod.lift_fst, tensorHom_id, ← Category.assoc, rightUnitor_naturality,
          Category.assoc, Category.assoc]
        exact congrArg ((ρ_ Pk).hom ≫ ·) hcompat.symm
      · dsimp [φk, τ1, τ2, τ2b, SConcrete]
        rw [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, Category.assoc,
          biprod.lift_snd, R4.ch_hom_neg_eq, ← Category.assoc, id_tensor_f0_comp_tensorX0Iso,
          Category.assoc, tensorX0Inl_naturality, Category.assoc]
    let mcMap := mappingCone.map φk (SConcrete k).f τ1 τ2 hsq
    let ψ : mappingCone φk ⟶ (SConcrete k).X₃ :=
      mcMap ≫ mappingCone.descShortComplex (SConcrete k)
    have hQτ1 : IsIso (Q.map τ1) := by
      have h : IsIso (Q.map ((ρ_ Pk).hom ≫ ψk)) := by
        rw [Q.map_comp]
        have _ : IsIso (Q.map (ρ_ Pk).hom) := inferInstance
        have _ : IsIso (Q.map ψk) := hQψk
        exact IsIso.comp_isIso
      exact h
    have hQτ2 : IsIso (Q.map τ2) := by
      have hq_a : QuasiIso τ2a := by
        have _ : IsIso τ2a := IsIso.comp_isIso
        exact (HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso τ2a).mp inferInstance
      have hQ_b : IsIso (Q.map τ2b) := by
        dsimp [τ2b]
        rw [CategoryTheory.Functor.map_comp]
        have _ : IsIso (Q.map (tensorX0Iso Pk).hom) := inferInstance
        have _ : IsIso (Q.map (tensorX0Map ψk)) := isIso_Q_map_tensorX0Map ψk hQψk
        exact IsIso.comp_isIso
      have hq_b : QuasiIso τ2b :=
        (HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso τ2b).mp hQ_b
      have _ : QuasiIso τ2a := hq_a
      have _ : QuasiIso τ2b := hq_b
      exact (HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso τ2).mpr
        (quasiIso_biprod_map τ2a τ2b)
    have hQmc : IsIso (Q.map mcMap) := by
      let tMap := Q.mapTriangle.map (mappingCone.triangleMap φk (SConcrete k).f τ1 τ2 hsq)
      exact Pretriangulated.isIso₃_of_isIso₁₂ tMap
        (DerivedCategory.mappingCone_triangle_distinguished φk)
        (DerivedCategory.mappingCone_triangle_distinguished (SConcrete k).f)
        hQτ1 hQτ2
    have hQdesc : IsIso (Q.map (mappingCone.descShortComplex (SConcrete k))) :=
      (HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso _).mpr
        (mappingCone.quasiIso_descShortComplex (SConcrete_shortExact k))
    refine ⟨ψ, ?_, ?_⟩
    · change IsIso (Q.map (mcMap ≫ mappingCone.descShortComplex (SConcrete k)))
      rw [Q.map_comp]
      have _ : IsIso (Q.map mcMap) := hQmc
      have _ : IsIso (Q.map (mappingCone.descShortComplex (SConcrete k))) := hQdesc
      exact IsIso.comp_isIso
    · have heqφβ : HomComplex.δ (-1) 0 0 = HomComplex.Cochain.ofHom (φk ≫ βk) := by
        rw [HomComplex.δ_zero, ← HomComplex.Cochain.ofHom_zero]
        congr 1
        symm
        dsimp [φk, βk]
        rw [biprod.lift_desc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
          Preadditive.neg_comp, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
          add_neg_cancel]
      let inc2 : (SConcrete k).X₃ ⟶ cPow (k + 2) :=
        truncIncl (-(↑(k + 2) : ℤ)) (cPow (k + 2))
      let p2 : tensorPow X0 (k + 1) ⊗ X0 ⟶ cPow (k + 2) := (powIso (k + 2)).hom
      apply HomologicalComplex.hom_ext
      intro n
      change (ψ ≫ inc2).f n =
        (mappingCone.desc φk 0 βk heqφβ ≫ p2).f n
      rw [mappingCone.ext_from_iff φk (n + 1) n rfl]
      constructor
      · have hL : (mappingCone.inl φk).v (n + 1) n (by omega) ≫ mcMap.f n =
            τ1.f (n + 1) ≫ (mappingCone.inl (SConcrete k).f).v (n + 1) n (by omega) := by
          dsimp only [mcMap, mappingCone.map, mappingCone.mapOfHomotopy]
          rw [mappingCone.inl_v_desc_f,
            HomComplex.Cochain.comp_v _ _ (zero_add (-1)) (n + 1) (n + 1) n
              (add_zero (n + 1)) (by omega),
            HomComplex.Cochain.ofHom_v]
        change (mappingCone.inl φk).v (n + 1) n (by omega) ≫
            (mcMap.f n ≫ (mappingCone.descShortComplex (SConcrete k)).f n) ≫ inc2.f n =
          (mappingCone.inl φk).v (n + 1) n (by omega) ≫
            (mappingCone.desc φk 0 βk heqφβ).f n ≫ p2.f n
        rw [← Category.assoc ((mappingCone.inl φk).v _ _ _),
          ← Category.assoc ((mappingCone.inl φk).v _ _ _), hL, Category.assoc (τ1.f (n + 1)),
          mappingCone.inl_v_descShortComplex_f, comp_zero, zero_comp,
          ← Category.assoc ((mappingCone.inl φk).v _ _ _),
          mappingCone.inl_v_desc_f, HomComplex.Cochain.zero_v, zero_comp]
      · have hmr : (mappingCone.inr φk).f n ≫ mcMap.f n =
            τ2.f n ≫ (mappingCone.inr (SConcrete k).f).f n := by
          dsimp only [mcMap, mappingCone.map, mappingCone.mapOfHomotopy]
          rw [mappingCone.inr_f_desc_f]
          rfl
        change (mappingCone.inr φk).f n ≫
            (mcMap.f n ≫ (mappingCone.descShortComplex (SConcrete k)).f n) ≫ inc2.f n =
          (mappingCone.inr φk).f n ≫
            (mappingCone.desc φk 0 βk heqφβ).f n ≫ p2.f n
        rw [← Category.assoc ((mappingCone.inr φk).f n),
          ← Category.assoc ((mappingCone.inr φk).f n), hmr, Category.assoc (τ2.f n),
          mappingCone.inr_f_descShortComplex_f, Category.assoc,
          ← Category.assoc ((mappingCone.inr φk).f n), mappingCone.inr_f_desc_f]
        let gInc : cPow (k + 1) ⊞ tensorX0 (Ck (k + 1)) ⟶ cPow (k + 2) :=
          (SConcrete k).g ≫ inc2
        have hmain : biprod.map τ2a τ2b ≫ gInc = βk ≫ p2 := by
          have hg1 : (biprod.inl : cPow (k + 1) ⟶ cPow (k + 1) ⊞ tensorX0 (Ck (k + 1))) ≫ gInc =
              (tensorX0Inl (cPow (k + 1)) : cPow (k + 1) ⟶ cPow (k + 2)) := by
            dsimp only [gInc, SConcrete, inc2]
            rw [biprod.inl_desc_assoc]
            exact truncLift_comp_truncIncl
              (tensorX0Inl (cPow (k + 1)) : cPow (k + 1) ⟶ cPow (k + 2)) _
          have hg2 : (biprod.inr : tensorX0 (Ck (k + 1)) ⟶ cPow (k + 1) ⊞ tensorX0 (Ck (k + 1))) ≫
              gInc =
              (tensorX0Map (truncIncl (-(↑(k + 1) : ℤ)) (cPow (k + 1))) :
                tensorX0 (Ck (k + 1)) ⟶ cPow (k + 2)) := by
            dsimp only [gInc, SConcrete, inc2]
            rw [biprod.inr_desc_assoc]
            exact truncLift_comp_truncIncl
              (tensorX0Map (truncIncl (-(↑(k + 1) : ℤ)) (cPow (k + 1))) :
                tensorX0 (Ck (k + 1)) ⟶ cPow (k + 2)) _
          have hp2 : p2 = ((powIso (k + 1)).hom ⊗ₘ 𝟙 X0) ≫ (tensorX0Iso (cPow (k + 1))).hom := rfl
          apply biprod.hom_ext'
          · dsimp only [βk]
            rw [biprod.inl_map_assoc, hg1, biprod.inl_desc_assoc, hp2]
            have hnat : (𝟙 (tensorPow X0 (k + 1)) ⊗ₘ f0) ≫ ((powIso (k + 1)).hom ⊗ₘ 𝟙 X0) =
                ((powIso (k + 1)).hom ⊗ₘ 𝟙 (𝟙_ _)) ≫ (𝟙 (cPow (k + 1)) ⊗ₘ f0) := by
              rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
                Category.comp_id, Category.comp_id, Category.id_comp]
            change ((ρ_ (tensorPow X0 (k + 1))).hom ≫ (powIso (k + 1)).hom) ≫
                tensorX0Inl (cPow (k + 1)) =
              (𝟙 (tensorPow X0 (k + 1)) ⊗ₘ f0) ≫
                ((powIso (k + 1)).hom ⊗ₘ 𝟙 X0) ≫ (tensorX0Iso (cPow (k + 1))).hom
            rw [← Category.assoc (𝟙 _ ⊗ₘ f0), hnat,
              Category.assoc ((powIso (k + 1)).hom ⊗ₘ 𝟙 (𝟙_ _)),
              id_tensor_f0_comp_tensorX0Iso,
              ← Category.assoc ((powIso (k + 1)).hom ⊗ₘ 𝟙 (𝟙_ _)),
              tensorHom_id, rightUnitor_naturality]
          · dsimp only [βk]
            rw [biprod.inr_map_assoc, hg2, biprod.inr_desc_assoc, hp2]
            change ((tensorX0Iso Pk).hom ≫ tensorX0Map ψk) ≫
                tensorX0Map (truncIncl (-(↑(k + 1) : ℤ)) (cPow (k + 1))) =
              (uk ⊗ₘ 𝟙 X0) ≫ ((powIso (k + 1)).hom ⊗ₘ 𝟙 X0) ≫ (tensorX0Iso (cPow (k + 1))).hom
            rw [Category.assoc, ← tensorX0Map_comp, hcompat,
              tensorX0Map_comp, ← Category.assoc, ← tensorX0Iso_naturality,
              Category.assoc, ← tensorX0Iso_naturality, ← Category.assoc,
              tensorHom_comp_tensorHom, Category.id_comp]
        exact congrArg (fun φ : _ ⟶ cPow (k + 2) => φ.f n) hmain

lemma puncturedCubeColim_derivedEquiv_Ck3 :
    IsDerivedEquiv (puncturedCubeColim X0 f0 2) (Ck 3) := by
  rcases puncturedCube_qiso_Ck 2 with ⟨ψ, hQψ, _⟩
  let _ := HasDerivedCategory.standard (ModuleCat.{0} R4)
  exact ⟨@asIso _ _ _ _ ((DerivedCategory.Q (C := ModuleCat.{0} R4)).map ψ) hQψ⟩

/-! #### Section 7: Homology ranks over `ZMod 2` and final parity contradiction -/

lemma homology_isZero_of_X_isZero {K : CochainComplex (ModuleCat.{0} R4) ℤ} {n : ℤ}
    (h : IsZero (K.X n)) : IsZero (K.homology n) := by
  let S := K.sc' (n - 1) n (n + 1)
  let e : K.homology n ≅ S.moduleCatLeftHomologyData.H :=
    K.homologyIsoSc' (n - 1) n (n + 1)
      ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel n 1))
      ((ComplexShape.up ℤ).next_eq' rfl) ≪≫
      S.moduleCatHomologyIso
  have _ : Subsingleton S.X₂ := isZero_subsingleton h
  have _ : Subsingleton (LinearMap.ker S.g.hom) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have _ : Subsingleton S.moduleCatLeftHomologyData.H :=
    ⟨fun x y => Quotient.inductionOn₂ x y fun a b =>
      congrArg (Submodule.Quotient.mk) (Subsingleton.elim a b)⟩
  exact IsZero.of_iso
    (ModuleCat.isZero_of_subsingleton S.moduleCatLeftHomologyData.H) e

lemma Ck3_homology_isZero_of_le_neg3 {n : ℤ} (hn : n ≤ -3) :
    IsZero ((Ck 3).homology n) :=
  homology_isZero_of_X_isZero (truncAbove_X_isZero (cPow 3) (by omega))

lemma cPow_homology_isZero_lt (k : ℕ) {n : ℤ} (hn : n < -(k : ℤ)) :
    IsZero ((cPow k).homology n) :=
  homology_isZero_of_X_isZero (cPow_X_isZero_lt k hn)

noncomputable def homologyIsoKerOfPrevIsZero
    (K : CochainComplex (ModuleCat.{0} R4) ℤ) (n : ℤ) (hprev : IsZero (K.X (n - 1))) :
    K.homology n ≅ ModuleCat.of R4 (LinearMap.ker (K.d n (n + 1)).hom) := by
  let S := K.sc' (n - 1) n (n + 1)
  have _ : Subsingleton S.X₁ := isZero_subsingleton hprev
  have hbot : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, map_zero]
    exact Submodule.zero_mem ⊥
  exact K.homologyIsoSc' (n - 1) n (n + 1)
      ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel n 1))
      ((ComplexShape.up ℤ).next_eq' rfl) ≪≫
    S.moduleCatHomologyIso ≪≫
    (Submodule.quotEquivOfEqBot _ hbot).toModuleIso

noncomputable def topCycle : (k : ℕ) → (cPow k).X (-(k : ℤ))
  | 0 => (1 : R4)
  | k + 1 =>
    (eqToHom (congrArg (cPow k).X (by push_cast; omega : -(k : ℤ) = -(↑(k + 1) : ℤ) + 1))
      (topCycle k), 0, 0)

lemma topCycle_ne_zero (k : ℕ) : R4.xyR • topCycle k ≠ 0 := by
  induction k with
  | zero =>
    change R4.xyR * (1 : R4) ≠ 0
    rw [mul_one]
    exact R4.xyR_ne_zero
  | succ k ih =>
    intro h
    have h1 := congrArg (fun p => p.1) h
    have heq : -(k : ℤ) = -(↑(k + 1) : ℤ) + 1 := by push_cast; omega
    change R4.xyR • (eqToHom (congrArg (cPow k).X heq) (topCycle k)) = 0 at h1
    rw [← map_smul] at h1
    have h2 : R4.xyR • topCycle k = 0 :=
      (ModuleCat.mono_iff_injective (eqToHom (congrArg (cPow k).X heq))).mp inferInstance
        (by rw [h1, map_zero])
    exact ih h2

lemma eqToHom_comp_d {K : CochainComplex (ModuleCat.{0} R4) ℤ} {a a' b b' : ℤ}
    (ha : a = a') (hb : b = b') :
    eqToHom (congrArg K.X ha) ≫ K.d a' b' = K.d a b ≫ eqToHom (congrArg K.X hb) := by
  subst ha; subst hb; simp

lemma topCycle_d_zero (k : ℕ) :
    (cPow k).d (-(k : ℤ)) (-(k : ℤ) + 1) (R4.xyR • topCycle k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have heq : -(k : ℤ) = -(↑(k + 1) : ℤ) + 1 := by push_cast; omega
    have hstep := tensorX0_d_succ_apply (cPow k) (-(↑(k + 1) : ℤ)) (R4.xyR • topCycle (k + 1))
    change (tensorX0 (cPow k)).d (-(↑(k + 1) : ℤ)) (-(↑(k + 1) : ℤ) + 1)
      (R4.xyR • topCycle (k + 1)) = 0
    rw [hstep]
    change ((cPow k).d (-(↑(k + 1) : ℤ) + 1) (-(↑(k + 1) : ℤ) + 1 + 1)
        (R4.xyR • eqToHom (congrArg (cPow k).X heq) (topCycle k)),
      (cPow k).d _ _ (R4.xyR • (0 : (cPow k).X _)),
      R4.xR • (R4.xyR • eqToHom (congrArg (cPow k).X heq) (topCycle k)) +
        R4.yR • (R4.xyR • (0 : (cPow k).X _)) +
        (cPow k).d _ _ (R4.xyR • (0 : (cPow k).X _))) = 0
    have h1 : (cPow k).d (-(↑(k + 1) : ℤ) + 1) (-(↑(k + 1) : ℤ) + 1 + 1)
        (R4.xyR • eqToHom (congrArg (cPow k).X heq) (topCycle k)) = 0 := by
      have heq2 : (-(k : ℤ) + 1) = -(↑(k + 1) : ℤ) + 1 + 1 := by omega
      have hcomm := eqToHom_comp_d (K := cPow k) heq heq2
      rw [← map_smul, ← apply_comp (eqToHom _), hcomm, apply_comp, ih, map_zero]
    have h3 : R4.xR • (R4.xyR • eqToHom (congrArg (cPow k).X heq) (topCycle k)) = 0 := by
      rw [← mul_smul, R4.xR_mul_xyR, zero_smul]
    rw [h1, h3]
    simp
    rfl

lemma cPow_homology_not_isZero (k : ℕ) : ¬ IsZero ((cPow k).homology (-(k : ℤ))) := by
  intro hz
  let e := homologyIsoKerOfPrevIsZero (cPow k) (-(k : ℤ))
    (cPow_X_isZero_lt k (by omega))
  have hzK : IsZero (ModuleCat.of R4 (LinearMap.ker ((cPow k).d (-(k : ℤ)) (-(k : ℤ) + 1)).hom)) :=
    IsZero.of_iso hz e.symm
  have _ : Subsingleton (LinearMap.ker ((cPow k).d (-(k : ℤ)) (-(k : ℤ) + 1)).hom) :=
    isZero_subsingleton hzK
  let c : LinearMap.ker ((cPow k).d (-(k : ℤ)) (-(k : ℤ) + 1)).hom :=
    ⟨R4.xyR • topCycle k, topCycle_d_zero k⟩
  have hc0 : c = 0 := Subsingleton.elim c 0
  exact topCycle_ne_zero k (congrArg Subtype.val hc0)

/-- Rank-nullity kernel dimension over `ZMod 2` certified by sparse linear witnesses. -/
lemma finrank_ker_of_witnesses {n m r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (P : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (U : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m - r) → ZMod 2))
    (W : (Fin (m - r) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hLP : ∀ j : Fin r, L (f (P (Pi.single j 1))) = Pi.single j 1)
    (hUf : ∀ i : Fin n, U (f (Pi.single i 1)) = 0)
    (hUW : ∀ k : Fin (m - r), U (W (Pi.single k 1)) = Pi.single k 1) :
    Module.finrank (ZMod 2) (LinearMap.ker f) = n - r := by
  have hLP_eq : L.comp (f.comp P) = LinearMap.id := by
    apply LinearMap.pi_ext'
    intro j
    apply LinearMap.ext_ring
    exact hLP j
  have hUf_eq : U.comp f = 0 := by
    apply LinearMap.pi_ext'
    intro i
    apply LinearMap.ext_ring
    exact hUf i
  have hUW_eq : U.comp W = LinearMap.id := by
    apply LinearMap.pi_ext'
    intro k
    apply LinearMap.ext_ring
    exact hUW k
  have hinj : Function.Injective (f.comp P) :=
    Function.LeftInverse.injective (fun v => congrArg (fun φ => φ v) hLP_eq)
  have hsurj : Function.Surjective U :=
    Function.RightInverse.surjective (fun v => congrArg (fun φ => φ v) hUW_eq)
  have hr_le : r ≤ Module.finrank (ZMod 2) (LinearMap.range f) := by
    have h1 : Module.finrank (ZMod 2) (LinearMap.range (f.comp P)) = r := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    have hsub : LinearMap.range (f.comp P) ≤ LinearMap.range f := by
      rintro y ⟨x, rfl⟩; exact ⟨P x, rfl⟩
    rw [← h1]
    exact Submodule.finrank_mono hsub
  have hle_kerU : LinearMap.range f ≤ LinearMap.ker U := by
    rintro y ⟨x, rfl⟩
    change (U.comp f) x = 0
    rw [hUf_eq, LinearMap.zero_apply]
  have hkerU : Module.finrank (ZMod 2) (LinearMap.ker U) = r := by
    have hrU : Module.finrank (ZMod 2) (LinearMap.range U) = m - r := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    have hrnU := LinearMap.finrank_range_add_finrank_ker U
    rw [hrU, Module.finrank_fin_fun] at hrnU
    omega
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range f) ≤ r := by
    rw [← hkerU]
    exact Submodule.finrank_mono hle_kerU
  have hrange : Module.finrank (ZMod 2) (LinearMap.range f) = r := le_antisymm hrange_le hr_le
  have hrnf := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, Module.finrank_fin_fun] at hrnf
  omega

/-- Helper to build a `ZMod 2`-linear map from a list of column indices per output row. -/
def sparseRows {m k : ℕ} (rows : Fin k → List (Fin m)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun v i := ((rows i).map v).sum
  map_add' u v := by
    funext i
    change ((rows i).map (u + v)).sum = ((rows i).map u).sum + ((rows i).map v).sum
    generalize rows i = l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
      ring
  map_smul' s v := by
    funext i
    change ((rows i).map (s • v)).sum = s * ((rows i).map v).sum
    generalize rows i = l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Pi.smul_apply, smul_eq_mul, ih, mul_add]

/-- Helper to embed `Fin k → ZMod 2` into `Fin n → ZMod 2` via single-1 columns. -/
def singleCols {n k : ℕ} (cols : Fin k → Fin n) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun v i := ∑ j : Fin k, if cols j = i then v j else 0
  map_add' u v := by
    funext i
    change (∑ j : Fin k, if cols j = i then u j + v j else 0) =
      (∑ j : Fin k, if cols j = i then u j else 0) +
      (∑ j : Fin k, if cols j = i then v j else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  map_smul' s v := by
    funext i
    change (∑ j : Fin k, if cols j = i then s * v j else 0) =
      s * (∑ j : Fin k, if cols j = i then v j else 0)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

def r4BlockToZ2 {k : ℕ} : (Fin k → R4) ≃ₗ[ZMod 2] (Fin (4 * k) → ZMod 2) where
  toFun v i := R4.equivFin4 (v ⟨i.1 / 4, by omega⟩) ⟨i.1 % 4, by omega⟩
  invFun w j :=
    ⟨w ⟨4 * j.1, by omega⟩, w ⟨4 * j.1 + 1, by omega⟩,
     w ⟨4 * j.1 + 2, by omega⟩, w ⟨4 * j.1 + 3, by omega⟩⟩
  left_inv v := by
    funext j
    have q0 : 4 * j.1 / 4 = j.1 := by omega
    have q1 : (4 * j.1 + 1) / 4 = j.1 := by omega
    have q2 : (4 * j.1 + 2) / 4 = j.1 := by omega
    have q3 : (4 * j.1 + 3) / 4 = j.1 := by omega
    have r0 : 4 * j.1 % 4 = 0 := by omega
    have r1 : (4 * j.1 + 1) % 4 = 1 := by omega
    have r2 : (4 * j.1 + 2) % 4 = 2 := by omega
    have r3 : (4 * j.1 + 3) % 4 = 3 := by omega
    apply R4.ext
    · simp [R4.equivFin4, q0, r0]
    · simp [R4.equivFin4, q1, r1]
    · simp [R4.equivFin4, q2, r2]
    · simp [R4.equivFin4, q3, r3]
  right_inv w := by
    funext i
    have hq : 4 * (i.1 / 4) + i.1 % 4 = i.1 := by omega
    have hr : i.1 % 4 = 0 ∨ i.1 % 4 = 1 ∨ i.1 % 4 = 2 ∨ i.1 % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr <;>
      simp [R4.equivFin4, hr] <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  map_add' u v := by
    funext i
    exact congrFun (R4.equivFin4.map_add (u ⟨i.1 / 4, by omega⟩) (v ⟨i.1 / 4, by omega⟩))
      ⟨i.1 % 4, by omega⟩
  map_smul' s v := by
    funext i
    exact congrFun (R4.equivFin4.map_smul s (v ⟨i.1 / 4, by omega⟩)) ⟨i.1 % 4, by omega⟩

/-- Explicit computable `d_2 : (Fin 4 → R4) →ₗ[ZMod 2] (Fin 4 → R4)` for `cPow 2` at `-2 → -1`. -/
def d2R4 : (Fin 4 → R4) →ₗ[ZMod 2] (Fin 4 → R4) where
  toFun v := ![R4.xR * v 0 + R4.yR * v 1, R4.xR * v 2 + R4.yR * v 3,
               R4.xR * v 0 + R4.yR * v 2, R4.xR * v 1 + R4.yR * v 3]
  map_add' u v := by funext i; fin_cases i <;> simp [mul_add] <;> ring
  map_smul' s v := by
    funext i; fin_cases i <;> simp [Algebra.smul_def] <;> ring

def d2Z2 : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  r4BlockToZ2.toLinearMap.comp (d2R4.comp r4BlockToZ2.symm.toLinearMap)

def P2 : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  singleCols ![0, 2, 4, 5, 6, 8, 10, 12]

def L2 : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  sparseRows ![[1], [11], [2], [3, 11], [15], [5], [7], [6]]

def U2 : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  sparseRows ![[0], [1, 9], [2, 13], [4], [5, 10], [6, 14], [8], [12]]

def W2 : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  singleCols ![0, 1, 2, 4, 5, 6, 8, 12]

lemma finrank_ker_d2Z2 : Module.finrank (ZMod 2) (LinearMap.ker d2Z2) = 8 := by
  have h := finrank_ker_of_witnesses (n := 16) (m := 16) (r := 8) (by omega) (by omega)
    d2Z2 P2 L2 U2 W2 (by decide) (by decide) (by decide)
  exact h

noncomputable def equivCPow2Neg2 : (cPow 2).X (-2) ≃ₗ[ZMod 2] (Fin 4 → R4) where
  toFun p := ![p.1.1, p.1.2.1, p.2.1.1, p.2.1.2.1]
  invFun v := ((v 0, v 1, PUnit.unit), (v 2, v 3, PUnit.unit), (PUnit.unit, PUnit.unit, PUnit.unit))
  left_inv p := by
    rcases p with ⟨⟨a, b, ⟨⟩⟩, ⟨c, d, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩, ⟨⟩⟩⟩
    rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' s p := by funext i; fin_cases i <;> rfl

noncomputable def equivCPow2Neg1 : (cPow 2).X (-1) ≃ₗ[ZMod 2] (Fin 4 → R4) where
  toFun q := ![q.1.2.2, q.2.1.2.2, q.2.2.1, q.2.2.2.1]
  invFun w := ((PUnit.unit, PUnit.unit, w 0), (PUnit.unit, PUnit.unit, w 1), (w 2, w 3, PUnit.unit))
  left_inv q := by
    rcases q with ⟨⟨⟨⟩, ⟨⟩, a⟩, ⟨⟨⟩, ⟨⟩, b⟩, ⟨c, d, ⟨⟩⟩⟩
    rfl
  right_inv w := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' s p := by funext i; fin_cases i <;> rfl

lemma cPow1_d_neg1 (a b : R4) :
    (cPow 1).d (-1) 0 ((a, b, PUnit.unit) : (cPow 1).X (-1)) =
      ((PUnit.unit, PUnit.unit, R4.xR * a + R4.yR * b) : (cPow 1).X 0) := by
  let q : cPow0.X (-1 + 1) × cPow0.X (-1 + 1) × cPow0.X (-1) := (a, b, PUnit.unit)
  have h := tensorX0_d_succ_apply cPow0 (-1) q
  change (tensorX0 cPow0).d (-1) (-1 + 1) q = _
  rw [h]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · change R4.xR * a + R4.yR * b + 0 = R4.xR * a + R4.yR * b
      rw [add_zero]

lemma cPow2_d_neg2_symm (v : Fin 4 → R4) :
    equivCPow2Neg1 ((cPow 2).d (-2) (-1) (equivCPow2Neg2.symm v)) = d2R4 v := by
  let p1 : (cPow 1).X (-1) := (v 0, v 1, PUnit.unit)
  let p2 : (cPow 1).X (-1) := (v 2, v 3, PUnit.unit)
  let p3 : (cPow 1).X (-2) := 0
  let p : (cPow 1).X (-2 + 1) × (cPow 1).X (-2 + 1) × (cPow 1).X (-2) := (p1, p2, p3)
  have hp := tensorX0_d_succ_apply (cPow 1) (-2) p
  have heq : equivCPow2Neg2.symm v = p := by
    apply Prod.ext rfl
    apply Prod.ext rfl
    have _ : Subsingleton ((cPow 1).X (-2)) := isZero_subsingleton (cPow_X_isZero_lt 1 (by omega))
    exact Subsingleton.elim _ _
  rw [heq]
  change equivCPow2Neg1 ((tensorX0 (cPow 1)).d (-2) (-2 + 1) p) = d2R4 v
  rw [hp]
  have hd1 : (cPow 1).d (-1) 0 p1 =
      ((PUnit.unit, PUnit.unit, R4.xR * v 0 + R4.yR * v 1) : (cPow 1).X 0) :=
    cPow1_d_neg1 (v 0) (v 1)
  have hd2 : (cPow 1).d (-1) 0 p2 =
      ((PUnit.unit, PUnit.unit, R4.xR * v 2 + R4.yR * v 3) : (cPow 1).X 0) :=
    cPow1_d_neg1 (v 2) (v 3)
  have hd3 : (cPow 1).d (-2) (-1) p3 = 0 := map_zero _
  change equivCPow2Neg1 ((cPow 1).d (-1) 0 p1, (cPow 1).d (-1) 0 p2,
    R4.xR • p1 + R4.yR • p2 + (cPow 1).d (-2) (-1) p3) = d2R4 v
  rw [hd1, hd2, hd3, add_zero]
  funext i
  fin_cases i <;> rfl

lemma cPow2_d_neg2_eq (p : (cPow 2).X (-2)) :
    equivCPow2Neg1 ((cPow 2).d (-2) (-1) p) = d2R4 (equivCPow2Neg2 p) := by
  have h := cPow2_d_neg2_symm (equivCPow2Neg2 p)
  rwa [equivCPow2Neg2.symm_apply_apply] at h

lemma z2Finrank_cPow2_homology_neg2 : z2Finrank ((cPow 2).homology (-2)) = 8 := by
  let eH := homologyIsoKerOfPrevIsZero (cPow 2) (-2) (cPow_X_isZero_lt 2 (by omega))
  rw [z2Finrank_eq_of_iso eH]
  let eTot : (cPow 2).X (-2) ≃ₗ[ZMod 2] (Fin 16 → ZMod 2) := equivCPow2Neg2.trans r4BlockToZ2
  let eKer : LinearMap.ker ((cPow 2).d (-2) (-1)).hom ≃ₗ[ZMod 2] LinearMap.ker d2Z2 :=
    { toFun := fun x => ⟨eTot x.1, by
        change r4BlockToZ2 (d2R4 (r4BlockToZ2.symm (r4BlockToZ2 (equivCPow2Neg2 x.1)))) = 0
        rw [r4BlockToZ2.symm_apply_apply, ← cPow2_d_neg2_eq x.1, x.2, map_zero, map_zero]⟩
      invFun := fun y => ⟨eTot.symm y.1, by
        apply equivCPow2Neg1.injective
        rw [map_zero, cPow2_d_neg2_eq]
        apply r4BlockToZ2.injective
        rw [map_zero]
        have hy : d2Z2 y.1 = 0 := y.2
        simpa [eTot, d2Z2] using hy⟩
      left_inv := fun x => Subtype.ext (eTot.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eTot.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (eTot.map_add x.1 y.1)
      map_smul' := fun s x => Subtype.ext (eTot.map_smul s x.1) }
  change Module.finrank (ZMod 2) (LinearMap.ker ((cPow 2).d (-2) (-1)).hom) = 8
  rw [eKer.finrank_eq, finrank_ker_d2Z2]

/-- Explicit computable `d_3 : (Fin 12 → R4) →ₗ[ZMod 2] (Fin 6 → R4)` for `Ck 3` at `-2 → -1`. -/
def d3R4 : (Fin 12 → R4) →ₗ[ZMod 2] (Fin 6 → R4) where
  toFun v :=
    ![R4.xR * v 0 + R4.yR * v 1 + R4.xR * v 2 + R4.yR * v 3,
      R4.xR * v 4 + R4.yR * v 5 + R4.xR * v 6 + R4.yR * v 7,
      R4.xR * v 0 + R4.yR * v 4 + R4.xR * v 8 + R4.yR * v 9,
      R4.xR * v 1 + R4.yR * v 5 + R4.xR * v 10 + R4.yR * v 11,
      R4.xR * v 2 + R4.yR * v 6 + R4.xR * v 8 + R4.yR * v 10,
      R4.xR * v 3 + R4.yR * v 7 + R4.xR * v 9 + R4.yR * v 11]
  map_add' u v := by funext i; fin_cases i <;> simp [mul_add] <;> ring
  map_smul' s v := by
    funext i; fin_cases i <;> simp [Algebra.smul_def] <;> ring

def d3Z2 : (Fin 48 → ZMod 2) →ₗ[ZMod 2] (Fin 24 → ZMod 2) :=
  r4BlockToZ2.toLinearMap.comp (d3R4.comp r4BlockToZ2.symm.toLinearMap)

def P3 : (Fin 15 → ZMod 2) →ₗ[ZMod 2] (Fin 48 → ZMod 2) :=
  singleCols ![0, 2, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 36]

def L3 : (Fin 24 → ZMod 2) →ₗ[ZMod 2] (Fin 15 → ZMod 2) :=
  sparseRows ![[9], [11], [13], [3, 11, 19], [15], [1, 9], [19], [2, 13], [23],
               [5, 18], [7], [14], [18], [6, 14], [5, 10, 18]]

def U3 : (Fin 24 → ZMod 2) →ₗ[ZMod 2] (Fin 9 → ZMod 2) :=
  sparseRows ![[0], [1, 9, 17], [2, 5, 10, 13, 18, 21], [4], [6, 14, 22],
               [8], [12], [16], [20]]

def W3 : (Fin 9 → ZMod 2) →ₗ[ZMod 2] (Fin 24 → ZMod 2) :=
  singleCols ![0, 1, 2, 4, 6, 8, 12, 16, 20]

lemma finrank_ker_d3Z2 : Module.finrank (ZMod 2) (LinearMap.ker d3Z2) = 33 := by
  have h := finrank_ker_of_witnesses (n := 48) (m := 24) (r := 15) (by omega) (by omega)
    d3Z2 P3 L3 U3 W3 (by decide) (by decide) (by decide)
  exact h

noncomputable def equivCPow3Neg2 : (cPow 3).X (-2) ≃ₗ[ZMod 2] (Fin 12 → R4) where
  toFun p :=
    ![p.1.1.2.2, p.1.2.1.2.2, p.1.2.2.1, p.1.2.2.2.1,
      p.2.1.1.2.2, p.2.1.2.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2.1,
      p.2.2.1.1, p.2.2.1.2.1, p.2.2.2.1.1, p.2.2.2.1.2.1]
  invFun v :=
    (equivCPow2Neg1.symm ![v 0, v 1, v 2, v 3],
     equivCPow2Neg1.symm ![v 4, v 5, v 6, v 7],
     equivCPow2Neg2.symm ![v 8, v 9, v 10, v 11])
  left_inv p := by
    rcases p with ⟨q1, q2, q3⟩
    have h1 : equivCPow2Neg1.symm ![q1.1.2.2, q1.2.1.2.2, q1.2.2.1, q1.2.2.2.1] = q1 :=
      equivCPow2Neg1.left_inv q1
    have h2 : equivCPow2Neg1.symm ![q2.1.2.2, q2.2.1.2.2, q2.2.2.1, q2.2.2.2.1] = q2 :=
      equivCPow2Neg1.left_inv q2
    have h3 : equivCPow2Neg2.symm ![q3.1.1, q3.1.2.1, q3.2.1.1, q3.2.1.2.1] = q3 :=
      equivCPow2Neg2.left_inv q3
    exact Prod.ext h1 (Prod.ext h2 h3)
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' s p := by funext i; fin_cases i <;> rfl

noncomputable def equivCPow3Neg1 : (cPow 3).X (-1) ≃ₗ[ZMod 2] (Fin 6 → R4) where
  toFun q := ![q.1.2.2.2.2, q.2.1.2.2.2.2, q.2.2.1.2.2, q.2.2.2.1.2.2, q.2.2.2.2.1, q.2.2.2.2.2.1]
  invFun w :=
    (((PUnit.unit, PUnit.unit, PUnit.unit), (PUnit.unit, PUnit.unit, PUnit.unit),
        (PUnit.unit, PUnit.unit, w 0)),
     ((PUnit.unit, PUnit.unit, PUnit.unit), (PUnit.unit, PUnit.unit, PUnit.unit),
        (PUnit.unit, PUnit.unit, w 1)),
     equivCPow2Neg1.symm ![w 2, w 3, w 4, w 5])
  left_inv q := by
    rcases q with ⟨⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩, a⟩⟩,
                   ⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩, b⟩⟩, q3⟩
    have h3 : equivCPow2Neg1.symm ![q3.1.2.2, q3.2.1.2.2, q3.2.2.1, q3.2.2.2.1] = q3 :=
      equivCPow2Neg1.left_inv q3
    exact Prod.ext rfl (Prod.ext rfl h3)
  right_inv w := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' s p := by funext i; fin_cases i <;> rfl

lemma cPow2_d_neg1_symm (w : Fin 4 → R4) :
    ((cPow 2).d (-1) 0 (equivCPow2Neg1.symm w)).2.2.2.2 =
      R4.xR * w 0 + R4.yR * w 1 + R4.xR * w 2 + R4.yR * w 3 := by
  let q1 : (cPow 1).X 0 := (PUnit.unit, PUnit.unit, w 0)
  let q2 : (cPow 1).X 0 := (PUnit.unit, PUnit.unit, w 1)
  let q3 : (cPow 1).X (-1) := (w 2, w 3, PUnit.unit)
  let q : (cPow 1).X (-1 + 1) × (cPow 1).X (-1 + 1) × (cPow 1).X (-1) := (q1, q2, q3)
  have hq := tensorX0_d_succ_apply (cPow 1) (-1) q
  change ((tensorX0 (cPow 1)).d (-1) (-1 + 1) q).2.2.2.2 = _
  rw [hq]
  let z : R4 := ((cPow 1).d (-1) 0 q3).2.2
  have hz : z = R4.xR * w 2 + R4.yR * w 3 :=
    congrArg (fun t => t.2.2) (cPow1_d_neg1 (w 2) (w 3))
  change R4.xR * w 0 + R4.yR * w 1 + z = R4.xR * w 0 + R4.yR * w 1 + R4.xR * w 2 + R4.yR * w 3
  rw [hz]
  ring

lemma cPow3_d_neg2_symm (v : Fin 12 → R4) :
    equivCPow3Neg1 ((cPow 3).d (-2) (-1) (equivCPow3Neg2.symm v)) = d3R4 v := by
  let w1 : Fin 4 → R4 := ![v 0, v 1, v 2, v 3]
  let w2 : Fin 4 → R4 := ![v 4, v 5, v 6, v 7]
  let w3 : Fin 4 → R4 := ![v 8, v 9, v 10, v 11]
  let q1 : (cPow 2).X (-1) := equivCPow2Neg1.symm w1
  let q2 : (cPow 2).X (-1) := equivCPow2Neg1.symm w2
  let q3 : (cPow 2).X (-2) := equivCPow2Neg2.symm w3
  let p : (cPow 2).X (-2 + 1) × (cPow 2).X (-2 + 1) × (cPow 2).X (-2) := (q1, q2, q3)
  have hp := tensorX0_d_succ_apply (cPow 2) (-2) p
  have hd3 : equivCPow2Neg1 ((cPow 2).d (-2) (-1) q3) = d2R4 w3 := cPow2_d_neg2_symm w3
  change equivCPow3Neg1 ((tensorX0 (cPow 2)).d (-2) (-2 + 1) p) = d3R4 v
  rw [hp]
  funext i
  fin_cases i
  · exact cPow2_d_neg1_symm w1
  · exact cPow2_d_neg1_symm w2
  · let z : R4 := ((cPow 2).d (-2) (-1) q3).1.2.2
    have h : z = R4.xR * v 8 + R4.yR * v 9 := congrFun hd3 0
    change R4.xR * v 0 + R4.yR * v 4 + z = R4.xR * v 0 + R4.yR * v 4 + R4.xR * v 8 + R4.yR * v 9
    rw [h]
    ring
  · let z : R4 := ((cPow 2).d (-2) (-1) q3).2.1.2.2
    have h : z = R4.xR * v 10 + R4.yR * v 11 := congrFun hd3 1
    change R4.xR * v 1 + R4.yR * v 5 + z = R4.xR * v 1 + R4.yR * v 5 + R4.xR * v 10 + R4.yR * v 11
    rw [h]
    ring
  · let z : R4 := ((cPow 2).d (-2) (-1) q3).2.2.1
    have h : z = R4.xR * v 8 + R4.yR * v 10 := congrFun hd3 2
    change R4.xR * v 2 + R4.yR * v 6 + z = R4.xR * v 2 + R4.yR * v 6 + R4.xR * v 8 + R4.yR * v 10
    rw [h]
    ring
  · let z : R4 := ((cPow 2).d (-2) (-1) q3).2.2.2.1
    have h : z = R4.xR * v 9 + R4.yR * v 11 := congrFun hd3 3
    change R4.xR * v 3 + R4.yR * v 7 + z = R4.xR * v 3 + R4.yR * v 7 + R4.xR * v 9 + R4.yR * v 11
    rw [h]
    ring

lemma cPow3_d_neg2_eq (p : (cPow 3).X (-2)) :
    equivCPow3Neg1 ((cPow 3).d (-2) (-1) p) = d3R4 (equivCPow3Neg2 p) := by
  have h := cPow3_d_neg2_symm (equivCPow3Neg2 p)
  rwa [equivCPow3Neg2.symm_apply_apply] at h

lemma z2Finrank_Ck3_homology_neg2 : z2Finrank ((Ck 3).homology (-2)) = 33 := by
  let eH := homologyIsoKerOfPrevIsZero (Ck 3) (-2)
    (truncAbove_X_isZero (cPow 3) (by omega))
  rw [z2Finrank_eq_of_iso eH]
  have hd_eq : (Ck 3).d (-2) (-1) = (cPow 3).d (-2) (-1) := by
    change (eqToIso rfl).hom ≫ (cPow 3).d (-2) (-1) ≫ (eqToIso rfl).inv = _
    simp
  let eTot : (cPow 3).X (-2) ≃ₗ[ZMod 2] (Fin 48 → ZMod 2) :=
    equivCPow3Neg2.trans r4BlockToZ2
  let eKer : LinearMap.ker ((Ck 3).d (-2) (-1)).hom ≃ₗ[ZMod 2] LinearMap.ker d3Z2 :=
    { toFun := fun x => ⟨eTot x.1, by
        change r4BlockToZ2 (d3R4 (r4BlockToZ2.symm (r4BlockToZ2 (equivCPow3Neg2 x.1)))) = 0
        have hx : (cPow 3).d (-2) (-1) x.1 = 0 := by rw [← hd_eq]; exact x.2
        rw [r4BlockToZ2.symm_apply_apply, ← cPow3_d_neg2_eq x.1, hx, map_zero, map_zero]⟩
      invFun := fun y => ⟨eTot.symm y.1, by
        have hzero : (cPow 3).d (-2) (-1) (eTot.symm y.1) = 0 := by
          apply equivCPow3Neg1.injective
          rw [map_zero, cPow3_d_neg2_eq]
          apply r4BlockToZ2.injective
          rw [map_zero]
          have hy : d3Z2 y.1 = 0 := y.2
          simpa [eTot, d3Z2] using hy
        change ((Ck 3).d (-2) (-1)) (eTot.symm y.1) = 0
        rw [hd_eq]
        exact hzero⟩
      left_inv := fun x => Subtype.ext (eTot.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eTot.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (eTot.map_add x.1 y.1)
      map_smul' := fun s x => Subtype.ext (eTot.map_smul s x.1) }
  change Module.finrank (ZMod 2) (LinearMap.ker ((Ck 3).d (-2) (-1)).hom) = 33
  rw [eKer.finrank_eq, finrank_ker_d3Z2]

lemma finite_Ck3_homology_neg2 : Module.Finite (ZMod 2) ((Ck 3).homology (-2)) := by
  have hpos : 0 < z2Finrank ((Ck 3).homology (-2)) := by
    rw [z2Finrank_Ck3_homology_neg2]; omega
  exact Module.finite_of_finrank_pos hpos

lemma disproof_main :
    ¬ (∀ (R : Type) [CommRing R] (X : CochainComplex (ModuleCat.{0} R) ℤ)
        (_ : IsBoundedFiniteFree X)
        (f : 𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ X) (k : ℕ),
        ∃ (m : ℕ) (ij : Fin m → ℕ × ℕ),
          IsDerivedEquiv (puncturedCubeColim X f k)
            (∐ fun r : Fin m =>
              tensorPow X (ij r).1 ⊗ tensorPow (CochainComplex.mappingCone f) (ij r).2)) := by
  intro hmain
  rcases hmain R4 X0 isBoundedFiniteFree_X0 f0 2 with ⟨m, ij, hde⟩
  let F : Fin m → CochainComplex (ModuleCat.{0} R4) ℤ := fun r =>
    tensorPow X0 (ij r).1 ⊗ tensorPow (mappingCone f0) (ij r).2
  have hde_Ck3 : IsDerivedEquiv (Ck 3) (∐ F) := by
    let _ := HasDerivedCategory.standard (ModuleCat.{0} R4)
    rcases puncturedCubeColim_derivedEquiv_Ck3 with ⟨e1⟩
    rcases hde with ⟨e2⟩
    exact ⟨e1.symm ≪≫ e2⟩
  rcases homology_iso_of_derivedEquiv hde_Ck3 (-2) with ⟨eH2⟩
  have hfin_sigma : Module.Finite (ZMod 2) ((∐ F).homology (-2)) := by
    have _ : Module.Finite (ZMod 2) ((Ck 3).homology (-2)) := finite_Ck3_homology_neg2
    exact Module.Finite.equiv (moduleCatIsoToZ2Equiv eH2)
  have h33 : (∑ r : Fin m, z2Finrank ((F r).homology (-2))) = 33 := by
    rw [← z2Finrank_homology_sigma_of_finite F (-2) hfin_sigma,
      ← z2Finrank_eq_of_iso eH2, z2Finrank_Ck3_homology_neg2]
  have heven_each : ∀ r : Fin m, Even (z2Finrank ((F r).homology (-2))) := by
    intro r
    cases hj : (ij r).2 with
    | succ j' =>
      change Even (z2Finrank
        ((tensorPow X0 (ij r).1 ⊗ tensorPow (mappingCone f0) (ij r).2).homology (-2)))
      rw [hj]
      exact even_z2Finrank_of_pos_j (ij r).1 j'
    | zero =>
      let isoR : F r ≅ cPow (ij r).1 :=
        (by change tensorPow X0 (ij r).1 ⊗ tensorPow (mappingCone f0) (ij r).2 ≅ _
            rw [hj]; exact ρ_ (tensorPow X0 (ij r).1)) ≪≫ powIso (ij r).1
      let isoH : (F r).homology (-2) ≅ (cPow (ij r).1).homology (-2) :=
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ) (-2)).mapIso isoR
      rw [z2Finrank_eq_of_iso isoH]
      rcases (show (ij r).1 = 0 ∨ (ij r).1 = 1 ∨ (ij r).1 = 2 ∨ 3 ≤ (ij r).1 by omega) with
        hi0 | hi1 | hi2 | hi3
      · rw [hi0, z2Finrank_eq_zero_of_isZero (cPow_homology_isZero_lt 0 (by omega))]
        exact ⟨0, rfl⟩
      · rw [hi1, z2Finrank_eq_zero_of_isZero (cPow_homology_isZero_lt 1 (by omega))]
        exact ⟨0, rfl⟩
      · rw [hi2, z2Finrank_cPow2_homology_neg2]
        exact ⟨4, rfl⟩
      · exfalso
        have hle : -(↑(ij r).1 : ℤ) ≤ -3 := by omega
        rcases homology_iso_of_derivedEquiv hde_Ck3 (-(↑(ij r).1 : ℤ)) with ⟨eHi⟩
        have hzSigma : IsZero ((∐ F).homology (-(↑(ij r).1 : ℤ))) :=
          IsZero.of_iso (Ck3_homology_isZero_of_le_neg3 hle) eHi.symm
        have hzFr : IsZero ((F r).homology (-(↑(ij r).1 : ℤ))) :=
          homology_summand_eq_zero_of_isZero F (-(↑(ij r).1 : ℤ)) hzSigma r
        let isoHi : (F r).homology (-(↑(ij r).1 : ℤ)) ≅
            (cPow (ij r).1).homology (-(↑(ij r).1 : ℤ)) :=
          (HomologicalComplex.homologyFunctor (ModuleCat.{0} R4) (ComplexShape.up ℤ)
            (-(↑(ij r).1 : ℤ))).mapIso isoR
        exact cPow_homology_not_isZero (ij r).1 (IsZero.of_iso hzFr isoHi.symm)
  have heven_sum : Even (∑ r : Fin m, z2Finrank ((F r).homology (-2))) :=
    Finset.even_sum _ fun r _ => heven_each r
  rw [h33] at heven_sum
  rcases heven_sum with ⟨t, ht⟩
  omega

end MO454344Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454344.main) :=
  MO454344Proof.disproof_main
