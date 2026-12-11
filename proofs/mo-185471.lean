import OMAStatements.S_mo_185471
import Mathlib.Analysis.CStarAlgebra.Hom

namespace OMA.S_mo_185471.Proof

universe u

private lemma CStarHom.ext {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {f g : CStarHom A B} (h : ∀ a : A, f.toHom a = g.toHom a) : f = g := by
  cases f; cases g
  congr 1
  exact DFunLike.ext _ _ h

/-! ### Part 1: The zero C*-algebra subobject and vanishing of K-theory on zero morphisms -/

private def zeroSubAlg (A : Type u) [NonUnitalCStarAlgebra A] : NonUnitalStarSubalgebra ℂ A where
  carrier := {0}
  zero_mem' := rfl
  add_mem' ha hb := by simp [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  mul_mem' ha _ := by simp [Set.mem_singleton_iff.mp ha]
  smul_mem' _ {_} ha := by simp [Set.mem_singleton_iff.mp ha]
  star_mem' ha := by simp [Set.mem_singleton_iff.mp ha]

private abbrev ZeroSub (A : Type u) [NonUnitalCStarAlgebra A] : Type u :=
  zeroSubAlg A

private noncomputable instance instNonUnitalCStarAlgebraZeroSub
    (A : Type u) [NonUnitalCStarAlgebra A] : NonUnitalCStarAlgebra (ZeroSub A) :=
  letI : IsClosed ((zeroSubAlg A : NonUnitalStarSubalgebra ℂ A) : Set A) := isClosed_singleton
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (zeroSubAlg A)

private lemma zeroSub_eq_zero {A : Type u} [NonUnitalCStarAlgebra A] (x : ZeroSub A) : x = 0 :=
  Subtype.ext x.2

private def zeroHom (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    CStarHom A B where
  toHom := 0
  continuous_toFun := continuous_const

private noncomputable def zeroSES (A : Type u) [NonUnitalCStarAlgebra A] :
    ShortExactSeq (ZeroSub A) (ZeroSub A) (ZeroSub A) where
  iota := CStarHom.id (ZeroSub A)
  pi := CStarHom.id (ZeroSub A)
  injective_iota := Function.injective_id
  surjective_pi := Function.surjective_id
  exact a := ⟨fun _ => ⟨a, rfl⟩, fun _ => zeroSub_eq_zero a⟩

private lemma K0_zeroSub_eq_zero (K : CStarKTheory.{u}) (A : Type u) [NonUnitalCStarAlgebra A]
    (x : K.K0 (ZeroSub A)) : x = 0 := by
  have h := (K.exact_K0_mid (zeroSES A) x).mpr ⟨x, K.map0_id (ZeroSub A) x⟩
  simpa [zeroSES, K.map0_id] using h

private lemma K1_zeroSub_eq_zero (K : CStarKTheory.{u}) (A : Type u) [NonUnitalCStarAlgebra A]
    (x : K.K1 (ZeroSub A)) : x = 0 := by
  have h := (K.exact_K1_mid (zeroSES A) x).mpr ⟨x, K.map1_id (ZeroSub A) x⟩
  simpa [zeroSES, K.map1_id] using h

private lemma map0_zeroHom (K : CStarKTheory.{u}) (A B : Type u)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (x : K.K0 A) :
    K.map0 (zeroHom A B) x = 0 := by
  have hcomp : zeroHom A B = (zeroHom (ZeroSub A) B).comp (zeroHom A (ZeroSub A)) := by
    apply CStarHom.ext
    intro a
    rfl
  rw [hcomp, K.map0_comp, K0_zeroSub_eq_zero K A (K.map0 (zeroHom A (ZeroSub A)) x), map_zero]

private lemma map1_zeroHom (K : CStarKTheory.{u}) (A B : Type u)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (x : K.K1 A) :
    K.map1 (zeroHom A B) x = 0 := by
  have hcomp : zeroHom A B = (zeroHom (ZeroSub A) B).comp (zeroHom A (ZeroSub A)) := by
    apply CStarHom.ext
    intro a
    rfl
  rw [hcomp, K.map1_comp, K1_zeroSub_eq_zero K A (K.map1 (zeroHom A (ZeroSub A)) x), map_zero]

/-! ### Part 2: Direct sum of C*-algebras and additivity of K_0, K_1 -/

private noncomputable instance instNonUnitalNormedRingProd
    (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    NonUnitalNormedRing (A × B) where
  dist_eq x y := by
    rw [dist_eq_norm, ← norm_neg, neg_sub, sub_eq_neg_add]
  norm_mul_le x y := by
    change max ‖x.1 * y.1‖ ‖x.2 * y.2‖ ≤ max ‖x.1‖ ‖x.2‖ * max ‖y.1‖ ‖y.2‖
    refine max_le ?_ ?_
    · exact (norm_mul_le x.1 y.1).trans
        (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
          (le_trans (norm_nonneg _) (le_max_left _ _)))
    · exact (norm_mul_le x.2 y.2).trans
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
          (le_trans (norm_nonneg _) (le_max_right _ _)))

private noncomputable instance instNonUnitalCStarAlgebraProd
    (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    NonUnitalCStarAlgebra (A × B) where

private noncomputable def cstarInl (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] : CStarHom A (A × B) where
  toHom :=
    { toFun := fun a => (a, 0)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
      map_mul' := fun _ _ => Prod.ext rfl (mul_zero 0).symm
      map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm
      map_star' := fun _ => Prod.ext rfl (star_zero _).symm }
  continuous_toFun := continuous_id.prodMk continuous_const

private noncomputable def cstarInr (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] : CStarHom B (A × B) where
  toHom :=
    { toFun := fun b => (0, b)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext (add_zero 0).symm rfl
      map_mul' := fun _ _ => Prod.ext (mul_zero 0).symm rfl
      map_smul' := fun _ _ => Prod.ext (smul_zero _).symm rfl
      map_star' := fun _ => Prod.ext (star_zero _).symm rfl }
  continuous_toFun := continuous_const.prodMk continuous_id

private noncomputable def cstarFst (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] : CStarHom (A × B) A where
  toHom :=
    { toFun := Prod.fst
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  continuous_toFun := continuous_fst

private noncomputable def cstarSnd (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] : CStarHom (A × B) B where
  toHom :=
    { toFun := Prod.snd
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  continuous_toFun := continuous_snd

private noncomputable def prodSES (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] : ShortExactSeq A (A × B) B where
  iota := cstarInl A B
  pi := cstarSnd A B
  injective_iota := fun _ _ h => congrArg Prod.fst h
  surjective_pi := fun b => ⟨(0, b), rfl⟩
  exact p := by
    constructor
    · intro hp
      exact ⟨p.1, Prod.ext rfl hp.symm⟩
    · rintro ⟨a, rfl⟩
      rfl

private lemma map0_prod_decomp (K : CStarKTheory.{u}) (A B : Type u)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (x : K.K0 (A × B)) :
    K.map0 (cstarInl A B) (K.map0 (cstarFst A B) x) +
      K.map0 (cstarInr A B) (K.map0 (cstarSnd A B) x) = x := by
  set y : K.K0 (A × B) := x - K.map0 (cstarInr A B) (K.map0 (cstarSnd A B) x)
  have hsnd_inr : (cstarSnd A B).comp (cstarInr A B) = CStarHom.id B :=
    CStarHom.ext fun _ => rfl
  have hfst_inl : (cstarFst A B).comp (cstarInl A B) = CStarHom.id A :=
    CStarHom.ext fun _ => rfl
  have hfst_inr : (cstarFst A B).comp (cstarInr A B) = zeroHom B A :=
    CStarHom.ext fun _ => rfl
  have hy_ker : K.map0 (prodSES A B).pi y = 0 := by
    change K.map0 (cstarSnd A B) (x - K.map0 (cstarInr A B) (K.map0 (cstarSnd A B) x)) = 0
    rw [map_sub, ← K.map0_comp, hsnd_inr, K.map0_id, sub_self]
  rcases (K.exact_K0_mid (prodSES A B) y).mp hy_ker with ⟨a, ha⟩
  change K.map0 (cstarInl A B) a = y at ha
  have ha_eq : a = K.map0 (cstarFst A B) x := by
    have h1 : K.map0 (cstarFst A B) (K.map0 (cstarInl A B) a) = K.map0 (cstarFst A B) y :=
      congrArg (K.map0 (cstarFst A B)) ha
    rw [← K.map0_comp, hfst_inl, K.map0_id] at h1
    rw [h1]
    change K.map0 (cstarFst A B) (x - K.map0 (cstarInr A B) (K.map0 (cstarSnd A B) x)) = _
    rw [map_sub, ← K.map0_comp, hfst_inr, map0_zeroHom, sub_zero]
  rw [← ha_eq, ha]
  exact sub_add_cancel x _

private lemma map1_prod_decomp (K : CStarKTheory.{u}) (A B : Type u)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (x : K.K1 (A × B)) :
    K.map1 (cstarInl A B) (K.map1 (cstarFst A B) x) +
      K.map1 (cstarInr A B) (K.map1 (cstarSnd A B) x) = x := by
  set y : K.K1 (A × B) := x - K.map1 (cstarInr A B) (K.map1 (cstarSnd A B) x)
  have hsnd_inr : (cstarSnd A B).comp (cstarInr A B) = CStarHom.id B :=
    CStarHom.ext fun _ => rfl
  have hfst_inl : (cstarFst A B).comp (cstarInl A B) = CStarHom.id A :=
    CStarHom.ext fun _ => rfl
  have hfst_inr : (cstarFst A B).comp (cstarInr A B) = zeroHom B A :=
    CStarHom.ext fun _ => rfl
  have hy_ker : K.map1 (prodSES A B).pi y = 0 := by
    change K.map1 (cstarSnd A B) (x - K.map1 (cstarInr A B) (K.map1 (cstarSnd A B) x)) = 0
    rw [map_sub, ← K.map1_comp, hsnd_inr, K.map1_id, sub_self]
  rcases (K.exact_K1_mid (prodSES A B) y).mp hy_ker with ⟨a, ha⟩
  change K.map1 (cstarInl A B) a = y at ha
  have ha_eq : a = K.map1 (cstarFst A B) x := by
    have h1 : K.map1 (cstarFst A B) (K.map1 (cstarInl A B) a) = K.map1 (cstarFst A B) y :=
      congrArg (K.map1 (cstarFst A B)) ha
    rw [← K.map1_comp, hfst_inl, K.map1_id] at h1
    rw [h1]
    change K.map1 (cstarFst A B) (x - K.map1 (cstarInr A B) (K.map1 (cstarSnd A B) x)) = _
    rw [map_sub, ← K.map1_comp, hfst_inr, map1_zeroHom, sub_zero]
  rw [← ha_eq, ha]
  exact sub_add_cancel x _

/-! ### Part 3: The intermediate closed ideal I = ker(A_{11} -> A_{22}) and auxiliary extensions -/

private def pi22 (G : Grid3x3.{u}) : CStarHom G.A11 G.A22 :=
  G.H2.pi.comp G.V1.pi

private lemma pi22_eq_alt (G : Grid3x3.{u}) (a : G.A11) :
    (pi22 G).toHom a = G.V2.pi.toHom (G.H1.pi.toHom a) :=
  G.comm_11 a

private def midIdeal (G : Grid3x3.{u}) : NonUnitalStarSubalgebra ℂ G.A11 where
  carrier := {a : G.A11 | (pi22 G).toHom a = 0}
  zero_mem' := map_zero _
  add_mem' ha hb := by
    show (pi22 G).toHom (_ + _) = 0
    rw [map_add, ha, hb, add_zero]
  mul_mem' ha _ := by
    show (pi22 G).toHom (_ * _) = 0
    rw [map_mul, ha, zero_mul]
  smul_mem' c {_} ha := by
    show (pi22 G).toHom (c • _) = 0
    rw [map_smul, ha, smul_zero]
  star_mem' ha := by
    show (pi22 G).toHom (star _) = 0
    rw [map_star, ha, star_zero]

private lemma isClosed_midIdeal (G : Grid3x3.{u}) :
    IsClosed ((midIdeal G : NonUnitalStarSubalgebra ℂ G.A11) : Set G.A11) :=
  isClosed_singleton.preimage (pi22 G).continuous_toFun

private noncomputable instance instNonUnitalCStarAlgebraMidIdeal (G : Grid3x3.{u}) :
    NonUnitalCStarAlgebra (midIdeal G) :=
  letI : IsClosed ((midIdeal G : NonUnitalStarSubalgebra ℂ G.A11) : Set G.A11) :=
    isClosed_midIdeal G
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (midIdeal G)

private noncomputable def inclMid (G : Grid3x3.{u}) : CStarHom (midIdeal G) G.A11 where
  toHom :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  continuous_toFun := continuous_subtype_val

private noncomputable def sesStar (G : Grid3x3.{u}) : ShortExactSeq (midIdeal G) G.A11 G.A22 where
  iota := inclMid G
  pi := pi22 G
  injective_iota := Subtype.val_injective
  surjective_pi := G.H2.surjective_pi.comp G.V1.surjective_pi
  exact a := ⟨fun ha => ⟨⟨a, ha⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩

private noncomputable def psi1Fun (G : Grid3x3.{u}) (a : midIdeal G) : G.A20 :=
  Classical.choose ((G.H2.exact (G.V1.pi.toHom a.1)).mp a.2)

private lemma H2_iota_psi1Fun (G : Grid3x3.{u}) (a : midIdeal G) :
    G.H2.iota.toHom (psi1Fun G a) = G.V1.pi.toHom a.1 :=
  Classical.choose_spec ((G.H2.exact (G.V1.pi.toHom a.1)).mp a.2)

private noncomputable def psi1 (G : Grid3x3.{u}) : CStarHom (midIdeal G) G.A20 where
  toHom :=
    { toFun := psi1Fun G
      map_zero' := G.H2.injective_iota (by
        rw [H2_iota_psi1Fun, map_zero]
        exact map_zero G.V1.pi.toHom)
      map_add' := fun a b => G.H2.injective_iota (by
        rw [map_add, H2_iota_psi1Fun, H2_iota_psi1Fun, H2_iota_psi1Fun, ← map_add]; rfl)
      map_mul' := fun a b => G.H2.injective_iota (by
        rw [map_mul, H2_iota_psi1Fun, H2_iota_psi1Fun, H2_iota_psi1Fun, ← map_mul]; rfl)
      map_smul' := fun c a => G.H2.injective_iota (by
        rw [map_smul, H2_iota_psi1Fun, H2_iota_psi1Fun, ← map_smul]; rfl)
      map_star' := fun a => G.H2.injective_iota (by
        rw [map_star, H2_iota_psi1Fun, H2_iota_psi1Fun, ← map_star]; rfl) }
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro a ε hε
    have hc : Continuous (fun x : midIdeal G => G.V1.pi.toHom x.1) :=
      G.V1.pi.continuous_toFun.comp continuous_subtype_val
    rcases Metric.continuous_iff.mp hc a ε hε with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun b hb => ?_⟩
    change dist (psi1Fun G b) (psi1Fun G a) < ε
    rw [dist_eq_norm, ← NonUnitalStarAlgHom.norm_map G.H2.iota.toHom G.H2.injective_iota,
      map_sub, H2_iota_psi1Fun, H2_iota_psi1Fun, ← dist_eq_norm]
    exact h b hb

private noncomputable def psi2Fun (G : Grid3x3.{u}) (a : midIdeal G) : G.A02 :=
  Classical.choose ((G.V2.exact (G.H1.pi.toHom a.1)).mp ((pi22_eq_alt G a.1).symm.trans a.2))

private lemma V2_iota_psi2Fun (G : Grid3x3.{u}) (a : midIdeal G) :
    G.V2.iota.toHom (psi2Fun G a) = G.H1.pi.toHom a.1 :=
  Classical.choose_spec
    ((G.V2.exact (G.H1.pi.toHom a.1)).mp ((pi22_eq_alt G a.1).symm.trans a.2))

private noncomputable def psi2 (G : Grid3x3.{u}) : CStarHom (midIdeal G) G.A02 where
  toHom :=
    { toFun := psi2Fun G
      map_zero' := G.V2.injective_iota (by
        rw [V2_iota_psi2Fun, map_zero]
        exact map_zero G.H1.pi.toHom)
      map_add' := fun a b => G.V2.injective_iota (by
        rw [map_add, V2_iota_psi2Fun, V2_iota_psi2Fun, V2_iota_psi2Fun, ← map_add]; rfl)
      map_mul' := fun a b => G.V2.injective_iota (by
        rw [map_mul, V2_iota_psi2Fun, V2_iota_psi2Fun, V2_iota_psi2Fun, ← map_mul]; rfl)
      map_smul' := fun c a => G.V2.injective_iota (by
        rw [map_smul, V2_iota_psi2Fun, V2_iota_psi2Fun, ← map_smul]; rfl)
      map_star' := fun a => G.V2.injective_iota (by
        rw [map_star, V2_iota_psi2Fun, V2_iota_psi2Fun, ← map_star]; rfl) }
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro a ε hε
    have hc : Continuous (fun x : midIdeal G => G.H1.pi.toHom x.1) :=
      G.H1.pi.continuous_toFun.comp continuous_subtype_val
    rcases Metric.continuous_iff.mp hc a ε hε with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun b hb => ?_⟩
    change dist (psi2Fun G b) (psi2Fun G a) < ε
    rw [dist_eq_norm, ← NonUnitalStarAlgHom.norm_map G.V2.iota.toHom G.V2.injective_iota,
      map_sub, V2_iota_psi2Fun, V2_iota_psi2Fun, ← dist_eq_norm]
    exact h b hb

private noncomputable def psi (G : Grid3x3.{u}) : CStarHom (midIdeal G) (G.A20 × G.A02) where
  toHom :=
    { toFun := fun a => ((psi1 G).toHom a, (psi2 G).toHom a)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_mul' := fun _ _ => Prod.ext (map_mul _ _ _) (map_mul _ _ _)
      map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (map_smul _ _ _)
      map_star' := fun _ => Prod.ext (map_star _ _) (map_star _ _) }
  continuous_toFun := (psi1 G).continuous_toFun.prodMk (psi2 G).continuous_toFun

private noncomputable def inclA01 (G : Grid3x3.{u}) : CStarHom G.A01 (midIdeal G) where
  toHom :=
    { toFun := fun b => ⟨G.V1.iota.toHom b, by
        show G.H2.pi.toHom (G.V1.pi.toHom (G.V1.iota.toHom b)) = 0
        have h0 : G.V1.pi.toHom (G.V1.iota.toHom b) = 0 :=
          (G.V1.exact _).mpr ⟨b, rfl⟩
        rw [h0, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      map_star' := fun _ => Subtype.ext (map_star _ _) }
  continuous_toFun := G.V1.iota.continuous_toFun.subtype_mk _

private noncomputable def inclA10 (G : Grid3x3.{u}) : CStarHom G.A10 (midIdeal G) where
  toHom :=
    { toFun := fun c => ⟨G.H1.iota.toHom c, by
        show (pi22 G).toHom (G.H1.iota.toHom c) = 0
        rw [pi22_eq_alt]
        have h0 : G.H1.pi.toHom (G.H1.iota.toHom c) = 0 :=
          (G.H1.exact _).mpr ⟨c, rfl⟩
        rw [h0, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      map_star' := fun _ => Subtype.ext (map_star _ _) }
  continuous_toFun := G.H1.iota.continuous_toFun.subtype_mk _

private noncomputable def inclA00 (G : Grid3x3.{u}) : CStarHom G.A00 (midIdeal G) :=
  (inclA01 G).comp G.H0.iota

private lemma psi1_inclA01 (G : Grid3x3.{u}) (b : G.A01) :
    (psi1 G).toHom ((inclA01 G).toHom b) = 0 := by
  apply G.H2.injective_iota
  rw [map_zero]
  exact (H2_iota_psi1Fun G ((inclA01 G).toHom b)).trans ((G.V1.exact _).mpr ⟨b, rfl⟩)

private lemma psi2_inclA01 (G : Grid3x3.{u}) (b : G.A01) :
    (psi2 G).toHom ((inclA01 G).toHom b) = G.H0.pi.toHom b := by
  apply G.V2.injective_iota
  exact (V2_iota_psi2Fun G ((inclA01 G).toHom b)).trans (G.comm_01 b).symm

private lemma psi1_inclA10 (G : Grid3x3.{u}) (c : G.A10) :
    (psi1 G).toHom ((inclA10 G).toHom c) = G.V0.pi.toHom c := by
  apply G.H2.injective_iota
  exact (H2_iota_psi1Fun G ((inclA10 G).toHom c)).trans (G.comm_10 c).symm

private lemma psi2_inclA10 (G : Grid3x3.{u}) (c : G.A10) :
    (psi2 G).toHom ((inclA10 G).toHom c) = 0 := by
  apply G.V2.injective_iota
  rw [map_zero]
  exact (V2_iota_psi2Fun G ((inclA10 G).toHom c)).trans ((G.H1.exact _).mpr ⟨c, rfl⟩)

private noncomputable def sesStarStar (G : Grid3x3.{u}) :
    ShortExactSeq G.A00 (midIdeal G) (G.A20 × G.A02) where
  iota := inclA00 G
  pi := psi G
  injective_iota := fun _ _ h =>
    G.H0.injective_iota (G.V1.injective_iota (congrArg Subtype.val h))
  surjective_pi := fun ⟨x, y⟩ => by
    rcases G.V0.surjective_pi x with ⟨c, rfl⟩
    rcases G.H0.surjective_pi y with ⟨b, rfl⟩
    refine ⟨(inclA01 G).toHom b + (inclA10 G).toHom c, ?_⟩
    apply Prod.ext
    · change (psi1 G).toHom ((inclA01 G).toHom b + (inclA10 G).toHom c) = G.V0.pi.toHom c
      rw [map_add, psi1_inclA01, psi1_inclA10, zero_add]
    · change (psi2 G).toHom ((inclA01 G).toHom b + (inclA10 G).toHom c) = G.H0.pi.toHom b
      rw [map_add, psi2_inclA01, psi2_inclA10, add_zero]
  exact a := by
    constructor
    · intro ha
      have h1 : (psi1 G).toHom a = 0 := congrArg Prod.fst ha
      have h2 : (psi2 G).toHom a = 0 := congrArg Prod.snd ha
      have hv1 : G.V1.pi.toHom a.1 = 0 := by
        rw [← H2_iota_psi1Fun G a]
        change G.H2.iota.toHom ((psi1 G).toHom a) = 0
        rw [h1, map_zero]
      rcases (G.V1.exact a.1).mp hv1 with ⟨b, hb⟩
      have hv2 : G.V2.iota.toHom (G.H0.pi.toHom b) = 0 := by
        rw [G.comm_01 b, hb, ← V2_iota_psi2Fun G a]
        change G.V2.iota.toHom ((psi2 G).toHom a) = 0
        rw [h2, map_zero]
      have hh0 : G.H0.pi.toHom b = 0 := G.V2.injective_iota (hv2.trans (map_zero _).symm)
      rcases (G.H0.exact b).mp hh0 with ⟨x, hx⟩
      refine ⟨x, Subtype.ext ?_⟩
      change G.V1.iota.toHom (G.H0.iota.toHom x) = a.1
      rw [hx, hb]
    · rintro ⟨x, rfl⟩
      apply Prod.ext
      · exact psi1_inclA01 G (G.H0.iota.toHom x)
      · change (psi2 G).toHom ((inclA01 G).toHom (G.H0.iota.toHom x)) = 0
        rw [psi2_inclA01, (G.H0.exact _).mpr ⟨x, rfl⟩]

/-! ### Part 4: Four morphisms of short exact sequences and anti-commutativity -/

private noncomputable def morH2 (G : Grid3x3.{u}) : SESMorphism (sesStar G) G.H2 where
  fI := psi1 G
  fA := G.V1.pi
  fQ := CStarHom.id G.A22
  comm_left a := (H2_iota_psi1Fun G a).symm
  comm_right _ := rfl

private noncomputable def morV2 (G : Grid3x3.{u}) : SESMorphism (sesStar G) G.V2 where
  fI := psi2 G
  fA := G.H1.pi
  fQ := CStarHom.id G.A22
  comm_left a := (V2_iota_psi2Fun G a).symm
  comm_right a := G.comm_11 a

private noncomputable def morV0 (G : Grid3x3.{u}) : SESMorphism G.V0 (sesStarStar G) where
  fI := CStarHom.id G.A00
  fA := inclA10 G
  fQ := cstarInl G.A20 G.A02
  comm_left x := Subtype.ext (G.comm_00 x).symm
  comm_right c := Prod.ext (psi1_inclA10 G c).symm (psi2_inclA10 G c).symm

private noncomputable def morH0 (G : Grid3x3.{u}) : SESMorphism G.H0 (sesStarStar G) where
  fI := CStarHom.id G.A00
  fA := inclA01 G
  fQ := cstarInr G.A20 G.A02
  comm_left _ := Subtype.ext rfl
  comm_right b := Prod.ext (psi1_inclA01 G b).symm (psi2_inclA01 G b).symm

private lemma square2_anticomm (K : CStarKTheory.{u}) (G : Grid3x3.{u}) (g : K.K1 G.A22) :
    K.delta0 G.V0 (K.delta1 G.H2 g) = -(K.delta0 G.H0 (K.delta1 G.V2 g)) := by
  apply eq_neg_of_add_eq_zero_left
  set z : K.K0 (midIdeal G) := K.delta1 (sesStar G) g
  have hH2 : K.delta1 G.H2 g = K.map0 (psi1 G) z := by
    have h := K.delta1_natural (morH2 G) g
    simpa [morH2, K.map1_id] using h.symm
  have hV2 : K.delta1 G.V2 g = K.map0 (psi2 G) z := by
    have h := K.delta1_natural (morV2 G) g
    simpa [morV2, K.map1_id] using h.symm
  have hV0 : K.delta0 G.V0 (K.delta1 G.H2 g) =
      K.delta0 (sesStarStar G) (K.map0 (cstarInl G.A20 G.A02) (K.map0 (psi1 G) z)) := by
    rw [hH2]
    have h := K.delta0_natural (morV0 G) (K.map0 (psi1 G) z)
    simpa [morV0, K.map1_id] using h
  have hH0 : K.delta0 G.H0 (K.delta1 G.V2 g) =
      K.delta0 (sesStarStar G) (K.map0 (cstarInr G.A20 G.A02) (K.map0 (psi2 G) z)) := by
    rw [hV2]
    have h := K.delta0_natural (morH0 G) (K.map0 (psi2 G) z)
    simpa [morH0, K.map1_id] using h
  have hfst_psi : (cstarFst G.A20 G.A02).comp (psi G) = psi1 G := CStarHom.ext fun _ => rfl
  have hsnd_psi : (cstarSnd G.A20 G.A02).comp (psi G) = psi2 G := CStarHom.ext fun _ => rfl
  rw [hV0, hH0, ← map_add]
  have hsum :
      K.map0 (cstarInl G.A20 G.A02) (K.map0 (psi1 G) z) +
        K.map0 (cstarInr G.A20 G.A02) (K.map0 (psi2 G) z) =
      K.map0 (psi G) z := by
    rw [← hfst_psi, ← hsnd_psi, K.map0_comp, K.map0_comp]
    exact map0_prod_decomp K G.A20 G.A02 (K.map0 (psi G) z)
  rw [hsum]
  exact (K.exact_K0_right (sesStarStar G) (K.map0 (psi G) z)).mpr ⟨z, rfl⟩

private lemma square3_anticomm (K : CStarKTheory.{u}) (G : Grid3x3.{u}) (g : K.K0 G.A22) :
    K.delta1 G.V0 (K.delta0 G.H2 g) = -(K.delta1 G.H0 (K.delta0 G.V2 g)) := by
  apply eq_neg_of_add_eq_zero_left
  set z : K.K1 (midIdeal G) := K.delta0 (sesStar G) g
  have hH2 : K.delta0 G.H2 g = K.map1 (psi1 G) z := by
    have h := K.delta0_natural (morH2 G) g
    simpa [morH2, K.map0_id] using h.symm
  have hV2 : K.delta0 G.V2 g = K.map1 (psi2 G) z := by
    have h := K.delta0_natural (morV2 G) g
    simpa [morV2, K.map0_id] using h.symm
  have hV0 : K.delta1 G.V0 (K.delta0 G.H2 g) =
      K.delta1 (sesStarStar G) (K.map1 (cstarInl G.A20 G.A02) (K.map1 (psi1 G) z)) := by
    rw [hH2]
    have h := K.delta1_natural (morV0 G) (K.map1 (psi1 G) z)
    simpa [morV0, K.map0_id] using h
  have hH0 : K.delta1 G.H0 (K.delta0 G.V2 g) =
      K.delta1 (sesStarStar G) (K.map1 (cstarInr G.A20 G.A02) (K.map1 (psi2 G) z)) := by
    rw [hV2]
    have h := K.delta1_natural (morH0 G) (K.map1 (psi2 G) z)
    simpa [morH0, K.map0_id] using h
  have hfst_psi : (cstarFst G.A20 G.A02).comp (psi G) = psi1 G := CStarHom.ext fun _ => rfl
  have hsnd_psi : (cstarSnd G.A20 G.A02).comp (psi G) = psi2 G := CStarHom.ext fun _ => rfl
  rw [hV0, hH0, ← map_add]
  have hsum :
      K.map1 (cstarInl G.A20 G.A02) (K.map1 (psi1 G) z) +
        K.map1 (cstarInr G.A20 G.A02) (K.map1 (psi2 G) z) =
      K.map1 (psi G) z := by
    rw [← hfst_psi, ← hsnd_psi, K.map1_comp, K.map1_comp]
    exact map1_prod_decomp K G.A20 G.A02 (K.map1 (psi G) z)
  rw [hsum]
  exact (K.exact_K1_right (sesStarStar G) (K.map1 (psi G) z)).mpr ⟨z, rfl⟩

end OMA.S_mo_185471.Proof

theorem OMA.solution : type_of% @OMA.S_mo_185471.main := fun K G =>
  ⟨OMA.S_mo_185471.Proof.square2_anticomm K G, OMA.S_mo_185471.Proof.square3_anticomm K G⟩
