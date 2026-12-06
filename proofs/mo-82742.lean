import OMAStatements.S_mo_82742
import Mathlib

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace OMAHelp

abbrev B : Subring (PowerSeries ℝ) :=
  (algebraMap ℚ ℝ).range.comap PowerSeries.constantCoeff

abbrev cc : B →+* ℝ := PowerSeries.constantCoeff.comp B.subtype

lemma memB {f : PowerSeries ℝ} (r : ℚ) (h : algebraMap ℚ ℝ r = PowerSeries.constantCoeff f) :
    f ∈ B := Subring.mem_comap.2 (RingHom.mem_range.2 ⟨r, h⟩)

lemma hu (a : B) (ha : cc a ≠ 0) : IsUnit a := by
  obtain ⟨r, hr⟩ := RingHom.mem_range.1 (Subring.mem_comap.1 a.2)
  have hb : (a.1)⁻¹ ∈ B := memB r⁻¹ (by rw [map_inv₀, hr, PowerSeries.constantCoeff_inv])
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hb⟩, Subtype.ext (PowerSeries.mul_inv_cancel _ ha)⟩

instance : IsLocalRing B := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
  by_cases h : cc a = 0
  · exact Or.inr (hu _ (by rw [map_sub, map_one, h, sub_zero]; exact one_ne_zero))
  · exact Or.inl (hu _ h)

noncomputable instance : Module B ℝ := Module.compHom ℝ cc

instance : IsLocalHom cc := ⟨fun a h => hu a h.ne_zero⟩

abbrev k := IsLocalRing.ResidueField B

abbrev F : ModuleCat.{0} B ⥤ ModuleCat.{0} B :=
  (MonoidalCategory.tensoringLeft (ModuleCat.{0} B)).obj (ModuleCat.of B k)

lemma hk (a : B) (ha : cc a = 0) (y : k) : a • y = 0 := by
  have hm : a ∈ IsLocalRing.maximalIdeal B :=
    (IsLocalRing.mem_maximalIdeal a).2 fun h => (h.map cc).ne_zero ha
  rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq,
    (IsLocalRing.residue_eq_zero_iff a).2 hm, zero_mul]

end OMAHelp

open OMAHelp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82742.main) := by
  intro H
  have h1 : Module.Finite B k :=
    Module.Finite.of_surjective (Algebra.linearMap B k) IsLocalRing.residue_surjective
  have h2 : Module.IsTorsion B k := by
    intro y
    let x : B := ⟨PowerSeries.X, memB 0 ((map_zero _).trans PowerSeries.constantCoeff_X.symm)⟩
    have hx : x ≠ 0 := fun h => PowerSeries.X_ne_zero (congrArg Subtype.val h)
    exact ⟨⟨x, mem_nonZeroDivisors_of_ne_zero hx⟩, hk x PowerSeries.constantCoeff_X y⟩
  have hT := H B k h1 h2
  let P := projectiveResolution (ModuleCat.of B k)
  have h' : Module.Finite B ((F.leftDerived 1).obj (ModuleCat.of B k)) := hT
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  have hfin : Module.Finite B (K.homology 1) :=
    Module.Finite.equiv (P.isoLeftDerivedObj F 1).toLinearEquiv
  let pr : P.complex.X 0 ⟶ ModuleCat.of B k := P.π.f 0
  let d : P.complex.X 1 →ₗ[B] P.complex.X 0 := (P.complex.d 1 0).hom
  have hs : Function.Surjective pr.hom := (ModuleCat.epi_iff_surjective (P.π.f 0)).1 inferInstance
  have hex : ∀ v : P.complex.X 0, pr.hom v = 0 → ∃ w : P.complex.X 1, d w = v :=
    (ShortComplex.moduleCat_exact_iff _).1 P.exact₀
  have hpr0 : P.complex.d 1 0 ≫ pr = 0 := P.complex_d_comp_π_f_zero
  have hprd : ∀ p, pr.hom (d p) = 0 := fun p =>
    congrArg (fun f : P.complex.X 1 ⟶ ModuleCat.of B k => f.hom p) hpr0
  have : Epi pr := (ModuleCat.epi_iff_surjective pr).2 hs
  have := P.projective 0
  let e : ModuleCat.of B B ⟶ ModuleCat.of B k := ModuleCat.ofHom (Algebra.linearMap B k)
  have : Epi e := (ModuleCat.epi_iff_surjective e).2 IsLocalRing.residue_surjective
  let t : P.complex.X 0 →ₗ[B] B := (Projective.factorThru pr e).hom
  let ψ : k →ₗ[B] ℝ :=
    { toFun := IsLocalRing.ResidueField.lift cc
      map_add' := map_add _
      map_smul' := fun b m => by
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective m
        show IsLocalRing.ResidueField.lift cc (b • IsLocalRing.residue B a)
          = cc b * IsLocalRing.ResidueField.lift cc (IsLocalRing.residue B a)
        rw [Algebra.smul_def, map_mul]
        rfl }
  have hψ1 : ψ 1 = 1 := map_one (IsLocalRing.ResidueField.lift cc)
  have hτ : ∀ v, cc (t v) = ψ (pr.hom v) := by
    intro v
    have h3 : e.hom (t v) = pr.hom v :=
      congrArg (fun f : P.complex.X 0 ⟶ ModuleCat.of B k => f.hom v)
        (Projective.factorThru_comp pr e)
    rw [← h3]
    rfl
  let h : P.complex.X 1 →ₗ[B] ℝ :=
    { toFun := fun p => PowerSeries.coeff 1 (t (d p)).1
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun r p => by
        have h0 : PowerSeries.constantCoeff (t (d p)).1 = 0 :=
          (hτ (d p)).trans (by rw [hprd, map_zero])
        show PowerSeries.coeff 1 (t (d (r • p))).1 = cc r * PowerSeries.coeff 1 (t (d p)).1
        rw [map_smul, map_smul]
        show PowerSeries.coeff 1 (r.1 * (t (d p)).1) = _
        rw [PowerSeries.coeff_one_mul, h0, mul_zero, zero_add]
        exact mul_comm _ _ }
  let q : K.X 1 ⟶ ModuleCat.of B ℝ := ModuleCat.ofHom (TensorProduct.lift
    (LinearMap.mk₂ B (fun (m : k) (p : P.complex.X 1) => ψ m * h p)
      (fun a b n => by simp only [map_add, add_mul])
      (fun r m n => (congrArg (· * h n) (ψ.map_smul r m)).trans (mul_assoc (cc r) (ψ m) (h n)))
      (fun m a b => by simp only [map_add, mul_add])
      (fun r m n => (congrArg (ψ m * ·) (h.map_smul r n)).trans
        (mul_left_comm (ψ m) (cc r) (h n)))))
  have hq : K.d 2 1 ≫ q = 0 := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun m p => ?_
    show ψ m * h ((P.complex.d 2 1).hom p) = 0
    have hdd : d ((P.complex.d 2 1).hom p) = 0 :=
      congrArg (fun f : P.complex.X 2 ⟶ P.complex.X 0 => f.hom p) (P.complex.d_comp_d 2 1 0)
    have h4 : h ((P.complex.d 2 1).hom p) = 0 := by
      show PowerSeries.coeff 1 (t (d ((P.complex.d 2 1).hom p))).1 = 0
      rw [hdd, map_zero t]
      exact map_zero (PowerSeries.coeff 1)
    rw [h4, mul_zero]
  have hR : Module.Finite B ℝ := by
    have h2' : (ComplexShape.down ℕ).prev 1 = 2 := ComplexShape.prev_eq' _ rfl
    refine Module.Finite.of_surjective (K.homologyι 1 ≫ K.descOpcycles q 2 h2' hq).hom
      fun y => ?_
    have h0 : PowerSeries.constantCoeff (PowerSeries.mk fun n : ℕ => if n = 1 then y else 0)
        = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
        if_neg zero_ne_one]
    let a : B := ⟨_, memB 0 ((map_zero _).trans h0.symm)⟩
    have ha : cc a = 0 := h0
    obtain ⟨p0, hp0⟩ := hs (1 : k)
    obtain ⟨p1, hd⟩ := hex (a • p0) (by rw [map_smul, hp0]; exact hk a ha 1)
    let z : K.X 1 := ((1 : k) ⊗ₜ[B] p1 : TensorProduct B k (P.complex.X 1))
    let l : ModuleCat.of B B ⟶ K.X 1 := ModuleCat.ofHom (LinearMap.toSpanSingleton B (K.X 1) z)
    have hl : l ≫ K.d 1 0 = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      show (K.d 1 0).hom ((1 : B) • z) = 0
      rw [one_smul]
      show (1 : k) ⊗ₜ[B] (d p1) = (0 : TensorProduct B k (P.complex.X 0))
      rw [hd, ← TensorProduct.smul_tmul, hk a ha, TensorProduct.zero_tmul]
    have h0' : (ComplexShape.down ℕ).next 1 = 0 := ComplexShape.next_eq' _ rfl
    have key : (K.liftCycles l 0 h0' hl ≫ K.homologyπ 1) ≫
        (K.homologyι 1 ≫ K.descOpcycles q 2 h2' hq) = l ≫ q := by
      simp only [Category.assoc, HomologicalComplex.homology_π_ι_assoc,
        HomologicalComplex.p_descOpcycles, HomologicalComplex.liftCycles_i_assoc]
    refine ⟨(K.liftCycles l 0 h0' hl ≫ K.homologyπ 1).hom (1 : B),
      (congrArg (fun g : ModuleCat.of B B ⟶ ModuleCat.of B ℝ => g.hom (1 : B)) key).trans ?_⟩
    show q.hom ((1 : B) • z) = y
    rw [one_smul]
    show ψ 1 * PowerSeries.coeff 1 (t (d p1)).1 = y
    have h5 : PowerSeries.constantCoeff (t p0).1 = 1 := (hτ p0).trans (by rw [hp0, hψ1])
    rw [hψ1, one_mul, hd, map_smul]
    show PowerSeries.coeff 1 (a.1 * (t p0).1) = y
    have h6 : PowerSeries.constantCoeff a.1 = 0 := h0
    rw [PowerSeries.coeff_one_mul, h5, h6, mul_one, mul_zero, add_zero]
    show PowerSeries.coeff 1 (PowerSeries.mk fun n : ℕ => if n = 1 then y else 0) = y
    simp [PowerSeries.coeff_mk]
  obtain ⟨s, hs'⟩ := Module.finite_def.1 hR
  have hQ : Module.Finite ℚ ℝ := Module.finite_def.2 ⟨s, by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    have hy : y ∈ Submodule.span B (s : Set ℝ) := by
      rw [hs']
      trivial
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x z _ _ hx hz => exact add_mem hx hz
    | smul a x _ hx =>
      obtain ⟨r, hr⟩ := RingHom.mem_range.1 (Subring.mem_comap.1 a.2)
      have h7 : a • x = r • x :=
        (congrArg (· * x) hr.symm).trans (Algebra.smul_def r x).symm
      rw [h7]
      exact Submodule.smul_mem _ r hx⟩
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' ℚ ℝ
  have : Countable ℝ := hg.countable
  exact Cardinal.not_countable_real Set.countable_univ
