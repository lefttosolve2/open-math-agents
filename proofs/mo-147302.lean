import OMAStatements.S_mo_147302

namespace OMA.P_mo_147302

open Coalgebra HopfAlgebra
open scoped TensorProduct

section Helpers

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]

private noncomputable def evalLeft (φ : H →ₗ[k] k) : H ⊗[k] H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ LinearMap.rTensor H φ

private lemma evalLeft_tmul (φ : H →ₗ[k] k) (a b : H) :
    evalLeft (k := k) (H := H) φ (a ⊗ₜ[k] b) = φ a • b := by
  simp [evalLeft]

private noncomputable def twistMap (g : H →ₐ[k] k) : H →ₐ[k] H where
  toFun z := evalLeft (k := k) (H := H) g.toLinearMap (CoalgebraStruct.comul z)
  map_one' := by
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def, evalLeft_tmul]
  map_mul' a b := by
    have hmul : CoalgebraStruct.comul (R := k) (a * b) =
        CoalgebraStruct.comul a * CoalgebraStruct.comul b := Bialgebra.comul_mul a b
    rw [hmul]
    have hlin : (evalLeft (k := k) (H := H) g.toLinearMap) =
        ((Algebra.TensorProduct.lid k H).toAlgHom.comp
          (Algebra.TensorProduct.map g (AlgHom.id k H))).toLinearMap := by
      apply TensorProduct.ext'
      intro u v
      simp [evalLeft_tmul]
    rw [hlin]
    exact map_mul ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map g (AlgHom.id k H))) _ _
  map_zero' := by simp
  map_add' a b := by simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, evalLeft_tmul]
    change r • g 1 • (1 : H) = r • 1
    rw [map_one, one_smul]

private lemma twistMap_inv (g : H →ₐ[k] k) (h : H) :
    twistMap (k := k) (H := H) g
      (evalLeft (k := k) (H := H) (g.toLinearMap ∘ₗ HopfAlgebraStruct.antipode k)
        (CoalgebraStruct.comul h)) = h := by
  let S : H →ₗ[k] H := HopfAlgebraStruct.antipode k
  let gBar : H →ₗ[k] k := g.toLinearMap ∘ₗ S
  let M : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    TensorProduct.lift
      { toFun := fun a =>
          TensorProduct.lift
            { toFun := fun b => (gBar a * g b) • LinearMap.id
              map_add' := fun b₁ b₂ => by
                ext c
                simp [mul_add, add_smul]
              map_smul' := fun r b => by
                ext c
                simp [smul_smul, mul_left_comm] }
        map_add' := fun a₁ a₂ => by
          apply TensorProduct.ext'
          intro b c
          simp [add_mul, add_smul]
        map_smul' := fun r a => by
          apply TensorProduct.ext'
          intro b c
          simp [smul_smul, mul_assoc] }
  have hM_tmul : ∀ a b c : H, M (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (gBar a * g b) • c := by
    intro a b c
    simp [M]
  have hLHS :
      (M ∘ₗ LinearMap.lTensor H CoalgebraStruct.comul) ∘ₗ CoalgebraStruct.comul =
        (twistMap (k := k) (H := H) g).toLinearMap ∘ₗ
          evalLeft (k := k) (H := H) gBar ∘ₗ CoalgebraStruct.comul := by
    have hsub : M ∘ₗ LinearMap.lTensor H CoalgebraStruct.comul =
        (twistMap (k := k) (H := H) g).toLinearMap ∘ₗ evalLeft (k := k) (H := H) gBar := by
      apply TensorProduct.ext'
      intro a b
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, evalLeft_tmul]
      change M (a ⊗ₜ[k] CoalgebraStruct.comul b) =
        evalLeft (k := k) (H := H) g.toLinearMap (CoalgebraStruct.comul (gBar a • b))
      rw [map_smul, map_smul]
      induction CoalgebraStruct.comul (R := k) b using TensorProduct.induction_on with
      | zero => simp
      | tmul b₁ b₂ =>
          rw [hM_tmul, evalLeft_tmul, mul_smul]
          rfl
      | add u v hu hv =>
          simp only [TensorProduct.tmul_add, map_add, smul_add] at hu hv ⊢
          rw [hu, hv]
    rw [hsub, LinearMap.comp_assoc]
  have hRHS :
      (M ∘ₗ (TensorProduct.assoc k H H H).toLinearMap) ∘ₗ
          LinearMap.rTensor H CoalgebraStruct.comul ∘ₗ CoalgebraStruct.comul =
        (TensorProduct.lid k H).toLinearMap ∘ₗ
          LinearMap.rTensor H CoalgebraStruct.counit ∘ₗ CoalgebraStruct.comul := by
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
    refine congrArg (· ∘ₗ CoalgebraStruct.comul) ?_
    apply TensorProduct.ext'
    intro a c
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul]
    have hstep : ∀ u : H ⊗[k] H,
        M ((TensorProduct.assoc k H H H) (u ⊗ₜ[k] c)) =
          g (LinearMap.mul' k H (LinearMap.rTensor H S u)) • c := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a₁ a₂ =>
          simp only [TensorProduct.assoc_tmul, hM_tmul, LinearMap.rTensor_tmul,
            LinearMap.mul'_apply, map_mul, LinearMap.comp_apply, gBar, S]
          rfl
      | add u₁ u₂ hu₁ hu₂ =>
          simp only [TensorProduct.add_tmul, map_add, add_smul] at hu₁ hu₂ ⊢
          rw [hu₁, hu₂]
    have hstepa := hstep (CoalgebraStruct.comul (R := k) a)
    change M ((TensorProduct.assoc k H H H) (CoalgebraStruct.comul a ⊗ₜ[k] c)) =
      (TensorProduct.lid k H) (CoalgebraStruct.counit a ⊗ₜ[k] c)
    rw [hstepa]
    have hant := LinearMap.congr_fun
      (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H)) a
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hant
    rw [hant]
    simp
  have hco := congrArg (fun f => M (f h)) (Coalgebra.coassoc (R := k) (A := H))
  have hco2 : ((M ∘ₗ LinearMap.lTensor H CoalgebraStruct.comul) ∘ₗ CoalgebraStruct.comul) h =
      ((M ∘ₗ (TensorProduct.assoc k H H H).toLinearMap) ∘ₗ
        LinearMap.rTensor H CoalgebraStruct.comul ∘ₗ CoalgebraStruct.comul) h := by
    simp only [LinearMap.comp_apply] at hco ⊢
    exact hco.symm
  rw [hLHS, hRHS] at hco2
  simpa [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul] using hco2

private lemma g_evalLeft_gBar (g : H →ₐ[k] k) (h : H) :
    g (evalLeft (k := k) (H := H) (g.toLinearMap ∘ₗ HopfAlgebraStruct.antipode k)
        (CoalgebraStruct.comul h)) =
      CoalgebraStruct.counit (R := k) h := by
  let S : H →ₗ[k] H := HopfAlgebraStruct.antipode k
  have hmap : g.toLinearMap ∘ₗ evalLeft (k := k) (H := H) (g.toLinearMap ∘ₗ S) =
      g.toLinearMap ∘ₗ LinearMap.mul' k H ∘ₗ LinearMap.rTensor H S := by
    apply TensorProduct.ext'
    intro a b
    simp [evalLeft_tmul]
  have h1 := LinearMap.congr_fun hmap (CoalgebraStruct.comul (R := k) h)
  have h2 := LinearMap.congr_fun
    (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H)) h
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at h1 h2
  change g.toLinearMap (evalLeft (k := k) (H := H) (g.toLinearMap ∘ₗ S)
    (CoalgebraStruct.comul (R := k) h)) = CoalgebraStruct.counit (R := k) h
  rw [h1, h2]
  simp

private lemma counit_twistMap (g : H →ₐ[k] k) (x : H) :
    CoalgebraStruct.counit (R := k) (twistMap (k := k) (H := H) g x) = g x := by
  have hmap : CoalgebraStruct.counit (R := k) (A := H) ∘ₗ evalLeft (k := k) (H := H) g.toLinearMap =
      g.toLinearMap ∘ₗ (TensorProduct.rid k H).toLinearMap ∘ₗ
        LinearMap.lTensor H (CoalgebraStruct.counit (R := k) (A := H)) := by
    apply TensorProduct.ext'
    intro a b
    simp [evalLeft_tmul, mul_comm, map_smul]
  have h1 := LinearMap.congr_fun hmap (CoalgebraStruct.comul (R := k) x)
  simp only [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul] at h1
  simpa [twistMap] using h1

private lemma maschke_of_integral (y : H)
    (hy : ∀ h : H, h * y = CoalgebraStruct.counit (R := k) h • y)
    (hcy : CoalgebraStruct.counit (R := k) y = 1) :
    IsSemisimpleRing H := by
  change IsSemisimpleModule H H
  rw [isSemisimpleModule_iff]
  refine ⟨fun I => ?_⟩
  let Ik : Submodule k H := I.restrictScalars k
  obtain ⟨J, hIJ⟩ := Submodule.exists_isCompl Ik
  let proj : H →ₗ[k] Ik := Submodule.projectionOnto Ik J hIJ
  let π : H →ₗ[k] H := Ik.subtype.comp proj
  have hπ_mem : ∀ z : H, π z ∈ I := fun z => (proj z).2
  have hπ_idem : ∀ z ∈ I, π z = z := fun z hz => by
    change (proj z : H) = z
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hIJ ⟨z, hz⟩)
  let S : H →ₗ[k] H := HopfAlgebraStruct.antipode k
  let step (m : H) : H ⊗[k] H →ₗ[k] H :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => a * π (b * m)
            map_add' := fun b₁ b₂ => by simp [add_mul, mul_add]
            map_smul' := fun r b => by simp [map_smul] }
        map_add' := fun a₁ a₂ => by
          ext b
          simp [add_mul]
        map_smul' := fun r a => by
          ext b
          simp }
  have hstep_tmul : ∀ m a b : H, step m (a ⊗ₜ[k] b) = a * π (b * m) := fun m a b => by
    simp [step]
  let t0 : H ⊗[k] H := LinearMap.lTensor H S (CoalgebraStruct.comul (R := k) y)
  have hstep_add : ∀ m₁ m₂ : H, ∀ t : H ⊗[k] H,
      step (m₁ + m₂) t = step m₁ t + step m₂ t := by
    intro m₁ m₂ t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
        simp only [hstep_tmul, mul_add, map_add]
    | add u v hu hv =>
        simp only [map_add] at hu hv ⊢
        rw [hu, hv]
        abel
  have hmem : ∀ m : H, step m t0 ∈ I := by
    intro m
    induction t0 using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
        rw [hstep_tmul]
        exact I.smul_mem a (hπ_mem (b * m))
    | add u v hu hv =>
        rw [map_add]
        exact I.add_mem hu hv
  have hidem : ∀ i ∈ I, step i t0 = i := by
    intro i hi
    have hstep_eq : step i = LinearMap.mulRight k i ∘ₗ LinearMap.mul' k H := by
      apply TensorProduct.ext'
      intro a b
      simp only [hstep_tmul, LinearMap.comp_apply, LinearMap.mul'_apply, LinearMap.mulRight_apply]
      rw [hπ_idem (b * i) (I.smul_mem b hi), mul_assoc]
    rw [hstep_eq]
    simp only [LinearMap.comp_apply, t0]
    have hant := LinearMap.congr_fun
      (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := H)) y
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hant
    rw [hant, hcy, map_one]
    simp
  have hcomm_t0 : ∀ h : H,
      LinearMap.rTensor H (LinearMap.mulLeft k h) t0 =
        LinearMap.lTensor H (LinearMap.mulRight k h) t0 := by
    intro h
    let reduceR : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      LinearMap.lTensor H (LinearMap.mul' k H ∘ₗ LinearMap.rTensor H S)
    have hred1 : (reduceR ∘ₗ LinearMap.lTensor H CoalgebraStruct.comul ∘ₗ CoalgebraStruct.comul) h =
        h ⊗ₜ[k] (1 : H) := by
      have hl : reduceR ∘ₗ LinearMap.lTensor H CoalgebraStruct.comul =
          LinearMap.lTensor H (Algebra.linearMap k H ∘ₗ CoalgebraStruct.counit) := by
        apply TensorProduct.ext'
        intro a b
        simp only [reduceR, LinearMap.comp_apply, LinearMap.lTensor_tmul]
        have hant := LinearMap.congr_fun
          (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H)) b
        simp only [LinearMap.comp_apply] at hant
        rw [hant]
      rw [← LinearMap.comp_assoc, hl]
      have hl2 : LinearMap.lTensor H (Algebra.linearMap k H ∘ₗ
            (CoalgebraStruct.counit (R := k) (A := H))) =
          LinearMap.lTensor H (Algebra.linearMap k H) ∘ₗ
            LinearMap.lTensor H (CoalgebraStruct.counit (R := k) (A := H)) := by
        apply TensorProduct.ext'
        intro a b
        simp
      rw [hl2, LinearMap.comp_assoc]
      simp only [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, LinearMap.lTensor_tmul,
        Algebra.linearMap_apply, map_one]
    have hred2 : (reduceR ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
        LinearMap.rTensor H CoalgebraStruct.comul ∘ₗ CoalgebraStruct.comul) h =
        h ⊗ₜ[k] (1 : H) := by
      have hco := congrArg (fun f => reduceR (f h)) (Coalgebra.coassoc (R := k) (A := H))
      rw [← hred1]
      simpa [LinearMap.comp_apply] using hco
    let act : (H ⊗[k] H) →ₗ[k] (H ⊗[k] H) →ₗ[k] (H ⊗[k] H) :=
      TensorProduct.lift
        { toFun := fun p =>
            { toFun := fun q =>
                TensorProduct.lift
                  { toFun := fun u =>
                      { toFun := fun v => (u * p) ⊗ₜ[k] (q * v)
                        map_add' := fun v₁ v₂ => by simp [mul_add, TensorProduct.tmul_add]
                        map_smul' := fun r v => by simp [TensorProduct.tmul_smul] }
                    map_add' := fun u₁ u₂ => by
                      ext v
                      simp [add_mul, TensorProduct.add_tmul]
                    map_smul' := fun r u => by
                      ext v
                      simp [TensorProduct.smul_tmul] }
              map_add' := fun q₁ q₂ => by
                apply TensorProduct.ext'
                intro u v
                simp [add_mul, TensorProduct.tmul_add]
              map_smul' := fun r q => by
                apply TensorProduct.ext'
                intro u v
                simp [TensorProduct.tmul_smul] }
          map_add' := fun p₁ p₂ => by
            ext q u v
            simp [mul_add, TensorProduct.add_tmul]
          map_smul' := fun r p => by
            ext q u v
            simp [TensorProduct.smul_tmul] }
    have hact_tmul : ∀ p q u v : H, act (p ⊗ₜ[k] q) (u ⊗ₜ[k] v) = (u * p) ⊗ₜ[k] (q * v) :=
      fun p q u v => by simp [act]
    have hact_h1 : act t0 (h ⊗ₜ[k] (1 : H)) = LinearMap.rTensor H (LinearMap.mulLeft k h) t0 := by
      induction t0 using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [hact_tmul]
      | add t₁ t₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢
          rw [h₁, h₂]
    let Φ : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
      reduceR ∘ₗ (TensorProduct.assoc k H H H).toLinearMap
    have hΦ_tmul : ∀ u v w : H, Φ ((u ⊗ₜ[k] v) ⊗ₜ[k] w) = u ⊗ₜ[k] (S v * w) :=
      fun u v w => by simp [Φ, reduceR]
    have hact_Φ : ∀ (u v : H ⊗[k] H) (w : H),
        act (LinearMap.lTensor H S v) (reduceR ((TensorProduct.assoc k H H H) (u ⊗ₜ[k] w))) =
          Φ ((u * v) ⊗ₜ[k] w) := by
      intro u v w
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a₁ a₂ =>
          induction v using TensorProduct.induction_on with
          | zero => simp
          | tmul y₁ y₂ =>
              simp only [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, reduceR,
                LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
                hact_tmul, Algebra.TensorProduct.tmul_mul_tmul, hΦ_tmul]
              dsimp only [S]
              rw [HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
          | add v₁ v₂ hv₁ hv₂ =>
              simp only [map_add, LinearMap.add_apply, mul_add, TensorProduct.add_tmul] at hv₁ hv₂ ⊢
              rw [hv₁, hv₂]
      | add u₁ u₂ hu₁ hu₂ =>
          simp only [TensorProduct.add_tmul, map_add, add_mul] at hu₁ hu₂ ⊢
          rw [hu₁, hu₂]
    have hact_co : act t0 ((reduceR ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
        LinearMap.rTensor H CoalgebraStruct.comul ∘ₗ CoalgebraStruct.comul) h) =
        Φ (LinearMap.rTensor H (CoalgebraStruct.comul ∘ₗ LinearMap.mulRight k y)
          (CoalgebraStruct.comul (R := k) h)) := by
      simp only [LinearMap.comp_apply]
      induction CoalgebraStruct.comul (R := k) h using TensorProduct.induction_on with
      | zero => simp
      | tmul h₁ h₂ =>
          simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply]
          rw [Bialgebra.comul_mul]
          exact hact_Φ (CoalgebraStruct.comul (R := k) h₁) (CoalgebraStruct.comul (R := k) y) h₂
      | add a b ha hb =>
          simp only [map_add] at ha hb ⊢
          rw [ha, hb]
    have hrhs1 : LinearMap.rTensor H (LinearMap.mulRight k y) (CoalgebraStruct.comul (R := k) h) =
        y ⊗ₜ[k] h := by
      have hmy : LinearMap.mulRight k y =
          LinearMap.smulRight (CoalgebraStruct.counit (R := k) (A := H)) y := by
        ext a
        simp [hy a]
      rw [hmy]
      have hcomp : LinearMap.rTensor H
          (LinearMap.smulRight (CoalgebraStruct.counit (R := k) (A := H)) y) =
          LinearMap.rTensor H (LinearMap.toSpanSingleton k H y) ∘ₗ
            LinearMap.rTensor H (CoalgebraStruct.counit (R := k) (A := H)) := by
        apply TensorProduct.ext'
        intro a b
        simp
      rw [hcomp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
      simp
    have hrhs2 : Φ (LinearMap.rTensor H (CoalgebraStruct.comul ∘ₗ LinearMap.mulRight k y)
        (CoalgebraStruct.comul (R := k) h)) = LinearMap.lTensor H (LinearMap.mulRight k h) t0 := by
      have hcomp2 : LinearMap.rTensor H (CoalgebraStruct.comul ∘ₗ LinearMap.mulRight k y) =
          LinearMap.rTensor H (CoalgebraStruct.comul (R := k) (A := H)) ∘ₗ
            LinearMap.rTensor H (LinearMap.mulRight k y) := by
        apply TensorProduct.ext'
        intro a b
        simp
      have hr : LinearMap.rTensor H (CoalgebraStruct.comul ∘ₗ LinearMap.mulRight k y)
          (CoalgebraStruct.comul (R := k) h) = CoalgebraStruct.comul (R := k) y ⊗ₜ[k] h := by
        rw [hcomp2, LinearMap.comp_apply, hrhs1]
        simp
      rw [hr]
      simp only [t0]
      induction CoalgebraStruct.comul (R := k) y using TensorProduct.induction_on with
      | zero => simp
      | tmul y₁ y₂ => simp [hΦ_tmul]
      | add a b ha hb =>
          simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢
          rw [ha, hb]
    rw [← hact_h1, ← hred2, hact_co, hrhs2]
  let πtilde : H →ₗ[H] H :=
    { toFun := fun m => step m t0
      map_add' := fun m₁ m₂ => hstep_add m₁ m₂ t0
      map_smul' := fun h m => by
        change step (h * m) t0 = h * step m t0
        have hl : step (h * m) t0 = step m (LinearMap.lTensor H (LinearMap.mulRight k h) t0) := by
          induction t0 using TensorProduct.induction_on with
          | zero => simp
          | tmul a b => simp [hstep_tmul, mul_assoc]
          | add u v hu hv =>
              simp only [map_add] at hu hv ⊢
              rw [hu, hv]
        have hr : h * step m t0 = step m (LinearMap.rTensor H (LinearMap.mulLeft k h) t0) := by
          induction t0 using TensorProduct.induction_on with
          | zero => simp
          | tmul a b => simp [hstep_tmul, mul_assoc]
          | add u v hu hv =>
              simp only [map_add, mul_add] at hu hv ⊢
              rw [hu, hv]
        rw [hl, hr, hcomm_t0 h] }
  refine ⟨LinearMap.ker πtilde, isCompl_iff.mpr ⟨?_, ?_⟩⟩
  · rw [disjoint_iff]
    refine le_antisymm ?_ bot_le
    intro x ⟨hxI, hxker⟩
    rw [Submodule.mem_bot]
    have hi : πtilde x = x := hidem x hxI
    rw [← hi]
    exact LinearMap.mem_ker.mp hxker
  · rw [codisjoint_iff, ← top_le_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨πtilde x, hmem x, x - πtilde x, ?_, add_sub_cancel _ _⟩
    have hi : πtilde (πtilde x) = πtilde x := hidem (πtilde x) (hmem x)
    rw [LinearMap.mem_ker, map_sub, hi, sub_self]

end Helpers

end OMA.P_mo_147302

theorem OMA.solution : type_of% @OMA.S_mo_147302.main := by
  intro k _ H _ _ hns ⟨g, x, hx, hgx⟩
  apply hns
  let T := OMA.P_mo_147302.twistMap (k := k) (H := H) g
  let S : H →ₗ[k] H := HopfAlgebraStruct.antipode k
  let gBar : H →ₗ[k] k := g.toLinearMap ∘ₗ S
  let y : H := (g x)⁻¹ • T x
  refine OMA.P_mo_147302.maschke_of_integral (k := k) y ?_ ?_
  · intro h
    let h' : H := OMA.P_mo_147302.evalLeft (k := k) (H := H) gBar (CoalgebraStruct.comul h)
    have h1 : h * T x = T h' * T x := by
      have hinv := OMA.P_mo_147302.twistMap_inv (k := k) (H := H) g h
      change T h' = h at hinv
      rw [hinv]
    have h2 : g h' = CoalgebraStruct.counit (R := k) h :=
      OMA.P_mo_147302.g_evalLeft_gBar (k := k) (H := H) g h
    have h3 : h * T x = CoalgebraStruct.counit (R := k) h • T x := by
      rw [h1, ← map_mul, hx h', h2, map_smul]
    calc
      h * y = (g x)⁻¹ • (h * T x) := by simp [y]
      _ = (g x)⁻¹ • (CoalgebraStruct.counit (R := k) h • T x) := by rw [h3]
      _ = CoalgebraStruct.counit (R := k) h • y := by dsimp only [y]; rw [smul_comm]
  · dsimp only [y, T]
    rw [map_smul, smul_eq_mul, OMA.P_mo_147302.counit_twistMap, inv_mul_cancel₀ hgx]
