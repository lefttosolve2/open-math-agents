import OMAStatements.S_mo_474508

/-!
Disproof of `OMA.S_mo_474508.main` via `OMA.disproof`.
Take `k = ℚ` and `A = T₂(ℚ)` (upper-triangular `2 × 2` matrices over `ℚ`).
Every f.g. left `A`-module `M` sits in `0 → P₁^m → P₁^{n₁} ⊕ P₂^{n₂} → M → 0` with `P₁, P₂`
summands of `A`, so `D^b(A-mod) = D^perf(A-mod)` and `SingularityCategory A` has zero
hom-sets, whereas `S₂` satisfies `Hom_A(S₂, A) = 0` so `id_{S₂} ≠ 0` in `StableModuleCat A`.
-/

namespace OMA.P_mo_474508

open CategoryTheory Limits ZeroObject Pretriangulated Triangulated
open OMA.S_mo_474508

/-! ### Section 1: The upper triangular algebra `T₂(ℚ)` -/

private def T2Subalg : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := { M | M 1 0 = 0 }
  mul_mem' {A B} hA hB := by
    change A 1 0 = 0 at hA; change B 1 0 = 0 at hB
    change (A * B) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0; simp
  add_mem' {A B} hA hB := by
    change A 1 0 = 0 at hA; change B 1 0 = 0 at hB
    change (A + B) 1 0 = 0; simp [hA, hB]
  zero_mem' := by simp
  algebraMap_mem' q := by simp [Algebra.algebraMap_eq_smul_one]

private abbrev T2 : Type := T2Subalg

private def T2.a (x : T2) : ℚ := x.1 0 0
private def T2.b (x : T2) : ℚ := x.1 0 1
private def T2.c (x : T2) : ℚ := x.1 1 1

private def T2.mk (a b c : ℚ) : T2 := ⟨!![a, b; 0, c], rfl⟩

private lemma T2.ext {x y : T2} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact x.2.trans y.2.symm
  · exact hc

@[simp] private lemma T2.mk_a (a b c : ℚ) : (T2.mk a b c).a = a := rfl
@[simp] private lemma T2.mk_b (a b c : ℚ) : (T2.mk a b c).b = b := rfl
@[simp] private lemma T2.mk_c (a b c : ℚ) : (T2.mk a b c).c = c := rfl
@[simp] private lemma T2.zero_a : (0 : T2).a = 0 := rfl
@[simp] private lemma T2.zero_b : (0 : T2).b = 0 := rfl
@[simp] private lemma T2.zero_c : (0 : T2).c = 0 := rfl
@[simp] private lemma T2.one_a : (1 : T2).a = 1 := rfl
@[simp] private lemma T2.one_b : (1 : T2).b = 0 := rfl
@[simp] private lemma T2.one_c : (1 : T2).c = 1 := rfl
@[simp] private lemma T2.add_a (x y : T2) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma T2.add_b (x y : T2) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma T2.add_c (x y : T2) : (x + y).c = x.c + y.c := rfl
@[simp] private lemma T2.mul_a (x y : T2) : (x * y).a = x.a * y.a := by
  have hy : y.1 1 0 = 0 := y.2
  change (x.1 * y.1) 0 0 = x.1 0 0 * y.1 0 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, hy]
@[simp] private lemma T2.mul_b (x y : T2) : (x * y).b = x.a * y.b + x.b * y.c := by
  change (x.1 * y.1) 0 1 = x.1 0 0 * y.1 0 1 + x.1 0 1 * y.1 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] private lemma T2.mul_c (x y : T2) : (x * y).c = x.c * y.c := by
  have hx : x.1 1 0 = 0 := x.2
  change (x.1 * y.1) 1 1 = x.1 1 1 * y.1 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, hx]
@[simp] private lemma T2.alg_a (q : ℚ) : (algebraMap ℚ T2 q).a = q := by
  change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) 0 0 = q
  simp [Algebra.algebraMap_eq_smul_one]
@[simp] private lemma T2.alg_b (q : ℚ) : (algebraMap ℚ T2 q).b = 0 := by
  change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) 0 1 = 0
  simp [Algebra.algebraMap_eq_smul_one]
@[simp] private lemma T2.alg_c (q : ℚ) : (algebraMap ℚ T2 q).c = q := by
  change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) 1 1 = q
  simp [Algebra.algebraMap_eq_smul_one]

private instance : IsNoetherianRing T2 := IsNoetherianRing.of_finite ℚ T2

/-! ### Section 2: Summands `P₁, P₂`, simple module `S₂`, and `¬ factorsThroughProjective (𝟙 S₂) 0` -/

private def e11 : T2 := T2.mk 1 0 0
private def e12 : T2 := T2.mk 0 1 0
private def e22 : T2 := T2.mk 0 0 1

private structure P1Mod where
  val : ℚ

private structure P2Mod where
  u : ℚ
  v : ℚ

private structure S2Mod where
  val : ℚ

private lemma P1Mod.ext {x y : P1Mod} (h : x.val = y.val) : x = y := by cases x; cases y; subst h; rfl
private lemma P2Mod.ext {x y : P2Mod} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by cases x; cases y; subst hu hv; rfl
private instance : Zero P1Mod := ⟨⟨0⟩⟩
private instance : Add P1Mod := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg P1Mod := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub P1Mod := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul ℕ P1Mod := ⟨fun n x => ⟨n * x.val⟩⟩
private instance : SMul ℤ P1Mod := ⟨fun n x => ⟨n * x.val⟩⟩
private instance : AddCommGroup P1Mod :=
  Function.Injective.addCommGroup P1Mod.val (fun ⟨_⟩ ⟨_⟩ h => by cases h; rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] private lemma P1Mod.add_val (x y : P1Mod) : (x + y).val = x.val + y.val := rfl
@[simp] private lemma P1Mod.zero_val : (0 : P1Mod).val = 0 := rfl
private instance : SMul T2 P1Mod := ⟨fun t x => ⟨t.a * x.val⟩⟩
@[simp] private lemma P1Mod.smul_val (t : T2) (x : P1Mod) : (t • x).val = t.a * x.val := rfl
private instance : Module T2 P1Mod where
  one_smul x := by cases x; change P1Mod.mk ((1 : T2).a * _) = _; simp
  mul_smul t₁ t₂ x := by cases x; change P1Mod.mk ((t₁ * t₂).a * _) = P1Mod.mk (t₁.a * (t₂.a * _)); simp [mul_assoc]
  smul_zero t := by change P1Mod.mk (t.a * 0) = P1Mod.mk 0; simp
  smul_add t x y := by cases x; cases y; change P1Mod.mk (t.a * (_ + _)) = P1Mod.mk (t.a * _ + t.a * _); simp [mul_add]
  add_smul t₁ t₂ x := by cases x; change P1Mod.mk ((t₁ + t₂).a * _) = P1Mod.mk (t₁.a * _ + t₂.a * _); simp [add_mul]
  zero_smul x := by cases x; change P1Mod.mk ((0 : T2).a * _) = P1Mod.mk 0; simp

private instance : Module.Finite T2 P1Mod :=
  ⟨⟨{⟨1⟩}, eq_top_iff.mpr fun ⟨q⟩ _ => by
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨T2.mk q 0 0, ?_⟩
    change P1Mod.mk ((T2.mk q 0 0).a * 1) = P1Mod.mk q
    simp⟩⟩

private instance : Zero P2Mod := ⟨⟨0, 0⟩⟩
private instance : Add P2Mod := ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
private instance : Neg P2Mod := ⟨fun x => ⟨-x.u, -x.v⟩⟩
private instance : Sub P2Mod := ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
private instance : SMul ℕ P2Mod := ⟨fun n x => ⟨n * x.u, n * x.v⟩⟩
private instance : SMul ℤ P2Mod := ⟨fun n x => ⟨n * x.u, n * x.v⟩⟩
private instance : AddCommGroup P2Mod :=
  Function.Injective.addCommGroup (fun x : P2Mod => (x.u, x.v))
    (fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; subst h1 h2; rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] private lemma P2Mod.add_u (x y : P2Mod) : (x + y).u = x.u + y.u := rfl
@[simp] private lemma P2Mod.add_v (x y : P2Mod) : (x + y).v = x.v + y.v := rfl
@[simp] private lemma P2Mod.zero_u : (0 : P2Mod).u = 0 := rfl
@[simp] private lemma P2Mod.zero_v : (0 : P2Mod).v = 0 := rfl
private instance : SMul T2 P2Mod := ⟨fun t x => ⟨t.a * x.u + t.b * x.v, t.c * x.v⟩⟩
@[simp] private lemma P2Mod.smul_u (t : T2) (x : P2Mod) : (t • x).u = t.a * x.u + t.b * x.v := rfl
@[simp] private lemma P2Mod.smul_v (t : T2) (x : P2Mod) : (t • x).v = t.c * x.v := rfl
private instance : Module T2 P2Mod where
  one_smul x := by cases x; change P2Mod.mk ((1 : T2).a * _ + (1 : T2).b * _) ((1 : T2).c * _) = _; simp
  mul_smul t₁ t₂ x := by
    cases x
    change P2Mod.mk ((t₁ * t₂).a * _ + (t₁ * t₂).b * _) ((t₁ * t₂).c * _) =
      P2Mod.mk (t₁.a * (t₂.a * _ + t₂.b * _) + t₁.b * (t₂.c * _)) (t₁.c * (t₂.c * _))
    congr 1 <;> simp <;> ring
  smul_zero t := by change P2Mod.mk (t.a * 0 + t.b * 0) (t.c * 0) = P2Mod.mk 0 0; simp
  smul_add t x y := by
    cases x; cases y
    change P2Mod.mk (t.a * (_ + _) + t.b * (_ + _)) (t.c * (_ + _)) =
      P2Mod.mk ((t.a * _ + t.b * _) + (t.a * _ + t.b * _)) (t.c * _ + t.c * _)
    congr 1 <;> ring
  add_smul t₁ t₂ x := by
    cases x
    change P2Mod.mk ((t₁ + t₂).a * _ + (t₁ + t₂).b * _) ((t₁ + t₂).c * _) =
      P2Mod.mk ((t₁.a * _ + t₁.b * _) + (t₂.a * _ + t₂.b * _)) (t₁.c * _ + t₂.c * _)
    simp; constructor <;> ring
  zero_smul x := by cases x; change P2Mod.mk ((0 : T2).a * _ + (0 : T2).b * _) ((0 : T2).c * _) = P2Mod.mk 0 0; simp

private instance : Module.Finite T2 P2Mod :=
  ⟨⟨{⟨0, 1⟩}, eq_top_iff.mpr fun ⟨u, v⟩ _ => by
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨T2.mk 0 u v, ?_⟩
    change P2Mod.mk ((T2.mk 0 u v).a * 0 + (T2.mk 0 u v).b * 1) ((T2.mk 0 u v).c * 1) = P2Mod.mk u v
    simp⟩⟩

private instance : Zero S2Mod := ⟨⟨0⟩⟩
private instance : Add S2Mod := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg S2Mod := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub S2Mod := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul ℕ S2Mod := ⟨fun n x => ⟨n * x.val⟩⟩
private instance : SMul ℤ S2Mod := ⟨fun n x => ⟨n * x.val⟩⟩
private instance : AddCommGroup S2Mod :=
  Function.Injective.addCommGroup S2Mod.val (fun ⟨_⟩ ⟨_⟩ h => by cases h; rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private instance : SMul T2 S2Mod := ⟨fun t x => ⟨t.c * x.val⟩⟩
private instance : Module T2 S2Mod where
  one_smul x := by cases x; change S2Mod.mk ((1 : T2).c * _) = _; simp
  mul_smul t₁ t₂ x := by cases x; change S2Mod.mk ((t₁ * t₂).c * _) = S2Mod.mk (t₁.c * (t₂.c * _)); simp [mul_assoc]
  smul_zero t := by change S2Mod.mk (t.c * 0) = S2Mod.mk 0; simp
  smul_add t x y := by cases x; cases y; change S2Mod.mk (t.c * (_ + _)) = S2Mod.mk (t.c * _ + t.c * _); simp [mul_add]
  add_smul t₁ t₂ x := by cases x; change S2Mod.mk ((t₁ + t₂).c * _) = S2Mod.mk (t₁.c * _ + t₂.c * _); simp [add_mul]
  zero_smul x := by cases x; change S2Mod.mk ((0 : T2).c * _) = S2Mod.mk 0; simp

private instance : Module.Finite T2 S2Mod :=
  ⟨⟨{⟨1⟩}, eq_top_iff.mpr fun ⟨q⟩ _ => by
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨T2.mk 0 0 q, ?_⟩
    change S2Mod.mk ((T2.mk 0 0 q).c * 1) = S2Mod.mk q
    simp⟩⟩

private noncomputable def P1Obj : FGModuleCat T2 := FGModuleCat.of T2 P1Mod
private noncomputable def P2Obj : FGModuleCat T2 := FGModuleCat.of T2 P2Mod
private noncomputable def S2Obj : FGModuleCat T2 := FGModuleCat.of T2 S2Mod
private noncomputable def T2Obj : FGModuleCat T2 := FGModuleCat.of T2 T2

private noncomputable def P1_retract_T2 : Retract P1Obj T2Obj where
  i := ObjectProperty.homMk (ModuleCat.ofHom
    { toFun := fun x => T2.mk x.val 0 0
      map_add' := fun _ _ => by apply T2.ext <;> simp
      map_smul' := fun t x => by apply T2.ext <;> simp })
  r := ObjectProperty.homMk (ModuleCat.ofHom
    { toFun := fun t => ⟨t.a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun t x => by change P1Mod.mk (t * x).a = P1Mod.mk (t.a * x.a); simp })
  retract := by apply InducedCategory.hom_ext; ext x; rfl

private noncomputable def P2_retract_T2 : Retract P2Obj T2Obj where
  i := ObjectProperty.homMk (ModuleCat.ofHom
    { toFun := fun x => T2.mk 0 x.u x.v
      map_add' := fun _ _ => by apply T2.ext <;> simp
      map_smul' := fun t x => by apply T2.ext <;> simp })
  r := ObjectProperty.homMk (ModuleCat.ofHom
    { toFun := fun t => ⟨t.b, t.c⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun t x => by
        change P2Mod.mk (t * x).b (t * x).c = P2Mod.mk (t.a * x.b + t.b * x.c) (t.c * x.c)
        simp })
  retract := by apply InducedCategory.hom_ext; ext x; rfl

private lemma hom_S2_T2_eq_zero (f : S2Obj ⟶ T2Obj) : f = 0 := by
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨q⟩
  let g : S2Mod →ₗ[T2] T2 := f.hom.hom
  have h1 : (g ⟨1⟩).a = 0 ∧ (g ⟨1⟩).b = 0 := by
    have he11 : e11 • (⟨1⟩ : S2Mod) = 0 := by change S2Mod.mk ((T2.mk 1 0 0).c * 1) = ⟨0⟩; simp
    have hm := g.map_smul e11 ⟨1⟩; rw [he11, map_zero] at hm
    have ha := congrArg T2.a hm.symm; have hb := congrArg T2.b hm.symm
    simp only [e11, smul_eq_mul, T2.mul_a, T2.mul_b, T2.mk_a, T2.mk_b, T2.zero_a, T2.zero_b] at ha hb
    exact ⟨by linarith, by linarith⟩
  have hc : (g ⟨1⟩).c = 0 := by
    have he12 : e12 • (⟨1⟩ : S2Mod) = 0 := by change S2Mod.mk ((T2.mk 0 1 0).c * 1) = ⟨0⟩; simp
    have hm := g.map_smul e12 ⟨1⟩; rw [he12, map_zero] at hm
    have hb := congrArg T2.b hm.symm
    simp only [e12, smul_eq_mul, T2.mul_b, T2.mk_a, T2.mk_b, T2.zero_b] at hb
    linarith
  have hq : (⟨q⟩ : S2Mod) = T2.mk 0 0 q • ⟨1⟩ := by change S2Mod.mk q = S2Mod.mk ((T2.mk 0 0 q).c * 1); simp
  have hg1 : g ⟨1⟩ = 0 := T2.ext (by simpa using h1.1) (by simpa using h1.2) (by simpa using hc)
  change g ⟨q⟩ = 0
  rw [hq, g.map_smul, hg1, smul_zero]

private instance : Congruence (factorsThroughProjective T2) where
  equivalence :=
    { refl := fun f => ⟨0, inferInstance, 0, 0, by simp⟩
      symm := fun ⟨P, hP, s, t, hst⟩ => ⟨P, hP, -s, t, by rw [← neg_sub, hst]; simp⟩
      trans := fun {f₁ f₂ f₃} ⟨P₁, hP₁, s₁, t₁, h₁⟩ ⟨P₂, hP₂, s₂, t₂, h₂⟩ =>
        ⟨P₁ ⊞ P₂, inferInstance, biprod.lift s₁ s₂, biprod.desc t₁ t₂, by
          rw [show f₁ - f₃ = (f₁ - f₂) + (f₂ - f₃) by abel, h₁, h₂, biprod.lift_desc]⟩ }
  comp_left := fun g _ _ ⟨P, hP, s, t, hst⟩ =>
    ⟨P, hP, g ≫ s, t, by rw [← Preadditive.comp_sub, hst, Category.assoc]⟩
  comp_right := fun g ⟨P, hP, s, t, hst⟩ =>
    ⟨P, hP, s, t ≫ g, by rw [← Preadditive.sub_comp, hst, Category.assoc]⟩

private lemma not_factors_S2_id : ¬ factorsThroughProjective T2 (𝟙 S2Obj) 0 := by
  rintro ⟨P, hP, s, t, hst⟩; rw [sub_zero] at hst
  have hs_ne : s ≠ 0 := fun h0 => by
    have := congrArg (fun u : S2Obj ⟶ S2Obj => (u.hom.hom ⟨1⟩).val) hst
    rw [h0, zero_comp] at this
    change (1 : ℚ) = 0 at this; norm_num at this
  obtain ⟨S, hS⟩ := (inferInstance : Module.Finite T2 P.obj).fg_top
  let n := S.card; let e : Fin n ≃ S := S.equivFin.symm
  let g : FGModuleCat.of T2 (Fin n → T2) ⟶ P :=
    ObjectProperty.homMk (ModuleCat.ofHom
      { toFun := fun v => ∑ i : Fin n, v i • (e i).1
        map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] })
  have hg_epi_mod : Epi g.hom := (ModuleCat.epi_iff_surjective _).mpr fun p => by
    have hp : p ∈ Submodule.span T2 (S : Set P) := hS ▸ Submodule.mem_top
    rw [Submodule.mem_span_finset] at hp; obtain ⟨c, hc⟩ := hp
    refine ⟨fun i => c (e i).1, ?_⟩; dsimp [g]; rw [← hc.2]
    exact (Fintype.sum_equiv e (fun i => c (e i).1 • (e i).1) (fun x : S => c x.1 • x.1) (fun _ => rfl)).trans
      (Finset.sum_coe_sort S (fun x => c x • x))
  have hg_epi : Epi g := ⟨fun {Z} h₁ h₂ h =>
    InducedCategory.hom_ext ((cancel_epi g.hom).mp (congrArg InducedCategory.Hom.hom h))⟩
  let lift : P ⟶ FGModuleCat.of T2 (Fin n → T2) := Projective.factorThru (𝟙 P) g
  have hcomp_ne : s ≫ lift ≠ 0 := fun h0 => hs_ne (by
    calc s = s ≫ 𝟙 P := (Category.comp_id s).symm
      _ = s ≫ (lift ≫ g) := by rw [Projective.factorThru_comp]
      _ = (s ≫ lift) ≫ g := (Category.assoc _ _ _).symm
      _ = 0 := by rw [h0, zero_comp])
  obtain ⟨x, hx⟩ : ∃ x : S2Mod, (s ≫ lift).hom.hom x ≠ 0 := by
    by_contra h; push Not at h
    exact hcomp_ne (InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext h)))
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ((s ≫ lift).hom.hom x) i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  let pi : FGModuleCat.of T2 (Fin n → T2) ⟶ T2Obj :=
    ObjectProperty.homMk (ModuleCat.ofHom
      { toFun := fun v => v i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
  have h0 := hom_S2_T2_eq_zero ((s ≫ lift) ≫ pi)
  have h1 := congrArg (fun f : S2Obj ⟶ T2Obj => f.hom.hom x) h0
  exact hi h1

/-! ### Section 3: Explicit 2-term projective resolution for every `M : FGModuleCat T2` -/

private lemma he11_e12 : e11 * e12 = e12 := by apply T2.ext <;> simp [e11, e12]
private lemma he12_e11 : e12 * e11 = 0 := by apply T2.ext <;> simp [e11, e12]
private lemma he22_e12 : e22 * e12 = 0 := by apply T2.ext <;> simp [e22, e12]
private lemma he11_e22 : e11 * e22 = 0 := by apply T2.ext <;> simp [e11, e22]
private lemma he22_e11 : e22 * e11 = 0 := by apply T2.ext <;> simp [e11, e22]
private lemma he11_11 : e11 * e11 = e11 := by apply T2.ext <;> simp [e11]
private lemma he22_22 : e22 * e22 = e22 := by apply T2.ext <;> simp [e22]
private lemma he_sum : e11 + e22 = 1 := by apply T2.ext <;> simp [e11, e22]
private lemma ht_decomp (t : T2) :
    t = algebraMap ℚ T2 t.a * e11 + algebraMap ℚ T2 t.b * e12 + algebraMap ℚ T2 t.c * e22 := by
  apply T2.ext <;> simp [e11, e12, e22]

private lemma exists_ses_FGMod (M : FGModuleCat.{0} T2) :
    ∃ (m n1 n2 : ℕ) (S : ShortComplex (FGModuleCat.{0} T2)), S.ShortExact ∧
      Nonempty (S.X₁ ≅ FGModuleCat.of T2 (Fin m → P1Mod)) ∧
      Nonempty (S.X₂ ≅ FGModuleCat.of T2 ((Fin n1 → P1Mod) × (Fin n2 → P2Mod))) ∧
      S.X₃ = M := by
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ T2)
  have : IsScalarTower ℚ T2 M := ⟨fun q t x => by
    rw [Algebra.smul_def]; exact mul_smul (algebraMap ℚ T2 q) t x⟩
  have : SMulCommClass ℚ T2 M := ⟨fun q t x => by
    change algebraMap ℚ T2 q • (t • x) = t • (algebraMap ℚ T2 q • x)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  have : Module.Finite ℚ M := Module.Finite.trans T2 M
  let V1 : Submodule ℚ M :=
    { carrier := {x | e11 • x = x}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy; change e11 • (x + y) = x + y; rw [smul_add, hx, hy]
      smul_mem' := by intro q x hx; change e11 • (q • x) = q • x; rw [smul_comm e11 q x, hx] }
  let V2 : Submodule ℚ M :=
    { carrier := {x | e22 • x = x}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy; change e22 • (x + y) = x + y; rw [smul_add, hx, hy]
      smul_mem' := by intro q x hx; change e22 • (q • x) = q • x; rw [smul_comm e22 q x, hx] }
  let bV1 := Module.finBasis ℚ V1; let bV2 := Module.finBasis ℚ V2
  let n1 := Module.finrank ℚ V1; let n2 := Module.finrank ℚ V2
  let P0 := (Fin n1 → P1Mod) × (Fin n2 → P2Mod)
  have hv1_act (t : T2) (x : M) (hx : e11 • x = x) : t • x = t.a • x := by
    conv_lhs => rw [ht_decomp t]; simp only [add_smul, mul_smul]
    have h12 : e12 • x = 0 := by rw [← hx, ← mul_smul, he12_e11, zero_smul]
    have h22 : e22 • x = 0 := by rw [← hx, ← mul_smul, he22_e11, zero_smul]
    rw [hx, h12, h22, smul_zero, smul_zero, add_zero, add_zero]; rfl
  have hv2_act (t : T2) (x : M) (hx : e22 • x = x) : t • x = t.b • (e12 • x) + t.c • x := by
    conv_lhs => rw [ht_decomp t]; simp only [add_smul, mul_smul]
    have h11 : e11 • x = 0 := by rw [← hx, ← mul_smul, he11_e22, zero_smul]
    rw [h11, hx, smul_zero, zero_add]; rfl
  let phi : P0 →ₗ[T2] M :=
    { toFun := fun p => (∑ i : Fin n1, (p.1 i).val • (bV1 i).1) +
        (∑ j : Fin n2, ((p.2 j).u • (e12 • (bV2 j).1) + (p.2 j).v • (bV2 j).1))
      map_add' := fun p q => by
        change (∑ i : Fin n1, ((p.1 i).val + (q.1 i).val) • (bV1 i).1) +
            (∑ j : Fin n2, (((p.2 j).u + (q.2 j).u) • (e12 • (bV2 j).1) +
              ((p.2 j).v + (q.2 j).v) • (bV2 j).1)) = _
        simp only [add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun t p => by
        dsimp; rw [smul_add, Finset.smul_sum, Finset.smul_sum]; congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          change (t.a * (p.1 i).val) • (bV1 i).1 = t • ((p.1 i).val • (bV1 i).1)
          rw [smul_comm t (p.1 i).val, hv1_act t _ (bV1 i).2, ← mul_smul, mul_comm]
        · refine Finset.sum_congr rfl fun j _ => ?_
          change (t.a * (p.2 j).u + t.b * (p.2 j).v) • (e12 • (bV2 j).1) +
            (t.c * (p.2 j).v) • (bV2 j).1 = t • ((p.2 j).u • (e12 • (bV2 j).1) + (p.2 j).v • (bV2 j).1)
          have h12_v1 : e11 • (e12 • (bV2 j).1) = e12 • (bV2 j).1 := by rw [← mul_smul, he11_e12]
          rw [smul_add, smul_comm t (p.2 j).u, hv1_act t _ h12_v1,
            smul_comm t (p.2 j).v, hv2_act t _ (bV2 j).2]
          simp only [smul_add, add_smul, ← mul_smul]
          rw [mul_comm (p.2 j).u t.a, mul_comm (p.2 j).v t.b, mul_comm (p.2 j).v t.c]
          abel }
  have hphi_surj : Function.Surjective phi := fun x => by
    let x1 : V1 := ⟨e11 • x, by change e11 • (e11 • x) = e11 • x; rw [← mul_smul, he11_11]⟩
    let x2 : V2 := ⟨e22 • x, by change e22 • (e22 • x) = e22 • x; rw [← mul_smul, he22_22]⟩
    refine ⟨(fun i => ⟨bV1.repr x1 i⟩, fun j => ⟨0, bV2.repr x2 j⟩), ?_⟩
    dsimp [phi]
    have hs1 : (∑ i : Fin n1, bV1.repr x1 i • (bV1 i).1) = e11 • x := by
      have h := congrArg Subtype.val (bV1.sum_repr x1)
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    have hs2 : (∑ j : Fin n2, ((0 : ℚ) • (e12 • (bV2 j).1) + bV2.repr x2 j • (bV2 j).1)) = e22 • x := by
      have h := congrArg Subtype.val (bV2.sum_repr x2)
      simpa only [zero_smul, zero_add, Submodule.coe_sum, SetLike.val_smul] using h
    rw [hs1, hs2, ← add_smul, he_sum, one_smul]
  let K := LinearMap.ker phi
  let _ : Module ℚ P0 := Module.compHom P0 (algebraMap ℚ T2)
  have : IsScalarTower ℚ T2 P0 := ⟨fun q t p => by
    rw [Algebra.smul_def]; exact mul_smul (algebraMap ℚ T2 q) t p⟩
  have : Module.Finite ℚ P0 := Module.Finite.trans T2 P0
  have hK_v : ∀ p ∈ K, ∀ j : Fin n2, (p.2 j).v = 0 := fun p hp j => by
    have h0 : e22 • phi p = 0 := by rw [LinearMap.mem_ker.mp hp, smul_zero]
    dsimp [phi] at h0; rw [smul_add, Finset.smul_sum, Finset.smul_sum] at h0
    have hsum1 : (∑ i : Fin n1, e22 • ((p.1 i).val • (bV1 i).1)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [smul_comm, ← (bV1 i).2, ← mul_smul, he22_e11, zero_smul, smul_zero]
    have hsum2 : (∑ k : Fin n2, e22 • ((p.2 k).u • (e12 • (bV2 k).1) + (p.2 k).v • (bV2 k).1)) =
        ∑ k : Fin n2, (p.2 k).v • (bV2 k).1 := Finset.sum_congr rfl fun k _ => by
      rw [smul_add, smul_comm, ← mul_smul, he22_e12, zero_smul, smul_zero, zero_add, smul_comm, (bV2 k).2]
    rw [hsum1, zero_add, hsum2] at h0
    have h0' : (∑ k : Fin n2, (p.2 k).v • bV2 k) = 0 := Subtype.ext (by simpa [Submodule.coe_sum] using h0)
    exact Fintype.linearIndependent_iff.mp bV2.linearIndependent _ h0' j
  have hK_smul : ∀ (t : T2) (p : P0), p ∈ K → t • p = (algebraMap ℚ T2 t.a) • p := fun t p hp => by
    apply Prod.ext
    · funext i; apply P1Mod.ext; change t.a * (p.1 i).val = (algebraMap ℚ T2 t.a).a * (p.1 i).val; simp
    · funext j; apply P2Mod.ext
      · change t.a * (p.2 j).u + t.b * (p.2 j).v = (algebraMap ℚ T2 t.a).a * (p.2 j).u + (algebraMap ℚ T2 t.a).b * (p.2 j).v
        simp [hK_v p hp j]
      · change t.c * (p.2 j).v = (algebraMap ℚ T2 t.a).c * (p.2 j).v; simp [hK_v p hp j]
  let Kℚ := K.restrictScalars ℚ; let bK := Module.finBasis ℚ Kℚ; let m := Module.finrank ℚ Kℚ
  let kEquiv : (Fin m → P1Mod) ≃ₗ[T2] K :=
    { toFun := fun x => ⟨∑ i : Fin m, (x i).val • (bK i).1,
        K.sum_mem fun i _ => K.smul_mem (algebraMap ℚ T2 (x i).val) (bK i).2⟩
      invFun := fun k i => ⟨bK.repr ⟨k.1, k.2⟩ i⟩
      left_inv := fun x => by
        funext i; apply P1Mod.ext
        change bK.repr ⟨∑ j : Fin m, (x j).val • (bK j).1, _⟩ i = (x i).val
        have hs : (⟨∑ j : Fin m, (x j).val • (bK j).1,
            Kℚ.sum_mem fun j _ => Kℚ.smul_mem (x j).val (bK j).2⟩ : Kℚ) = ∑ j : Fin m, (x j).val • bK j := by
          apply Subtype.ext; simp
        rw [hs, map_sum]
        simp [map_smul, bK.repr_self, Finsupp.single_apply]
      right_inv := fun k => Subtype.ext (by
        have h := congrArg Subtype.val (bK.sum_repr ⟨k.1, k.2⟩)
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h)
      map_add' := fun _ _ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun t x => Subtype.ext (by
        change (∑ i : Fin m, (t.a * (x i).val) • (bK i).1) = t • (∑ i : Fin m, (x i).val • (bK i).1)
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        have hm := (hK_smul t _ (K.smul_mem (algebraMap ℚ T2 (x i).val) (bK i).2)).symm
        rw [mul_smul]; exact hm) }
  let fS : FGModuleCat.of T2 (Fin m → P1Mod) ⟶ FGModuleCat.of T2 P0 :=
    ObjectProperty.homMk (ModuleCat.ofHom (X := ModuleCat.of T2 (Fin m → P1Mod)) (Y := ModuleCat.of T2 P0)
      (K.subtype.comp kEquiv.toLinearMap))
  let gS : FGModuleCat.of T2 P0 ⟶ M :=
    ObjectProperty.homMk (ModuleCat.ofHom (X := ModuleCat.of T2 P0) (Y := M.obj) phi)
  let S : ShortComplex (FGModuleCat.{0} T2) :=
    ShortComplex.mk fS gS
      (by apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact (kEquiv x).2)
  have hS_mod : (S.map (forget₂ (FGModuleCat T2) (ModuleCat T2))).ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr fun p =>
        ⟨fun hp => ⟨kEquiv.symm ⟨p, hp⟩, congrArg Subtype.val (kEquiv.apply_symm_apply ⟨p, hp⟩)⟩,
         fun ⟨x, hx⟩ => by rw [← hx]; exact (kEquiv x).2⟩
      mono_f := (ModuleCat.mono_iff_injective _).mpr (K.injective_subtype.comp kEquiv.injective)
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hphi_surj }
  exact ⟨m, n1, n2, S, CategoryTheory.ShortExact.reflects_shortExact_of_faithful _ hS_mod,
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, rfl⟩

/-! ### Section 4: `D^b(T₂-mod) = D^perf(T₂-mod)` and `0 ≠ id_{S₂}` contradiction -/

private noncomputable def singleB0 (M : FGModuleCat.{0} T2) : BoundedDerivedCategory T2 :=
  ⟨(DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).obj M, ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩

private lemma perfectComplexes_retract {M N : BoundedDerivedCategory T2}
    (hR : Retract M N) (hN : perfectComplexes T2 N) : perfectComplexes T2 M :=
  fun Q hIso hTri hRet hA => hRet hR (hN Q hIso hTri hRet hA)

private noncomputable def triangleOfShortExact {S : ShortComplex (FGModuleCat.{0} T2)} (hS : S.ShortExact) :
    Triangle (BoundedDerivedCategory T2) :=
  Triangle.mk
    (ObjectProperty.homMk (X := singleB0 S.X₁) (Y := singleB0 S.X₂)
      ((DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map S.f))
    (ObjectProperty.homMk (X := singleB0 S.X₂) (Y := singleB0 S.X₃)
      ((DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map S.g))
    (ObjectProperty.homMk (X := singleB0 S.X₃) (Y := (singleB0 S.X₁)⟦(1 : ℤ)⟧)
      (hS.singleδ ≫ (DerivedCategory.TStructure.t.bounded.ι.commShiftIso (1 : ℤ)).inv.app (singleB0 S.X₁)))

private lemma triangleOfShortExact_distinguished {S : ShortComplex (FGModuleCat.{0} T2)} (hS : S.ShortExact) :
    triangleOfShortExact hS ∈ distTriang (BoundedDerivedCategory T2) :=
  isomorphic_distinguished _ hS.singleTriangle_distinguished _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change (DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map S.f ≫ 𝟙 _ = 𝟙 _ ≫ _
        simp)
      (by
        change (DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map S.g ≫ 𝟙 _ = 𝟙 _ ≫ _
        simp)
      (by
        let δ : DerivedCategory.TStructure.t.bounded.ι.obj (singleB0 S.X₃) ⟶
            (DerivedCategory.TStructure.t.bounded.ι ⋙
              shiftFunctor (DerivedCategory (FGModuleCat.{0} T2)) (1 : ℤ)).obj (singleB0 S.X₁) :=
          hS.singleδ
        change ((δ ≫ (DerivedCategory.TStructure.t.bounded.ι.commShiftIso (1 : ℤ)).inv.app (singleB0 S.X₁)) ≫
          (DerivedCategory.TStructure.t.bounded.ι.commShiftIso (1 : ℤ)).hom.app (singleB0 S.X₁)) ≫
          (shiftFunctor (DerivedCategory (FGModuleCat.{0} T2)) (1 : ℤ)).map (𝟙 _) = 𝟙 _ ≫ δ
        rw [CategoryTheory.Functor.map_id]
        change ((δ ≫ (DerivedCategory.TStructure.t.bounded.ι.commShiftIso (1 : ℤ)).inv.app (singleB0 S.X₁)) ≫
          (DerivedCategory.TStructure.t.bounded.ι.commShiftIso (1 : ℤ)).hom.app (singleB0 S.X₁)) ≫ 𝟙 _ = 𝟙 _ ≫ δ
        rw [Category.comp_id, Category.id_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]))

private lemma perfectComplexes_prod {A B : Type} [AddCommGroup A] [Module T2 A] [Module.Finite T2 A]
    [AddCommGroup B] [Module T2 B] [Module.Finite T2 B]
    (hA : perfectComplexes T2 (singleB0 (FGModuleCat.of T2 A)))
    (hB : perfectComplexes T2 (singleB0 (FGModuleCat.of T2 B))) :
    perfectComplexes T2 (singleB0 (FGModuleCat.of T2 (A × B))) := by
  let fP : FGModuleCat.of T2 A ⟶ FGModuleCat.of T2 (A × B) :=
    ObjectProperty.homMk (ModuleCat.ofHom (X := ModuleCat.of T2 A) (Y := ModuleCat.of T2 (A × B))
      { toFun := fun a => (a, 0)
        map_add' := fun _ _ => Prod.ext rfl (add_zero _).symm
        map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm })
  let gP : FGModuleCat.of T2 (A × B) ⟶ FGModuleCat.of T2 B :=
    ObjectProperty.homMk (ModuleCat.ofHom (X := ModuleCat.of T2 (A × B)) (Y := ModuleCat.of T2 B)
      { toFun := Prod.snd
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
  let S : ShortComplex (FGModuleCat.{0} T2) := ShortComplex.mk fP gP
    (by apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl)
  have hS : S.ShortExact := CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (FGModuleCat T2) (ModuleCat T2))
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr fun ⟨a, b⟩ =>
        ⟨fun hb => ⟨a, Prod.ext rfl (show (0 : B) = b from hb.symm)⟩,
         fun ⟨x, hx⟩ => by rw [← hx]; rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).mpr fun _ _ h => congrArg Prod.fst h
      epi_g := (ModuleCat.epi_iff_surjective _).mpr fun b => ⟨(0, b), rfl⟩ }
  exact (perfectComplexes T2).ext_of_isTriangulatedClosed₂ (triangleOfShortExact hS)
    (triangleOfShortExact_distinguished hS) hA hB

private lemma perfectComplexes_fin {M : Type} [AddCommGroup M] [Module T2 M] [Module.Finite T2 M]
    (hM : perfectComplexes T2 (singleB0 (FGModuleCat.of T2 M))) :
    ∀ n : ℕ, perfectComplexes T2 (singleB0 (FGModuleCat.of T2 (Fin n → M)))
  | 0 => by
    have hz : IsZero (singleB0 (FGModuleCat.of T2 (Fin 0 → M))) := by
      have hz0 : IsZero (FGModuleCat.of T2 (Fin 0 → M)) :=
        { unique_to := fun Y => ⟨⟨0⟩, fun f => InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x => by
            rw [show x = 0 from Subsingleton.elim _ _, map_zero]; rfl))⟩
          unique_from := fun Y => ⟨⟨0⟩, fun f => InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun _ =>
            Subsingleton.elim _ _))⟩ }
      have hz1 : IsZero (DerivedCategory.Bounded.ι.obj (singleB0 (FGModuleCat.of T2 (Fin 0 → M)))) :=
        (DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map_isZero hz0
      exact
        { unique_to := fun Y => ⟨⟨0⟩, fun f => InducedCategory.hom_ext (hz1.eq_of_src f.hom 0)⟩
          unique_from := fun Y => ⟨⟨0⟩, fun f => InducedCategory.hom_ext (hz1.eq_of_tgt f.hom 0)⟩ }
    exact (perfectComplexes T2).prop_of_iso (hz.iso (isZero_zero _)).symm (perfectComplexes T2).prop_zero
  | n + 1 => by
    let e : (Fin (n + 1) → M) ≃ₗ[T2] (M × (Fin n → M)) :=
      { toFun := fun v => (v 0, fun i => v i.succ), invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => funext (Fin.cases rfl fun _ => rfl)
        right_inv := fun ⟨a, f⟩ => by ext <;> simp
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let eFG : FGModuleCat.of T2 (M × (Fin n → M)) ≅ FGModuleCat.of T2 (Fin (n + 1) → M) :=
      { hom := ObjectProperty.homMk e.symm.toModuleIso.hom
        inv := ObjectProperty.homMk e.symm.toModuleIso.inv
        hom_inv_id := InducedCategory.hom_ext e.symm.toModuleIso.hom_inv_id
        inv_hom_id := InducedCategory.hom_ext e.symm.toModuleIso.inv_hom_id }
    let iso : singleB0 (FGModuleCat.of T2 (M × (Fin n → M))) ≅ singleB0 (FGModuleCat.of T2 (Fin (n + 1) → M)) :=
      DerivedCategory.Bounded.ι.preimageIso
        ((DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).mapIso eFG)
    exact (perfectComplexes T2).prop_of_iso iso (perfectComplexes_prod hM (perfectComplexes_fin hM n))

private lemma perfectComplexes_singleB0 (M : FGModuleCat.{0} T2) : perfectComplexes T2 (singleB0 M) := by
  have hP1 : perfectComplexes T2 (singleB0 P1Obj) :=
    perfectComplexes_retract
      { i := ObjectProperty.homMk (X := singleB0 P1Obj) (Y := singleB0 T2Obj)
          ((DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map P1_retract_T2.i)
        r := ObjectProperty.homMk (X := singleB0 T2Obj) (Y := singleB0 P1Obj)
          ((DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map P1_retract_T2.r)
        retract := InducedCategory.hom_ext (by
          change (DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map P1_retract_T2.i ≫
            (DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map P1_retract_T2.r = 𝟙 _
          rw [← Functor.map_comp, P1_retract_T2.retract, CategoryTheory.Functor.map_id]) }
      (fun Q _ _ _ hA => hA)
  have hP2 : perfectComplexes T2 (singleB0 P2Obj) :=
    perfectComplexes_retract
      { i := ObjectProperty.homMk (X := singleB0 P2Obj) (Y := singleB0 T2Obj)
          ((DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map P2_retract_T2.i)
        r := ObjectProperty.homMk (X := singleB0 T2Obj) (Y := singleB0 P2Obj)
          ((DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map P2_retract_T2.r)
        retract := InducedCategory.hom_ext (by
          change (DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map P2_retract_T2.i ≫
            (DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).map P2_retract_T2.r = 𝟙 _
          rw [← Functor.map_comp, P2_retract_T2.retract, CategoryTheory.Functor.map_id]) }
      (fun Q _ _ _ hA => hA)
  obtain ⟨m, n1, n2, S, hS, ⟨e1⟩, ⟨e2⟩, hX3⟩ := exists_ses_FGMod M
  have h1 : perfectComplexes T2 (singleB0 S.X₁) := (perfectComplexes T2).prop_of_iso
    (DerivedCategory.Bounded.ι.preimageIso (X := singleB0 (FGModuleCat.of T2 (Fin m → P1Mod))) (Y := singleB0 S.X₁)
      ((DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).mapIso e1.symm))
    (perfectComplexes_fin hP1 m)
  have h2 : perfectComplexes T2 (singleB0 S.X₂) := (perfectComplexes T2).prop_of_iso
    (DerivedCategory.Bounded.ι.preimageIso (X := singleB0 (FGModuleCat.of T2 ((Fin n1 → P1Mod) × (Fin n2 → P2Mod)))) (Y := singleB0 S.X₂)
      ((DerivedCategory.singleFunctor (FGModuleCat.{0} T2) 0).mapIso e2.symm))
    (perfectComplexes_prod (perfectComplexes_fin hP1 n1) (perfectComplexes_fin hP2 n2))
  rw [← hX3]
  exact (perfectComplexes T2).ext_of_isTriangulatedClosed₃ (triangleOfShortExact hS)
    (triangleOfShortExact_distinguished hS) h1 h2

private lemma perfectComplexes_all (X : BoundedDerivedCategory T2) : perfectComplexes T2 X := by
  let tb : TStructure (BoundedDerivedCategory T2) := DerivedCategory.TStructure.t.onBounded
  have aux : ∀ (k : ℕ) (Y : BoundedDerivedCategory T2) (a b : ℤ),
      tb.IsGE Y a → tb.IsLE Y b → (b - a).toNat ≤ k → perfectComplexes T2 Y := by
    intro k; induction k with
    | zero =>
      intro Y a b hge hle hk
      by_cases hlt : b < a
      · have hz := tb.isZero Y b a hlt
        exact (perfectComplexes T2).prop_of_iso (hz.iso (isZero_zero _)).symm (perfectComplexes T2).prop_zero
      · have hab : a = b := by omega
        subst hab
        have hYge : Y.obj.IsGE a := (DerivedCategory.TStructure.t.bounded.tStructure_isGE_iff _ Y a).mp hge
        have hYle : Y.obj.IsLE a := (DerivedCategory.TStructure.t.bounded.tStructure_isLE_iff _ Y a).mp hle
        obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y.obj a
        let es := ((DerivedCategory.singleFunctors (FGModuleCat T2)).shiftIso (-a) a 0 (neg_add_cancel a)).app M
        let iso : (singleB0 M)⟦-a⟧ ≅ Y := DerivedCategory.Bounded.ι.preimageIso
          ((DerivedCategory.Bounded.ι.commShiftIso (-a)).app (singleB0 M) ≪≫ es ≪≫ e.symm)
        exact (perfectComplexes T2).prop_of_iso iso ((perfectComplexes T2).le_shift (-a) _ (perfectComplexes_singleB0 M))
    | succ k ih =>
      intro Y a b hge hle hk
      by_cases hle' : b ≤ a
      · exact ih Y a b hge hle (by omega)
      · let T := (tb.triangleLEGT a).obj Y
        have hT := tb.triangleLEGT_distinguished a Y
        have h1_le : tb.IsLE T.obj₁ a := by change tb.IsLE ((tb.truncLE a).obj Y) a; infer_instance
        have h3_ge : tb.IsGE T.obj₃ (a + 1) := by change tb.IsGE ((tb.truncGT a).obj Y) (a + 1); infer_instance
        have h1_ge : tb.IsGE T.obj₁ a := by
          have : tb.IsGE T.invRotate.obj₁ (a + 2) := tb.isGE_shift _ (a + 1) (-1) (a + 2) (by omega)
          have hsh' : tb.IsGE T.invRotate.obj₁ a := tb.isGE_of_ge _ a (a + 2) (by omega)
          exact tb.isGE₂ _ (inv_rot_of_distTriang _ hT) a hsh' hge
        have h1 : perfectComplexes T2 T.obj₁ := ih T.obj₁ a a h1_ge h1_le (by omega)
        have h3_le : tb.IsLE T.obj₃ b := by
          have : tb.IsLE T.rotate.obj₃ (a - 1) := tb.isLE_shift _ a 1 (a - 1) (by omega)
          exact tb.isLE₂ _ (rot_of_distTriang _ hT) b hle (tb.isLE_of_le _ (a - 1) b (by omega))
        have h3 : perfectComplexes T2 T.obj₃ := ih T.obj₃ (a + 1) b h3_ge h3_le (by omega)
        exact (perfectComplexes T2).ext_of_isTriangulatedClosed₂ T hT h1 h3
  obtain ⟨⟨a, hga⟩, ⟨b, hlb⟩⟩ := X.2
  exact aux (b - a).toNat X a b ((DerivedCategory.TStructure.t.bounded.tStructure_isGE_iff _ X a).mpr hga)
    ((DerivedCategory.TStructure.t.bounded.tStructure_isLE_iff _ X b).mpr hlb) le_rfl

private theorem disproof_main : ¬ (type_of% @OMA.S_mo_474508.main) := by
  intro h; obtain ⟨E⟩ := h ℚ T2
  let W := (perfectComplexes T2).trW
  have hSingSub : ∀ (Y : SingularityCategory T2) (f g : Y ⟶ Y), f = g := fun Y f g => by
    have := Localization.essSurj W.Q W
    let X := W.Q.objPreimage Y; let e := W.Q.objObjPreimageIso Y
    have hW : W (0 : (0 : BoundedDerivedCategory T2) ⟶ X) :=
      ⟨X, 𝟙 X, 0, contractible_distinguished₁ X, perfectComplexes_all X⟩
    have : IsIso (W.Q.map (0 : (0 : BoundedDerivedCategory T2) ⟶ X)) :=
      Localization.inverts W.Q W _ hW
    have hZ : IsZero (W.Q.obj X) :=
      IsZero.of_iso (W.Q.map_isZero (isZero_zero _)) (asIso (W.Q.map (0 : (0 : BoundedDerivedCategory T2) ⟶ X))).symm
    exact (IsZero.of_iso hZ e.symm).eq_of_src f g
  let S2Q := (CategoryTheory.Quotient.functor (factorsThroughProjective T2)).obj S2Obj
  have hS2Q : (CategoryTheory.Quotient.functor (factorsThroughProjective T2)).map (𝟙 S2Obj) =
      (CategoryTheory.Quotient.functor (factorsThroughProjective T2)).map (0 : S2Obj ⟶ S2Obj) :=
    E.inverse.map_injective (hSingSub (E.inverse.obj S2Q) _ _)
  exact not_factors_S2_id ((CategoryTheory.Quotient.functor_map_eq_iff _ (𝟙 S2Obj) 0).mp hS2Q)

end OMA.P_mo_474508

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474508.main) := OMA.P_mo_474508.disproof_main
