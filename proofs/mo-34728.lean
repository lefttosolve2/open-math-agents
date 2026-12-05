import OMAStatements.S_mo_34728

/-!
Private development for mo-34728. The ring is the actual square-zero extension
of `ZMod 2` by a two-dimensional vector space. Its dual is the coextension of
the residue field, equipped with the canonical multiplication-induced action.
-/

namespace OMA.Radical34728

open CategoryTheory OMA.S_mo_34728

theorem reduction_onto : Function.Surjective reduction := fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩

theorem maximalIdeal_maximal : maximalIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective reduction reduction_onto

theorem only_maximal (m : Ideal A) (hm : m.IsMaximal) : m = maximalIdeal := by
  apply hm.eq_of_le maximalIdeal_maximal.ne_top
  intro x hx
  change reduction x = 0
  by_contra he
  have hxU : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 he)
  exact hm.ne_top (m.eq_top_of_isUnit_mem hx hxU)

def xVar : A := TrivSqZeroExt.inr ![1, 0]
def yVar : A := TrivSqZeroExt.inr ![0, 1]

theorem xVar_mem : xVar ∈ maximalIdeal := rfl
theorem yVar_mem : yVar ∈ maximalIdeal := rfl

theorem xVar_ne_zero : xVar ≠ 0 := by
  intro h
  have h' := congrArg (fun r : A => r.snd 0) h
  norm_num [xVar] at h'

theorem yVar_ne_zero : yVar ≠ 0 := by
  intro h
  have h' := congrArg (fun r : A => r.snd 1) h
  norm_num [yVar] at h'

theorem mul_radical_zero (r s : A) (hr : r ∈ maximalIdeal) (hs : s ∈ maximalIdeal) : r * s = 0 := by
  change r.fst = 0 at hr
  change s.fst = 0 at hs
  ext <;> simp [TrivSqZeroExt.snd_mul, hr, hs]

noncomputable abbrev DualField : ModuleCat k := ModuleCat.of k k
noncomputable abbrev E : ModuleCat A := (ModuleCat.coextendScalars (algebraMap k A)).obj DualField

private noncomputable abbrev RestrictedA :=
  (ModuleCat.restrictScalars (algebraMap k A)).obj (ModuleCat.of A A)

private def ringValue (r : RestrictedA) : A := r

private theorem ringValue_smul (a : k) (r : RestrictedA) :
    ringValue (a • r) = algebraMap k A a * ringValue r := rfl

private theorem ringValue_add (r s : RestrictedA) :
    ringValue (r + s) = ringValue r + ringValue s := rfl

private theorem field_injective : Injective DualField := by
  constructor
  intro X Y g f hf
  have hf' : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
  refine ⟨ModuleCat.ofHom (g.hom.comp f.hom.leftInverse), ?_⟩
  ext z
  change g.hom (f.hom.leftInverse (f.hom z)) = _
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hf')]

theorem E_injective : Injective E := by
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (ModuleCat.restrictCoextendScalarsAdj (algebraMap k A))
  exact Functor.injective_obj_of_injective _ field_injective

noncomputable def beta : E :=
  (ModuleCat.CoextendScalars.equiv (algebraMap k A) DualField).symm
    { toFun := fun r ↦ r.snd 0
      map_add' := by intro r s; rfl
      map_smul' := by
        intro a r
        change (ringValue (a • r)).snd 0 = a * (ringValue r).snd 0
        rw [ringValue_smul, show algebraMap k A a = TrivSqZeroExt.inl a by rfl]
        simp [TrivSqZeroExt.snd_mul] }

noncomputable def gamma : E :=
  (ModuleCat.CoextendScalars.equiv (algebraMap k A) DualField).symm
    { toFun := fun r ↦ r.snd 1
      map_add' := by intro r s; rfl
      map_smul' := by
        intro a r
        change (ringValue (a • r)).snd 1 = a * (ringValue r).snd 1
        rw [ringValue_smul, show algebraMap k A a = TrivSqZeroExt.inl a by rfl]
        simp [TrivSqZeroExt.snd_mul] }

noncomputable def cover : A × A →ₗ[A] E where
  toFun q := q.1 • beta + q.2 • gamma
  map_add' := by
    intro q r
    change (q.1 + r.1) • beta + (q.2 + r.2) • gamma = _
    simp only [add_smul]
    abel
  map_smul' := by
    intro a q
    change (a * q.1) • beta + (a * q.2) • gamma = _
    simp [mul_smul, smul_add]

private theorem beta_eval (r : A) : beta r = r.snd 0 := rfl
private theorem gamma_eval (r : A) : gamma r = r.snd 1 := rfl

private theorem cover_eval (a b w : A) :
    cover (a, b) w = (w * a).snd 0 + (w * b).snd 1 := by
  change (a • beta + b • gamma) w = _
  rw [show (a • beta + b • gamma) w = (a • beta) w + (b • gamma) w by rfl]
  rw [ModuleCat.CoextendScalars.smul_apply, ModuleCat.CoextendScalars.smul_apply,
    beta_eval, gamma_eval]

private theorem cover_eval_coord (a b w : A) :
    cover (a, b) w = w.fst * (a.snd 0 + b.snd 1) + w.snd 0 * a.fst + w.snd 1 * b.fst := by
  rw [cover_eval]
  simp [TrivSqZeroExt.snd_mul]
  ring

theorem cover_ker_coordinate (a b : A) :
    cover (a, b) = 0 ↔ a.fst = 0 ∧ b.fst = 0 ∧ a.snd 0 + b.snd 1 = 0 := by
  constructor
  · intro h
    have h₀ := congrArg (fun e : E => e (1 : A)) h
    have hₓ := congrArg (fun e : E => e xVar) h
    have hᵧ := congrArg (fun e : E => e yVar) h
    change cover (a, b) (1 : A) = 0 at h₀
    change cover (a, b) xVar = 0 at hₓ
    change cover (a, b) yVar = 0 at hᵧ
    rw [cover_eval] at h₀ hₓ hᵧ
    exact ⟨by simpa [xVar, TrivSqZeroExt.snd_mul] using hₓ,
      by simpa [yVar, TrivSqZeroExt.snd_mul] using hᵧ, by simpa using h₀⟩
  · rintro ⟨ha, hb, hab⟩
    apply ModuleCat.CoextendScalars.ext
    ext w
    exact (cover_eval_coord a b (ringValue w)).trans (by simp [ha, hb, hab])

private noncomputable def restrictedCoordinates (a b c : k) : RestrictedA :=
  let e₀ : RestrictedA := (1 : A)
  let e₁ : RestrictedA := xVar
  let e₂ : RestrictedA := yVar
  a • e₀ + b • e₁ + c • e₂

private theorem field_span_coordinates (w : RestrictedA) :
    w = restrictedCoordinates (ringValue w).fst ((ringValue w).snd 0) ((ringValue w).snd 1) := by
  let e₀ : RestrictedA := (1 : A)
  let e₁ : RestrictedA := xVar
  let e₂ : RestrictedA := yVar
  change ringValue w = ringValue ((ringValue w).fst • e₀ +
    (ringValue w).snd 0 • e₁ + (ringValue w).snd 1 • e₂)
  have hinl (a : k) : algebraMap k A a = TrivSqZeroExt.inl a := rfl
  simp only [ringValue_add, ringValue_smul, hinl]
  change ringValue w = TrivSqZeroExt.inl (ringValue w).fst * 1 +
    TrivSqZeroExt.inl ((ringValue w).snd 0) * xVar +
    TrivSqZeroExt.inl ((ringValue w).snd 1) * yVar
  apply TrivSqZeroExt.ext
  · simp [xVar, yVar]
  · funext i
    fin_cases i <;> simp [xVar, yVar, TrivSqZeroExt.snd_mul]

set_option maxHeartbeats 1500000 in
private theorem dual_ext {u v : E} (h₀ : u (1 : A) = v (1 : A))
    (hx : u xVar = v xVar) (hy : u yVar = v yVar) : u = v := by
  apply ModuleCat.CoextendScalars.ext
  ext w
  let fu : RestrictedA →ₗ[k] k := ModuleCat.CoextendScalars.equiv (algebraMap k A) DualField u
  let fv : RestrictedA →ₗ[k] k := ModuleCat.CoextendScalars.equiv (algebraMap k A) DualField v
  change fu (1 : A) = fv (1 : A) at h₀
  change fu xVar = fv xVar at hx
  change fu yVar = fv yVar at hy
  change fu w = fv w
  have hsum (a b c : k) (r s t : RestrictedA)
      (hr : fu r = fv r) (hs : fu s = fv s) (ht : fu t = fv t) :
      fu (a • r + b • s + c • t) = fv (a • r + b • s + c • t) := by
    simp only [map_add, map_smul, hr, hs, ht]
  have hfu := congrArg (fun z : RestrictedA ↦ fu z) (field_span_coordinates w)
  have hfv := congrArg (fun z : RestrictedA ↦ fv z) (field_span_coordinates w)
  have he := hsum (ringValue w).fst ((ringValue w).snd 0) ((ringValue w).snd 1)
    (1 : A) xVar yVar h₀ hx hy
  let v := restrictedCoordinates (ringValue w).fst ((ringValue w).snd 0) ((ringValue w).snd 1)
  change fu v = fv v at he
  exact hfu.trans (he.trans hfv.symm)

theorem cover_surjective : Function.Surjective cover := by
  intro u
  let a : A := ⟨u xVar, ![u (1 : A), 0]⟩
  let b : A := ⟨u yVar, 0⟩
  refine ⟨(a,b), dual_ext ?_ ?_ ?_⟩
  · have hf := cover_eval_coord a b (1 : A)
    exact hf.trans (by simp [a, b])
  · have hf := cover_eval_coord a b xVar
    exact hf.trans (by simp [a, b, xVar])
  · have hf := cover_eval_coord a b yVar
    exact hf.trans (by simp [a, b, yVar])

noncomputable abbrev K := (ModuleCat.restrictScalars reduction).obj (ModuleCat.of k k)
noncomputable abbrev J := ModuleCat.of A maximalIdeal

noncomputable def toK : A →ₗ[A] K where
  toFun := reduction
  map_add' := reduction.map_add
  map_smul' := by intro r a; exact reduction.map_mul r a

noncomputable def residueSequence : ShortComplex (ModuleCat A) :=
  ShortComplex.mk (ModuleCat.ofHom maximalIdeal.subtype) (ModuleCat.ofHom toK) (by
    ext r
    exact r.property)

theorem residue_exact : residueSequence.ShortExact := by
  haveI : Mono residueSequence.f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  haveI : Epi residueSequence.g := (ModuleCat.epi_iff_surjective _).2 reduction_onto
  constructor
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro r hr
  exact ⟨⟨r, hr⟩, rfl⟩

private def residueValue (a : K) : k := a

private theorem residueValue_smul (r : A) (a : K) :
    residueValue (r • a) = r.fst * residueValue a := rfl

noncomputable def residueToRadical : K →ₗ[A] J where
  toFun a := ⟨TrivSqZeroExt.inr ![residueValue a,0], rfl⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    apply TrivSqZeroExt.ext
    · rfl
    · funext i
      fin_cases i <;> simp [residueValue]
      all_goals rfl
  map_smul' := by
    intro r a
    apply Subtype.ext
    change TrivSqZeroExt.inr ![residueValue (r • a), 0] = r * TrivSqZeroExt.inr ![residueValue a, 0]
    apply TrivSqZeroExt.ext
    · simp
    · rw [residueValue_smul]
      funext i
      fin_cases i <;> simp [TrivSqZeroExt.snd_mul]

noncomputable def radicalToResidue : J →ₗ[A] K where
  toFun a := a.val.snd 0
  map_add' := by intro a b; rfl
  map_smul' := by
    intro r a
    have ha : a.val.fst = 0 := a.property
    change (r * a.val).snd 0 = r.fst * a.val.snd 0
    simp [TrivSqZeroExt.snd_mul, ha]

private theorem residue_retract : ModuleCat.ofHom residueToRadical ≫ ModuleCat.ofHom radicalToResidue = 𝟙 K := by
  ext a
  rfl

noncomputable abbrev KernelOfCover := ModuleCat.of A cover.ker

noncomputable def residueToKernel : K →ₗ[A] KernelOfCover where
  toFun a := ⟨(TrivSqZeroExt.inr ![0,residueValue a], 0), by
    exact (cover_ker_coordinate _ _).2 (by simp)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    apply Prod.ext
    · apply TrivSqZeroExt.ext
      · rfl
      · funext i
        fin_cases i <;> simp [residueValue]
        all_goals rfl
    · change (0 : A) = 0 + 0
      simp
  map_smul' := by
    intro r a
    apply Subtype.ext
    apply Prod.ext
    · change TrivSqZeroExt.inr ![0,residueValue (r • a)] = r * TrivSqZeroExt.inr ![0,residueValue a]
      apply TrivSqZeroExt.ext
      · simp
      · rw [residueValue_smul]
        funext i
        fin_cases i <;> simp [TrivSqZeroExt.snd_mul]
    · change (0 : A) = r * 0
      simp

noncomputable def kernelToResidue : KernelOfCover →ₗ[A] K where
  toFun a := a.val.1.snd 1
  map_add' := by intro a b; rfl
  map_smul' := by
    intro r a
    have ha : a.val.1.fst = 0 := (cover_ker_coordinate a.val.1 a.val.2).1 a.property |>.1
    change (r * a.val.1).snd 1 = r.fst * a.val.1.snd 1
    simp [TrivSqZeroExt.snd_mul, ha]

private theorem kernel_retract : ModuleCat.ofHom residueToKernel ≫ ModuleCat.ofHom kernelToResidue = 𝟙 K := by
  ext a
  rfl

noncomputable abbrev coverSequence : ShortComplex (ModuleCat A) := cover.shortComplexKer

theorem cover_exact : coverSequence.ShortExact := LinearMap.shortExact_shortComplexKer cover_surjective

noncomputable def exchangeAxes : J →ₗ[A] A where
  toFun a := TrivSqZeroExt.inr ![0,a.val.snd 0]
  map_add' := by
    intro a b
    apply TrivSqZeroExt.ext
    · rfl
    · funext i
      fin_cases i <;> simp
  map_smul' := by
    intro r a
    have ha : a.val.fst = 0 := a.property
    change TrivSqZeroExt.inr ![0,(r * a.val).snd 0] = r * TrivSqZeroExt.inr ![0,a.val.snd 0]
    apply TrivSqZeroExt.ext
    · simp
    · funext i
      fin_cases i <;> simp [TrivSqZeroExt.snd_mul, ha]

private theorem id_J_does_not_extend (g : residueSequence.X₂ ⟶ J) :
    residueSequence.f ≫ g ≠ 𝟙 J := by
  intro h
  let gg : A →ₗ[A] J := g.hom
  have hx := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) (⟨xVar,xVar_mem⟩ : maximalIdeal)
  change gg xVar = (⟨xVar,xVar_mem⟩ : maximalIdeal) at hx
  have hg : gg xVar = 0 := by
    have h₁ := gg.map_smul xVar (1 : A)
    change gg (xVar * 1) = xVar • gg 1 at h₁
    rw [mul_one] at h₁
    exact h₁.trans (Subtype.ext (mul_radical_zero _ _ xVar_mem (gg 1).property))
  rw [hg] at hx
  exact xVar_ne_zero (congrArg Subtype.val hx).symm

private theorem exchange_does_not_extend (g : residueSequence.X₂ ⟶ ModuleCat.of A A) :
    residueSequence.f ≫ g ≠ ModuleCat.ofHom exchangeAxes := by
  intro h
  let gg : A →ₗ[A] A := g.hom
  have hx := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) (⟨xVar,xVar_mem⟩ : maximalIdeal)
  change gg xVar = yVar at hx
  have hg := gg.map_smul xVar (1 : A)
  change gg (xVar * 1) = xVar * gg 1 at hg
  rw [mul_one, hx] at hg
  have hc := congrArg (fun r : A => r.snd 1) hg
  norm_num [TrivSqZeroExt.snd_mul, xVar, yVar] at hc

open CategoryTheory.Abelian

private def HasNonzeroExt (X Y : ModuleCat A) (n : ℕ) : Prop :=
  ∃ x : Ext X Y n, x ≠ 0

private theorem ext_one_of_not_extend {S : ShortComplex (ModuleCat A)}
    (hS : S.ShortExact) {Y : ModuleCat A} (f : S.X₁ ⟶ Y)
    (hf : ∀ g : S.X₂ ⟶ Y, S.f ≫ g ≠ f) : HasNonzeroExt S.X₃ Y 1 := by
  refine ⟨hS.extClass.comp (Ext.mk₀ f) (add_zero 1), ?_⟩
  intro hz
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ f) (add_zero 1) hz
  obtain ⟨g, rfl⟩ := Ext.homEquiv₀.symm.surjective x
  apply hf g
  exact Ext.homEquiv₀.symm.injective (by simpa using hx)

private theorem ext_of_retract {X Y : ModuleCat A} {n : ℕ}
    (i : K ⟶ X) (p : X ⟶ K) (hp : i ≫ p = 𝟙 K)
    (h : HasNonzeroExt K Y n) : HasNonzeroExt X Y n := by
  obtain ⟨x, hx⟩ := h
  refine ⟨(Ext.mk₀ p).comp x (zero_add n), ?_⟩
  intro hz
  have hg := congrArg (fun y ↦ (Ext.mk₀ i).comp y (zero_add n)) hz
  rw [Ext.mk₀_comp_mk₀_assoc, hp, Ext.mk₀_id_comp, Ext.comp_zero] at hg
  exact hx hg

private theorem ext_step {S : ShortComplex (ModuleCat A)} (hS : S.ShortExact)
    [Projective S.X₂] {Y : ModuleCat A} {n : ℕ} (h : HasNonzeroExt S.X₁ Y (n + 1)) :
    HasNonzeroExt S.X₃ Y (n + 2) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨hS.extClass.comp x (by omega), ?_⟩
  intro hz
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS Y x (by omega : 1 + (n + 1) = n + 2) hz
  have hy₀ : y = 0 := Ext.eq_zero_of_projective _
  rw [hy₀, Ext.comp_zero] at hy
  exact hx hy.symm

theorem residue_ext_forever {Y : ModuleCat A} (h : HasNonzeroExt K Y 1) (n : ℕ) :
    HasNonzeroExt K Y (n + 1) := by
  induction n with
  | zero => exact h
  | succ n ih =>
      have : Projective residueSequence.X₂ := by
        change Projective (ModuleCat.of A A)
        infer_instance
      let i := ModuleCat.ofHom residueToRadical
      let p := ModuleCat.ofHom radicalToResidue
      exact ext_step residue_exact (ext_of_retract i p residue_retract ih)

theorem dual_ext_forever (n : ℕ) : HasNonzeroExt E J (n + 2) := by
  have h₁ : HasNonzeroExt K J 1 := ext_one_of_not_extend residue_exact (𝟙 J) id_J_does_not_extend
  have : Projective coverSequence.X₂ := by
    change Projective (ModuleCat.of A (A × A))
    infer_instance
  let i := ModuleCat.ofHom residueToKernel
  let p := ModuleCat.ofHom kernelToResidue
  exact ext_step cover_exact (ext_of_retract i p kernel_retract (residue_ext_forever h₁ n))

theorem regular_injective_dimension_infinite : injectiveDimension (ModuleCat.of A A) = ⊤ := by
  by_contra hz
  obtain ⟨n, hn⟩ := (injectiveDimension_ne_top_iff _).1 hz
  have h₁ : HasNonzeroExt K (ModuleCat.of A A) 1 :=
    ext_one_of_not_extend residue_exact (ModuleCat.ofHom exchangeAxes) exchange_does_not_extend
  obtain ⟨x, hx⟩ := residue_ext_forever h₁ n
  letI := hn
  exact hx (x.eq_zero_of_hasInjectiveDimensionLT (n + 1) (le_refl _))

end OMA.Radical34728

universe u

namespace OMA.Gorenstein34728

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_34728

variable {R : Type u} [Ring R]

private theorem degree_one_zero (data : InjectiveCycles R) (Q : ModuleCat.{u} R)
    (hQ : Injective Q) (i : ℤ) (x : Ext Q (data.Z i) 1) : x = 0 := by
  let S := ShortComplex.mk (data.incoming i) (data.outgoing i) (data.comp_zero i)
  have hS : S.ShortExact := data.exact i
  letI : Injective S.X₂ := data.inj i
  have hx : x.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ Q hS x hx (zero_add 1)
  obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective y
  obtain ⟨g, hg⟩ := data.lift_test i Q hQ f
  rw [← hy]
  change (Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0
  have hg' : g ≫ S.g = f := hg
  rw [← hg', ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    hS.comp_extClass, Ext.comp_zero]

private theorem positive_degrees_zero (data : InjectiveCycles R) (Q : ModuleCat.{u} R)
    (hQ : Injective Q) (n : ℕ) (i : ℤ) (x : Ext Q (data.Z i) (n + 1)) : x = 0 := by
  induction n generalizing i with
  | zero => exact degree_one_zero data Q hQ i x
  | succ n ih =>
      let S := ShortComplex.mk (data.incoming i) (data.outgoing i) (data.comp_zero i)
      have hS : S.ShortExact := data.exact i
      letI : Injective S.X₂ := data.inj i
      have hx : x.comp (Ext.mk₀ S.f) (add_zero (n + 1 + 1)) = 0 := Ext.eq_zero_of_injective _
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ Q hS x hx (rfl : n + 1 + 1 = n + 1 + 1)
      rw [← hy, ih (i + 1) y, Ext.zero_comp]

theorem gorenstein_injective_ext_zero {M Q : ModuleCat.{u} R} (hM : IsGorensteinInjective M)
    (hQ : Injective Q) (n : ℕ) (x : Ext Q M (n + 1)) : x = 0 := by
  obtain ⟨data, rfl⟩ := hM
  exact positive_degrees_zero data Q hQ n 0 x

theorem finite_gorenstein_injective_ext_bound {M Q : ModuleCat.{u} R} (hQ : Injective Q)
    {n : ℕ} (hM : GorensteinInjectiveDimensionLE n M) {m : ℕ} (hm : n < m)
    (x : Ext Q M m) : x = 0 := by
  induction n generalizing M m with
  | zero =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      exact gorenstein_injective_ext_zero hM hQ j x
  | succ n ih =>
      obtain ⟨S, rfl, hS, hI, hN⟩ := hM
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hx : x.comp (Ext.mk₀ S.f) (add_zero (j + 1)) = 0 :=
        gorenstein_injective_ext_zero hI hQ j _
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ Q hS x hx (rfl : j + 1 = j + 1)
      rw [← hy, ih hN (by omega) y, Ext.zero_comp]

end OMA.Gorenstein34728


open CategoryTheory OMA.S_mo_34728 OMA.Radical34728 OMA.Gorenstein34728

theorem OMA.solution : type_of% @OMA.S_mo_34728.main := by
  refine ⟨?_, maximalIdeal_maximal, ?_, only_maximal, regular_injective_dimension_infinite, ?_⟩
  · exact Finite.of_injective (fun a : A => (a.fst, a.snd)) (by
      intro a b h
      exact TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  · intro h
    exact xVar_ne_zero (by simpa [h] using xVar_mem)
  · rintro ⟨n, h⟩
    obtain ⟨x, hx⟩ := dual_ext_forever n
    exact hx (finite_gorenstein_injective_ext_bound E_injective h (by omega) x)
