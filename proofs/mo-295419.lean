import OMAStatements.S_mo_295419
import Mathlib

-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.X295419

open OMA.S_mo_295419

universe u

theorem summand (R I X X' : Type u) [Ring R] [AddCommGroup I] [Module R I]
    [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
    (h : isDirectSummand R X X') (hX' : isExtZero R I X') : isExtZero R I X := by
  obtain ⟨s, r, hrs⟩ := h
  have hrs' : ∀ x, r (s x) = x := fun x => LinearMap.congr_fun hrs x
  intro Y Z _ _ _ _ f g hf hg hfg α
  let g' : (Z × LinearMap.ker r) →ₗ[R] X' :=
    s.comp (g.comp (LinearMap.fst R Z _)) + (LinearMap.ker r).subtype.comp (LinearMap.snd R Z _)
  let f' : Y →ₗ[R] (Z × LinearMap.ker r) := (LinearMap.inl R Z _).comp f
  have hg'_apply : ∀ z k, g' (z, k) = s (g z) + (k : X') := fun z k => rfl
  have hgf : ∀ y, g (f y) = 0 := by
    intro y
    have : f y ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f y
    exact this
  have inj : Function.Injective f' := by
    intro y1 y2 h
    exact hf (congrArg Prod.fst h)
  have surj : Function.Surjective g' := by
    intro x'
    obtain ⟨z, hz⟩ := hg (r x')
    refine ⟨(z, ⟨x' - s (r x'), ?_⟩), ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hrs', sub_self]
    · rw [hg'_apply, hz]
      simp
  have ex : LinearMap.range f' = LinearMap.ker g' := by
    ext ⟨z, k⟩
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy]
      show g' (f y, 0) = 0
      rw [hg'_apply, hgf]
      simp
    · intro hz
      rw [LinearMap.mem_ker, hg'_apply] at hz
      have h1 := congrArg r hz
      rw [map_add, hrs', map_zero] at h1
      have hk : r (k : X') = 0 := k.2
      rw [hk, add_zero] at h1
      have hz' : z ∈ LinearMap.range f := by rw [hfg]; exact h1
      obtain ⟨y, rfl⟩ := hz'
      refine ⟨y, ?_⟩
      have hk0 : (k : X') = 0 := by
        rw [h1, map_zero, zero_add] at hz
        exact hz
      show (f y, (0 : LinearMap.ker r)) = (f y, k)
      congr 1
      exact (Subtype.ext hk0).symm
  obtain ⟨β', hβ'⟩ := hX' Y (Z × LinearMap.ker r) f' g' inj surj ex α
  refine ⟨β'.comp (LinearMap.inl R Z _), ?_⟩
  rw [← hβ']
  rfl

theorem iso_acyclic (R I X X' : Type u) [Ring R] [AddCommGroup I] [Module R I]
    [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
    (e : X ≃ₗ[R] X') (hX' : isExtZero R I X') : isExtZero R I X :=
  summand R I X X' ⟨e.toLinearMap, e.symm.toLinearMap, by ext x; simp⟩ hX'

theorem extension (R I X₁ X₂ X₃ : Type u) [Ring R] [AddCommGroup I] [Module R I]
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup X₃] [Module R X₃]
    (i : X₁ →ₗ[R] X₂) (p : X₂ →ₗ[R] X₃)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : LinearMap.range i = LinearMap.ker p)
    (h1 : isExtZero R I X₁) (h3 : isExtZero R I X₃) : isExtZero R I X₂ := by
  intro Y Z _ _ _ _ f g hf hg hfg α
  have hgf : ∀ y, g (f y) = 0 := by
    intro y
    have : f y ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f y
    exact this
  let Z1 : Submodule R Z := Submodule.comap g (LinearMap.range i)
  let f1 : Y →ₗ[R] Z1 := LinearMap.codRestrict Z1 f (fun y => by
    show g (f y) ∈ LinearMap.range i
    rw [hgf]; exact Submodule.zero_mem _)
  let g1 : Z1 →ₗ[R] X₁ := (LinearEquiv.ofInjective i hi).symm.toLinearMap.comp
    (LinearMap.codRestrict (LinearMap.range i) (g.comp Z1.subtype) (fun z => z.2))
  have hg1 : ∀ z : Z1, i (g1 z) = g z := by
    intro z
    show i ((LinearEquiv.ofInjective i hi).symm _) = g z
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  have inj1 : Function.Injective f1 := by
    intro y1 y2 h
    exact hf (congrArg Subtype.val h)
  have surj1 : Function.Surjective g1 := by
    intro x1
    obtain ⟨z, hz⟩ := hg (i x1)
    have hzm : z ∈ Z1 := by
      show g z ∈ LinearMap.range i
      rw [hz]; exact LinearMap.mem_range_self i x1
    refine ⟨⟨z, hzm⟩, hi ?_⟩
    rw [hg1]
    exact hz
  have ex1 : LinearMap.range f1 = LinearMap.ker g1 := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      apply hi
      rw [hg1, map_zero]
      exact hgf y
    · intro hz
      rw [LinearMap.mem_ker] at hz
      have hgz : g z = 0 := by rw [← hg1, hz, map_zero]
      have : (z : Z) ∈ LinearMap.range f := by rw [hfg]; exact hgz
      obtain ⟨y, hy⟩ := this
      exact ⟨y, Subtype.ext hy⟩
  obtain ⟨β1, hβ1⟩ := h1 Y Z1 f1 g1 inj1 surj1 ex1 α
  have surj2 : Function.Surjective (p.comp g) := hp.comp hg
  have ex2 : LinearMap.range Z1.subtype = LinearMap.ker (p.comp g) := by
    rw [Submodule.range_subtype]
    ext z
    show g z ∈ LinearMap.range i ↔ _
    rw [hip]
    rfl
  obtain ⟨β, hβ⟩ := h3 Z1 Z Z1.subtype (p.comp g) Subtype.val_injective surj2 ex2 β1
  refine ⟨β, ?_⟩
  ext y
  have := LinearMap.congr_fun hβ (f1 y)
  rw [← hβ1]
  exact this

theorem zero_acyclic (R I X : Type u) [Ring R] [AddCommGroup I] [Module R I]
    [AddCommGroup X] [Module R X] (hX : ∀ x : X, x = 0) : isExtZero R I X := by
  intro Y Z _ _ _ _ f g hf hg hfg α
  have hs : Function.Surjective f := by
    intro z
    have : z ∈ LinearMap.ker g := by rw [LinearMap.mem_ker]; exact hX _
    rw [← hfg] at this
    exact this
  let e := LinearEquiv.ofBijective f ⟨hf, hs⟩
  refine ⟨α.comp e.symm.toLinearMap, ?_⟩
  ext y
  show α (e.symm (f y)) = α y
  congr 1
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem filtration (R I X : Type u) [Ring R] [AddCommGroup I] [Module R I]
    [AddCommGroup X] [Module R X] (m : ℕ) (F : Fin (m + 1) → Submodule R X)
    (h0 : F 0 = ⊥) (htop : F ⟨m, Nat.lt_succ_self m⟩ = ⊤) (hmono : Monotone F)
    (hstep : ∀ r : Fin m,
          isExtZero R I
            (F r.succ ⧸ (F r.castSucc).comap (F r.succ).subtype)) :
    isExtZero R I X := by
  have key : ∀ j : Fin (m + 1), isExtZero R I (F j) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      apply zero_acyclic
      intro x
      obtain ⟨v, hv⟩ := x
      rw [h0] at hv
      exact Subtype.ext ((Submodule.mem_bot R).1 hv)
    | succ r ih =>
      have hle : F r.castSucc ≤ F r.succ := hmono (Fin.castSucc_le_succ r)
      have h1 : isExtZero R I ((F r.castSucc).comap (F r.succ).subtype) :=
        iso_acyclic R I _ _ (Submodule.comapSubtypeEquivOfLe hle) ih
      refine extension R I _ _ _ ((F r.castSucc).comap (F r.succ).subtype).subtype
        ((F r.castSucc).comap (F r.succ).subtype).mkQ Subtype.val_injective
        (Submodule.mkQ_surjective _) ?_ h1 (hstep r)
      rw [Submodule.range_subtype, Submodule.ker_mkQ]
  have hlast := key ⟨m, Nat.lt_succ_self m⟩
  exact iso_acyclic R I X _ (Submodule.topEquiv.symm.trans
    (LinearEquiv.ofEq _ _ htop.symm)) hlast

def Wt (H M : Type u) : Type u := H × M

instance Wt.instACG (H M : Type u) [AddCommGroup H] [AddCommGroup M] :
    AddCommGroup (Wt H M) := inferInstanceAs (AddCommGroup (H × M))

def Wt.mk {H M : Type u} (h : H) (m : M) : Wt H M := (h, m)

theorem Wt.mk_add {H M : Type u} [AddCommGroup H] [AddCommGroup M] (h h' : H) (m m' : M) :
    Wt.mk h m + Wt.mk h' m' = Wt.mk (h + h') (m + m') := rfl

theorem tmul_comm' (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (a : A) (b : B) :
    (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) = ((1 : A) ⊗ₜ[k] b) * (a ⊗ₜ[k] (1 : B)) := by
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem tmul_split (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (a : A) (b : B) :
    a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem tmul_mul1 (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (a a' : A) :
    (a * a') ⊗ₜ[k] (1 : B) = (a ⊗ₜ[k] (1 : B)) * (a' ⊗ₜ[k] (1 : B)) := by
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem tmul_alg (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (c : k) :
    (algebraMap k A c) ⊗ₜ[k] (1 : B) = (1 : A) ⊗ₜ[k] (algebraMap k B c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem pure (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (I : Type u) [AddCommGroup I] [Module (A ⊗[k] B) I]
    (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module k M] [IsScalarTower k A M]
    [Module B N] [Module k N] [IsScalarTower k B N]
    [Module (A ⊗[k] B) (M ⊗[k] N)]
    (hMN : ∀ (a : A) (b : B) (m : M) (n : N),
      (a ⊗ₜ[k] b) • (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] (b • n)) :
    letI : Module B I :=
      Module.compHom I (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
    isInjectiveMod B I →
    isHomAInjective k A B I N →
    isExtZero (A ⊗[k] B) I (M ⊗[k] N) := by
  intro hInj hHom Y Z _ _ _ _ f g hf hg hfg α
  letI BI : Module B I :=
    Module.compHom I (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  have smulBI : ∀ (b : B) (x : I), b • x = ((1 : A) ⊗ₜ[k] b) • x := fun _ _ => rfl
  letI BZ : Module B Z :=
    Module.compHom Z (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  letI BY : Module B Y :=
    Module.compHom Y (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  let fB : Y →ₗ[B] Z :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun b y => f.map_smul ((1 : A) ⊗ₜ[k] b) y }
  let αB : Y →ₗ[B] I :=
    { toFun := α, map_add' := α.map_add, map_smul' := fun b y => α.map_smul ((1 : A) ⊗ₜ[k] b) y }
  obtain ⟨γ0, hγ0⟩ := hInj Y Z fB hf αB
  have hγ0f : ∀ y, γ0 (f y) = α y := fun y => LinearMap.congr_fun hγ0 y
  have hγ0B : ∀ (b : B) (z : Z), γ0 (((1 : A) ⊗ₜ[k] b) • z) = ((1 : A) ⊗ₜ[k] b) • γ0 z :=
    fun b z => γ0.map_smul b z
  have hgf : ∀ y, g (f y) = 0 := by
    intro y
    have : f y ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f y
    exact this
  -- the obstruction
  let δ : A → Z → I := fun a z =>
    γ0 ((a ⊗ₜ[k] (1 : B)) • z) - (a ⊗ₜ[k] (1 : B)) • γ0 z
  have δ_add : ∀ a z z', δ a (z + z') = δ a z + δ a z' := by
    intro a z z'
    simp only [δ, smul_add, map_add]
    abel
  have δ_f : ∀ a y, δ a (f y) = 0 := by
    intro a y
    simp only [δ]
    rw [← f.map_smul, hγ0f, hγ0f, α.map_smul, sub_self]
  let σ := Function.surjInv hg
  have hσ : ∀ x, g (σ x) = x := Function.surjInv_eq hg
  let dbar : A → M ⊗[k] N → I := fun a x => δ a (σ x)
  have dbar_spec : ∀ a z, dbar a (g z) = δ a z := by
    intro a z
    have hz : z - σ (g z) ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, hσ, sub_self]
    rw [← hfg] at hz
    obtain ⟨y, hy⟩ := hz
    have : z = σ (g z) + f y := by rw [hy]; abel
    show δ a (σ (g z)) = δ a z
    conv_rhs => rw [this]
    rw [δ_add, δ_f, add_zero]
  have dbar_add : ∀ a x x', dbar a (x + x') = dbar a x + dbar a x' := by
    intro a x x'
    have : x + x' = g (σ x + σ x') := by rw [map_add, hσ, hσ]
    rw [this, dbar_spec, δ_add]
  have dbar_zero : ∀ a, dbar a 0 = 0 := by
    intro a
    have := dbar_add a 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have dbar_B : ∀ a (b : B) x, dbar a (((1 : A) ⊗ₜ[k] b) • x) = ((1 : A) ⊗ₜ[k] b) • dbar a x := by
    intro a b x
    have : ((1 : A) ⊗ₜ[k] b) • x = g (((1 : A) ⊗ₜ[k] b) • σ x) := by rw [map_smul, hσ]
    rw [this, dbar_spec]
    show δ a _ = _ • δ a (σ x)
    simp only [δ]
    have hc : ∀ (V : Type u) [AddCommGroup V] [Module (A ⊗[k] B) V] (v : V),
        (a ⊗ₜ[k] (1 : B)) • ((1 : A) ⊗ₜ[k] b) • v = ((1 : A) ⊗ₜ[k] b) • (a ⊗ₜ[k] (1 : B)) • v := by
      intro V _ _ v
      rw [smul_smul, smul_smul, tmul_comm']
    rw [hc Z, hγ0B, hγ0B, hc I, smul_sub]
  have dbar_mul : ∀ a a' x, dbar (a * a') x =
      dbar a ((a' ⊗ₜ[k] (1 : B)) • x) + (a ⊗ₜ[k] (1 : B)) • dbar a' x := by
    intro a a' x
    have : (a' ⊗ₜ[k] (1 : B)) • x = g ((a' ⊗ₜ[k] (1 : B)) • σ x) := by rw [map_smul, hσ]
    rw [this, dbar_spec]
    show δ (a * a') (σ x) = δ a _ + _ • δ a' (σ x)
    simp only [δ]
    rw [tmul_mul1, mul_smul, mul_smul, smul_sub]
    abel
  have dbar_addA : ∀ a a' x, dbar (a + a') x = dbar a x + dbar a' x := by
    intro a a' x
    show δ (a + a') (σ x) = δ a (σ x) + δ a' (σ x)
    simp only [δ, TensorProduct.add_tmul, add_smul, map_add]
    abel
  have dbar_one : ∀ x, dbar 1 x = 0 := by
    intro x
    show δ 1 (σ x) = 0
    simp only [δ, ← Algebra.TensorProduct.one_def, one_smul, sub_self]
  have dbar_alg : ∀ (c : k) x, dbar (algebraMap k A c) x = 0 := by
    intro c x
    show δ _ (σ x) = 0
    simp only [δ]
    rw [tmul_alg, hγ0B, sub_self]
  -- the cocycle with values in Hom_B(N, I)
  have tmB : ∀ (b : B) (m : M) (n : N), m ⊗ₜ[k] (b • n) = ((1 : A) ⊗ₜ[k] b) • (m ⊗ₜ[k] n) := by
    intro b m n
    rw [hMN, one_smul]
  have tmA : ∀ (a : A) (m : M) (n : N), (a ⊗ₜ[k] (1 : B)) • (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] n := by
    intro a m n
    rw [hMN, one_smul]
  let D : A → M → (N →ₗ[B] I) := fun a m =>
    { toFun := fun n => dbar a (m ⊗ₜ[k] n)
      map_add' := fun n n' => by rw [TensorProduct.tmul_add, dbar_add]
      map_smul' := fun b n => by
        rw [tmB, dbar_B]
        rfl }
  have D_apply : ∀ a m n, D a m n = dbar a (m ⊗ₜ[k] n) := fun _ _ _ => rfl
  let actH : A → (N →ₗ[B] I) → (N →ₗ[B] I) := fun a h =>
    { toFun := fun n => (a ⊗ₜ[k] (1 : B)) • h n
      map_add' := fun n n' => by rw [map_add, smul_add]
      map_smul' := fun b n => by
        rw [h.map_smul, smulBI, smulBI, smul_smul, smul_smul, tmul_comm']
        rfl }
  have actH_apply : ∀ a h n, actH a h n = (a ⊗ₜ[k] (1 : B)) • h n := fun _ _ _ => rfl
  letI WA : Module A (Wt (N →ₗ[B] I) M) :=
    { smul := fun a w => ((actH a (w : (N →ₗ[B] I) × M).1 + D a (w : (N →ₗ[B] I) × M).2,
        a • (w : (N →ₗ[B] I) × M).2) : (N →ₗ[B] I) × M)
      one_smul := by
        rintro ⟨h, m⟩
        refine Prod.ext ?_ (one_smul A m)
        ext n
        show actH 1 h n + D 1 m n = h n
        rw [actH_apply, D_apply, dbar_one, add_zero, ← Algebra.TensorProduct.one_def, one_smul]
      mul_smul := by
        rintro a a' ⟨h, m⟩
        refine Prod.ext ?_ (mul_smul a a' m)
        ext n
        show actH (a * a') h n + D (a * a') m n =
          actH a (actH a' h + D a' m) n + D a (a' • m) n
        rw [actH_apply, actH_apply, D_apply, D_apply, LinearMap.add_apply, actH_apply, D_apply,
          dbar_mul, tmA, tmul_mul1, mul_smul, smul_add]
        abel
      smul_zero := by
        intro a
        refine Prod.ext ?_ (smul_zero a)
        ext n
        show actH a 0 n + D a 0 n = 0
        rw [actH_apply, D_apply, TensorProduct.zero_tmul, dbar_zero, LinearMap.zero_apply,
          smul_zero, add_zero]
      smul_add := by
        rintro a ⟨h, m⟩ ⟨h', m'⟩
        refine Prod.ext ?_ (smul_add a m m')
        ext n
        show actH a (h + h') n + D a (m + m') n = (actH a h n + D a m n) + (actH a h' n + D a m' n)
        rw [actH_apply, actH_apply, actH_apply, D_apply, D_apply, D_apply, LinearMap.add_apply,
          smul_add, TensorProduct.add_tmul, dbar_add]
        abel
      add_smul := by
        rintro a a' ⟨h, m⟩
        refine Prod.ext ?_ (add_smul a a' m)
        ext n
        show actH (a + a') h n + D (a + a') m n = (actH a h n + D a m n) + (actH a' h n + D a' m n)
        rw [actH_apply, actH_apply, actH_apply, D_apply, D_apply, D_apply, TensorProduct.add_tmul,
          add_smul, dbar_addA]
        abel
      zero_smul := by
        rintro ⟨h, m⟩
        refine Prod.ext ?_ (zero_smul A m)
        ext n
        show actH 0 h n + D 0 m n = 0
        have h0 : dbar 0 (m ⊗ₜ[k] n) = 0 := by
          have := dbar_addA 0 0 (m ⊗ₜ[k] n)
          rw [add_zero] at this
          exact left_eq_add.mp this
        rw [actH_apply, D_apply, h0, TensorProduct.zero_tmul, zero_smul, add_zero] }
  let sndA : Wt (N →ₗ[B] I) M →ₗ[A] M :=
    { toFun := fun w => (w : (N →ₗ[B] I) × M).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let α₁ : LinearMap.ker sndA →+ (N →ₗ[B] I) :=
    { toFun := fun x => ((x : Wt (N →ₗ[B] I) M) : (N →ₗ[B] I) × M).1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcomp₁ : ∀ (a : A) (x : LinearMap.ker sndA) (n : N),
      α₁ (a • x) n = (a ⊗ₜ[k] (1 : B)) • α₁ x n := by
    intro a x n
    have hx : ((x : Wt (N →ₗ[B] I) M) : (N →ₗ[B] I) × M).2 = 0 := x.2
    show actH a ((x : Wt (N →ₗ[B] I) M) : (N →ₗ[B] I) × M).1 n +
      D a ((x : Wt (N →ₗ[B] I) M) : (N →ₗ[B] I) × M).2 n = _
    rw [hx, D_apply, TensorProduct.zero_tmul, dbar_zero, add_zero, actH_apply]
    rfl
  obtain ⟨β, hβc, hβf⟩ := hHom (LinearMap.ker sndA) (Wt (N →ₗ[B] I) M) (LinearMap.ker sndA).subtype
    Subtype.val_injective α₁ hcomp₁
  have hβ0 : ∀ h : N →ₗ[B] I, β (Wt.mk (h) (0)) = h := by
    intro h
    exact hβf ⟨Wt.mk h 0, rfl⟩
  let ψ : M → (N →ₗ[B] I) := fun m => β (Wt.mk (0) (m))
  have ψ_add : ∀ m m', ψ (m + m') = ψ m + ψ m' := by
    intro m m'
    show β (Wt.mk (0) (m + m')) =
      β (Wt.mk (0) (m)) +
        β (Wt.mk (0) (m'))
    rw [← map_add, Wt.mk_add, add_zero]
  have key : ∀ (a : A) (m : M) (n : N),
      dbar a (m ⊗ₜ[k] n) + ψ (a • m) n = (a ⊗ₜ[k] (1 : B)) • ψ m n := by
    intro a m n
    have h1 := hβc a (Wt.mk (0) (m)) n
    have e : (a • (Wt.mk (0) (m))) =
        (Wt.mk (D a m) (0)) +
          (Wt.mk (0) (a • m)) := by
      rw [Wt.mk_add]
      show Wt.mk (actH a 0 + D a m) (a • m) = Wt.mk (D a m + 0) (0 + a • m)
      have : actH a 0 = 0 := by
        ext n
        rw [actH_apply, LinearMap.zero_apply, smul_zero]
      rw [this, zero_add, add_zero, zero_add]
    rw [e, map_add, hβ0, LinearMap.add_apply] at h1
    rw [← D_apply]
    exact h1
  have balanced : ∀ (c : k) (m : M) (n : N), ψ (c • m) n = ψ m (c • n) := by
    intro c m n
    have h1 := key (algebraMap k A c) m n
    rw [dbar_alg, zero_add, algebraMap_smul] at h1
    rw [h1, ← algebraMap_smul B c n, (ψ m).map_smul, smulBI, tmul_alg]
  let ψ' : M →+ N →+ I := AddMonoidHom.mk' (fun m => (ψ m).toAddMonoidHom) (fun m m' => by
    ext n
    simp only [AddMonoidHom.add_apply, LinearMap.toAddMonoidHom_coe]
    rw [ψ_add, LinearMap.add_apply])
  let ψt : M ⊗[k] N →+ I := TensorProduct.liftAddHom ψ' balanced
  have ψt_tmul : ∀ m n, ψt (m ⊗ₜ[k] n) = ψ m n := fun _ _ => rfl
  have ψt_A : ∀ (a : A) (x : M ⊗[k] N),
      dbar a x + ψt ((a ⊗ₜ[k] (1 : B)) • x) = (a ⊗ₜ[k] (1 : B)) • ψt x := by
    intro a x
    induction x using TensorProduct.induction_on with
    | zero => rw [dbar_zero, smul_zero, map_zero, smul_zero, add_zero]
    | tmul m n => rw [tmA, ψt_tmul, ψt_tmul, key]
    | add x y hx hy =>
      rw [dbar_add, smul_add, map_add, map_add, smul_add, ← hx, ← hy]
      abel
  have ψt_B : ∀ (b : B) (x : M ⊗[k] N),
      ψt (((1 : A) ⊗ₜ[k] b) • x) = ((1 : A) ⊗ₜ[k] b) • ψt x := by
    intro b x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul m n => rw [← tmB, ψt_tmul, ψt_tmul, (ψ m).map_smul, smulBI]
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  let Γ : Z → I := fun z => γ0 z + ψt (g z)
  have Γ_add : ∀ z z', Γ (z + z') = Γ z + Γ z' := by
    intro z z'
    simp only [Γ, map_add]
    abel
  have Γ_A : ∀ (a : A) (z : Z), Γ ((a ⊗ₜ[k] (1 : B)) • z) = (a ⊗ₜ[k] (1 : B)) • Γ z := by
    intro a z
    simp only [Γ]
    rw [map_smul g, smul_add, ← ψt_A, dbar_spec]
    simp only [δ]
    abel
  have Γ_B : ∀ (b : B) (z : Z), Γ (((1 : A) ⊗ₜ[k] b) • z) = ((1 : A) ⊗ₜ[k] b) • Γ z := by
    intro b z
    simp only [Γ]
    rw [map_smul g, hγ0B, ψt_B, smul_add]
  have Γ_smul : ∀ (t : A ⊗[k] B) (z : Z), Γ (t • z) = t • Γ z := by
    intro t z
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [zero_smul, zero_smul]
      simp only [Γ, map_zero, add_zero]
    | tmul a b => rw [tmul_split, mul_smul, mul_smul, Γ_A, Γ_B]
    | add t t' ht ht' => rw [add_smul, add_smul, Γ_add, ht, ht']
  let γ : Z →ₗ[A ⊗[k] B] I :=
    { toFun := Γ
      map_add' := Γ_add
      map_smul' := Γ_smul }
  refine ⟨γ, ?_⟩
  ext y
  show γ0 (f y) + ψt (g (f y)) = α y
  rw [hγ0f, hgf, map_zero, add_zero]

end OMA.X295419

theorem OMA.solution : type_of% @OMA.S_mo_295419.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k A B _ _ _ _ _ I _ _ M N _ _ _ _ _ _ _ _ _ hMN
    exact OMA.X295419.pure k A B I M N hMN
  · intro R I X X' _ _ _ _ _ _ _ h hX'
    exact OMA.X295419.summand R I X X' h hX'
  · intro R I X₁ X₂ X₃ _ _ _ _ _ _ _ _ _ i p hi hp hip h1 h3
    exact OMA.X295419.extension R I X₁ X₂ X₃ i p hi hp hip h1 h3
  · intro R I X _ _ _ _ _ m F h0 htop hmono hstep
    exact OMA.X295419.filtration R I X m F h0 htop hmono hstep
  · intro k A B _ _ _ _ _ I X _ _ _ _ m F hInj hHom h0 htop hmono hfac
    apply OMA.X295419.filtration _ I X m F h0 htop hmono
    intro r
    obtain ⟨M, N, _, _, _, _, _, _, _, _, _, hMN, hds⟩ := hfac r
    exact OMA.X295419.summand _ I _ _ hds (OMA.X295419.pure k A B I M N hMN hInj (hHom N))
