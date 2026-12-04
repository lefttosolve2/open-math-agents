import OMAStatements.S_mo_27360
open OMA.S_mo_27360
open CategoryTheory
universe u

private lemma d_apply {A : Type u} [CommRing A] {N : ModuleCat.{u} A}
    (I : InjectiveResolution N) (i j k : ℕ) (x : I.cocomplex.X i) :
    (I.cocomplex.d j k).hom ((I.cocomplex.d i j).hom x) = 0 := by
  have h := I.cocomplex.d_comp_d i j k
  exact congrArg (fun f : I.cocomplex.X i ⟶ I.cocomplex.X k => f.hom x) h

private lemma cycle_iff {A : Type u} [CommRing A] {M N : ModuleCat.{u} A}
    (I : InjectiveResolution N) (n : ℕ) (f : M ⟶ I.cocomplex.X n) :
    f ∈ cycles M I n ↔ ∀ x : M, (I.cocomplex.d n (n+1)).hom (f.hom x) = 0 := by
  constructor
  · intro h x
    exact congrArg (fun g : M ⟶ I.cocomplex.X (n+1) => g.hom x)
      (LinearMap.mem_ker.mp h)
  · intro h
    apply LinearMap.mem_ker.mpr
    apply ModuleCat.hom_ext
    exact LinearMap.ext h

private lemma finite_zero {A : Type u} [CommRing A] [IsNoetherianRing A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] [Module.Finite A N]
    (I : InjectiveResolution N) :
    Module.Finite A (cycles M I 0 ⧸ boundaries M I 0) := by
  let j : N ⟶ I.cocomplex.X 0 := I.ι.f 0
  have hj : Function.Injective j.hom :=
    (ModuleCat.mono_iff_injective (I.ι.f 0)).mp inferInstance
  have hex := (ShortComplex.moduleCat_exact_iff _).mp I.exact₀
  change ∀ y : I.cocomplex.X 0, (I.cocomplex.d 0 1).hom y = 0 →
    ∃ x : N, j.hom x = y at hex
  let l : (M →ₗ[A] N) →ₗ[A] (M ⟶ I.cocomplex.X 0) :=
    { toFun := fun f => ModuleCat.ofHom (j.hom.comp f)
      map_add' := by
        intro f g
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun x => j.hom.map_add (f x) (g x)
      map_smul' := by
        intro a f
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun x => j.hom.map_smul a (f x) }
  have hl (f : M →ₗ[A] N) : l f ∈ cycles M I 0 := by
    apply (cycle_iff I 0 _).mpr
    intro x
    have h : j ≫ I.cocomplex.d 0 1 = 0 :=
      (fun (S : ShortComplex (ModuleCat.{u} A)) (_ : S.Exact) => S.zero) _ I.exact₀
    exact congrArg (fun g : N ⟶ I.cocomplex.X 1 => g.hom (f x)) h
  let L := l.codRestrict (cycles M I 0) hl
  have hL : Function.Surjective L := by
    intro g
    have hg := (cycle_iff I 0 g.val).mp g.property
    choose v hv using fun x : M => hex (g.val.hom x) (hg x)
    change ∀ x, j.hom (v x) = g.val.hom x at hv
    let f : M →ₗ[A] N :=
      { toFun := v
        map_add' := by
          intro x y
          apply hj
          simp only [map_add, hv]
        map_smul' := by
          intro a x
          apply hj
          change j.hom (v (a • x)) = j.hom (a • v x)
          simp only [map_smul, hv] }
    refine ⟨f, Subtype.ext (ModuleCat.hom_ext (LinearMap.ext ?_))⟩
    exact hv
  have : Module.Finite A (cycles M I 0) := Module.Finite.of_surjective L hL
  exact Module.Finite.of_surjective _ (Submodule.mkQ_surjective (boundaries M I 0))

private lemma factor_linear {A : Type u} [CommRing A]
    {X Y Z : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z]
    (p : X →ₗ[A] Y) (f : X →ₗ[A] Z) (hp : Function.Surjective p)
    (h : p.ker ≤ f.ker) :
    ∃ q : Y →ₗ[A] Z, ∀ x, q (p x) = f x := by
  let e := p.quotKerEquivOfSurjective hp
  refine ⟨(p.ker.liftQ f h).comp e.symm.toLinearMap, ?_⟩
  intro x
  have he : e (p.ker.mkQ x) = p x := rfl
  change p.ker.liftQ f h (e.symm (p x)) = f x
  rw [← he, e.symm_apply_apply]
  rfl

private lemma extend_injective {A : Type u} [CommRing A]
    {P M N : ModuleCat.{u} A} (I : InjectiveResolution N) (n : ℕ)
    (p : P →ₗ[A] M) (g : ModuleCat.of A p.ker ⟶ I.cocomplex.X n) :
    ∃ e : P ⟶ I.cocomplex.X n, ∀ x : p.ker, e.hom x = g.hom x := by
  have := I.injective n
  let j : ModuleCat.of A p.ker ⟶ P := ModuleCat.ofHom p.ker.subtype
  have : Mono j := (ModuleCat.mono_iff_injective j).mpr Subtype.val_injective
  obtain ⟨e, he⟩ := Injective.factors g j
  exact ⟨e, fun x => congrArg (fun f : ModuleCat.of A p.ker ⟶ I.cocomplex.X n => f.hom x) he⟩

private lemma finite_of_kernel {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X Y Z : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z] [Module.Finite A Y]
    (f : X →ₗ[A] Y) (g : X →ₗ[A] Z)
    (hg : Function.Surjective g) (h : f.ker ≤ g.ker) : Module.Finite A Z := by
  have hf : Function.Surjective f.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hk : f.rangeRestrict.ker ≤ g.ker := by
    intro x hx
    apply h
    have he := LinearMap.mem_ker.mp hx
    exact LinearMap.mem_ker.mpr (congrArg Subtype.val he)
  obtain ⟨q, hq⟩ := factor_linear f.rangeRestrict g hf hk
  exact Module.Finite.of_surjective q fun z => by
    obtain ⟨x, rfl⟩ := hg z
    exact ⟨f.rangeRestrict x, hq x⟩

private lemma lift_free {A : Type u} [CommRing A] {Y Z : ModuleCat.{u} A}
    {k : ℕ} (d : Y ⟶ Z) (f : ModuleCat.of A (Fin k →₀ A) ⟶ Z)
    (hf : ∀ x : Fin k →₀ A, ∃ y : Y, d.hom y = f.hom x) :
    ∃ g : ModuleCat.of A (Fin k →₀ A) ⟶ Y, g ≫ d = f := by
  choose v hv using fun i : Fin k => hf (Finsupp.single i 1)
  refine ⟨ModuleCat.ofHom (Finsupp.linearCombination A v), ?_⟩
  apply ModuleCat.hom_ext
  apply (Finsupp.basisSingleOne (R := A) (ι := Fin k)).ext
  intro i
  change d.hom (Finsupp.linearCombination A v (Finsupp.single i 1)) =
    f.hom (Finsupp.single i 1)
  rw [Finsupp.linearCombination_single, one_smul]
  exact hv i

set_option maxHeartbeats 800000 in
private lemma finite_succ {A : Type u} [CommRing A] [IsNoetherianRing A]
    (M N : ModuleCat.{u} A) [Module.Finite A M]
    (I : InjectiveResolution N) (n : ℕ)
    (ih : ∀ (K : ModuleCat.{u} A) [Module.Finite A K],
      Module.Finite A (cycles K I n ⧸ boundaries K I n)) :
    Module.Finite A (cycles M I (n+1) ⧸ boundaries M I (n+1)) := by
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let P := ModuleCat.of A (Fin k →₀ A)
  let p : P →ₗ[A] M := Finsupp.linearCombination A s
  have hp : Function.Surjective p := by
    apply LinearMap.range_eq_top.mp
    change (Finsupp.linearCombination A s).range = ⊤
    rw [Finsupp.range_linearCombination, hs]
  let K := ModuleCat.of A p.ker
  have : Module.Finite A P := by
    change Module.Finite A (Fin k →₀ A)
    infer_instance
  have : Module.Finite A K := by
    change Module.Finite A p.ker
    infer_instance
  have := ih K
  let ep : P ⟶ M := ModuleCat.ofHom p
  let j : K ⟶ P := ModuleCat.ofHom p.ker.subtype
  let C := (cycles M I (n+1)) × (P ⟶ I.cocomplex.X n)
  let fst : C →ₗ[A] cycles M I (n+1) := LinearMap.fst A _ _
  let snd : C →ₗ[A] (P ⟶ I.cocomplex.X n) := LinearMap.snd A _ _
  let rel : C →ₗ[A] (P ⟶ I.cocomplex.X (n+1)) :=
    (differential P I n (n+1)).comp snd -
      (Linear.leftComp A (I.cocomplex.X (n+1)) ep).comp
        ((cycles M I (n+1)).subtype.comp fst)
  let R := rel.ker
  have hrel (r : R) : r.val.2 ≫ I.cocomplex.d n (n+1) = ep ≫ r.val.1.val :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp r.property)
  have heval (r : R) (x : P) :
      (I.cocomplex.d n (n+1)).hom (r.val.2.hom x) =
        r.val.1.val.hom (p x) :=
    congrArg (fun h : P ⟶ I.cocomplex.X (n+1) => h.hom x) (hrel r)
  let restrict : R →ₗ[A] (K ⟶ I.cocomplex.X n) :=
    (Linear.leftComp A (I.cocomplex.X n) j).comp (snd.comp R.subtype)
  have hrestrict (r : R) : restrict r ∈ cycles K I n := by
    apply (cycle_iff I n _).mpr
    intro x
    change (I.cocomplex.d n (n+1)).hom (r.val.2.hom (x : P)) = 0
    rw [heval, LinearMap.mem_ker.mp x.property, map_zero]
  let a := (boundaries K I n).mkQ.comp ((restrict).codRestrict (cycles K I n) hrestrict)
  let b := (boundaries M I (n+1)).mkQ.comp (fst.comp R.subtype)
  apply finite_of_kernel a b
  · intro y
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (boundaries M I (n+1)) y
    have hex := (ShortComplex.moduleCat_exact_iff _).mp (I.exact_succ n)
    change ∀ y : I.cocomplex.X (n+1), (I.cocomplex.d (n+1) (n+2)).hom y = 0 →
      ∃ x : I.cocomplex.X n, (I.cocomplex.d n (n+1)).hom x = y at hex
    have hlift (x : P) : ∃ z : I.cocomplex.X n,
        (I.cocomplex.d n (n+1)).hom z = (ep ≫ f.val).hom x :=
      hex _ ((cycle_iff I (n+1) f.val).mp f.property (p x))
    obtain ⟨g, hg⟩ := lift_free (I.cocomplex.d n (n+1)) (ep ≫ f.val) hlift
    have hr : (f, g) ∈ R := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hg)
    exact ⟨⟨(f, g), hr⟩, rfl⟩
  · intro r hr
    have hz : (restrict.codRestrict (cycles K I n) hrestrict) r ∈
        boundaries K I n :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hr)
    change restrict r ∈ LinearMap.range (differential K I (n-1) n) at hz
    obtain ⟨g, hg⟩ := hz
    obtain ⟨e, he⟩ := extend_injective I (n-1) p g
    let l : P →ₗ[A] I.cocomplex.X n :=
      r.val.2.hom - (I.cocomplex.d (n-1) n).hom.comp e.hom
    have hl : p.ker ≤ l.ker := by
      intro x hx
      apply LinearMap.mem_ker.mpr
      have hh := congrArg (fun h : K ⟶ I.cocomplex.X n => h.hom ⟨x, hx⟩) hg
      change (I.cocomplex.d (n-1) n).hom (g.hom ⟨x, hx⟩) = r.val.2.hom x at hh
      have he' := congrArg (I.cocomplex.d (n-1) n).hom (he ⟨x, hx⟩)
      exact sub_eq_zero.mpr (he'.trans hh).symm
    obtain ⟨q, hq⟩ := factor_linear p l hp hl
    apply LinearMap.mem_ker.mpr
    change Submodule.Quotient.mk r.val.1 = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change r.val.1.val ∈ LinearMap.range (differential M I n (n+1))
    refine ⟨ModuleCat.ofHom q, ModuleCat.hom_ext (LinearMap.ext ?_)⟩
    intro y
    obtain ⟨x, rfl⟩ := hp y
    change (I.cocomplex.d n (n+1)).hom (q (p x)) = r.val.1.val.hom (p x)
    rw [hq]
    change (I.cocomplex.d n (n+1)).hom
      (r.val.2.hom x - (I.cocomplex.d (n-1) n).hom (e.hom x)) = _
    rw [map_sub, d_apply, sub_zero, heval]

theorem OMA.solution : type_of% @OMA.S_mo_27360.main := by
  intro A _ _ M N _ _ I n
  induction n generalizing M with
  | zero => exact finite_zero M N I
  | succ n ih => exact finite_succ M N I n ih
