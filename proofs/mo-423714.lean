import OMAStatements.S_mo_423714

open OMA.S_mo_423714
open TensorProduct
open scoped TensorProduct OMA.S_mo_423714

namespace OMA.AffineBundles

noncomputable section

variable {A W L : Type*} [CommRing A] [Algebra ℂ A]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]
  (e : A →ₐ[ℂ] ℂ) (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
  (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)

private lemma diag_tmul (x : L) (a : A) (w : W) :
    diagonal d s x (a ⊗ₜ[ℂ] w) = d x a ⊗ₜ[ℂ] w + a ⊗ₜ[ℂ] s x w := by
  simp [diagonal]

private lemma fiber_tmul (a : A) (w : W) :
    fiber e (a ⊗ₜ[ℂ] w) = e a • w := by
  simp [fiber]

private lemma diag_flat (x y : L) :
    diagonal d s ⁅x, y⁆ = ⁅diagonal d s x, diagonal d s y⁆ := by
  apply TensorProduct.ext'
  intro a w
  have hd : d ⁅x, y⁆ a = d x (d y a) - d y (d x a) := by
    rw [d.map_lie]
    rfl
  have hs : s ⁅x, y⁆ w = s x (s y w) - s y (s x w) := by
    rw [s.map_lie]
    rfl
  change diagonal d s ⁅x, y⁆ (a ⊗ₜ[ℂ] w) =
    diagonal d s x (diagonal d s y (a ⊗ₜ[ℂ] w)) -
      diagonal d s y (diagonal d s x (a ⊗ₜ[ℂ] w))
  simp only [diag_tmul, map_add, hd, hs, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private lemma diag_leibniz (x : L) (a : A) (v : Bundle A W) :
    diagonal d s x (a • v) = d x a • v + a • diagonal d s x v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v u hv hu => simp only [smul_add, map_add, hv, hu]; abel
  | tmul b w =>
    change diagonal d s x ((a * b) ⊗ₜ[ℂ] w) =
      (d x a * b) ⊗ₜ[ℂ] w + a • diagonal d s x (b ⊗ₜ[ℂ] w)
    rw [diag_tmul, diag_tmul, Derivation.leibniz, smul_add]
    change (a * d x b + b * d x a) ⊗ₜ[ℂ] w + (a * b) ⊗ₜ[ℂ] s x w =
      (d x a * b) ⊗ₜ[ℂ] w + ((a * d x b) ⊗ₜ[ℂ] w + (a * b) ⊗ₜ[ℂ] s x w)
    rw [TensorProduct.add_tmul, mul_comm b (d x a)]
    abel

private lemma diag_fiber (hd : ∀ x a, e (d x a) = 0) (x : L) (v : Bundle A W) :
    fiber e (diagonal d s x v) = s x (fiber e v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v u hv hu => simp only [map_add, hv, hu]
  | tmul a w => simp [diag_tmul, fiber_tmul, hd]

private lemma twist_flat_iff (b : L →ₗ[ℂ] Module.End A (Bundle A W)) (x y : L) :
    twisted d s b ⁅x, y⁆ = ⁅twisted d s b x, twisted d s b y⁆ ↔
      forget (b ⁅x, y⁆) =
        ⁅diagonal d s x, forget (b y)⁆ + ⁅forget (b x), diagonal d s y⁆ +
          ⁅forget (b x), forget (b y)⁆ := by
  have expand (a b c f : Module.End ℂ (Bundle A W)) :
      ⁅a + b, c + f⁆ = ⁅a, c⁆ + (⁅a, f⁆ + ⁅b, c⁆ + ⁅b, f⁆) := by
    apply LinearMap.ext
    intro v
    change (a + b) ((c + f) v) - (c + f) ((a + b) v) =
      (a (c v) - c (a v)) + ((a (f v) - f (a v)) + (b (c v) - c (b v)) +
        (b (f v) - f (b v)))
    simp only [LinearMap.add_apply, map_add]
    abel
  unfold twisted
  rw [diag_flat, expand]
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h v
    simp only [LinearMap.add_apply] at hv ⊢
    exact add_left_cancel hv
  · exact fun h => congrArg (fun f => ⁅diagonal d s x, diagonal d s y⁆ + f) h

private def fromCocycle (hd : ∀ x a, e (d x a) = 0)
    (b : Cocycles e d s) : Action e d s where
  rep :=
    { toFun := twisted d s b.oneForm
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro v
        simp only [twisted, forget, map_add, LinearMap.add_apply,
          LinearMap.restrictScalars_apply]
        abel
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro v
        simp only [twisted, forget, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.restrictScalars_apply, RingHom.id_apply, smul_add]
      map_lie' := by
        intro x y
        exact (twist_flat_iff d s b.oneForm x y).2 (b.flat x y) }
  leibniz := by
    intro x a v
    change twisted d s b.oneForm x (a • v) = d x a • v + a • twisted d s b.oneForm x v
    simp only [twisted, forget, LinearMap.add_apply, LinearMap.restrictScalars_apply,
      diag_leibniz, map_smul, smul_add]
    abel
  reduction := by
    intro x v
    change fiber e (twisted d s b.oneForm x v) = _
    simp [twisted, forget, diag_fiber e d s hd, b.vanishes]

private def difference (p : Action e d s) (x : L) : Module.End A (Bundle A W) where
  toFun v := p.rep x v - diagonal d s x v
  map_add' v u := by simp only [map_add]; abel
  map_smul' a v := by
    simp only [RingHom.id_apply, p.leibniz, diag_leibniz, smul_sub]
    abel

private def differenceLinear (p : Action e d s) : L →ₗ[ℂ] Module.End A (Bundle A W) where
  toFun := difference e d s p
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change p.rep (x + y) v - diagonal d s (x + y) v =
      (p.rep x v - diagonal d s x v) + (p.rep y v - diagonal d s y v)
    simp only [map_add, LinearMap.add_apply]
    abel
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    change p.rep (c • x) v - diagonal d s (c • x) v =
      c • (p.rep x v - diagonal d s x v)
    simp [map_smul, smul_sub]

private lemma twist_difference (p : Action e d s) (x : L) :
    twisted d s (differenceLinear e d s p) x = p.rep x := by
  apply LinearMap.ext
  intro v
  change diagonal d s x v + (p.rep x v - diagonal d s x v) = _
  abel

private def toCocycle (hd : ∀ x a, e (d x a) = 0) (p : Action e d s) :
    Cocycles e d s where
  oneForm := differenceLinear e d s p
  vanishes := by
    intro x v
    change fiber e (p.rep x v - diagonal d s x v) = 0
    rw [map_sub, p.reduction, diag_fiber e d s hd, sub_self]
  flat := by
    intro x y
    apply (twist_flat_iff d s (differenceLinear e d s p) x y).1
    simpa only [twist_difference] using p.rep.map_lie x y

private lemma cocycles_ext {b c : Cocycles e d s} (h : b.oneForm = c.oneForm) : b = c := by
  cases b
  cases c
  cases h
  rfl

private lemma action_ext {b c : Action e d s} (h : b.rep = c.rep) : b = c := by
  cases b
  cases c
  cases h
  rfl

private def correspondence (hd : ∀ x a, e (d x a) = 0) :
    Cocycles e d s ≃ Action e d s where
  toFun := fromCocycle e d s hd
  invFun := toCocycle e d s hd
  left_inv b := by
    apply cocycles_ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro v
    change diagonal d s x v + b.oneForm x v - diagonal d s x v = b.oneForm x v
    abel
  right_inv p := by
    apply action_ext
    apply LieHom.ext
    intro x
    exact twist_difference e d s p x

private lemma gauge_iff (hd : ∀ x a, e (d x a) = 0) (b c : Cocycles e d s) :
    Isomorphic (correspondence e d s hd b) (correspondence e d s hd c) ↔ Gauge b c := by
  constructor
  · rintro ⟨g, h⟩
    refine ⟨g, fun x v => ?_⟩
    have h₀ := h x v
    change g (diagonal d s x v + b.oneForm x v) =
      diagonal d s x (g v) + c.oneForm x (g v) at h₀
    rw [map_add] at h₀
    exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans h₀)
  · rintro ⟨g, h⟩
    refine ⟨g, fun x v => ?_⟩
    change g (diagonal d s x v + b.oneForm x v) =
      diagonal d s x (g v) + c.oneForm x (g v)
    rw [map_add, add_comm (g (diagonal d s x v))]
    exact sub_eq_sub_iff_add_eq_add.mp (h x v)

omit [LieRing L] [LieAlgebra ℂ L] in
private lemma columns_iff {M N ι : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N]
    (B : Module.Basis ι ℂ M) (p : L → Module.End ℂ M) (q : L → Module.End ℂ N) :
    (∃ g : M ≃ₗ[ℂ] N, ∀ x v, g (p x v) = q x (g v)) ↔ ColumnCriterion B p q := by
  classical
  have column (g : M ≃ₗ[ℂ] N) (v : M) :
      g v = (B.repr v).sum (fun j a => a • g (B j)) := by
    conv_lhs => rw [← B.linearCombination_repr v, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, map_sum, map_smul]
  constructor
  · rintro ⟨g, hg⟩
    let C := B.map g
    refine ⟨fun i => C i, C.linearIndependent, C.span_eq, fun x i => ?_⟩
    change q x (g (B i)) = (B.repr (p x (B i))).sum (fun j a => a • g (B j))
    rw [← hg, column]
  · rintro ⟨u, hu, hs, hcol⟩
    let C : Module.Basis ι ℂ N := Module.Basis.mk hu hs.ge
    let g := B.repr.trans C.repr.symm
    have hgi (i : ι) : g (B i) = u i := by
      change C.repr.symm (B.repr (B i)) = u i
      rw [B.repr_self, C.repr_symm_single, one_smul]
      exact Module.Basis.mk_apply hu hs.ge i
    refine ⟨g, fun x v => ?_⟩
    have hmaps : g.toLinearMap.comp (p x) = (q x).comp g.toLinearMap := by
      apply B.ext
      intro i
      change g (p x (B i)) = q x (g (B i))
      rw [column, hgi, hcol]
      simp only [hgi]
    exact DFunLike.congr_fun hmaps v

private lemma fiber_smul (a : A) (v : Bundle A W) :
    fiber e (a • v) = e a • fiber e v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp [smul_add, hp, hq]
  | tmul b w =>
    change fiber e ((a * b) ⊗ₜ[ℂ] w) = e a • fiber e (b ⊗ₜ[ℂ] w)
    simp [fiber_tmul, mul_smul]

private lemma bundle_fiber : PresentsFiber e (fiber (W := W) e) := by
  refine ⟨fun w => ⟨1 ⊗ₜ[ℂ] w, by simp [fiber_tmul]⟩, fiber_smul e, fun v => ?_⟩
  let I := RingHom.ker e.toRingHom
  let J : Submodule A (Bundle A W) := I • ⊤
  have hdiff (u : Bundle A W) : u - (1 ⊗ₜ[ℂ] fiber e u) ∈ J := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      have h : (a + b) - (1 ⊗ₜ[ℂ] fiber e (a + b)) =
          (a - (1 ⊗ₜ[ℂ] fiber e a)) + (b - (1 ⊗ₜ[ℂ] fiber e b)) := by
        rw [map_add, TensorProduct.tmul_add]
        abel
      rw [h]
      exact J.add_mem ha hb
    | tmul a w =>
      have hI : a - algebraMap ℂ A (e a) ∈ I := by
        change e (a - algebraMap ℂ A (e a)) = 0
        simp
      have h : (a - algebraMap ℂ A (e a)) • (1 ⊗ₜ[ℂ] w) ∈ J :=
        Submodule.smul_mem_smul hI Submodule.mem_top
      change ((a - algebraMap ℂ A (e a)) * 1) ⊗ₜ[ℂ] w ∈ J at h
      rw [mul_one, TensorProduct.sub_tmul] at h
      have hs : algebraMap ℂ A (e a) ⊗ₜ[ℂ] w = 1 ⊗ₜ[ℂ] (e a • w) := by
        rw [← TensorProduct.smul_tmul]
        simp [Algebra.smul_def]
      rwa [hs, ← fiber_tmul e] at h
  constructor
  · intro h
    change v ∈ J
    simpa [h] using hdiff v
  · intro h
    refine Submodule.smul_induction_on h (fun a ha u _ => ?_) (fun u v hu hv => ?_)
    · change e a = 0 at ha
      simp [fiber_smul, ha]
    · simp [hu, hv]

omit [Algebra ℂ A] in
private lemma coordinate_mem {M : Type*} [AddCommGroup M] [Module A M]
    (I : Ideal A) (f : M →ₗ[A] A) {v : M}
    (hv : v ∈ I • (⊤ : Submodule A M)) : f v ∈ I := by
  have h : f v ∈ (I • (⊤ : Submodule A M)).map f := ⟨v, hv, rfl⟩
  rw [Submodule.map_smul''] at h
  exact (Submodule.smul_mono le_rfl (show (⊤ : Submodule A M).map f ≤ ⊤ from le_top)) h
    |> fun h' => by simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using h'

private lemma free_frame {M : Type*} [AddCommGroup M] [Module A M] [Module ℂ M]
    [IsScalarTower ℂ A M] [Module.Free A M]
    (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q) :
    ∃ t : M ≃ₗ[A] Bundle A W, ∀ m, fiber e (t m) = q m := by
  classical
  let b := Module.Free.chooseBasis A M
  let ι := Module.Free.ChooseBasisIndex A M
  let red : (ι →₀ A) →ₗ[ℂ] (ι →₀ ℂ) := Finsupp.mapRange.linearMap e.toLinearMap
  let lift : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ A) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap ℂ A)
  let Q : (ι →₀ ℂ) →ₗ[ℂ] W :=
    Finsupp.lsum ℂ (fun i => LinearMap.id.smulRight (q (b i)))
  have single_eval (i : ι) (c : ℂ) : Q (Finsupp.single i c) = c • q (b i) := by
    simp [Q, Finsupp.lsum_single]
  have red_eval (v : ι →₀ A) : Q (red v) = q (b.repr.symm v) := by
    induction v using Finsupp.induction with
    | zero => simp
    | single_add i a v _ _ hv =>
      rw [map_add, map_add, map_add, map_add, hv]
      rw [show red (Finsupp.single i a) = Finsupp.single i (e a) by
        simp [red, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]]
      rw [single_eval, Module.Basis.repr_symm_single, hq.2.1]
  have red_lift (v : ι →₀ ℂ) : red (lift v) = v := by
    ext i
    change e (algebraMap ℂ A (v i)) = v i
    exact e.commutes (v i)
  have qinj : Function.Injective Q := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hz : q (b.repr.symm (lift v)) = 0 := by
      rw [← red_eval, red_lift, hv]
    have hvI := (hq.2.2 _).mp hz
    ext i
    have hi := coordinate_mem (RingHom.ker e.toRingHom) (b.coord i) hvI
    change e (b.repr (b.repr.symm (lift v)) i) = 0 at hi
    rw [LinearEquiv.apply_symm_apply] at hi
    change e (algebraMap ℂ A (v i)) = 0 at hi
    simpa using hi
  have qsurj : Function.Surjective Q := by
    intro w
    obtain ⟨m, hm⟩ := hq.1 w
    exact ⟨red (b.repr m), by rw [red_eval, LinearEquiv.symm_apply_apply, hm]⟩
  let bW : Module.Basis ι ℂ W :=
    Finsupp.basisSingleOne.map (LinearEquiv.ofBijective Q ⟨qinj, qsurj⟩)
  have bw (i : ι) : bW i = q (b i) := by
    change Q (Finsupp.single i 1) = _
    rw [single_eval, one_smul]
  let t := b.repr.trans (bW.baseChange A).repr.symm
  refine ⟨t, fun m => ?_⟩
  have h (v : ι →₀ A) : fiber e (t (b.repr.symm v)) = q (b.repr.symm v) := by
    induction v using Finsupp.induction with
    | zero => simp
    | single_add i a v _ _ hv =>
      rw [map_add, map_add, map_add, map_add, hv]
      rw [Module.Basis.repr_symm_single, map_smul, fiber_smul e, hq.2.1]
      have hti : t (b i) = 1 ⊗ₜ[ℂ] bW i := by
        change (bW.baseChange A).repr.symm (b.repr (b i)) = _
        rw [Module.Basis.repr_self, Module.Basis.repr_symm_single, one_smul,
          Module.Basis.baseChange_apply]
      rw [hti, fiber_tmul, map_one, one_smul, bw]
  simpa only [LinearEquiv.symm_apply_apply] using h (b.repr m)

private lemma classify_free {M : Type*} [AddCommGroup M] [Module A M] [Module ℂ M]
    [IsScalarTower ℂ A M] [Module.Free A M] (q : M →ₗ[ℂ] W)
    (hd : ∀ x a, e (d x a) = 0) (hq : PresentsFiber e q)
    (p : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hl : ∀ x a m, p x (a • m) = d x a • m + a • p x m)
    (hr : ∀ x m, q (p x m) = s x (q m)) :
    ∃ (t : M ≃ₗ[A] Bundle A W) (b : Cocycles e d s),
      (∀ m, fiber e (t m) = q m) ∧
      (∀ x m, t (p x m) = twisted d s b.oneForm x (t m)) := by
  obtain ⟨t, ht⟩ := free_frame e q hq
  let transported : Action e d s :=
    { rep := (t.restrictScalars ℂ).lieConj.toLieHom.comp p
      leibniz := by
        intro x a v
        change t (p x (t.symm (a • v))) = d x a • v + a • t (p x (t.symm v))
        rw [map_smul, hl, map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply]
      reduction := by
        intro x v
        change fiber e (t (p x (t.symm v))) = s x (fiber e v)
        rw [ht, hr, ← ht (t.symm v), LinearEquiv.apply_symm_apply] }
  refine ⟨t, toCocycle e d s hd transported, ht, fun x m => ?_⟩
  change t (p x m) = twisted d s (differenceLinear e d s transported) x (t m)
  rw [twist_difference]
  change t (p x m) = t (p x (t.symm (t m)))
  rw [LinearEquiv.symm_apply_apply]

private lemma perfect_zero {M : Type*} [IsDomain A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M] [Module.Free A M]
    (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q) (hp : Perfect L)
    (p : L →ₗ⁅ℂ⁆ Module.End ℂ M) (hlin : ∀ (x : L) (a : A) (m : M), p x (a • m) = a • p x m)
    (hf : ∀ x m, q (p x m) = 0) (x : L) (m : M) : p x m = 0 := by
  let I := RingHom.ker e.toRingHom
  let f (y : L) : Module.End A M :=
    { toFun := p y
      map_add' := (p y).map_add
      map_smul' := hlin y }
  have image_one (y : L) : (⊤ : Submodule A M).map (f y) ≤ I • ⊤ := by
    rintro _ ⟨z, _, rfl⟩
    exact (hq.2.2 _).mp (hf y z)
  have hpow (k : ℕ) (y : L) (v : M) : p y v ∈ I ^ k • (⊤ : Submodule A M) := by
    induction k generalizing y v with
    | zero => simp [Ideal.one_eq_top, Submodule.top_smul]
    | succ k ih =>
      let J : Submodule A M := I ^ (k + 1) • ⊤
      let eval : L →ₗ[ℂ] M :=
        { toFun := fun z => p z v
          map_add' := by intro a b; simp
          map_smul' := by intro c a; simp }
      have hb : ∀ a b : L, p ⁅a, b⁆ v ∈ J := by
        rw [show J = I ^ k • (I • (⊤ : Submodule A M)) by
          simp only [J, pow_succ, Submodule.mul_smul]]
        have hc (a b : L) : p a (p b v) ∈ I ^ k • (I • (⊤ : Submodule A M)) := by
          have hmap : f a (p b v) ∈ (I ^ k • (⊤ : Submodule A M)).map (f a) :=
            ⟨p b v, ih b v, rfl⟩
          rw [Submodule.map_smul''] at hmap
          exact (Submodule.smul_mono le_rfl (image_one a)) hmap
        intro a b
        rw [p.map_lie]
        change p a (p b v) - p b (p a v) ∈ _
        exact Submodule.sub_mem _ (hc a b) (hc b a)
      have hle : Submodule.span ℂ (Set.range fun ab : L × L => ⁅ab.1, ab.2⁆) ≤
          (J.restrictScalars ℂ).comap eval := by
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨a, b⟩, rfl⟩
        exact hb a b
      rw [hp] at hle
      exact hle (Submodule.mem_top (R := ℂ) (M := L))
  have hI : I ≠ ⊤ := by
    intro h
    have h₀ : (1 : A) ∈ I := h ▸ Submodule.mem_top
    have h₁ : e (1 : A) = 0 := h₀
    simp at h₁
  have hsep := (IsHausdorff.of_isDomain I hI).iInf_pow_smul
  let b := Module.Free.chooseBasis A M
  apply b.repr.injective
  ext i
  have hi (n : ℕ) := coordinate_mem (I ^ n) (b.coord i) (hpow n x m)
  have hz : b.coord i (p x m) ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule A A) := by
    refine (Submodule.mem_iInf _).2 (fun n => ?_)
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hi n
  rw [hsep] at hz
  rw [map_zero, Finsupp.zero_apply]
  change b.coord i (p x m) = 0
  exact (Submodule.mem_bot A).mp hz

private lemma complex_line_abelian (x y : ℂ) : ⁅x, y⁆ = 0 := by
  change x * y - y * x = 0
  rw [mul_comm x y, sub_self]

private def scalarAction (a : A) (χ : L →ₗ[ℂ] ℂ)
    (hχ : ∀ x y : L, χ ⁅x, y⁆ = 0) : L →ₗ⁅ℂ⁆ Module.End ℂ A where
  toFun x := χ x • Algebra.lmul ℂ A a
  map_add' x y := by rw [map_add, add_smul]
  map_smul' c x := by simp [smul_smul]
  map_lie' := by
    intro x y
    apply LinearMap.ext
    intro f
    change χ ⁅x, y⁆ • (a * f) =
      χ x • (a * (χ y • (a * f))) - χ y • (a * (χ x • (a * f)))
    simp only [hχ, zero_smul, mul_smul_comm, smul_smul, mul_comm (χ x) (χ y), sub_self]

private lemma origin_fiber : PresentsFiber e e.toLinearMap := by
  refine ⟨fun c => ⟨algebraMap ℂ A c, e.commutes c⟩, ?_, ?_⟩
  · intro a f
    exact map_mul e a f
  · intro f
    simp only [Ideal.smul_eq_mul, Ideal.mul_top]
    rfl

private lemma diagonal_zero (x : L) :
    diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ) x = 0 := by
  apply TensorProduct.ext'
  intro a w
  simp [diag_tmul]

private lemma scalar_action_formula (a : A) (χ : L →ₗ[ℂ] ℂ)
    (hχ : ∀ x y : L, χ ⁅x, y⁆ = 0) (x : L) (f : A) :
    scalarAction a χ hχ x f = χ x • (a * f) := rfl

private lemma scalar_action_mul (a : A) (χ : L →ₗ[ℂ] ℂ)
    (hχ : ∀ x y : L, χ ⁅x, y⁆ = 0) (x : L) (b f : A) :
    scalarAction a χ hχ x (b * f) = b * scalarAction a χ hχ x f := by
  rw [scalar_action_formula, scalar_action_formula, mul_smul_comm, mul_left_comm a b]

private lemma scalar_action_fiber (a : A) (ha : e a = 0) (χ : L →ₗ[ℂ] ℂ)
    (hχ : ∀ x y : L, χ ⁅x, y⁆ = 0) (x : L) (f : A) :
    e (scalarAction a χ hχ x f) = 0 := by
  change e.toLinearMap (χ x • (a * f)) = 0
  rw [map_smul]
  change χ x • e (a * f) = 0
  simp [ha]

private lemma scalar_not_trivial (a : A) (ha : a ≠ 0) (χ : L →ₗ[ℂ] ℂ)
    (hχ : ∀ x y : L, χ ⁅x, y⁆ = 0) (x : L) (hx : χ x ≠ 0) :
    ¬ ∃ g : A ≃ₗ[ℂ] Bundle A ℂ, ∀ y f, g (scalarAction a χ hχ y f) =
      diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ) y (g f) := by
  rintro ⟨g, hg⟩
  have h := hg x 1
  rw [diagonal_zero, LinearMap.zero_apply, scalar_action_formula, mul_one, ← map_zero g] at h
  exact smul_ne_zero hx ha (g.injective h)

private lemma rank_one_triviality [IsDomain A] [IsNoetherianRing A]
    (a : A) (ha : e a = 0) (ha₀ : a ≠ 0) :
    Perfect L ↔
      ∀ p : L →ₗ⁅ℂ⁆ Module.End ℂ A, (∀ x b f, p x (b * f) = b * p x f) →
        (∀ x f, e (p x f) = 0) →
        ∃ g : A ≃ₗ[ℂ] Bundle A ℂ, ∀ x f, g (p x f) =
          diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ) x
            (g f) := by
  constructor
  · intro hp p hm hf
    refine ⟨(TensorProduct.rid ℂ A).symm, fun x f => ?_⟩
    have hz := perfect_zero e e.toLinearMap (origin_fiber e) hp p hm hf x f
    rw [hz, diagonal_zero, LinearMap.zero_apply, map_zero]
  · intro ht
    by_contra h
    let D := Submodule.span ℂ (Set.range fun xy : L × L => ⁅xy.1, xy.2⁆)
    have hD : D < ⊤ := lt_of_le_of_ne le_top h
    obtain ⟨χ, hχ₀, hχD⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hD inferInstance
    have hχ (x y : L) : χ ⁅x, y⁆ = 0 := by
      have hm : χ ⁅x, y⁆ ∈ D.map χ :=
        ⟨⁅x, y⁆, Submodule.subset_span ⟨(x, y), rfl⟩, rfl⟩
      rwa [hχD, Submodule.mem_bot] at hm
    obtain ⟨x, hx⟩ : ∃ x, χ x ≠ 0 := by
      by_contra! hall
      exact hχ₀ (LinearMap.ext hall)
    exact scalar_not_trivial a ha₀ χ hχ x hx
      (ht (scalarAction a χ hχ) (scalar_action_mul a χ hχ) (scalar_action_fiber e a ha χ hχ))

end

end OMA.AffineBundles

open OMA.AffineBundles

theorem OMA.solution : type_of% @OMA.S_mo_423714.main := by
  constructor
  · intro A W L _ _ _ _ _ _ e d s hd
    refine ⟨bundle_fiber e, correspondence e d s hd, ?_, gauge_iff e d s hd, ?_⟩
    · intro b x v
      rfl
    · intro ι B b c
      exact columns_iff B (twisted d s b.oneForm) (twisted d s c.oneForm)
  · constructor
    · intro A M W L _ _ _ _ _ _ _ _ _ _ _ e d s q hd hq p hl hr
      obtain ⟨t, b, htf, ht⟩ := classify_free e d s q hd hq p hl hr
      refine ⟨t, b, htf, ht, fun {_} B => ?_⟩
      rw [← columns_iff B (diagonal d s) (twisted d s b.oneForm)]
      let T := t.restrictScalars ℂ
      constructor
      · rintro ⟨g, hg⟩
        refine ⟨g.trans T, fun x v => ?_⟩
        change t (g (diagonal d s x v)) = twisted d s b.oneForm x (t (g v))
        rw [hg, ht]
      · rintro ⟨g, hg⟩
        refine ⟨g.trans T.symm, fun x v => ?_⟩
        apply t.injective
        change t (t.symm (g (diagonal d s x v))) = t (p x (t.symm (g v)))
        rw [ht, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hg]
    · constructor
      · intro A M W L _ _ _ _ _ _ _ _ _ _ _ _ _ e q hq hp p hlin hf x m
        exact perfect_zero e q hq hp p hlin hf x m
      · constructor
        · intro A L _ _ _ _ _ _ e a ha ha₀
          exact rank_one_triviality e a ha ha₀
        · have hχ : ∀ x y : ℂ, (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ⁅x, y⁆ = 0 :=
            complex_line_abelian
          have hX : lineOrigin Polynomial.X = 0 := by simp [lineOrigin]
          refine ⟨complex_line_abelian, origin_fiber lineOrigin,
            scalarAction Polynomial.X LinearMap.id hχ, scalar_action_formula _ _ _,
            scalar_action_mul _ _ _, scalar_action_fiber lineOrigin _ hX _ _,
            scalar_not_trivial _ Polynomial.X_ne_zero _ _ 1 one_ne_zero⟩
