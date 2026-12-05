import OMAStatements.S_mo_302509
import Mathlib

open OMA.S_mo_302509

namespace OMA.X_mo_302509

variable {R : Type} [Ring R]

theorem fp0 {n : ℕ} {M : Type} [AddCommGroup M] [Module R M] (h : IsFP R n M) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Finite R P)
      (_ : Module.Projective R P) (f : P →ₗ[R] M), Function.Surjective f := by
  cases n with
  | zero => exact h
  | succ n => obtain ⟨P, i1, i2, i3, i4, f, hf, -⟩ := h; exact ⟨P, i1, i2, i3, i4, f, hf⟩

noncomputable def pre {A B X : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X]
    [Module R A] [Module R B] [Module R X] (f : A →ₗ[R] B) (hf : Function.Injective f)
    (D : X →ₗ[R] B) (hD : ∀ z, D z ∈ LinearMap.range f) : X →ₗ[R] A :=
  (LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ D.codRestrict (LinearMap.range f) hD

theorem f_pre {A B X : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X]
    [Module R A] [Module R B] [Module R X] (f : A →ₗ[R] B) (hf : Function.Injective f)
    (D : X →ₗ[R] B) (hD : ∀ z, D z ∈ LinearMap.range f) (z : X) : f (pre f hf D hD z) = D z := by
  unfold pre
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [← LinearEquiv.ofInjective_apply (h := hf), LinearEquiv.apply_symm_apply]
  rfl

theorem horse {A B C PA PC : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] [AddCommGroup PA] [Module R PA] [AddCommGroup PC]
    [Module R PC] [Module.Projective R PC]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (πA : PA →ₗ[R] A) (hA : Function.Surjective πA) (πC : PC →ₗ[R] C) (hC : Function.Surjective πC) :
    ∃ φ : PA × PC →ₗ[R] B, Function.Surjective φ ∧
      ∃ (ι : LinearMap.ker πA →ₗ[R] LinearMap.ker φ) (ρ : LinearMap.ker φ →ₗ[R] LinearMap.ker πC),
        Function.Injective ι ∧ Function.Surjective ρ ∧ LinearMap.range ι = LinearMap.ker ρ := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g πC hg
  have hgf : ∀ a, g (f a) = 0 := fun a => by
    have : f a ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f a
    exact this
  have hgh : ∀ y, g (h y) = πC y := fun y => by rw [← LinearMap.comp_apply, hh]
  let φ : PA × PC →ₗ[R] B := (f ∘ₗ πA).coprod h
  have hφ : ∀ x y, φ (x, y) = f (πA x) + h y := fun x y => rfl
  refine ⟨φ, ?_, ?_⟩
  · intro b
    obtain ⟨y, hy⟩ := hC (g b)
    have : b - h y ∈ LinearMap.range f := by
      rw [hfg, LinearMap.mem_ker, map_sub, hgh, hy, sub_self]
    obtain ⟨a, ha⟩ := this
    obtain ⟨x, rfl⟩ := hA a
    exact ⟨(x, y), by rw [hφ, ha]; abel⟩
  · let ι : LinearMap.ker πA →ₗ[R] LinearMap.ker φ :=
      LinearMap.codRestrict (LinearMap.ker φ) (LinearMap.inl R PA PC ∘ₗ (LinearMap.ker πA).subtype)
        (fun x => by
          simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
            Submodule.coe_subtype, LinearMap.inl_apply]
          rw [hφ, x.2, map_zero, map_zero, add_zero])
    let ρ : LinearMap.ker φ →ₗ[R] LinearMap.ker πC :=
      LinearMap.codRestrict (LinearMap.ker πC) (LinearMap.snd R PA PC ∘ₗ (LinearMap.ker φ).subtype)
        (fun z => by
          have hz : φ z.1 = 0 := z.2
          obtain ⟨⟨x, y⟩, _⟩ := z
          simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
            Submodule.coe_subtype, LinearMap.snd_apply]
          rw [hφ] at hz
          have := congrArg g hz
          rwa [map_add, hgf, zero_add, hgh, map_zero] at this)
    refine ⟨ι, ρ, ?_, ?_, ?_⟩
    · intro x x' e
      have := congrArg (fun z : LinearMap.ker φ => (z : PA × PC).1) e
      exact Subtype.ext this
    · intro y
      have : h y ∈ LinearMap.range f := by
        rw [hfg, LinearMap.mem_ker, hgh]; exact y.2
      obtain ⟨a, ha⟩ := this
      obtain ⟨x, rfl⟩ := hA a
      refine ⟨⟨(-x, y), ?_⟩, rfl⟩
      show φ (-x, y) = 0
      rw [hφ, map_neg, map_neg, ha, neg_add_cancel]
    · ext z
      constructor
      · rintro ⟨x, rfl⟩; rfl
      · intro hz
        have h2 : (z : PA × PC).2 = 0 := congrArg Subtype.val hz
        have hz' : φ z.1 = 0 := z.2
        obtain ⟨⟨x, y⟩, hzz⟩ := z
        simp only at h2; subst h2
        rw [hφ, map_zero, add_zero] at hz'
        have hx : πA x = 0 := hf (by rw [hz', map_zero])
        exact ⟨⟨x, hx⟩, rfl⟩

theorem two (n : ℕ) : ∀ (m : ℕ) (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C),
    Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
    IsFP R n A → IsFP R m C → IsFP R (min n m) B := by
  induction n with
  | zero =>
    intro m A B C _ _ _ _ _ _ f g hf hg hfg hA hC
    obtain ⟨PA, _, _, _, _, πA, sA⟩ := fp0 hA
    obtain ⟨PC, _, _, _, _, πC, sC⟩ := fp0 hC
    obtain ⟨φ, hφ, -⟩ := horse f g hf hg hfg πA sA πC sC
    rw [Nat.zero_min]
    exact ⟨PA × PC, inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ⟩
  | succ n ih =>
    intro m A B C _ _ _ _ _ _ f g hf hg hfg hA hC
    cases m with
    | zero =>
      obtain ⟨PA, _, _, _, _, πA, sA⟩ := fp0 hA
      obtain ⟨PC, _, _, _, _, πC, sC⟩ := fp0 hC
      obtain ⟨φ, hφ, -⟩ := horse f g hf hg hfg πA sA πC sC
      rw [Nat.min_zero]
      exact ⟨PA × PC, inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ⟩
    | succ m =>
      obtain ⟨PA, _, _, _, _, πA, sA, kA⟩ := hA
      obtain ⟨PC, _, _, _, _, πC, sC, kC⟩ := hC
      obtain ⟨φ, hφ, ι, ρ, hι, hρ, hιρ⟩ := horse f g hf hg hfg πA sA πC sC
      rw [Nat.succ_min_succ]
      exact ⟨PA × PC, inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ,
        ih m _ _ _ ι ρ hι hρ hιρ kA kC⟩

theorem three (n m : ℕ) (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hA : IsFP R n A) (hB : IsFP R m B) : IsFP R (min (n + 1) m) C := by
  cases m with
  | zero =>
    obtain ⟨P, _, _, _, _, π, sπ⟩ := fp0 hB
    rw [Nat.min_zero]
    exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, g ∘ₗ π, hg.comp sπ⟩
  | succ m =>
    obtain ⟨P, _, _, _, _, π, sπ, kπ⟩ := hB
    let ψ := g ∘ₗ π
    have hψ : Function.Surjective ψ := hg.comp sπ
    let ι : LinearMap.ker π →ₗ[R] LinearMap.ker ψ :=
      LinearMap.codRestrict (LinearMap.ker ψ) (LinearMap.ker π).subtype (fun x => by
        simp only [LinearMap.mem_ker, Submodule.coe_subtype, ψ, LinearMap.coe_comp,
          Function.comp_apply]
        rw [x.2, map_zero])
    have hD : ∀ z : LinearMap.ker ψ, (π ∘ₗ (LinearMap.ker ψ).subtype) z ∈ LinearMap.range f :=
      fun z => by rw [hfg]; exact z.2
    let σ := pre f hf _ hD
    have hσ : ∀ z, f (σ z) = π z := fun z => f_pre f hf _ hD z
    have key := two m n _ _ _ ι σ (fun x y e => Subtype.ext (congrArg
      (fun z : LinearMap.ker ψ => (z : P)) e))
      (fun a => by
        obtain ⟨x, hx⟩ := sπ (f a)
        have hx' : x ∈ LinearMap.ker ψ := by
          show g (π x) = 0
          rw [hx, ← LinearMap.mem_ker, ← hfg]; exact LinearMap.mem_range_self f a
        refine ⟨⟨x, hx'⟩, hf ?_⟩
        rw [hσ]; exact hx)
      (by
        ext z
        constructor
        · rintro ⟨x, rfl⟩
          show σ (ι x) = 0
          apply hf
          rw [hσ, map_zero]; exact x.2
        · intro hz
          have hz' : σ z = 0 := hz
          have : π z = 0 := by rw [← hσ, hz', map_zero]
          exact ⟨⟨z, this⟩, rfl⟩)
      kπ hA
    rw [show min (n + 1) (m + 1) = min m n + 1 by omega]
    exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, ψ, hψ, key⟩

theorem fp_sub (n : ℕ) : ∀ (Z : Type) [AddCommGroup Z] [Module R Z] [Subsingleton Z], IsFP R n Z := by
  induction n with
  | zero =>
    intro Z _ _ _
    exact ⟨Fin 0 → R, inferInstance, inferInstance, inferInstance, inferInstance, 0,
      fun z => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    intro Z _ _ _
    exact ⟨Fin 0 → R, inferInstance, inferInstance, inferInstance, inferInstance, 0,
      fun z => ⟨0, Subsingleton.elim _ _⟩, ih _⟩

theorem fp_proj (n : ℕ) (Q : Type) [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
    [Module.Projective R Q] : IsFP R n Q := by
  cases n with
  | zero => exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, LinearMap.id,
      Function.surjective_id⟩
  | succ n =>
    haveI : Subsingleton (LinearMap.ker (LinearMap.id : Q →ₗ[R] Q)) :=
      ⟨fun a b => Subtype.ext (by
        have ha : (a : Q) = 0 := a.2
        have hb : (b : Q) = 0 := b.2
        rw [ha, hb])⟩
    exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, LinearMap.id,
      Function.surjective_id, fp_sub n _⟩

theorem one (n m : ℕ) (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hB : IsFP R n B) (hC : IsFP R (m + 1) C) : IsFP R (min n m) A := by
  obtain ⟨P, _, _, _, _, π, sπ, kπ⟩ := hC
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g π hg
  have hgh : ∀ y, g (h y) = π y := fun y => by rw [← LinearMap.comp_apply, hh]
  have hgf : ∀ a, g (f a) = 0 := fun a => by
    have : f a ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f a
    exact this
  let X := LinearMap.ker (g ∘ₗ LinearMap.fst R B P - π ∘ₗ LinearMap.snd R B P)
  have memX : ∀ x y, (x, y) ∈ X ↔ g x = π y := fun x y => by
    simp only [X, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero]
  -- first sequence: ker π → X → B
  let ιK : LinearMap.ker π →ₗ[R] X :=
    LinearMap.codRestrict X (LinearMap.inr R B P ∘ₗ (LinearMap.ker π).subtype) (fun y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.inr_apply]
      rw [memX, map_zero]; exact y.2.symm)
  let pX : X →ₗ[R] B := LinearMap.fst R B P ∘ₗ X.subtype
  have hX : IsFP R (min m n) X := two m n _ _ _ ιK pX
    (fun y y' e => Subtype.ext (congrArg (fun z : X => (z : B × P).2) e))
    (fun b => by
      obtain ⟨y, hy⟩ := sπ (g b)
      exact ⟨⟨(b, y), (memX b y).2 hy.symm⟩, rfl⟩)
    (by
      ext z
      constructor
      · rintro ⟨y, rfl⟩; rfl
      · intro hz
        have h1 : (z : B × P).1 = 0 := hz
        have h2 := (memX _ _).1 (show ((z : B × P).1, (z : B × P).2) ∈ X from z.2)
        rw [h1, map_zero] at h2
        refine ⟨⟨(z : B × P).2, h2.symm⟩, Subtype.ext ?_⟩
        show ((0 : B), (z : B × P).2) = (z : B × P)
        rw [← h1])
    kπ hB
  -- second sequence: P → X → A, split by h
  let s : P →ₗ[R] X := LinearMap.codRestrict X (h.prod LinearMap.id) (fun y => by
    show (h y, y) ∈ X
    rw [memX, hgh])
  have hD : ∀ z : X, ((LinearMap.fst R B P - h ∘ₗ LinearMap.snd R B P) ∘ₗ X.subtype) z ∈
      LinearMap.range f := fun z => by
    rw [hfg]
    have := (memX _ _).1 (show ((z : B × P).1, (z : B × P).2) ∈ X from z.2)
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Submodule.coe_subtype, map_sub, hgh, this, sub_self]
  let r := pre f hf _ hD
  have hr : ∀ z : X, f (r z) = (z : B × P).1 - h (z : B × P).2 := fun z => f_pre f hf _ hD z
  have key := three (min m n) (min m n) P X A s r
    (fun y y' e => by
      have := congrArg (fun z : X => (z : B × P).2) e
      exact this)
    (fun a => by
      refine ⟨⟨(f a, 0), (memX _ _).2 (by rw [hgf, map_zero])⟩, hf ?_⟩
      rw [hr]; simp)
    (by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        show r (s y) = 0
        apply hf
        rw [hr, map_zero]
        show h y - h y = 0
        exact sub_self _
      · intro hz
        have hz' : r z = 0 := hz
        have e1 : (z : B × P).1 - h (z : B × P).2 = 0 := by rw [← hr, hz', map_zero]
        refine ⟨(z : B × P).2, Subtype.ext ?_⟩
        show (h (z : B × P).2, (z : B × P).2) = (z : B × P)
        rw [sub_eq_zero] at e1
        rw [← e1])
    (fp_proj _ P) hX
  rw [show min n m = min (min m n + 1) (min m n) by omega]
  exact key

end OMA.X_mo_302509

open OMA.X_mo_302509 in
theorem OMA.solution : type_of% @OMA.S_mo_302509.main := by
  intro R _ M' M M'' _ _ _ _ _ _ f g hf hg hfg
  exact ⟨fun n m hM hM'' => one n m _ _ _ f g hf hg hfg hM hM'',
    fun n m hM' hM'' => two n m _ _ _ f g hf hg hfg hM' hM'',
    fun n m hM' hM => three n m _ _ _ f g hf hg hfg hM' hM⟩
