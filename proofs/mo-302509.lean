import OMAStatements.S_mo_302509
import Mathlib

namespace Mo302509

open OMA.S_mo_302509

variable {R : Type} [Ring R]

theorem isFP_zero {M : Type} [AddCommGroup M] [Module R M] :
    IsFP R 0 M ↔ ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P)
        (_ : Module.Finite R P) (_ : Module.Projective R P) (f : P →ₗ[R] M),
        Function.Surjective f := Iff.rfl

theorem isFP_succ {n : ℕ} {M : Type} [AddCommGroup M] [Module R M] :
    IsFP R (n + 1) M ↔ ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P)
        (_ : Module.Finite R P) (_ : Module.Projective R P) (f : P →ₗ[R] M),
        Function.Surjective f ∧ IsFP R n (LinearMap.ker f) := Iff.rfl

theorem isFP_mono_succ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M]
    (h : IsFP R (n + 1) M) : IsFP R n M := by
  induction n generalizing M with
  | zero =>
    obtain ⟨P, i1, i2, i3, i4, f, hf, -⟩ := isFP_succ.1 h
    exact isFP_zero.2 ⟨P, i1, i2, i3, i4, f, hf⟩
  | succ n ih =>
    obtain ⟨P, i1, i2, i3, i4, f, hf, hk⟩ := isFP_succ.1 h
    exact isFP_succ.2 ⟨P, i1, i2, i3, i4, f, hf, ih _ hk⟩

theorem isFP_mono {n k : ℕ} (hk : k ≤ n) {M : Type} [AddCommGroup M] [Module R M]
    (h : IsFP R n M) : IsFP R k M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact h
  | succ d ih =>
    exact ih (Nat.le_add_right _ _) (isFP_mono_succ (k + d) M h)

theorem isFP_of_equiv (n : ℕ) {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (h : IsFP R n M) : IsFP R n N := by
  cases n with
  | zero =>
    obtain ⟨P, i1, i2, i3, i4, f, hf⟩ := isFP_zero.1 h
    exact isFP_zero.2 ⟨P, i1, i2, i3, i4, e.toLinearMap.comp f, e.surjective.comp hf⟩
  | succ n =>
    obtain ⟨P, i1, i2, i3, i4, f, hf, hk⟩ := isFP_succ.1 h
    refine isFP_succ.2 ⟨P, i1, i2, i3, i4, e.toLinearMap.comp f, e.surjective.comp hf, ?_⟩
    rw [LinearEquiv.ker_comp]
    exact hk

theorem isFP_of_proj (n : ℕ) (P : Type) [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] : IsFP R n P := by
  induction n generalizing P with
  | zero =>
    exact isFP_zero.2 ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
      LinearMap.id, Function.surjective_id⟩
  | succ n ih =>
    refine isFP_succ.2 ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
      LinearMap.id, Function.surjective_id, ?_⟩
    have hs : Subsingleton (LinearMap.ker (LinearMap.id : P →ₗ[R] P)) := by
      rw [LinearMap.ker_id]
      infer_instance
    have hfin : Module.Finite R (LinearMap.ker (LinearMap.id : P →ₗ[R] P)) := inferInstance
    exact ih _

theorem horseshoe (n : ℕ) : ∀ (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M]
    [AddCommGroup M''] [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
    Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
    IsFP R n M' → IsFP R n M'' → IsFP R n M := by
  induction n with
  | zero =>
    intro M' M M'' _ _ _ _ _ _ f g hf hg hfg h1 h2
    obtain ⟨P', _, _, _, _, p', hp'⟩ := isFP_zero.1 h1
    obtain ⟨P'', _, _, _, _, p'', hp''⟩ := isFP_zero.1 h2
    obtain ⟨h, hh⟩ := Module.projective_lifting_property g p'' hg
    refine isFP_zero.2 ⟨P' × P'', inferInstance, inferInstance, inferInstance, inferInstance,
      (f.comp p').coprod h, ?_⟩
    intro m
    obtain ⟨b, hb⟩ := hp'' (g m)
    have hm : m - h b ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, ← hb, ← hh]
      simp
    rw [← hfg] at hm
    obtain ⟨m', hm'⟩ := hm
    obtain ⟨a, rfl⟩ := hp' m'
    refine ⟨(a, b), ?_⟩
    simp [LinearMap.coprod_apply, hm']
  | succ n ih =>
    intro M' M M'' _ _ _ _ _ _ f g hf hg hfg h1 h2
    obtain ⟨P', _, _, _, _, p', hp', hK'⟩ := isFP_succ.1 h1
    obtain ⟨P'', _, _, _, _, p'', hp'', hK''⟩ := isFP_succ.1 h2
    obtain ⟨h, hh⟩ := Module.projective_lifting_property g p'' hg
    have hgh : ∀ b, g (h b) = p'' b := fun b => by rw [← hh]; rfl
    have hgf : ∀ a, g (f a) = 0 := fun a => by
      have : f a ∈ LinearMap.ker g := by rw [← hfg]; exact ⟨a, rfl⟩
      exact this
    refine isFP_succ.2 ⟨P' × P'', inferInstance, inferInstance, inferInstance, inferInstance,
      (f.comp p').coprod h, ?_, ?_⟩
    · intro m
      obtain ⟨b, hb⟩ := hp'' (g m)
      have hm : m - h b ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, ← hb, hgh]
        simp
      rw [← hfg] at hm
      obtain ⟨m', hm'⟩ := hm
      obtain ⟨a, rfl⟩ := hp' m'
      refine ⟨(a, b), ?_⟩
      simp [LinearMap.coprod_apply, hm']
    · let φ : P' × P'' →ₗ[R] M := (f.comp p').coprod h
      have hφ : ∀ x : P' × P'', φ x = f (p' x.1) + h x.2 := fun x => by
        simp [φ, LinearMap.coprod_apply]
      let α : LinearMap.ker p' →ₗ[R] LinearMap.ker φ :=
        ((LinearMap.inl R P' P'').comp (LinearMap.ker p').subtype).codRestrict (LinearMap.ker φ)
          (fun a => by
            have ha : p' a.1 = 0 := a.2
            simp [hφ, ha])
      let β : LinearMap.ker φ →ₗ[R] LinearMap.ker p'' :=
        ((LinearMap.snd R P' P'').comp (LinearMap.ker φ).subtype).codRestrict (LinearMap.ker p'')
          (fun x => by
            have hx : φ x.1 = 0 := x.2
            rw [hφ] at hx
            have := congrArg g hx
            rw [map_add, hgf, hgh, zero_add, map_zero] at this
            simpa using this)
      have hα1 : ∀ a : LinearMap.ker p',
          ((α a : LinearMap.ker φ) : P' × P'') = ((a : P'), (0 : P'')) := fun a => rfl
      have hβ1 : ∀ x : LinearMap.ker φ,
          ((β x : LinearMap.ker p'') : P'') = (x : P' × P'').2 := fun x => rfl
      have hα : Function.Injective α := by
        intro a a' haa
        have h3 : (α a).1 = (α a').1 := congrArg Subtype.val haa
        rw [hα1, hα1] at h3
        exact Subtype.ext (congrArg Prod.fst h3)
      have hβ : Function.Surjective β := by
        intro b
        have hb : p'' b.1 = 0 := b.2
        have hm : h b.1 ∈ LinearMap.ker g := by
          rw [LinearMap.mem_ker, hgh, hb]
        rw [← hfg] at hm
        obtain ⟨m', hm'⟩ := hm
        obtain ⟨a, rfl⟩ := hp' m'
        refine ⟨⟨(-a, b.1), ?_⟩, ?_⟩
        · rw [LinearMap.mem_ker, hφ]
          simp [hm']
        · exact Subtype.ext rfl
      have hαβ : LinearMap.range α = LinearMap.ker β := by
        ext x
        constructor
        · rintro ⟨a, rfl⟩
          rw [LinearMap.mem_ker]
          apply Subtype.ext
          rw [hβ1, hα1]
          rfl
        · intro hx
          rw [LinearMap.mem_ker] at hx
          have hx2 : x.1.2 = 0 := by
            have h4 := congrArg Subtype.val hx
            rw [hβ1] at h4
            exact h4
          have hx0 : φ x.1 = 0 := x.2
          rw [hφ, hx2, map_zero, add_zero] at hx0
          have hx1 : p' x.1.1 = 0 := by
            apply hf
            rw [hx0, map_zero]
          refine ⟨⟨x.1.1, hx1⟩, ?_⟩
          apply Subtype.ext
          rw [hα1]
          exact Prod.ext rfl hx2.symm
      exact ih _ _ _ α β hα hβ hαβ hK' hK''

theorem kerEquiv {M' M M'' : Type} [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hf : Function.Injective f)
    (hfg : LinearMap.range f = LinearMap.ker g) : Nonempty (M' ≃ₗ[R] LinearMap.ker g) :=
  ⟨(LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hfg)⟩

theorem quot_core (j : ℕ) {M' M M'' : Type} [AddCommGroup M'] [AddCommGroup M]
    [AddCommGroup M''] [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (h1 : IsFP R j M') (h2 : IsFP R (j + 1) M) : IsFP R (j + 1) M'' := by
  obtain ⟨e⟩ := kerEquiv f g hf hfg
  have hkg : IsFP R j (LinearMap.ker g) := isFP_of_equiv j e h1
  obtain ⟨P, _, _, _, _, p, hp, hK⟩ := isFP_succ.1 h2
  refine isFP_succ.2 ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    g.comp p, hg.comp hp, ?_⟩
  let α : LinearMap.ker p →ₗ[R] LinearMap.ker (g.comp p) :=
    Submodule.inclusion (LinearMap.ker_le_ker_comp p g)
  let β : LinearMap.ker (g.comp p) →ₗ[R] LinearMap.ker g :=
    (p.comp (LinearMap.ker (g.comp p)).subtype).codRestrict (LinearMap.ker g)
      (fun x => by
        have hx : (g.comp p) x.1 = 0 := x.2
        exact hx)
  have hα : Function.Injective α := Submodule.inclusion_injective _
  have hβ : Function.Surjective β := by
    intro y
    obtain ⟨x, hx⟩ := hp y.1
    have hy : g y.1 = 0 := y.2
    refine ⟨⟨x, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.comp_apply, hx, hy]
    · exact Subtype.ext hx
  have hαβ : LinearMap.range α = LinearMap.ker β := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rw [LinearMap.mem_ker]
      have ha : p a.1 = 0 := a.2
      exact Subtype.ext ha
    · intro hx
      rw [LinearMap.mem_ker] at hx
      have hx1 : p x.1 = 0 := congrArg Subtype.val hx
      exact ⟨⟨x.1, hx1⟩, Subtype.ext rfl⟩
  exact horseshoe j _ _ _ α β hα hβ hαβ hK hkg

theorem part3 {M' M M'' : Type} [AddCommGroup M'] [AddCommGroup M]
    [AddCommGroup M''] [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g) (n m : ℕ)
    (h1 : IsFP R n M') (h2 : IsFP R m M) : IsFP R (min (n + 1) m) M'' := by
  cases m with
  | zero =>
    have h0 : min (n + 1) 0 = 0 := by simp
    rw [h0]
    obtain ⟨P, i1, i2, i3, i4, p, hp⟩ := isFP_zero.1 h2
    exact isFP_zero.2 ⟨P, i1, i2, i3, i4, g.comp p, hg.comp hp⟩
  | succ j =>
    have h0 : min (n + 1) (j + 1) = min n j + 1 := by omega
    rw [h0]
    exact quot_core (min n j) f g hf hg hfg (isFP_mono (min_le_left _ _) h1)
      (isFP_mono (by omega) h2)

theorem part1 {M' M M'' : Type} [AddCommGroup M'] [AddCommGroup M]
    [AddCommGroup M''] [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g) (n m : ℕ)
    (h1 : IsFP R n M) (h2 : IsFP R (m + 1) M'') : IsFP R (min n m) M' := by
  obtain ⟨e⟩ := kerEquiv f g hf hfg
  refine isFP_of_equiv _ e.symm ?_
  have hM : IsFP R (min n m) M := isFP_mono (min_le_left _ _) h1
  have hM'' : IsFP R (min n m + 1) M'' := isFP_mono (by omega) h2
  generalize min n m = k at hM hM'' ⊢
  obtain ⟨P, _, _, _, _, p, hp, hK⟩ := isFP_succ.1 hM''
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g p hg
  have hgh : ∀ b, g (h b) = p b := fun b => by rw [← hh]; rfl
  let ψ : LinearMap.ker g × P →ₗ[R] M := (LinearMap.ker g).subtype.coprod h
  have hψ : ∀ x : LinearMap.ker g × P, ψ x = x.1.1 + h x.2 := fun x => by
    simp [ψ, LinearMap.coprod_apply]
  let γ : LinearMap.ker p →ₗ[R] LinearMap.ker g × P :=
    LinearMap.prod (-((h.comp (LinearMap.ker p).subtype).codRestrict (LinearMap.ker g)
      (fun b => by
        have hb : p b.1 = 0 := b.2
        simp [hgh, hb]))) (LinearMap.ker p).subtype
  have hγ1 : ∀ b : LinearMap.ker p, (((γ b).1 : LinearMap.ker g) : M) = -h b.1 :=
    fun b => rfl
  have hγ2 : ∀ b : LinearMap.ker p, (γ b).2 = b.1 := fun b => rfl
  have hγ : Function.Injective γ := by
    intro b b' hbb
    have h4 := congrArg Prod.snd hbb
    rw [hγ2, hγ2] at h4
    exact Subtype.ext h4
  have hψs : Function.Surjective ψ := by
    intro x
    obtain ⟨b, hb⟩ := hp (g x)
    have hx : x - h b ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, hgh, hb, sub_self]
    refine ⟨(⟨x - h b, hx⟩, b), ?_⟩
    rw [hψ]
    simp
  have hγψ : LinearMap.range γ = LinearMap.ker ψ := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      rw [LinearMap.mem_ker, hψ, hγ1, hγ2]
      exact neg_add_cancel _
    · intro hx
      rw [LinearMap.mem_ker, hψ] at hx
      have hx2 : p x.2 = 0 := by
        have := congrArg g hx
        have hx1 : g x.1.1 = 0 := x.1.2
        rw [map_add, hx1, hgh, zero_add, map_zero] at this
        exact this
      have hx3 : (x.1 : M) = -h x.2 := eq_neg_of_add_eq_zero_left hx
      refine ⟨⟨x.2, hx2⟩, ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        rw [hγ1]
        exact hx3.symm
      · rfl
  have hQ : IsFP R k (LinearMap.ker g × P) := horseshoe k _ _ _ γ ψ hγ hψs hγψ hK hM
  have h3 := part3 (LinearMap.inr R (LinearMap.ker g) P) (LinearMap.fst R (LinearMap.ker g) P)
    LinearMap.inr_injective LinearMap.fst_surjective (LinearMap.range_inr R _ _) k k
    (isFP_of_proj k P) hQ
  have hk : min (k + 1) k = k := by omega
  rw [hk] at h3
  exact h3

end Mo302509

theorem OMA.solution : type_of% @OMA.S_mo_302509.main := by
  intro R _ M' M M'' _ _ _ _ _ _ f g hf hg hfg
  refine ⟨fun n m h1 h2 => Mo302509.part1 f g hf hg hfg n m h1 h2, fun n m h1 h2 => ?_,
    fun n m h1 h2 => Mo302509.part3 f g hf hg hfg n m h1 h2⟩
  exact Mo302509.horseshoe (min n m) _ _ _ f g hf hg hfg
    (Mo302509.isFP_mono (min_le_left _ _) h1) (Mo302509.isFP_mono (min_le_right _ _) h2)
