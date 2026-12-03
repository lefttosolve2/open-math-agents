import OMAStatements.S_mo_302509
import Mathlib

namespace OMA.S_mo_302509.Proof

open OMA.S_mo_302509

private lemma isFP_zero_iff_finite {R : Type} [Ring R]
    (M : Type) [AddCommGroup M] [Module R M] :
    IsFP R 0 M ↔ Module.Finite R M := by
  constructor
  · rintro ⟨P, _, _, hFin, _, f, hf⟩
    exact Module.Finite.of_surjective f hf
  · intro hFin
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := R) (M := M)
    let φ : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R f
    refine ⟨Fin n → R, inferInstance, inferInstance, inferInstance, inferInstance, φ, ?_⟩
    intro m
    have hm : m ∈ Submodule.span R (Set.range f) := by rw [hf]; trivial
    rw [← Fintype.range_linearCombination] at hm
    exact hm

private lemma isFP_of_linearEquiv {R : Type} [Ring R] {n : ℕ}
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (hM : IsFP R n M) : IsFP R n N := by
  cases n with
  | zero =>
    obtain ⟨P, _, _, hFin, hProj, f, hf⟩ := hM
    exact ⟨P, inferInstance, inferInstance, hFin, hProj, e.toLinearMap.comp f,
      e.surjective.comp hf⟩
  | succ k =>
    obtain ⟨P, _, _, hFin, hProj, f, hf, hk⟩ := hM
    refine ⟨P, inferInstance, inferInstance, hFin, hProj, e.toLinearMap.comp f,
      e.surjective.comp hf, ?_⟩
    have hker : LinearMap.ker (e.toLinearMap.comp f) = LinearMap.ker f := by
      ext x
      simp
    exact hker ▸ hk

private lemma isFP_mono {R : Type} [Ring R] {k n : ℕ} (hkn : k ≤ n)
    {M : Type} [AddCommGroup M] [Module R M] (hM : IsFP R n M) : IsFP R k M := by
  induction k generalizing n M with
  | zero =>
    cases n with
    | zero => exact hM
    | succ n' =>
      obtain ⟨P, _, _, hFin, hProj, f, hf, _⟩ := hM
      exact ⟨P, inferInstance, inferInstance, hFin, hProj, f, hf⟩
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      obtain ⟨P, _, _, hFin, hProj, f, hf, hk⟩ := hM
      exact ⟨P, inferInstance, inferInstance, hFin, hProj, f, hf,
        ih (Nat.le_of_succ_le_succ hkn) hk⟩

private lemma isFP_prod_proj {R : Type} [Ring R] {n : ℕ}
    {M Q : Type} [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    [Module.Finite R Q] [Module.Projective R Q]
    (hM : IsFP R n M) : IsFP R n (M × Q) := by
  cases n with
  | zero =>
    rw [isFP_zero_iff_finite] at hM ⊢
    infer_instance
  | succ k =>
    obtain ⟨P, _, _, hFin, hProj, f, hf, hk⟩ := hM
    let φ : P × Q →ₗ[R] M × Q := LinearMap.prodMap f LinearMap.id
    have hφ : Function.Surjective φ := fun ⟨m, q⟩ => by
      obtain ⟨p, hp⟩ := hf m
      exact ⟨⟨p, q⟩, Prod.ext hp rfl⟩
    refine ⟨P × Q, inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ, ?_⟩
    let e : LinearMap.ker f ≃ₗ[R] LinearMap.ker φ :=
      { toFun := fun ⟨p, hp⟩ => ⟨⟨p, 0⟩, by
          simp only [LinearMap.mem_ker, φ, LinearMap.prodMap_apply, LinearMap.id_apply]
          exact Prod.ext hp rfl⟩
        invFun := fun ⟨⟨p, q⟩, hpq⟩ => ⟨p, by
          simp only [LinearMap.mem_ker, φ, LinearMap.prodMap_apply, LinearMap.id_apply] at hpq
          exact congrArg Prod.fst hpq⟩
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp
        left_inv := fun ⟨p, hp⟩ => rfl
        right_inv := fun ⟨⟨p, q⟩, hpq⟩ => by
          simp only [LinearMap.mem_ker, φ, LinearMap.prodMap_apply, LinearMap.id_apply] at hpq
          have hq : q = 0 := congrArg Prod.snd hpq
          ext
          · rfl
          · exact hq.symm }
    exact isFP_of_linearEquiv e hk

private lemma isFP_of_prod_proj {R : Type} [Ring R] {n : ℕ}
    {M Q : Type} [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    [Module.Finite R Q] [Module.Projective R Q]
    (hMQ : IsFP R n (M × Q)) : IsFP R n M := by
  cases n with
  | zero =>
    rw [isFP_zero_iff_finite] at hMQ ⊢
    exact Module.Finite.of_surjective (LinearMap.fst R M Q) Prod.fst_surjective
  | succ k =>
    obtain ⟨P, _, _, hFin, hProj, f, hf, hk⟩ := hMQ
    let g : P →ₗ[R] M := (LinearMap.fst R M Q).comp f
    have hg : Function.Surjective g := Prod.fst_surjective.comp hf
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f (LinearMap.inr R M Q) hf
    have hfs : ∀ q : Q, f (s q) = (0, q) := fun q => by
      have := DFunLike.congr_fun hs q
      simpa using this
    let e : (LinearMap.ker f × Q) ≃ₗ[R] LinearMap.ker g :=
      { toFun := fun ⟨⟨p, hp⟩, q⟩ => ⟨p + s q, by
          simp [g, LinearMap.mem_ker.mp hp, hfs]⟩
        invFun := fun ⟨p, hp⟩ =>
          (⟨p - s (f p).2, by
              simp only [LinearMap.mem_ker, map_sub, hfs]
              have hp1 : (f p).1 = 0 := hp
              exact Prod.ext (by simp [hp1]) (by simp)⟩,
            (f p).2)
        map_add' := fun ⟨⟨p₁, _⟩, q₁⟩ ⟨⟨p₂, _⟩, q₂⟩ => by
          ext; simp [map_add]; abel
        map_smul' := fun r ⟨⟨p, _⟩, q⟩ => by
          ext; simp [map_smul, smul_add]
        left_inv := fun ⟨⟨p, hp⟩, q⟩ => by
          have hp0 : f p = 0 := hp
          apply Prod.ext
          · ext
            simp [map_add, hp0, hfs]
          · simp [map_add, hp0, hfs]
        right_inv := fun ⟨p, hp⟩ => by
          ext; simp }
    refine ⟨P, inferInstance, inferInstance, hFin, hProj, g, hg, ?_⟩
    exact isFP_of_linearEquiv e (isFP_prod_proj hk)

private noncomputable def schanuel {R : Type} [Ring R]
    {P Q M : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup M]
    [Module R P] [Module R Q] [Module R M]
    [Module.Projective R P] [Module.Projective R Q]
    (f : P →ₗ[R] M) (g : Q →ₗ[R] M)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (LinearMap.ker f × Q) ≃ₗ[R] (LinearMap.ker g × P) := by
  classical
  let s : P →ₗ[R] Q := (Module.projective_lifting_property g f hg).choose
  have hs : g.comp s = f := (Module.projective_lifting_property g f hg).choose_spec
  let t : Q →ₗ[R] P := (Module.projective_lifting_property f g hf).choose
  have ht : f.comp t = g := (Module.projective_lifting_property f g hf).choose_spec
  have hgs : ∀ p, g (s p) = f p := fun p => DFunLike.congr_fun hs p
  have hft : ∀ q, f (t q) = g q := fun q => DFunLike.congr_fun ht q
  let X : Submodule R (P × Q) :=
    { carrier := {x | f x.1 = g x.2}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        show f (x.1 + y.1) = g (x.2 + y.2)
        rw [map_add, map_add, hx, hy]
      smul_mem' := fun r {x} hx => by
        show f (r • x.1) = g (r • x.2)
        rw [map_smul, map_smul, hx] }
  let e1 : (LinearMap.ker f × Q) ≃ₗ[R] X :=
    { toFun := fun ⟨⟨p, hp⟩, q⟩ => ⟨⟨p + t q, q⟩, by
        show f (p + t q) = g q
        rw [map_add, LinearMap.mem_ker.mp hp, hft, zero_add]⟩
      invFun := fun ⟨⟨p, q⟩, hpq⟩ =>
        (⟨p - t q, by
          simp only [LinearMap.mem_ker, map_sub, hft]
          exact sub_eq_zero.mpr hpq⟩, q)
      map_add' := fun ⟨⟨p₁, _⟩, q₁⟩ ⟨⟨p₂, _⟩, q₂⟩ => by
        ext
        · simp [map_add]; abel
        · rfl
      map_smul' := fun r ⟨⟨p, _⟩, q⟩ => by
        ext
        · simp [map_smul, smul_add]
        · rfl
      left_inv := fun ⟨⟨p, _⟩, q⟩ => by
        apply Prod.ext
        · ext; simp
        · rfl
      right_inv := fun ⟨⟨p, q⟩, _⟩ => by
        ext
        · simp
        · rfl }
  let e2 : X ≃ₗ[R] (LinearMap.ker g × P) :=
    { toFun := fun ⟨⟨p, q⟩, hpq⟩ =>
        (⟨q - s p, by
          simp only [LinearMap.mem_ker, map_sub, hgs]
          exact sub_eq_zero.mpr hpq.symm⟩, p)
      invFun := fun ⟨⟨q, hq⟩, p⟩ => ⟨⟨p, q + s p⟩, by
        show f p = g (q + s p)
        rw [map_add, LinearMap.mem_ker.mp hq, hgs, zero_add]⟩
      map_add' := fun ⟨⟨p₁, q₁⟩, _⟩ ⟨⟨p₂, q₂⟩, _⟩ => by
        apply Prod.ext
        · ext; simp [map_add]; abel
        · rfl
      map_smul' := fun r ⟨⟨p, q⟩, _⟩ => by
        apply Prod.ext
        · ext; simp [map_smul, smul_sub]
        · rfl
      left_inv := fun ⟨⟨p, q⟩, _⟩ => by
        ext
        · rfl
        · simp
      right_inv := fun ⟨⟨q, _⟩, p⟩ => by
        apply Prod.ext
        · ext; simp
        · rfl }
  exact e1.trans e2

private lemma isFP_ker_of_surjective {R : Type} [Ring R] {n : ℕ}
    {Q M : Type} [AddCommGroup Q] [AddCommGroup M] [Module R Q] [Module R M]
    [Module.Finite R Q] [Module.Projective R Q]
    (g : Q →ₗ[R] M) (hg : Function.Surjective g)
    (hM : IsFP R (n + 1) M) : IsFP R n (LinearMap.ker g) := by
  obtain ⟨P, _, _, hFin, hProj, f, hf, hk⟩ := hM
  have h1 : IsFP R n (LinearMap.ker f × Q) := isFP_prod_proj hk
  have h2 : IsFP R n (LinearMap.ker g × P) :=
    isFP_of_linearEquiv (schanuel f g hf hg) h1
  exact isFP_of_prod_proj h2

private lemma isFP_middle_eq {R : Type} [Ring R] :
    ∀ (k : ℕ)
      {M' M M'' : Type} [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
      [Module R M'] [Module R M] [Module R M'']
      (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
      Function.Injective f →
      Function.Surjective g →
      LinearMap.range f = LinearMap.ker g →
      IsFP R k M' → IsFP R k M'' → IsFP R k M := by
  intro k
  induction k with
  | zero =>
    intro M' M M'' _ _ _ _ _ _ f g hf hg hfg hM' hM''
    obtain ⟨P', _, _, hFin', hProj', π', hπ'⟩ := hM'
    obtain ⟨P'', _, _, hFin'', hProj'', π'', hπ''⟩ := hM''
    obtain ⟨s, hs⟩ := Module.projective_lifting_property g π'' hg
    let π : P' × P'' →ₗ[R] M := LinearMap.coprod (f.comp π') s
    have hπ : Function.Surjective π := fun m => by
      obtain ⟨p'', hp''⟩ := hπ'' (g m)
      have hgm : m - s p'' ∈ LinearMap.ker g := by
        simp only [LinearMap.mem_ker, map_sub]
        have hgs : g (s p'') = π'' p'' := DFunLike.congr_fun hs p''
        rw [hgs, hp'', sub_self]
      rw [← hfg] at hgm
      obtain ⟨m', hm'⟩ := hgm
      obtain ⟨p', hp'⟩ := hπ' m'
      refine ⟨(p', p''), ?_⟩
      simp only [π, LinearMap.coprod_apply, LinearMap.comp_apply, hp', hm']
      abel
    exact ⟨P' × P'', inferInstance, inferInstance, inferInstance, inferInstance, π, hπ⟩
  | succ k' ih =>
    intro M' M M'' _ _ _ _ _ _ f g hf hg hfg hM' hM''
    obtain ⟨P', _, _, hFin', hProj', π', hπ', hk'⟩ := hM'
    obtain ⟨P'', _, _, hFin'', hProj'', π'', hπ'', hk''⟩ := hM''
    obtain ⟨s, hs⟩ := Module.projective_lifting_property g π'' hg
    have hgs : ∀ p'', g (s p'') = π'' p'' := fun p'' => DFunLike.congr_fun hs p''
    let π : P' × P'' →ₗ[R] M := LinearMap.coprod (f.comp π') s
    have hπ : Function.Surjective π := fun m => by
      obtain ⟨p'', hp''⟩ := hπ'' (g m)
      have hgm : m - s p'' ∈ LinearMap.ker g := by
        simp only [LinearMap.mem_ker, map_sub, hgs, hp'', sub_self]
      rw [← hfg] at hgm
      obtain ⟨m', hm'⟩ := hgm
      obtain ⟨p', hp'⟩ := hπ' m'
      refine ⟨(p', p''), ?_⟩
      simp only [π, LinearMap.coprod_apply, LinearMap.comp_apply, hp', hm']
      abel
    let fK : LinearMap.ker π' →ₗ[R] LinearMap.ker π :=
      { toFun := fun ⟨p', hp'⟩ => ⟨(p', 0), by
          simp [π, LinearMap.mem_ker.mp hp']⟩
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp }
    let gK : LinearMap.ker π →ₗ[R] LinearMap.ker π'' :=
      { toFun := fun ⟨⟨p', p''⟩, hp⟩ => ⟨p'', by
          have h0 : f (π' p') + s p'' = 0 := by simpa [π] using hp
          have h1 : g (f (π' p')) = 0 := by
            rw [← LinearMap.mem_ker, ← hfg]
            exact ⟨π' p', rfl⟩
          have h2 : g (f (π' p') + s p'') = 0 := by rw [h0, map_zero]
          rw [map_add, h1, zero_add, hgs] at h2
          exact h2⟩
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp }
    have hfK : Function.Injective fK := fun ⟨p₁, _⟩ ⟨p₂, _⟩ h => by
      ext
      exact congrArg (fun x => x.1.1) h
    have hgK : Function.Surjective gK := fun ⟨p'', hp''⟩ => by
      have hsp : -s p'' ∈ LinearMap.ker g := by
        simp only [LinearMap.mem_ker, map_neg, hgs, LinearMap.mem_ker.mp hp'', neg_zero]
      rw [← hfg] at hsp
      obtain ⟨m', hm'⟩ := hsp
      obtain ⟨p', hp'⟩ := hπ' m'
      refine ⟨⟨(p', p''), ?_⟩, rfl⟩
      simp only [LinearMap.mem_ker, π, LinearMap.coprod_apply, LinearMap.comp_apply, hp', hm',
        neg_add_cancel]
    have hfgK : LinearMap.range fK = LinearMap.ker gK := by
      ext ⟨⟨p', p''⟩, hp⟩
      constructor
      · rintro ⟨⟨x, hx⟩, hEq⟩
        have h2 : p'' = 0 := (congrArg (fun z => z.1.2) hEq).symm
        rw [LinearMap.mem_ker]
        ext
        exact h2
      · intro hker
        have hp'' : p'' = 0 := congrArg Subtype.val hker
        have h0 : f (π' p') = 0 := by
          have := hp
          simp only [LinearMap.mem_ker, π, LinearMap.coprod_apply, LinearMap.comp_apply, hp'',
            map_zero, add_zero] at this
          exact this
        have hπ'0 : π' p' = 0 := hf (by simpa using h0)
        refine ⟨⟨p', hπ'0⟩, ?_⟩
        ext
        · rfl
        · exact hp''.symm
    refine ⟨P' × P'', inferInstance, inferInstance, inferInstance, inferInstance, π, hπ,
      ih fK gK hfK hgK hfgK hk' hk''⟩

private lemma isFP_middle {R : Type} [Ring R]
    {M' M M'' : Type} [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    {n m : ℕ} (hM' : IsFP R n M') (hM'' : IsFP R m M'') : IsFP R (min n m) M :=
  isFP_middle_eq (min n m) f g hf hg hfg
    (isFP_mono (min_le_left n m) hM')
    (isFP_mono (min_le_right n m) hM'')

private lemma kernel_ses {R : Type} [Ring R]
    {P M' M M'' : Type} [AddCommGroup P] [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R P] [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (π : P →ₗ[R] M)
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (hπ : Function.Surjective π) :
    ∃ (ι : LinearMap.ker π →ₗ[R] LinearMap.ker (g.comp π))
      (ρ : LinearMap.ker (g.comp π) →ₗ[R] M'),
      Function.Injective ι ∧
      Function.Surjective ρ ∧
      LinearMap.range ι = LinearMap.ker ρ := by
  let ι : LinearMap.ker π →ₗ[R] LinearMap.ker (g.comp π) :=
    { toFun := fun ⟨p, hp⟩ => ⟨p, by
        simp [LinearMap.mem_ker.mp hp]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : Function.Injective ι := fun ⟨p₁, _⟩ ⟨p₂, _⟩ h =>
    Subtype.ext (congrArg (fun x : LinearMap.ker (g.comp π) => x.1) h)
  let eRange : M' ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  let ρ : LinearMap.ker (g.comp π) →ₗ[R] M' :=
    { toFun := fun ⟨p, hp⟩ => eRange.symm ⟨π p, by
        rw [hfg]; exact hp⟩
      map_add' := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => by
        show eRange.symm ⟨π (p₁ + p₂), _⟩ =
          eRange.symm ⟨π p₁, _⟩ + eRange.symm ⟨π p₂, _⟩
        rw [← map_add]
        congr 1
        exact Subtype.ext (map_add π p₁ p₂)
      map_smul' := fun r ⟨p, hp⟩ => by
        show eRange.symm ⟨π (r • p), _⟩ = r • eRange.symm ⟨π p, _⟩
        rw [← map_smul]
        congr 1
        exact Subtype.ext (map_smul π r p) }
  have hρ_spec : ∀ x : LinearMap.ker (g.comp π), f (ρ x) = π x.1 := fun ⟨p, hp⟩ => by
    have h1 := eRange.apply_symm_apply ⟨π p, by rw [hfg]; exact hp⟩
    exact congrArg Subtype.val h1
  have hρ : Function.Surjective ρ := fun m' => by
    obtain ⟨p, hp⟩ := hπ (f m')
    have hpker : p ∈ LinearMap.ker (g.comp π) := by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, hp]
      rw [← LinearMap.mem_ker, ← hfg]
      exact ⟨m', rfl⟩
    refine ⟨⟨p, hpker⟩, hf ?_⟩
    rw [hρ_spec ⟨p, hpker⟩, hp]
  have hιρ : LinearMap.range ι = LinearMap.ker ρ := by
    ext ⟨p, hp⟩
    constructor
    · rintro ⟨⟨q, hq⟩, hEq⟩
      have hpq : p = q := (congrArg (fun x : LinearMap.ker (g.comp π) => x.1) hEq).symm
      rw [LinearMap.mem_ker]
      apply hf
      rw [hρ_spec ⟨p, hp⟩, map_zero]
      change π p = 0
      rw [hpq]
      exact LinearMap.mem_ker.mp hq
    · intro hker
      have hπp : π p = 0 := by
        rw [← hρ_spec ⟨p, hp⟩, LinearMap.mem_ker.mp hker, map_zero]
      exact ⟨⟨p, hπp⟩, rfl⟩
  exact ⟨ι, ρ, hι, hρ, hιρ⟩

private lemma isFP_right {R : Type} [Ring R]
    {M' M M'' : Type} [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    {n m : ℕ} (hM' : IsFP R n M') (hM : IsFP R m M) : IsFP R (min (n + 1) m) M'' := by
  cases m with
  | zero =>
    rw [min_zero, isFP_zero_iff_finite]
    rw [isFP_zero_iff_finite] at hM
    exact Module.Finite.of_surjective g hg
  | succ m' =>
    obtain ⟨P, _, _, hFin, hProj, π, hπ, hkπ⟩ := hM
    obtain ⟨ι, ρ, hι, hρ, hιρ⟩ := kernel_ses f g π hf hfg hπ
    have hkψ : IsFP R (min m' n) (LinearMap.ker (g.comp π)) :=
      isFP_middle ι ρ hι hρ hιρ hkπ hM'
    have hmin : min (n + 1) (m' + 1) = min m' n + 1 := by omega
    rw [hmin]
    exact ⟨P, inferInstance, inferInstance, hFin, hProj, g.comp π, hg.comp hπ, hkψ⟩

private lemma isFP_left {R : Type} [Ring R]
    {M' M M'' : Type} [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    {n m : ℕ} (hM : IsFP R n M) (hM'' : IsFP R (m + 1) M'') : IsFP R (min n m) M' := by
  cases n with
  | zero =>
    obtain ⟨P, _, _, hFin, hProj, π, hπ⟩ := hM
    obtain ⟨ι, ρ, _, hρ, _⟩ := kernel_ses f g π hf hfg hπ
    have hkψ : IsFP R m (LinearMap.ker (g.comp π)) :=
      isFP_ker_of_surjective (g.comp π) (hg.comp hπ) hM''
    have hkψ0 : IsFP R 0 (LinearMap.ker (g.comp π)) := isFP_mono (Nat.zero_le m) hkψ
    rw [Nat.zero_min, isFP_zero_iff_finite]
    rw [isFP_zero_iff_finite] at hkψ0
    exact Module.Finite.of_surjective ρ hρ
  | succ n' =>
    obtain ⟨P, _, _, hFin, hProj, π, hπ, hkπ⟩ := hM
    obtain ⟨ι, ρ, hι, hρ, hιρ⟩ := kernel_ses f g π hf hfg hπ
    have hkψ : IsFP R m (LinearMap.ker (g.comp π)) :=
      isFP_ker_of_surjective (g.comp π) (hg.comp hπ) hM''
    exact isFP_right ι ρ hι hρ hιρ hkπ hkψ

end OMA.S_mo_302509.Proof

theorem OMA.solution : type_of% @OMA.S_mo_302509.main := by
  intro R _ M' M M'' _ _ _ _ _ _ f g hf hg hfg
  refine ⟨?_, ?_, ?_⟩
  · intro n m hM hM''
    exact OMA.S_mo_302509.Proof.isFP_left f g hf hg hfg hM hM''
  · intro n m hM' hM''
    exact OMA.S_mo_302509.Proof.isFP_middle f g hf hg hfg hM' hM''
  · intro n m hM' hM
    exact OMA.S_mo_302509.Proof.isFP_right f g hf hg hfg hM' hM
