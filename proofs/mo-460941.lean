import OMAStatements.S_mo_460941

open CategoryTheory OMA.S_mo_460941

namespace MO460941Proof

section LinearAlgebra

variable {R : Type} [CommRing R]

-- Stable isomorphism implies ProjectivelyIso via the explicit Heller-Schanuel kernel retraction
lemma projectivelyIso_of_stableIso
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (α : M →ₗ[R] N) (α' : N →ₗ[R] M)
    (h1 : StableEq (α'.comp α) LinearMap.id)
    (h2 : StableEq (α.comp α') LinearMap.id) :
    ProjectivelyIso R M N := by
  rcases h1 with ⟨P₁, _, _, hP₁fin, hP₁proj, g₁, h₁, hfac₁⟩
  rcases h2 with ⟨P₂, _, _, hP₂fin, hP₂proj, g₂, h₂, hfac₂⟩
  -- α' ∘ α - id_M = h₁ ∘ g₁, so α'(α m) - h₁(g₁ m) = m
  -- α ∘ α' - id_N = h₂ ∘ g₂, so α(α' n) - h₂(g₂ n) = n
  let s : M →ₗ[R] N × P₁ := LinearMap.prod α (-g₁)
  let r : N × P₁ →ₗ[R] M := LinearMap.coprod α' h₁
  have hrs : ∀ m : M, r (s m) = m := by
    intro m
    have heq := LinearMap.congr_fun hfac₁ m
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at heq
    change α' (α m) + h₁ (-g₁ m) = m
    rw [map_neg, ← heq]
    abel
  let K := LinearMap.ker r
  -- Linear equiv M × K ≃ₗ[R] N × P₁
  let e : (M × K) ≃ₗ[R] (N × P₁) :=
    { toFun := fun p => s p.1 + p.2.1
      invFun := fun z => (r z, ⟨z - s (r z), by
        rw [LinearMap.mem_ker, map_sub, hrs, sub_self]⟩)
      map_add' := fun a b => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        abel
      map_smul' := fun c a => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul, RingHom.id_apply, smul_add]
      left_inv := fun ⟨m, ⟨k, hk⟩⟩ => by
        rw [LinearMap.mem_ker] at hk
        apply Prod.ext
        · dsimp; rw [map_add, hrs, hk, add_zero]
        · apply Subtype.ext; dsimp; rw [map_add, hrs, hk, add_zero, add_sub_cancel_left]
      right_inv := fun z => by
        simp only [add_sub_cancel] }
  -- Show K is a retract of P₂ × P₁, hence Module.Finite and Module.Projective
  let G : K →ₗ[R] P₂ × P₁ :=
    { toFun := fun k => (g₂ k.1.1, k.1.2)
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }
  let H₀ : P₂ × P₁ →ₗ[R] N × P₁ :=
    { toFun := fun q => (-h₂ q.1 - α (h₁ q.2), q.2)
      map_add' := fun a b => by
        ext
        · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
        · simp
      map_smul' := fun c a => by
        ext
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_neg, smul_sub, RingHom.id_apply]
        · simp }
  let π : N × P₁ →ₗ[R] K :=
    { toFun := fun z => ⟨z - s (r z), by rw [LinearMap.mem_ker, map_sub, hrs, sub_self]⟩
      map_add' := fun a b => by
        ext <;> simp only [map_add, Submodule.coe_add, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> abel
      map_smul' := fun c a => by
        ext <;> simp only [map_smul, SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
          smul_sub, RingHom.id_apply] }
  let H : P₂ × P₁ →ₗ[R] K := π.comp H₀
  have hHG : H.comp G = LinearMap.id := by
    ext ⟨⟨y, p⟩, hk⟩
    · -- First coordinate: show H₀(G k) = (y, p), then π(y, p) = (y, p)
      rw [LinearMap.mem_ker] at hk
      simp only [r, LinearMap.coprod_apply] at hk
      have hα_hk : α (α' y) + α (h₁ p) = 0 := by rw [← map_add, hk, map_zero]
      have heq2 := LinearMap.congr_fun hfac₂ y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at heq2
      have hy : -h₂ (g₂ y) - α (h₁ p) = y := by
        calc -h₂ (g₂ y) - α (h₁ p)
            = -(α (α' y) - y) - α (h₁ p) := by rw [← heq2]
          _ = y - (α (α' y) + α (h₁ p)) := by abel
          _ = y - 0 := by rw [hα_hk]
          _ = y := sub_zero y
      simp only [LinearMap.comp_apply, LinearMap.id_apply, H, G, π, H₀, LinearMap.coe_mk,
        AddHom.coe_mk, hy]
      have hr0 : r (y, p) = 0 := by simp [r, hk]
      simp [hr0]
    · rw [LinearMap.mem_ker] at hk
      simp only [r, LinearMap.coprod_apply] at hk
      have hα_hk : α (α' y) + α (h₁ p) = 0 := by rw [← map_add, hk, map_zero]
      have heq2 := LinearMap.congr_fun hfac₂ y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at heq2
      have hy : -h₂ (g₂ y) - α (h₁ p) = y := by
        calc -h₂ (g₂ y) - α (h₁ p)
            = -(α (α' y) - y) - α (h₁ p) := by rw [← heq2]
          _ = y - (α (α' y) + α (h₁ p)) := by abel
          _ = y - 0 := by rw [hα_hk]
          _ = y := sub_zero y
      simp only [LinearMap.comp_apply, LinearMap.id_apply, H, G, π, H₀, LinearMap.coe_mk,
        AddHom.coe_mk, hy]
      have hr0 : r (y, p) = 0 := by simp [r, hk]
      simp [hr0]
  have hH_surj : Function.Surjective H := fun k => ⟨G k, by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hHG k⟩
  have hKfin : Module.Finite R K := Module.Finite.of_surjective H hH_surj
  have hKproj : Module.Projective R K := Module.Projective.of_split G H hHG
  exact ⟨K, P₁, inferInstance, inferInstance, inferInstance, inferInstance,
    hKfin, hKproj, hP₁fin, hP₁proj, ⟨e⟩⟩

lemma projectivelyIso_prod_right
    {M N I : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup I] [Module R I]
    (hMN : ProjectivelyIso R M N) (hIfin : Module.Finite R I) (hIproj : Module.Projective R I) :
    ProjectivelyIso R M (N × I) := by
  rcases hMN with ⟨P, Q, _, _, _, _, hPfin, hPproj, hQfin, hQproj, ⟨e⟩⟩
  let e' : (M × (P × I)) ≃ₗ[R] ((N × I) × Q) :=
    (LinearEquiv.prodAssoc R M P I).symm.trans
      ((e.prodCongr (LinearEquiv.refl R I)).trans
        ((LinearEquiv.prodAssoc R N Q I).trans
          (((LinearEquiv.refl R N).prodCongr (LinearEquiv.prodComm R Q I)).trans
            (LinearEquiv.prodAssoc R N I Q).symm)))
  exact ⟨P × I, Q, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hQfin, hQproj, ⟨e'⟩⟩

-- Ext vanishing helpers using Abelian.Ext.mk₀ and functoriality
lemma ext_subsingleton_of_retract
    {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (s : X →ₗ[R] Y) (r : Y →ₗ[R] X) (hrs : r.comp s = LinearMap.id)
    (n : ℕ) (hY : Subsingleton (Abelian.Ext (ModuleCat.of R Y) (ModuleCat.of R R) n)) :
    Subsingleton (Abelian.Ext (ModuleCat.of R X) (ModuleCat.of R R) n) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ e : Abelian.Ext (ModuleCat.of R X) (ModuleCat.of R R) n, e = 0 := by
    intro e
    have hcomp : ModuleCat.ofHom s ≫ ModuleCat.ofHom r = 𝟙 (ModuleCat.of R X) := by
      rw [← ModuleCat.ofHom_comp, hrs, ModuleCat.ofHom_id]
    have he1 : (Abelian.Ext.mk₀ (ModuleCat.ofHom s ≫ ModuleCat.ofHom r)).comp e (zero_add n) = e := by
      rw [hcomp, Abelian.Ext.mk₀_id_comp]
    rw [← he1, ← Abelian.Ext.mk₀_comp_mk₀_assoc]
    have hmid : (Abelian.Ext.mk₀ (ModuleCat.ofHom r)).comp e (zero_add n) = 0 :=
      Subsingleton.elim _ _
    rw [hmid, Abelian.Ext.comp_zero]
  rw [hzero a, hzero b]

lemma ext_subsingleton_prod
    {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (n : ℕ)
    (hA : Subsingleton (Abelian.Ext (ModuleCat.of R A) (ModuleCat.of R R) n))
    (hB : Subsingleton (Abelian.Ext (ModuleCat.of R B) (ModuleCat.of R R) n)) :
    Subsingleton (Abelian.Ext (ModuleCat.of R (A × B)) (ModuleCat.of R R) n) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ e : Abelian.Ext (ModuleCat.of R (A × B)) (ModuleCat.of R R) n, e = 0 := by
    intro e
    let fstM : ModuleCat.of R (A × B) ⟶ ModuleCat.of R A := ModuleCat.ofHom (LinearMap.fst R A B)
    let sndM : ModuleCat.of R (A × B) ⟶ ModuleCat.of R B := ModuleCat.ofHom (LinearMap.snd R A B)
    let inlM : ModuleCat.of R A ⟶ ModuleCat.of R (A × B) := ModuleCat.ofHom (LinearMap.inl R A B)
    let inrM : ModuleCat.of R B ⟶ ModuleCat.of R (A × B) := ModuleCat.ofHom (LinearMap.inr R A B)
    have hid : fstM ≫ inlM + sndM ≫ inrM = 𝟙 (ModuleCat.of R (A × B)) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨x, y⟩
      apply Prod.ext <;> simp [fstM, sndM, inlM, inrM]
    calc e = (Abelian.Ext.mk₀ (𝟙 (ModuleCat.of R (A × B)))).comp e (zero_add n) :=
          (Abelian.Ext.mk₀_id_comp e).symm
      _ = (Abelian.Ext.mk₀ (fstM ≫ inlM + sndM ≫ inrM)).comp e (zero_add n) := by rw [hid]
      _ = (Abelian.Ext.mk₀ (fstM ≫ inlM)).comp e (zero_add n) +
            (Abelian.Ext.mk₀ (sndM ≫ inrM)).comp e (zero_add n) := by
          rw [Abelian.Ext.mk₀_add, Abelian.Ext.add_comp]
      _ = (Abelian.Ext.mk₀ fstM).comp ((Abelian.Ext.mk₀ inlM).comp e (zero_add n)) (zero_add n) +
            (Abelian.Ext.mk₀ sndM).comp ((Abelian.Ext.mk₀ inrM).comp e (zero_add n)) (zero_add n) := by
          rw [Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.mk₀_comp_mk₀_assoc]
      _ = (Abelian.Ext.mk₀ fstM).comp 0 (zero_add n) +
            (Abelian.Ext.mk₀ sndM).comp 0 (zero_add n) := by
          rw [Subsingleton.elim ((Abelian.Ext.mk₀ inlM).comp e (zero_add n)) 0,
              Subsingleton.elim ((Abelian.Ext.mk₀ inrM).comp e (zero_add n)) 0]
      _ = 0 := by rw [Abelian.Ext.comp_zero, Abelian.Ext.comp_zero, add_zero]
  rw [hzero a, hzero b]

lemma isMCM_prod_projective
    {N I : Type} [AddCommGroup N] [Module R N] [AddCommGroup I] [Module R I]
    (hN : IsMCM R N) (hIfin : Module.Finite R I) (hIproj : Module.Projective R I) :
    IsMCM R (N × I) := by
  haveI : Module.Finite R N := hN.1
  refine ⟨inferInstance, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    have hIext : Subsingleton (Abelian.Ext (ModuleCat.of R I) (ModuleCat.of R R) (m + 1)) :=
      Abelian.Ext.subsingleton_of_projective (ModuleCat.of R I) (ModuleCat.of R R) m
    exact ext_subsingleton_prod (m + 1) (hN.2 (m + 1) hn) hIext

lemma isMCM_of_stableRetract
    {L C : Type} [AddCommGroup L] [Module R L] [AddCommGroup C] [Module R C]
    (hL : IsMCM R L) (γ : L →ₗ[R] C) (γ' : C →ₗ[R] L)
    (h : StableEq (γ.comp γ') LinearMap.id) :
    IsMCM R C := by
  rcases h with ⟨P, _, _, hPfin, hPproj, gP, hP, hfac⟩
  let s : C →ₗ[R] L × P := LinearMap.prod γ' (-gP)
  let r : L × P →ₗ[R] C := LinearMap.coprod γ hP
  have hrs : r.comp s = LinearMap.id := by
    ext c
    have heq := LinearMap.congr_fun hfac c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at heq
    simp only [r, s, LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply,
      LinearMap.neg_apply, map_neg, LinearMap.id_apply]
    have : γ (γ' c) - hP (gP c) = c := by
      calc γ (γ' c) - hP (gP c) = γ (γ' c) - (γ (γ' c) - c) := by rw [← heq]
        _ = c := by abel
    simpa [sub_eq_add_neg] using this
  have hLP : IsMCM R (L × P) := isMCM_prod_projective hL hPfin hPproj
  haveI : Module.Finite R (L × P) := hLP.1
  have hr_surj : Function.Surjective r := fun c => ⟨s c, by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hrs c⟩
  refine ⟨Module.Finite.of_surjective r hr_surj, fun n hn => ?_⟩
  exact ext_subsingleton_of_retract s r hrs n (hLP.2 n hn)

-- Pushout of a monomorphism i₀ : M₀ → I₀ along f : M₀ → N₀ gives a short exact sequence 0 → M₀ → N₀ × I₀ → C → 0
lemma isShortExact_of_isPushout
    {M₀ N₀ I₀ C : Type}
    [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup N₀] [Module R N₀]
    [AddCommGroup I₀] [Module R I₀]
    [AddCommGroup C] [Module R C]
    (f : M₀ →ₗ[R] N₀) (i₀ : M₀ →ₗ[R] I₀) (g : N₀ →ₗ[R] C) (q : I₀ →ₗ[R] C)
    (hi₀ : Function.Injective i₀)
    (hpo : IsPushout (ModuleCat.ofHom f) (ModuleCat.ofHom i₀) (ModuleCat.ofHom g) (ModuleCat.ofHom q)) :
    IsShortExact (LinearMap.prod f (-i₀)) (LinearMap.coprod g q) := by
  let φ : M₀ →ₗ[R] N₀ × I₀ := LinearMap.prod f (-i₀)
  let ψ : N₀ × I₀ →ₗ[R] C := LinearMap.coprod g q
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have h2 : -i₀ a = -i₀ b := congrArg Prod.snd hab
    exact hi₀ (neg_inj.mp h2)
  -- Build the concrete quotient pushout Q = (N₀ × I₀) ⧸ range φ
  let Q := (N₀ × I₀) ⧸ LinearMap.range φ
  let gQ : N₀ →ₗ[R] Q := (LinearMap.range φ).mkQ.comp (LinearMap.inl R N₀ I₀)
  let qQ : I₀ →ₗ[R] Q := (LinearMap.range φ).mkQ.comp (LinearMap.inr R N₀ I₀)
  have hcomm : ModuleCat.ofHom f ≫ ModuleCat.ofHom gQ = ModuleCat.ofHom i₀ ≫ ModuleCat.ofHom qQ := by
    ext m
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, gQ, qQ,
      LinearMap.inl_apply, LinearMap.inr_apply]
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨m, by ext <;> simp [φ]⟩
  let coconeQ : Limits.PushoutCocone (ModuleCat.ofHom f) (ModuleCat.ofHom i₀) :=
    Limits.PushoutCocone.mk (ModuleCat.ofHom gQ) (ModuleCat.ofHom qQ) hcomm
  have hcolimQ : Limits.IsColimit coconeQ :=
    Limits.PushoutCocone.IsColimit.mk hcomm
      (fun s =>
        let u : N₀ × I₀ →ₗ[R] s.pt := LinearMap.coprod s.inl.hom s.inr.hom
        have hker : LinearMap.range φ ≤ LinearMap.ker u := by
          rintro _ ⟨m, rfl⟩
          rw [LinearMap.mem_ker]
          have hs := congrArg (fun k : ModuleCat.of R M₀ ⟶ s.pt => k.hom m) s.condition
          simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply] at hs
          change s.inl.hom (f m) + s.inr.hom (-i₀ m) = 0
          rw [map_neg, hs, add_neg_cancel]
        ModuleCat.ofHom (Submodule.liftQ (LinearMap.range φ) u hker))
      (fun s => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro n
        change s.inl.hom n + s.inr.hom 0 = s.inl.hom n
        simp)
      (fun s => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change s.inl.hom 0 + s.inr.hom x = s.inr.hom x
        simp)
      (fun s m hml hmr => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        obtain ⟨⟨n, x⟩, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range φ) z
        have h1 := congrArg (fun k : ModuleCat.of R N₀ ⟶ s.pt => k.hom n) hml
        have h2 := congrArg (fun k : ModuleCat.of R I₀ ⟶ s.pt => k.hom x) hmr
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, gQ, qQ,
          LinearMap.inl_apply, LinearMap.inr_apply] at h1 h2
        have hsplit : (LinearMap.range φ).mkQ (n, x) =
            (LinearMap.range φ).mkQ (n, 0) + (LinearMap.range φ).mkQ (0, x) := by
          rw [← map_add]; congr 1; ext <;> simp
        conv_lhs => rw [hsplit]
        rw [map_add, h1, h2]
        rfl)
  let iso : ModuleCat.of R C ≅ ModuleCat.of R Q :=
    Limits.IsColimit.coconePointUniqueUpToIso hpo.isColimit hcolimQ
  have hiso_g : ModuleCat.ofHom g ≫ iso.hom = ModuleCat.ofHom gQ :=
    Limits.IsColimit.comp_coconePointUniqueUpToIso_hom hpo.isColimit hcolimQ Limits.WalkingSpan.left
  have hiso_q : ModuleCat.ofHom q ≫ iso.hom = ModuleCat.ofHom qQ :=
    Limits.IsColimit.comp_coconePointUniqueUpToIso_hom hpo.isColimit hcolimQ Limits.WalkingSpan.right
  have hiso_ψ : ∀ z : N₀ × I₀, iso.hom.hom (ψ z) = (LinearMap.range φ).mkQ z := by
    rintro ⟨n, x⟩
    have hg := congrArg (fun k : ModuleCat.of R N₀ ⟶ ModuleCat.of R Q => k.hom n) hiso_g
    have hq := congrArg (fun k : ModuleCat.of R I₀ ⟶ ModuleCat.of R Q => k.hom x) hiso_q
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, gQ, qQ,
      LinearMap.inl_apply, LinearMap.inr_apply] at hg hq
    simp only [ψ, LinearMap.coprod_apply, map_add, hg, hq]
    rw [← map_add]; congr 1; ext <;> simp
  have hiso_inv_hom : ∀ c : C, iso.inv.hom (iso.hom.hom c) = c := fun c => by
    have := congrArg (fun k : ModuleCat.of R C ⟶ ModuleCat.of R C => k.hom c) iso.hom_inv_id
    simpa using this
  have hiso_hom_inv : ∀ y : Q, iso.hom.hom (iso.inv.hom y) = y := fun y => by
    have := congrArg (fun k : ModuleCat.of R Q ⟶ ModuleCat.of R Q => k.hom y) iso.inv_hom_id
    simpa using this
  refine ⟨hφ_inj, ?_, ?_⟩
  · intro c
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective (LinearMap.range φ) (iso.hom.hom c)
    refine ⟨z, ?_⟩
    rw [← hiso_inv_hom (ψ z), hiso_ψ z, hz, hiso_inv_hom]
  · intro z
    constructor
    · intro hψz
      have hmk : (LinearMap.range φ).mkQ z = 0 := by rw [← hiso_ψ z, hψz, map_zero]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
      exact hmk
    · rintro ⟨m, rfl⟩
      have hmk : (LinearMap.range φ).mkQ (φ m) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨m, rfl⟩
      rw [← hiso_inv_hom (ψ (φ m)), hiso_ψ (φ m), hmk, map_zero]

end LinearAlgebra

end MO460941Proof

theorem OMA.solution : type_of% @OMA.S_mo_460941.main := by
  intro R _ _ _ _hGor M N L SM _ _ _ _ _ _ _ _ u v w htri
  rcases htri with ⟨hM, hN, hL, _hSM,
    I_M, _, _, i_M, p_M, _hIMfin, _hIMproj, _hsesM,
    M₀, N₀, I₀, SM₀, C, _, _, _, _, _, _, _, _, _, _,
    i₀, p₀, f, g, q, h,
    hM₀, hN₀, _hSM₀, hI₀fin, hI₀proj, hses₀, hpo, _hhg, _hhq,
    α, α', β, β', γ, γ', δ, δ', k,
    hα1, hα2, hβ1, hβ2, hγ1, hγ2, _hδ1, _hδ2, _hk1, _hk2, _hsq1, _hsq2, _hsq3⟩
  refine ⟨M₀, N₀ × I₀, C, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, LinearMap.prod f (-i₀), LinearMap.coprod g q,
    hM₀,
    MO460941Proof.isMCM_prod_projective hN₀ hI₀fin hI₀proj,
    MO460941Proof.isMCM_of_stableRetract hL γ γ' hγ2,
    MO460941Proof.isShortExact_of_isPushout f i₀ g q hses₀.1 hpo,
    MO460941Proof.projectivelyIso_of_stableIso α α' hα1 hα2,
    MO460941Proof.projectivelyIso_prod_right
      (MO460941Proof.projectivelyIso_of_stableIso β β' hβ1 hβ2) hI₀fin hI₀proj,
    MO460941Proof.projectivelyIso_of_stableIso γ γ' hγ1 hγ2⟩
