import OMAStatements.S_mo_381157
import Mathlib

/-!
# Proof of MathOverflow 381157

Every universal geometric equivalence `f : 𝒳 ⟶ 𝒴` between Deligne-Mumford stacks is an
affine morphism:

1. For any affine scheme `A ⟶ 𝒴`, the 2-fiber product `𝒳_A = CostructuredArrow f yA` is an
   étale stack with a surjective étale atlas `uA`.
2. The representable sheaf `h_{uA}` on `SmallEtale pXA` maps epimorphically to the terminal
   sheaf; pushing forward across the geometric equivalence `f_*` yields a single affine
   surjective étale cover `g : V ⟶ A` and a section `η : h_{V, 𝒳_A} ⟶ h_{uA}`.
3. Evaluating `η` on `U_V = uA ×_A V` produces an idempotent `E : U_V ⟶ U_V` lifted to
   `Etilde : uA_V ⟶ uA_V` whose equalizer `S₀ = equalizer E (𝟙 U_V)` lifts to a terminal
   object `s₀` of `𝒳_V = CostructuredArrow f yV`.
4. Applying the universal geometric equivalence at `V` to classify subterminal sheaves on
   `SmallEtale pXV` and `V.Etale` shows that `W ↦ fV ⁻¹ᵁ W : V.Opens → S₀.Opens` is
   bijective, hence `fV` is a homeomorphism and `S₀` is affine.
5. Effective flat descent for the commutative `R`-algebra `C = Γ(S₀, ⊤)` along the étale
   surjective morphism `g : V ⟶ A` yields a descended `R`-subalgebra `D ⊆ C` with
   `S ⊗[R] D ≃ₐ[S] C`, along which `s₀` glues to an affine terminal object of `𝒳_A`.
-/

universe u

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry
  Opposite TopologicalSpace TensorProduct OMA.S_mo_381157

namespace OMA.S_mo_381157_Proof

/-! ### Etale topology on Scheme is subcanonical -/

lemma etaleTopology_le_fppfTopology :
    Scheme.etaleTopology.{u} ≤ Scheme.fppfTopology.{u} := by
  apply Scheme.grothendieckTopology_monotone
  intro X Y f hf
  exact ⟨inferInstance, inferInstance⟩

lemma etaleTopology_subcanonical : Scheme.etaleTopology.{u}.Subcanonical := by
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun Z ↦ ?_
  exact Presieve.isSheaf_of_le _ etaleTopology_le_fppfTopology
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Z))

lemma scheme_hom_eq_of_etale_cover {S T : Scheme.{u}}
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S)
    {g₁ g₂ : S ⟶ T} (h : ∀ i, 𝒰.f i ≫ g₁ = 𝒰.f i ≫ g₂) : g₁ = g₂ := by
  have hsh : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj T) :=
    etaleTopology_subcanonical.isSheaf_of_isRepresentable _
  have hmem : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.etaleTopology S := 𝒰.mem_grothendieckTopology
  have hfam : Presieve.IsSheafFor (yoneda.obj T) (Presieve.ofArrows 𝒰.X 𝒰.f) :=
    hsh.isSheafFor (Presieve.ofArrows 𝒰.X 𝒰.f) hmem
  let x : Presieve.FamilyOfElements (yoneda.obj T) (Presieve.ofArrows 𝒰.X 𝒰.f) :=
    fun _ k _ ↦ k ≫ g₁
  refine hfam.isSeparatedFor x g₁ g₂ (fun _ _ _ ↦ rfl) (fun _ _ hk ↦ ?_)
  obtain ⟨i⟩ := hk
  exact (h i).symm

lemma scheme_hom_glue_of_etale_cover {S T : Scheme.{u}}
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S)
    (gi : ∀ i, 𝒰.X i ⟶ T)
    (hcompat : ∀ (i j : 𝒰.I₀) (Z : Scheme.{u}) (a : Z ⟶ 𝒰.X i) (b : Z ⟶ 𝒰.X j),
      a ≫ 𝒰.f i = b ≫ 𝒰.f j → a ≫ gi i = b ≫ gi j) :
    ∃ g : S ⟶ T, ∀ i, 𝒰.f i ≫ g = gi i := by
  have hsh : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj T) :=
    etaleTopology_subcanonical.isSheaf_of_isRepresentable _
  have hmem : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.etaleTopology S := 𝒰.mem_grothendieckTopology
  have hfam : Presieve.IsSheafFor (yoneda.obj T) (Presieve.ofArrows 𝒰.X 𝒰.f) :=
    hsh.isSheafFor (Presieve.ofArrows 𝒰.X 𝒰.f) hmem
  have hmem_iff : ∀ {Z : Scheme.{u}} {k : Z ⟶ S},
      Presieve.ofArrows 𝒰.X 𝒰.f k ↔ ∃ i : 𝒰.I₀, ∃ hZ : Z = 𝒰.X i, k = eqToHom hZ ≫ 𝒰.f i := by
    intro Z k
    constructor
    · rintro ⟨i⟩; exact ⟨i, rfl, (Category.id_comp _).symm⟩
    · rintro ⟨i, rfl, rfl⟩; simp [Presieve.ofArrows.mk i]
  let x : Presieve.FamilyOfElements (yoneda.obj T) (Presieve.ofArrows 𝒰.X 𝒰.f) :=
    fun Z k hk ↦ by
      have hex := hmem_iff.mp hk
      exact eqToHom (Classical.choose_spec hex).1 ≫ gi (Classical.choose hex)
  have hx_eq : ∀ i : 𝒰.I₀, x (𝒰.f i) ⟨i⟩ = gi i := by
    intro i
    dsimp [x]
    set j := Classical.choose (hmem_iff.mp (Presieve.ofArrows.mk i))
    have hspec := Classical.choose_spec (hmem_iff.mp (Presieve.ofArrows.mk i))
    have hcomp : eqToHom hspec.1 ≫ 𝒰.f j = 𝟙 (𝒰.X i) ≫ 𝒰.f i := by
      rw [Category.id_comp]; exact hspec.2.symm
    simpa using hcompat j i (𝒰.X i) (eqToHom hspec.1) (𝟙 (𝒰.X i)) hcomp
  have hx_compat : x.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    obtain ⟨i⟩ := hf₁
    obtain ⟨j⟩ := hf₂
    change g₁ ≫ x (𝒰.f i) ⟨i⟩ = g₂ ≫ x (𝒰.f j) ⟨j⟩
    rw [hx_eq i, hx_eq j]
    exact hcompat i j Z g₁ g₂ hcomm
  obtain ⟨g, hg, _⟩ := hfam x hx_compat
  refine ⟨g, fun i ↦ ?_⟩
  have := hg (𝒰.f i) ⟨i⟩
  simpa [hx_eq] using this

/-! ### Basic lemmas for `IsFiberedInGroupoids` -/

section Fibered

variable {𝒳 : Type (u + 1)} [Category.{u} 𝒳] {p : 𝒳 ⥤ Scheme.{u}}

lemma isHomLift_domain_eq {R S : Scheme.{u}} {a b : 𝒳} {h : R ⟶ S} {φ : a ⟶ b}
    (H : IsHomLift p h φ) : p.obj a = R := by
  cases H; rfl

lemma isHomLift_codomain_eq {R S : Scheme.{u}} {a b : 𝒳} {h : R ⟶ S} {φ : a ⟶ b}
    (H : IsHomLift p h φ) : p.obj b = S := by
  cases H; rfl

lemma isHomLift_map_eq {R S : Scheme.{u}} {a b : 𝒳} {h : R ⟶ S} {φ : a ⟶ b}
    (H : IsHomLift p h φ) :
    p.map φ = eqToHom (isHomLift_domain_eq H) ≫ h ≫ eqToHom (isHomLift_codomain_eq H).symm := by
  cases H; simp

lemma isHomLift_of_eq {R S : Scheme.{u}} {a b : 𝒳} (h : R ⟶ S) (φ : a ⟶ b)
    (ha : p.obj a = R) (hb : p.obj b = S)
    (hm : p.map φ = eqToHom ha ≫ h ≫ eqToHom hb.symm) : IsHomLift p h φ := by
  subst ha; subst hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  rw [← hm]
  exact .map φ

lemma isHomLift_comp_eq {R S : Scheme.{u}} {a b : 𝒳} {h : R ⟶ S} {φ : a ⟶ b}
    {p' : 𝒳 ⥤ Scheme.{u}} (hp : p = p') (H : IsHomLift p h φ) : IsHomLift p' h φ := by
  subst hp; exact H

lemma _root_.OMA.S_mo_381157.IsFiberedInGroupoids.cancel_right (hp : IsFiberedInGroupoids p)
    {a b c : 𝒳} {χ₁ χ₂ : a ⟶ b} (ψ : b ⟶ c)
    (hbase : p.map χ₁ = p.map χ₂) (hcomp : χ₁ ≫ ψ = χ₂ ≫ ψ) : χ₁ = χ₂ := by
  have hfac : p.map χ₁ ≫ p.map ψ = p.map (χ₁ ≫ ψ) := (p.map_comp χ₁ ψ).symm
  obtain ⟨χ, ⟨_, _⟩, huniq⟩ := hp.cartesian (χ₁ ≫ ψ) ψ (p.map χ₁) hfac
  have h1 : χ₁ = χ := huniq χ₁ ⟨.map χ₁, rfl⟩
  have h2 : χ₂ = χ := huniq χ₂ ⟨hbase ▸ .map χ₂, hcomp.symm⟩
  exact h1.trans h2.symm

lemma _root_.OMA.S_mo_381157.IsFiberedInGroupoids.isIso_of_isIso_map (hp : IsFiberedInGroupoids p)
    {a b : 𝒳} (φ : a ⟶ b) [IsIso (p.map φ)] : IsIso φ := by
  have hfac : inv (p.map φ) ≫ p.map φ = p.map (𝟙 b) := by simp
  obtain ⟨ψ, ⟨hψlift, hψcomp⟩, _⟩ := hp.cartesian (𝟙 b) φ (inv (p.map φ)) hfac
  have hψmap : p.map ψ = inv (p.map φ) := by
    have := isHomLift_map_eq hψlift; simpa using this
  refine ⟨⟨ψ, ?_, hψcomp⟩⟩
  apply hp.cancel_right φ
  · simp [p.map_comp, hψmap]
  · simp [Category.assoc, hψcomp]

lemma _root_.OMA.S_mo_381157.IsFiberedInGroupoids.isIso_of_isHomLift_id
    (hp : IsFiberedInGroupoids p)
    {S : Scheme.{u}} {a b : 𝒳} (φ : a ⟶ b) (hφ : IsHomLift p (𝟙 S) φ) : IsIso φ := by
  have hmap : p.map φ = eqToHom (isHomLift_domain_eq hφ) ≫ 𝟙 S ≫
      eqToHom (isHomLift_codomain_eq hφ).symm := isHomLift_map_eq hφ
  have : IsIso (p.map φ) := by rw [hmap]; infer_instance
  exact hp.isIso_of_isIso_map φ

lemma _root_.OMA.S_mo_381157.IsFiberedInGroupoids.exists_lift_of_eq (hp : IsFiberedInGroupoids p)
    {x : 𝒳} {T S : Scheme.{u}} (hx : p.obj x = S) (h : T ⟶ S) :
    ∃ (x' : 𝒳) (φ : x' ⟶ x), IsHomLift p h φ := by
  subst hx
  exact hp.exists_lift h

end Fibered

/-! ### General gluing and uniqueness of morphisms in an étale stack -/

section EtaleStackLemmas

variable {𝒳 : Type (u + 1)} [Category.{u} 𝒳] {p : 𝒳 ⥤ Scheme.{u}}

lemma _root_.OMA.S_mo_381157.IsEtaleStack.hom_unique_general (hp : IsEtaleStack p)
    {S : Scheme.{u}} {x y : 𝒳}
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S)
    (xi : 𝒰.I₀ → 𝒳) (π : ∀ i, xi i ⟶ x)
    (hπ : ∀ i, IsHomLift p (𝒰.f i) (π i))
    (hx : p.obj x = S)
    {α β : x ⟶ y} (hagree : ∀ i, π i ≫ α = π i ≫ β) : α = β := by
  subst hx
  have hbase : p.map α = p.map β := by
    apply scheme_hom_eq_of_etale_cover 𝒰
    intro i
    have hπi : p.map (π i) = eqToHom (isHomLift_domain_eq (hπ i)) ≫ 𝒰.f i := by
      simpa using isHomLift_map_eq (hπ i)
    have h1 := congrArg p.map (hagree i)
    simp only [p.map_comp, hπi, Category.assoc] at h1
    exact (cancel_epi (eqToHom (isHomLift_domain_eq (hπ i)))).mp h1
  obtain ⟨x', φ, hφ⟩ := hp.exists_lift (p.map α)
  have hφ_map : p.map φ = eqToHom (isHomLift_domain_eq hφ) ≫ p.map α := by
    simpa using isHomLift_map_eq hφ
  obtain ⟨α', ⟨hα'lift, hα'comp⟩, _⟩ :=
    hp.cartesian α φ (eqToHom (isHomLift_domain_eq hφ).symm) (by simp [hφ_map])
  obtain ⟨β', ⟨hβ'lift, hβ'comp⟩, _⟩ :=
    hp.cartesian β φ (eqToHom (isHomLift_domain_eq hφ).symm) (by simp [hφ_map, hbase])
  have hα'id : IsHomLift p (𝟙 (p.obj x)) α' :=
    isHomLift_of_eq (𝟙 (p.obj x)) α' rfl (isHomLift_domain_eq hφ) (by
      simpa using isHomLift_map_eq hα'lift)
  have hβ'id : IsHomLift p (𝟙 (p.obj x)) β' :=
    isHomLift_of_eq (𝟙 (p.obj x)) β' rfl (isHomLift_domain_eq hφ) (by
      simpa using isHomLift_map_eq hβ'lift)
  have hα'eqβ' : α' = β' := by
    apply hp.hom_unique 𝒰 xi π hπ α' β' hα'id hβ'id
    intro i
    apply hp.toIsFiberedInGroupoids.cancel_right φ
    · simp [p.map_comp, isHomLift_map_eq hα'id, isHomLift_map_eq hβ'id]
    · simp only [Category.assoc, hα'comp, hβ'comp, hagree i]
  rw [← hα'comp, ← hβ'comp, hα'eqβ']

lemma _root_.OMA.S_mo_381157.IsEtaleStack.hom_glue_general (hp : IsEtaleStack p)
    {S : Scheme.{u}} {x y : 𝒳}
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S)
    (xi : 𝒰.I₀ → 𝒳) (π : ∀ i, xi i ⟶ x)
    (hπ : ∀ i, IsHomLift p (𝒰.f i) (π i))
    (hx : p.obj x = S)
    (αi : ∀ i, xi i ⟶ y)
    (hcompat : ∀ (i j : 𝒰.I₀) (z : 𝒳) (a : z ⟶ xi i) (b : z ⟶ xi j),
      a ≫ π i = b ≫ π j → a ≫ αi i = b ≫ αi j) :
    ∃ α : x ⟶ y, ∀ i, π i ≫ α = αi i := by
  subst hx
  let gi : ∀ i, 𝒰.X i ⟶ p.obj y := fun i ↦
    eqToHom (isHomLift_domain_eq (hπ i)).symm ≫ p.map (αi i)
  have hgi_compat : ∀ (i j : 𝒰.I₀) (Z : Scheme.{u}) (a : Z ⟶ 𝒰.X i) (b : Z ⟶ 𝒰.X j),
      a ≫ 𝒰.f i = b ≫ 𝒰.f j → a ≫ gi i = b ≫ gi j := by
    intro i j Z a b hab
    obtain ⟨z, za, hza⟩ := hp.toIsFiberedInGroupoids.exists_lift_of_eq
      (isHomLift_domain_eq (hπ i)) a
    have hπi : p.map (π i) = eqToHom (isHomLift_domain_eq (hπ i)) ≫ 𝒰.f i := by
      simpa using isHomLift_map_eq (hπ i)
    have hπj : p.map (π j) = eqToHom (isHomLift_domain_eq (hπ j)) ≫ 𝒰.f j := by
      simpa using isHomLift_map_eq (hπ j)
    have hza_map : p.map za = eqToHom (isHomLift_domain_eq hza) ≫ a ≫
        eqToHom (isHomLift_domain_eq (hπ i)).symm := isHomLift_map_eq hza
    have hfac : (eqToHom (isHomLift_domain_eq hza) ≫ b ≫
        eqToHom (isHomLift_domain_eq (hπ j)).symm) ≫ p.map (π j) = p.map (za ≫ π i) := by
      simp [p.map_comp, hza_map, hπi, hπj, hab]
    obtain ⟨zb, ⟨hzblift, hzbcomp⟩, _⟩ := hp.cartesian (za ≫ π i) (π j)
      (eqToHom (isHomLift_domain_eq hza) ≫ b ≫ eqToHom (isHomLift_domain_eq (hπ j)).symm) hfac
    have hzb_map : p.map zb = eqToHom (isHomLift_domain_eq hza) ≫ b ≫
        eqToHom (isHomLift_domain_eq (hπ j)).symm := by
      simpa using isHomLift_map_eq hzblift
    have hαeq := congrArg p.map (hcompat i j z za zb hzbcomp.symm)
    simp only [p.map_comp, hza_map, hzb_map, Category.assoc] at hαeq
    exact (cancel_epi (eqToHom (isHomLift_domain_eq hza))).mp hαeq
  obtain ⟨g, hg⟩ := scheme_hom_glue_of_etale_cover 𝒰 gi hgi_compat
  obtain ⟨x', φ, hφ⟩ := hp.exists_lift g
  have hφ_map : p.map φ = eqToHom (isHomLift_domain_eq hφ) ≫ g := by
    simpa using isHomLift_map_eq hφ
  have hfac_i : ∀ i,
      (eqToHom (isHomLift_domain_eq (hπ i)) ≫ 𝒰.f i ≫
        eqToHom (isHomLift_domain_eq hφ).symm) ≫ p.map φ = p.map (αi i) := by
    intro i
    simp [hφ_map, hg i, gi]
  let αi' : ∀ i, xi i ⟶ x' := fun i ↦
    Classical.choose (hp.cartesian (αi i) φ
      (eqToHom (isHomLift_domain_eq (hπ i)) ≫ 𝒰.f i ≫ eqToHom (isHomLift_domain_eq hφ).symm)
      (hfac_i i))
  have hαi'_spec : ∀ i,
      IsHomLift p (eqToHom (isHomLift_domain_eq (hπ i)) ≫ 𝒰.f i ≫
        eqToHom (isHomLift_domain_eq hφ).symm) (αi' i) ∧ αi' i ≫ φ = αi i :=
    fun i ↦ (Classical.choose_spec (hp.cartesian (αi i) φ
      (eqToHom (isHomLift_domain_eq (hπ i)) ≫ 𝒰.f i ≫ eqToHom (isHomLift_domain_eq hφ).symm)
      (hfac_i i))).1
  have hαi'_lift : ∀ i, IsHomLift p (𝒰.f i) (αi' i) := fun i ↦
    isHomLift_of_eq (𝒰.f i) (αi' i) (isHomLift_domain_eq (hπ i)) (isHomLift_domain_eq hφ) (by
      simpa using isHomLift_map_eq (hαi'_spec i).1)
  have hαi'_compat : ∀ (i j : 𝒰.I₀) (z : 𝒳) (a : z ⟶ xi i) (b : z ⟶ xi j),
      a ≫ π i = b ≫ π j → a ≫ αi' i = b ≫ αi' j := by
    intro i j z a b hab
    apply hp.toIsFiberedInGroupoids.cancel_right φ
    · have h1 := isHomLift_map_eq (hαi'_lift i)
      have h2 := isHomLift_map_eq (hαi'_lift j)
      have h3 := isHomLift_map_eq (hπ i)
      have h4 := isHomLift_map_eq (hπ j)
      have habm := congrArg p.map hab
      simp only [p.map_comp, h1, h2, h3, h4] at habm ⊢
      simpa [Category.assoc] using
        congrArg (· ≫ eqToHom (isHomLift_domain_eq hφ).symm) habm
    · simp only [Category.assoc, (hαi'_spec i).2, (hαi'_spec j).2, hcompat i j z a b hab]
  obtain ⟨γ, _, hγ⟩ := hp.hom_glue 𝒰 xi π hπ αi' hαi'_lift hαi'_compat
  exact ⟨γ ≫ φ, fun i ↦ by rw [← Category.assoc, hγ i, (hαi'_spec i).2]⟩

end EtaleStackLemmas

/-! ### 2-Fiber product `CostructuredArrow f yA` inherits `IsEtaleStack` -/

section FiberProdStack

variable {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
  {pX : 𝒳 ⥤ Scheme.{u}} {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}

lemma isHomLift_fp_to_X {yA : 𝒴} {R S : Scheme.{u}} {a b : CostructuredArrow f yA}
    {h : R ⟶ S} {φ : a ⟶ b} (H : IsHomLift (fiberProdProj pY f yA) h φ) :
    IsHomLift (f ⋙ pY) h φ.left := by
  cases H
  exact .map φ.left

lemma isHomLift_fp_to_Y {yA : 𝒴} {R S : Scheme.{u}} {a b : CostructuredArrow f yA}
    {h : R ⟶ S} {φ : a ⟶ b} (H : IsHomLift (fiberProdProj pY f yA) h φ) :
    IsHomLift pY h (f.map φ.left) := by
  cases H
  exact .map (f.map φ.left)

lemma isHomLift_X_to_fp {yA : 𝒴} {R S : Scheme.{u}} {a b : CostructuredArrow f yA}
    {h : R ⟶ S} {φ : a ⟶ b} (H : IsHomLift (f ⋙ pY) h φ.left) :
    IsHomLift (fiberProdProj pY f yA) h φ :=
  isHomLift_of_eq (p := fiberProdProj pY f yA) h φ
    (isHomLift_domain_eq (p := f ⋙ pY) H)
    (isHomLift_codomain_eq (p := f ⋙ pY) H)
    (isHomLift_map_eq (p := f ⋙ pY) H)

lemma isHomLift_X_to_Y {R S : Scheme.{u}} {a b : 𝒳}
    {h : R ⟶ S} {φ : a ⟶ b} (H : IsHomLift (f ⋙ pY) h φ) :
    IsHomLift pY h (f.map φ) := by
  cases H; exact .map (f.map φ)

lemma fiberProd_isFiberedInGroupoids (hf : f ⋙ pY = pX)
    (hpX : IsFiberedInGroupoids pX) (yA : 𝒴) :
    IsFiberedInGroupoids (fiberProdProj pY f yA) where
  exists_lift {c T} h := by
    subst hf
    obtain ⟨x', φ, hφ⟩ := hpX.exists_lift (x := c.left) h
    let c' : CostructuredArrow f yA := CostructuredArrow.mk (f.map φ ≫ c.hom)
    let φA : c' ⟶ c := CostructuredArrow.homMk φ rfl
    exact ⟨c', φA, isHomLift_X_to_fp (φ := φA) hφ⟩
  cartesian {a b c} φ ψ g hg := by
    subst hf
    obtain ⟨χ, ⟨hχlift, hχcomp⟩, huniq⟩ := hpX.cartesian φ.left ψ.left g hg
    have hw : f.map χ ≫ b.hom = a.hom := by
      rw [← CostructuredArrow.w ψ, ← Category.assoc, ← f.map_comp, hχcomp, CostructuredArrow.w φ]
    let χA : a ⟶ b := CostructuredArrow.homMk χ hw
    refine ⟨χA, ⟨isHomLift_X_to_fp (φ := χA) hχlift, by ext; exact hχcomp⟩, ?_⟩
    intro k ⟨hklift, hkcomp⟩
    ext
    exact huniq k.left ⟨isHomLift_fp_to_X hklift, congrArg CostructuredArrow.Hom.left hkcomp⟩

lemma fiberProd_isEtaleStack (hf : f ⋙ pY = pX)
    (hpX : IsEtaleStack pX) (hpY : IsEtaleStack pY) (yA : 𝒴) :
    IsEtaleStack (fiberProdProj pY f yA) where
  toIsFiberedInGroupoids := fiberProd_isFiberedInGroupoids hf hpX.toIsFiberedInGroupoids yA
  hom_unique {S x y} 𝒰 xi π hπ α β hα hβ hagree := by
    subst hf
    ext
    exact hpX.hom_unique 𝒰 (fun i ↦ (xi i).left) (fun i ↦ (π i).left)
      (fun i ↦ isHomLift_fp_to_X (hπ i)) α.left β.left
      (isHomLift_fp_to_X hα) (isHomLift_fp_to_X hβ)
      (fun i ↦ congrArg CostructuredArrow.Hom.left (hagree i))
  hom_glue {S x y} 𝒰 xi π hπ αi hαi hcompat := by
    subst hf
    have hπX : ∀ i, IsHomLift (f ⋙ pY) (𝒰.f i) (π i).left := fun i ↦ isHomLift_fp_to_X (hπ i)
    have hαiX : ∀ i, IsHomLift (f ⋙ pY) (𝒰.f i) (αi i).left := fun i ↦ isHomLift_fp_to_X (hαi i)
    have hcompatX : ∀ (i j : 𝒰.I₀) (z : 𝒳) (a : z ⟶ (xi i).left) (b : z ⟶ (xi j).left),
        a ≫ (π i).left = b ≫ (π j).left → a ≫ (αi i).left = b ≫ (αi j).left := by
      intro i j z a b hab
      let zA : CostructuredArrow f yA := CostructuredArrow.mk (f.map a ≫ (xi i).hom)
      have hwb : f.map b ≫ (xi j).hom = f.map a ≫ (xi i).hom := by
        rw [← CostructuredArrow.w (π j), ← Category.assoc, ← f.map_comp, ← hab,
          f.map_comp, Category.assoc, CostructuredArrow.w (π i)]
      let aA : zA ⟶ xi i := CostructuredArrow.homMk a rfl
      let bA : zA ⟶ xi j := CostructuredArrow.homMk b hwb
      have habA : aA ≫ π i = bA ≫ π j := by ext; exact hab
      exact congrArg CostructuredArrow.Hom.left (hcompat i j zA aA bA habA)
    obtain ⟨α, hα, hπα⟩ := hpX.hom_glue 𝒰 (fun i ↦ (xi i).left) (fun i ↦ (π i).left) hπX
      (fun i ↦ (αi i).left) hαiX hcompatX
    have hw : f.map α ≫ y.hom = x.hom := by
      refine hpY.hom_unique_general 𝒰 (fun i ↦ f.obj (xi i).left) (fun i ↦ f.map (π i).left)
        (fun i ↦ isHomLift_fp_to_Y (hπ i)) (isHomLift_domain_eq (p := f ⋙ pY) hα) ?_
      intro i
      rw [← Category.assoc, ← f.map_comp, hπα i, CostructuredArrow.w (αi i),
        CostructuredArrow.w (π i)]
    let αA : x ⟶ y := CostructuredArrow.homMk α hw
    exact ⟨αA, isHomLift_X_to_fp (φ := αA) hα, fun i ↦ by ext; exact hπα i⟩
  obj_glue {S} 𝒰 xi hxi xij a b ha hb hcoc := by
    subst hf
    have haX : ∀ i j, IsHomLift (f ⋙ pY) (pullback.fst (𝒰.f i) (𝒰.f j)) (a i j).left :=
      fun i j ↦ isHomLift_fp_to_X (ha i j)
    have hbX : ∀ i j, IsHomLift (f ⋙ pY) (pullback.snd (𝒰.f i) (𝒰.f j)) (b i j).left :=
      fun i j ↦ isHomLift_fp_to_X (hb i j)
    have hcocX : ∀ (i j k : 𝒰.I₀) (z : 𝒳)
        (u₁₂ : z ⟶ (xij i j).left) (u₂₃ : z ⟶ (xij j k).left) (u₁₃ : z ⟶ (xij i k).left),
        u₁₂ ≫ (a i j).left = u₁₃ ≫ (a i k).left →
        u₁₂ ≫ (b i j).left = u₂₃ ≫ (a j k).left →
        (f ⋙ pY).map (u₂₃ ≫ (b j k).left) = (f ⋙ pY).map (u₁₃ ≫ (b i k).left) →
        u₂₃ ≫ (b j k).left = u₁₃ ≫ (b i k).left := by
      intro i j k z u₁₂ u₂₃ u₁₃ h1 h2 h3
      let zA : CostructuredArrow f yA := CostructuredArrow.mk (f.map u₁₂ ≫ (xij i j).hom)
      have hw₁₃ : f.map u₁₃ ≫ (xij i k).hom = f.map u₁₂ ≫ (xij i j).hom := by
        rw [← CostructuredArrow.w (a i k), ← Category.assoc, ← f.map_comp, ← h1,
          f.map_comp, Category.assoc, CostructuredArrow.w (a i j)]
      have hw₂₃ : f.map u₂₃ ≫ (xij j k).hom = f.map u₁₂ ≫ (xij i j).hom := by
        rw [← CostructuredArrow.w (a j k), ← Category.assoc, ← f.map_comp, ← h2,
          f.map_comp, Category.assoc, CostructuredArrow.w (b i j)]
      let u₁₂A : zA ⟶ xij i j := CostructuredArrow.homMk u₁₂ rfl
      let u₂₃A : zA ⟶ xij j k := CostructuredArrow.homMk u₂₃ hw₂₃
      let u₁₃A : zA ⟶ xij i k := CostructuredArrow.homMk u₁₃ hw₁₃
      exact congrArg CostructuredArrow.Hom.left
        (hcoc i j k zA u₁₂A u₂₃A u₁₃A (by ext; exact h1) (by ext; exact h2) h3)
    obtain ⟨x₀, πX, hx₀, hπX, habX⟩ := hpX.obj_glue 𝒰 (fun i ↦ (xi i).left) hxi
      (fun i j ↦ (xij i j).left) (fun i j ↦ (a i j).left) (fun i j ↦ (b i j).left)
      haX hbX hcocX
    have hπY : ∀ i, IsHomLift pY (𝒰.f i) (f.map (πX i)) := fun i ↦ isHomLift_X_to_Y (hπX i)
    have hhom_compat : ∀ (i j : 𝒰.I₀) (z : 𝒴) (u : z ⟶ f.obj (xi i).left)
        (v : z ⟶ f.obj (xi j).left),
        u ≫ f.map (πX i) = v ≫ f.map (πX j) → u ≫ (xi i).hom = v ≫ (xi j).hom := by
      intro i j z u v huv
      have hfac : pY.map u ≫ (eqToHom (hxi i) ≫ 𝒰.f i) =
          pY.map v ≫ (eqToHom (hxi j) ≫ 𝒰.f j) := by
        have h1 := isHomLift_map_eq (hπY i)
        have h2 := isHomLift_map_eq (hπY j)
        have h3 := congrArg pY.map huv
        simp only [pY.map_comp, h1, h2] at h3
        simpa [Category.assoc] using (cancel_mono (eqToHom (isHomLift_codomain_eq (hπX i)).symm)).mp
          (by simpa [Category.assoc] using h3)
      have hxi' : ∀ i, pY.obj (f.obj (xi i).left) = 𝒰.X i := hxi
      let l : pY.obj z ⟶ pullback (𝒰.f i) (𝒰.f j) :=
        pullback.lift (pY.map u ≫ eqToHom (hxi' i)) (pY.map v ≫ eqToHom (hxi' j)) (by
          simpa [Category.assoc] using hfac)
      have ha_dom : pY.obj (f.obj (xij i j).left) = pullback (𝒰.f i) (𝒰.f j) :=
        isHomLift_domain_eq (p := f ⋙ pY) (haX i j)
      have ha_map : pY.map (f.map (a i j).left) =
          eqToHom ha_dom ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ eqToHom (hxi' i).symm :=
        isHomLift_map_eq (p := f ⋙ pY) (haX i j)
      have hb_map : pY.map (f.map (b i j).left) =
          eqToHom ha_dom ≫ pullback.snd (𝒰.f i) (𝒰.f j) ≫ eqToHom (hxi' j).symm :=
        isHomLift_map_eq (p := f ⋙ pY) (hbX i j)
      have hfa : (l ≫ eqToHom ha_dom.symm) ≫ pY.map (f.map (a i j).left) = pY.map u :=
        calc (l ≫ eqToHom ha_dom.symm) ≫ pY.map (f.map (a i j).left)
            = (l ≫ eqToHom ha_dom.symm) ≫
                (eqToHom ha_dom ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ eqToHom (hxi' i).symm) :=
              congrArg ((l ≫ eqToHom ha_dom.symm) ≫ ·) ha_map
          _ = l ≫ (eqToHom ha_dom.symm ≫ eqToHom ha_dom) ≫
                (pullback.fst (𝒰.f i) (𝒰.f j) ≫ eqToHom (hxi' i).symm) := by
              simp only [Category.assoc]
          _ = l ≫ (pullback.fst (𝒰.f i) (𝒰.f j) ≫ eqToHom (hxi' i).symm) := by
              simp only [eqToHom_trans, eqToHom_refl, Category.id_comp]
          _ = (l ≫ pullback.fst (𝒰.f i) (𝒰.f j)) ≫ eqToHom (hxi' i).symm :=
              (Category.assoc _ _ _).symm
          _ = (pY.map u ≫ eqToHom (hxi' i)) ≫ eqToHom (hxi' i).symm :=
              congrArg (· ≫ eqToHom (hxi' i).symm) (pullback.lift_fst _ _ _)
          _ = pY.map u := by
              rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      obtain ⟨w, ⟨hwlift, hwcomp⟩, _⟩ := hpY.cartesian u (f.map (a i j).left)
        (l ≫ eqToHom ha_dom.symm) hfa
      have hwb : w ≫ f.map (b i j).left = v := by
        apply hpY.toIsFiberedInGroupoids.cancel_right (f.map (πX j))
        · have hwm : pY.map w = l ≫ eqToHom ha_dom.symm := by
            simpa using isHomLift_map_eq hwlift
          exact calc pY.map (w ≫ f.map (b i j).left)
              = pY.map w ≫ pY.map (f.map (b i j).left) := pY.map_comp _ _
            _ = (l ≫ eqToHom ha_dom.symm) ≫
                  (eqToHom ha_dom ≫ pullback.snd (𝒰.f i) (𝒰.f j) ≫ eqToHom (hxi' j).symm) :=
                congrArg₂ (· ≫ ·) hwm hb_map
            _ = l ≫ (eqToHom ha_dom.symm ≫ eqToHom ha_dom) ≫
                  (pullback.snd (𝒰.f i) (𝒰.f j) ≫ eqToHom (hxi' j).symm) := by
                simp only [Category.assoc]
            _ = l ≫ (pullback.snd (𝒰.f i) (𝒰.f j) ≫ eqToHom (hxi' j).symm) := by
                simp only [eqToHom_trans, eqToHom_refl, Category.id_comp]
            _ = (l ≫ pullback.snd (𝒰.f i) (𝒰.f j)) ≫ eqToHom (hxi' j).symm :=
                (Category.assoc _ _ _).symm
            _ = (pY.map v ≫ eqToHom (hxi' j)) ≫ eqToHom (hxi' j).symm :=
                congrArg (· ≫ eqToHom (hxi' j).symm) (pullback.lift_snd _ _ _)
            _ = pY.map v := by
                rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        · rw [Category.assoc, ← f.map_comp, ← habX i j, f.map_comp, ← Category.assoc, hwcomp, huv]
      rw [← hwcomp, ← hwb, Category.assoc, Category.assoc,
        CostructuredArrow.w (a i j), CostructuredArrow.w (b i j)]
    obtain ⟨θ, hθ⟩ := hpY.hom_glue_general 𝒰 (fun i ↦ f.obj (xi i).left) (fun i ↦ f.map (πX i))
      hπY hx₀ (fun i ↦ (xi i).hom) hhom_compat
    let x₀A : CostructuredArrow f yA := CostructuredArrow.mk θ
    let πA : ∀ i, xi i ⟶ x₀A := fun i ↦ CostructuredArrow.homMk (πX i) (hθ i)
    refine ⟨x₀A, πA, hx₀, fun i ↦ isHomLift_X_to_fp (φ := πA i) (hπX i), ?_⟩
    intro i j; ext; exact habX i j

/-! ### `IsEtaleObj` is closed under étale precomposition, and `𝒳_A` has a surjective étale atlas -/

lemma isEtaleObj_of_etale {𝒳 : Type (u + 1)} [Category.{u} 𝒳] {p : 𝒳 ⥤ Scheme.{u}}
    (hp : IsFiberedInGroupoids p) {c c' : 𝒳} (hc : IsEtaleObj p c) (π : c' ⟶ c)
    (hπ : Etale (p.map π)) : IsEtaleObj p c' := by
  intro d
  obtain ⟨w, q₁, q₂, hpres, hq₂⟩ := hc d
  let W' : Scheme.{u} := pullback (p.map π) (p.map q₁)
  let a : W' ⟶ p.obj c' := pullback.fst (p.map π) (p.map q₁)
  let b : W' ⟶ p.obj w := pullback.snd (p.map π) (p.map q₁)
  have : Etale (p.map π) := hπ
  have hb_et : Etale b := inferInstance
  obtain ⟨w', bLift, hbLift⟩ := hp.exists_lift b
  have hbLift_map : p.map bLift = eqToHom (isHomLift_domain_eq hbLift) ≫ b := by
    simpa using isHomLift_map_eq hbLift
  have hfac_a : (eqToHom (isHomLift_domain_eq hbLift) ≫ a) ≫ p.map π = p.map (bLift ≫ q₁) := by
    rw [p.map_comp, hbLift_map, Category.assoc, Category.assoc, ← pullback.condition]
  obtain ⟨q₁', ⟨hq₁'lift, hq₁'comp⟩, _⟩ :=
    hp.cartesian (bLift ≫ q₁) π (eqToHom (isHomLift_domain_eq hbLift) ≫ a) hfac_a
  have hq₁'_map : p.map q₁' = eqToHom (isHomLift_domain_eq hbLift) ≫ a := by
    simpa using isHomLift_map_eq hq₁'lift
  let q₂' : w' ⟶ d := bLift ≫ q₂
  have hq₂'_et : Etale (p.map q₂') := by
    rw [p.map_comp, hbLift_map, Category.assoc]
    infer_instance
  refine ⟨w', q₁', q₂', ?_, hq₂'_et⟩
  intro x φ' ψ
  obtain ⟨z, r₁, r₂, hr₂_et, hr₂_surj, hr₁_q₁, hr₁_q₂, hz_uniq⟩ := hpres x (φ' ≫ π) ψ
  have hl_cond : p.map (r₂ ≫ φ') ≫ p.map π = p.map r₁ ≫ p.map q₁ := by
    rw [← p.map_comp, ← p.map_comp, Category.assoc, hr₁_q₁]
  let l : p.obj z ⟶ W' := pullback.lift (p.map (r₂ ≫ φ')) (p.map r₁) hl_cond
  have hfac_l : (l ≫ eqToHom (isHomLift_domain_eq hbLift).symm) ≫ p.map bLift = p.map r₁ := by
    rw [hbLift_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact pullback.lift_snd _ _ _
  obtain ⟨r₁', ⟨hr₁'lift, hr₁'comp⟩, _⟩ :=
    hp.cartesian r₁ bLift (l ≫ eqToHom (isHomLift_domain_eq hbLift).symm) hfac_l
  have hr₁'_map : p.map r₁' = l ≫ eqToHom (isHomLift_domain_eq hbLift).symm := by
    simpa using isHomLift_map_eq hr₁'lift
  have hr₁'_q₁' : r₁' ≫ q₁' = r₂ ≫ φ' := by
    apply hp.cancel_right π
    · rw [p.map_comp, hr₁'_map, hq₁'_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, hq₁'comp, ← Category.assoc, hr₁'comp, hr₁_q₁, Category.assoc]
  have hr₁'_q₂' : r₁' ≫ q₂' = r₂ ≫ ψ := by
    dsimp [q₂']; rw [← Category.assoc, hr₁'comp, hr₁_q₂]
  refine ⟨z, r₁', r₂, hr₂_et, hr₂_surj, hr₁'_q₁', hr₁'_q₂', ?_⟩
  intro y s₁' s₂ hs₁' hs₂'
  have hs₁_q₁ : (s₁' ≫ bLift) ≫ q₁ = s₂ ≫ (φ' ≫ π) := by
    rw [Category.assoc, ← hq₁'comp, ← Category.assoc, hs₁', Category.assoc]
  have hs₁_q₂ : (s₁' ≫ bLift) ≫ q₂ = s₂ ≫ ψ := by
    rw [Category.assoc]; exact hs₂'
  obtain ⟨k, ⟨hk₁, hk₂⟩, hk_uniq⟩ := hz_uniq y (s₁' ≫ bLift) s₂ hs₁_q₁ hs₁_q₂
  refine ⟨k, ⟨?_, hk₂⟩, ?_⟩
  · apply hp.cancel_right bLift
    · have h1 : p.map (k ≫ r₁') ≫ eqToHom (isHomLift_domain_eq hbLift) =
          p.map s₁' ≫ eqToHom (isHomLift_domain_eq hbLift) := by
        apply pullback.hom_ext
        · have hq := congrArg p.map (show (k ≫ r₁') ≫ q₁' = s₁' ≫ q₁' by
            rw [Category.assoc, hr₁'_q₁', ← Category.assoc, hk₂, hs₁'])
          simpa [p.map_comp, hq₁'_map, a, Category.assoc] using hq
        · have hq := congrArg p.map (show (k ≫ r₁') ≫ bLift = s₁' ≫ bLift by
            rw [Category.assoc, hr₁'comp, hk₁])
          simpa [p.map_comp, hbLift_map, b, Category.assoc] using hq
      exact (cancel_mono (eqToHom (isHomLift_domain_eq hbLift))).mp h1
    · rw [Category.assoc, hr₁'comp, hk₁]
  · intro k' ⟨hk'₁, hk'₂⟩
    exact hk_uniq k' ⟨by rw [← hr₁'comp, ← Category.assoc, hk'₁], hk'₂⟩

lemma exists_surjEtale_fiberProd (hf : f ⋙ pY = pX)
    (hpX : IsDeligneMumford pX) (hpY : IsDeligneMumford pY) (yA : 𝒴) :
    ∃ uA : CostructuredArrow f yA, IsSurjEtaleObj (fiberProdProj pY f yA) uA := by
  subst hf
  obtain ⟨u, hu⟩ := hpX.exists_atlas
  obtain ⟨w, q₁, q₂, hw_pres⟩ := hpY.diag_algSpace (f.obj u) yA
  obtain ⟨uA_left, lam₁, hlam₁⟩ := hpX.exists_lift (pY.map q₁)
  have hlam₁_dom : pY.obj (f.obj uA_left) = pY.obj w :=
    isHomLift_domain_eq (p := f ⋙ pY) hlam₁
  have hlam₁_map : pY.map (f.map lam₁) = eqToHom hlam₁_dom ≫ pY.map q₁ := by
    simpa using isHomLift_map_eq (p := f ⋙ pY) hlam₁
  obtain ⟨τ, ⟨hτlift, hτcomp⟩, _⟩ :=
    hpY.cartesian (f.map lam₁) q₁ (eqToHom hlam₁_dom) hlam₁_map.symm
  have hτ_map : pY.map τ = eqToHom hlam₁_dom := by
    simpa using isHomLift_map_eq hτlift
  have : IsIso (pY.map τ) := by rw [hτ_map]; infer_instance
  have : IsIso τ := hpY.toIsFiberedInGroupoids.isIso_of_isIso_map τ
  let uA : CostructuredArrow f yA := CostructuredArrow.mk (τ ≫ q₂)
  refine ⟨uA, fun d ↦ ?_⟩
  obtain ⟨v, r₁, r₂, hv_pres, hr₂_et, hr₂_surj⟩ := hu d.left
  obtain ⟨z, s₁, s₂, hs₂_et, hs₂_surj, hs₁_q₁, hs₁_q₂, hz_uniq⟩ :=
    hw_pres (f.obj v) (f.map r₁) (f.map r₂ ≫ d.hom)
  obtain ⟨z_X, t₂, ht₂⟩ := hpX.exists_lift (pY.map s₂)
  have ht₂_dom : pY.obj (f.obj z_X) = pY.obj z :=
    isHomLift_domain_eq (p := f ⋙ pY) ht₂
  have ht₂_map : pY.map (f.map t₂) = eqToHom ht₂_dom ≫ pY.map s₂ := by
    simpa using isHomLift_map_eq (p := f ⋙ pY) ht₂
  obtain ⟨σ, ⟨hσlift, hσcomp⟩, _⟩ :=
    hpY.cartesian (f.map t₂) s₂ (eqToHom ht₂_dom) ht₂_map.symm
  have hσ_map : pY.map σ = eqToHom ht₂_dom := by
    simpa using isHomLift_map_eq hσlift
  have : IsIso (pY.map σ) := by rw [hσ_map]; infer_instance
  have : IsIso σ := hpY.toIsFiberedInGroupoids.isIso_of_isIso_map σ
  have hfac_t₁ :
      (pY.map (σ ≫ s₁ ≫ inv τ)) ≫ pY.map (f.map lam₁) = pY.map (f.map (t₂ ≫ r₁)) := by
    rw [← pY.map_comp, Category.assoc, Category.assoc, ← hτcomp, IsIso.inv_hom_id_assoc,
      hs₁_q₁, ← Category.assoc, hσcomp, ← f.map_comp]
  obtain ⟨t₁, ⟨ht₁lift, ht₁comp⟩, _⟩ :=
    hpX.cartesian (t₂ ≫ r₁) lam₁ (pY.map (σ ≫ s₁ ≫ inv τ)) hfac_t₁
  have hft₁_eq : f.map t₁ ≫ τ = σ ≫ s₁ := by
    apply hpY.toIsFiberedInGroupoids.cancel_right q₁
    · have ht₁m : pY.map (f.map t₁) = pY.map (σ ≫ s₁ ≫ inv τ) := by
        simpa using isHomLift_map_eq ht₁lift
      simp [pY.map_comp, ht₁m]
    · rw [Category.assoc, hτcomp, ← f.map_comp, ht₁comp, f.map_comp, ← hσcomp, Category.assoc,
        Category.assoc, hs₁_q₁]
  let zA : CostructuredArrow f yA := CostructuredArrow.mk (σ ≫ s₁ ≫ q₂)
  have hm₁_w : f.map t₁ ≫ uA.hom = zA.hom := by
    dsimp [uA, zA]; rw [← Category.assoc, hft₁_eq, Category.assoc]
  have hm₂_w : f.map (t₂ ≫ r₂) ≫ d.hom = zA.hom := by
    dsimp [zA]; rw [f.map_comp, Category.assoc, ← hσcomp, Category.assoc, hs₁_q₂]
  let m₁ : zA ⟶ uA := CostructuredArrow.homMk t₁ hm₁_w
  let m₂ : zA ⟶ d := CostructuredArrow.homMk (t₂ ≫ r₂) hm₂_w
  have hm₂_et : Etale ((fiberProdProj pY f yA).map m₂) := by
    change Etale (pY.map (f.map (t₂ ≫ r₂)))
    have : Etale (pY.map s₂) := hs₂_et
    have : Etale (pY.map (f.map r₂)) := hr₂_et
    rw [f.map_comp, pY.map_comp, ht₂_map, Category.assoc]
    infer_instance
  have hm₂_surj : Surjective ((fiberProdProj pY f yA).map m₂) := by
    change Surjective (pY.map (f.map (t₂ ≫ r₂)))
    have : Surjective (pY.map s₂) := hs₂_surj
    have : Surjective (pY.map (f.map r₂)) := hr₂_surj
    rw [f.map_comp, pY.map_comp, ht₂_map, Category.assoc]
    infer_instance
  refine ⟨zA, m₁, m₂, ?_, hm₂_et, hm₂_surj⟩
  intro c α β
  obtain ⟨P, p₁, p₂, hp₂_et, hp₂_surj, hp₁_r₁, hp₁_r₂, hP_uniq⟩ :=
    hv_pres c.left (α.left ≫ lam₁) β.left
  let PA : CostructuredArrow f yA := CostructuredArrow.mk (f.map p₂ ≫ c.hom)
  have hP_q₁ : (f.map (p₂ ≫ α.left) ≫ τ) ≫ q₁ = f.map p₁ ≫ f.map r₁ := by
    rw [Category.assoc, hτcomp, ← f.map_comp, Category.assoc, ← hp₁_r₁, f.map_comp]
  have hP_q₂ : (f.map (p₂ ≫ α.left) ≫ τ) ≫ q₂ = f.map p₁ ≫ (f.map r₂ ≫ d.hom) := by
    rw [Category.assoc, show τ ≫ q₂ = uA.hom from rfl, f.map_comp, Category.assoc,
      CostructuredArrow.w α, ← CostructuredArrow.w β, ← Category.assoc, ← f.map_comp, ← hp₁_r₂,
      f.map_comp, Category.assoc]
  obtain ⟨k_Y, ⟨hkY_s₁, hkY_s₂⟩, _⟩ :=
    hz_uniq (f.obj P) (f.map (p₂ ≫ α.left) ≫ τ) (f.map p₁) hP_q₁ hP_q₂
  have hfac_P : pY.map (k_Y ≫ inv σ) ≫ pY.map (f.map t₂) = pY.map (f.map p₁) := by
    rw [← pY.map_comp, ← hσcomp, Category.assoc, IsIso.inv_hom_id_assoc, hkY_s₂]
  obtain ⟨r₁_X, ⟨hr₁X_lift, hr₁X_comp⟩, _⟩ :=
    hpX.cartesian p₁ t₂ (pY.map (k_Y ≫ inv σ)) hfac_P
  have hfr₁X : f.map r₁_X ≫ σ = k_Y := by
    apply hpY.toIsFiberedInGroupoids.cancel_right s₂
    · have hm : pY.map (f.map r₁_X) = pY.map (k_Y ≫ inv σ) := by
        simpa using isHomLift_map_eq hr₁X_lift
      simp [pY.map_comp, hm]
    · rw [Category.assoc, hσcomp, ← f.map_comp, hr₁X_comp, hkY_s₂]
  have hr₁_w : f.map r₁_X ≫ zA.hom = PA.hom := by
    dsimp [zA, PA]
    rw [← Category.assoc, hfr₁X, ← Category.assoc, hkY_s₁, Category.assoc,
      show τ ≫ q₂ = uA.hom from rfl, f.map_comp, Category.assoc, CostructuredArrow.w α]
  let r₁A : PA ⟶ zA := CostructuredArrow.homMk r₁_X hr₁_w
  let r₂A : PA ⟶ c := CostructuredArrow.homMk p₂ rfl
  have hr₁A_m₁ : r₁A ≫ m₁ = r₂A ≫ α := by
    ext
    change r₁_X ≫ t₁ = p₂ ≫ α.left
    apply hpX.toIsFiberedInGroupoids.cancel_right lam₁
    · have hm := congrArg pY.map (show f.map (r₁_X ≫ t₁) ≫ τ = f.map (p₂ ≫ α.left) ≫ τ by
        rw [f.map_comp, Category.assoc, hft₁_eq, ← Category.assoc, hfr₁X, hkY_s₁])
      simp only [pY.map_comp] at hm
      exact (cancel_mono (pY.map τ)).mp hm
    · rw [Category.assoc, ht₁comp, ← Category.assoc, hr₁X_comp, hp₁_r₁, Category.assoc]
  have hr₁A_m₂ : r₁A ≫ m₂ = r₂A ≫ β := by
    ext
    change r₁_X ≫ (t₂ ≫ r₂) = p₂ ≫ β.left
    rw [← Category.assoc, hr₁X_comp, hp₁_r₂]
  refine ⟨PA, r₁A, r₂A, hp₂_et, hp₂_surj, hr₁A_m₁, hr₁A_m₂, ?_⟩
  intro e s₁A s₂A hs₁A hs₂A
  have h1 : (s₁A.left ≫ t₂) ≫ r₁ = s₂A.left ≫ (α.left ≫ lam₁) := by
    rw [Category.assoc, ← ht₁comp, ← Category.assoc,
      show s₁A.left ≫ t₁ = s₂A.left ≫ α.left from congrArg CostructuredArrow.Hom.left hs₁A,
      Category.assoc]
  have h2 : (s₁A.left ≫ t₂) ≫ r₂ = s₂A.left ≫ β.left := by
    rw [Category.assoc]; exact congrArg CostructuredArrow.Hom.left hs₂A
  obtain ⟨k_X, ⟨hkX₁, hkX₂⟩, hkX_uniq⟩ := hP_uniq e.left (s₁A.left ≫ t₂) s₂A.left h1 h2
  have hk_w : f.map k_X ≫ PA.hom = e.hom := by
    dsimp [PA]; rw [← Category.assoc, ← f.map_comp, hkX₂, CostructuredArrow.w s₂A]
  let kA : e ⟶ PA := CostructuredArrow.homMk k_X hk_w
  refine ⟨kA, ⟨?_, by ext; exact hkX₂⟩, ?_⟩
  · ext
    change k_X ≫ r₁_X = s₁A.left
    apply hpX.toIsFiberedInGroupoids.cancel_right t₂
    · have hfk : f.map (k_X ≫ r₁_X) ≫ σ = f.map s₁A.left ≫ σ := by
        have hY1 : (f.map s₁A.left ≫ σ) ≫ s₁ = f.map (s₂A.left ≫ α.left) ≫ τ := by
          rw [Category.assoc, ← hft₁_eq, ← Category.assoc, ← f.map_comp,
            show s₁A.left ≫ t₁ = s₂A.left ≫ α.left from
              congrArg CostructuredArrow.Hom.left hs₁A]
        have hY2 : (f.map s₁A.left ≫ σ) ≫ s₂ = f.map (s₁A.left ≫ t₂) := by
          rw [Category.assoc, hσcomp, f.map_comp]
        have hY3 : (f.map (k_X ≫ r₁_X) ≫ σ) ≫ s₁ = f.map (s₂A.left ≫ α.left) ≫ τ := by
          rw [f.map_comp, Category.assoc, Category.assoc, ← Category.assoc (f.map r₁_X), hfr₁X,
            hkY_s₁, ← Category.assoc, ← f.map_comp, ← Category.assoc, hkX₂]
        have hY4 : (f.map (k_X ≫ r₁_X) ≫ σ) ≫ s₂ = f.map (s₁A.left ≫ t₂) := by
          rw [f.map_comp, Category.assoc, Category.assoc, ← Category.assoc (f.map r₁_X), hfr₁X,
            hkY_s₂, ← f.map_comp, hkX₁]
        obtain ⟨uY, _, huY_uniq⟩ :=
          hz_uniq (f.obj e.left) (f.map (s₂A.left ≫ α.left) ≫ τ) (f.map (s₁A.left ≫ t₂))
            (by rw [← hY1, Category.assoc, hs₁_q₁, ← Category.assoc, hY2])
            (by rw [← hY1, Category.assoc, hs₁_q₂, ← Category.assoc, hY2])
        exact (huY_uniq _ ⟨hY3, hY4⟩).trans (huY_uniq _ ⟨hY1, hY2⟩).symm
      have hm := congrArg pY.map hfk
      simp only [pY.map_comp] at hm
      exact (cancel_mono (pY.map σ)).mp hm
    · rw [Category.assoc, hr₁X_comp, hkX₁]
  · intro k' ⟨hk'₁, hk'₂⟩
    ext
    exact hkX_uniq k'.left ⟨by
      rw [← hr₁X_comp, ← Category.assoc, show k'.left ≫ r₁_X = s₁A.left from
        congrArg CostructuredArrow.Hom.left hk'₁],
      congrArg CostructuredArrow.Hom.left hk'₂⟩

end FiberProdStack


lemma etale_hom_ext {A : Scheme.{u}} {X Y : A.Etale} {f g : X ⟶ Y} (h : f.left = g.left) :
    f = g :=
  (Scheme.Etale.forget A ⋙ CategoryTheory.Over.forget A).map_injective h

/-- The presheaf sending `W : A.Etale` to `ULift (W.left.Opens)`. -/
def opensPresheaf (A : Scheme.{u}) : A.Etaleᵒᵖ ⥤ Type (u + 1) where
  obj W := ULift.{u + 1, u} W.unop.left.Opens
  map {_ _} g := TypeCat.ofHom (fun U ↦ ⟨g.unop.left ⁻¹ᵁ U.down⟩)
  map_id _ := by ext ⟨U⟩; rfl
  map_comp _ _ := by ext ⟨U⟩; rfl

lemma isSheaf_opensPresheaf (A : Scheme.{u}) :
    Presieve.IsSheaf (Scheme.smallEtaleTopology A) (opensPresheaf A) := by
  intro W S hS
  let idx := Σ Z : A.Etale, {g : Z ⟶ W // S g}
  let fidx : ∀ i : idx, i.1 ⟶ W := fun i ↦ i.2.1
  have hSeq : Sieve.ofArrows (fun i : idx ↦ i.1) fidx = S := by
    ext Z g
    constructor
    · rintro ⟨Y, h, _, ⟨i⟩, rfl⟩; exact S.downward_closed i.2.2 h
    · intro hg
      exact ⟨Z, 𝟙 Z, g, Presieve.ofArrows.mk (i := (⟨Z, ⟨g, hg⟩⟩ : idx)), Category.id_comp g⟩
  have hcov : ⋃ i : idx, Set.range (fidx i).left = .univ :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff fidx).mp (hSeq.symm ▸ hS)
  have hEt_arrow : ∀ (Z : A.Etale) (g : Z ⟶ W), Etale g.left := fun Z g ↦ by
    have hgw : g.left ≫ W.hom = Z.hom := by simpa using g.w
    exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale)
      g.left W.hom W.prop (by rw [hgw]; exact Z.prop)
  intro x hx
  let U₀ : W.left.Opens :=
    ⟨⋃ i : idx, (fidx i).left.base '' ((x (fidx i) i.2.2).down : Set i.1.left),
      isOpen_iUnion fun i ↦ by
        have : Etale (fidx i).left := hEt_arrow i.1 (fidx i)
        exact (fidx i).left.isOpenMap _ (x (fidx i) i.2.2).down.2⟩
  have hamalg : x.IsAmalgamation ⟨U₀⟩ := by
    intro Z g hg
    apply ULift.ext
    change g.left ⁻¹ᵁ U₀ = (x g hg).down
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, w, hw, hzw⟩
      obtain ⟨p, hp₁, hp₂⟩ := Scheme.Pullback.exists_preimage_pullback z w hzw.symm
      have : Etale g.left := hEt_arrow Z g
      have : Etale (fidx i).left := hEt_arrow i.1 (fidx i)
      have : Etale (pullback.fst g.left (fidx i).left) := inferInstance
      have : Etale Z.hom := Z.prop
      have hP_et : Etale (pullback.fst g.left (fidx i).left ≫ Z.hom) := inferInstance
      let P : A.Etale := ⟨Over.mk (pullback.fst g.left (fidx i).left ≫ Z.hom), hP_et⟩
      let a : P ⟶ Z := MorphismProperty.Over.homMk (pullback.fst g.left (fidx i).left) rfl
      have hgw : g.left ≫ W.hom = Z.hom := by simpa using g.w
      have hfw : (fidx i).left ≫ W.hom = i.1.hom := by simpa using (fidx i).w
      let b : P ⟶ i.1 := MorphismProperty.Over.homMk (pullback.snd g.left (fidx i).left) (by
        simp [P, ← hfw, ← pullback.condition_assoc, hgw])
      have hab : a ≫ g = b ≫ fidx i := etale_hom_ext pullback.condition
      have hcompat : pullback.fst g.left (fidx i).left ⁻¹ᵁ (x g hg).down =
          pullback.snd g.left (fidx i).left ⁻¹ᵁ (x (fidx i) i.2.2).down :=
        congrArg ULift.down (hx a b hg i.2.2 hab)
      have hmem : p ∈ (pullback.fst g.left (fidx i).left ⁻¹ᵁ (x g hg).down) := by
        rw [hcompat]
        change (pullback.snd g.left (fidx i).left).base p ∈ (x (fidx i) i.2.2).down
        rwa [hp₂]
      change (pullback.fst g.left (fidx i).left).base p ∈ (x g hg).down at hmem
      rwa [hp₁] at hmem
    · intro hz
      exact Set.mem_iUnion.mpr ⟨⟨Z, g, hg⟩, z, hz, rfl⟩
  refine ⟨⟨U₀⟩, hamalg, ?_⟩
  intro ⟨V⟩ hV
  apply ULift.ext
  change V = U₀
  ext w
  have hw : w ∈ ⋃ i : idx, Set.range (fidx i).left := by rw [hcov]; trivial
  obtain ⟨_, ⟨i, rfl⟩, y, rfl⟩ := hw
  have hiV : (fidx i).left ⁻¹ᵁ V = (x (fidx i) i.2.2).down :=
    congrArg ULift.down (hV (fidx i) i.2.2)
  have hiU : (fidx i).left ⁻¹ᵁ U₀ = (x (fidx i) i.2.2).down :=
    congrArg ULift.down (hamalg (fidx i) i.2.2)
  have : y ∈ ((fidx i).left ⁻¹ᵁ V : i.1.left.Opens) ↔
      y ∈ ((fidx i).left ⁻¹ᵁ U₀ : i.1.left.Opens) := by
    rw [hiV, hiU]
  exact this

def opensSheaf (A : Scheme.{u}) : Sheaf (Scheme.smallEtaleTopology A) (Type (u + 1)) :=
  ⟨opensPresheaf A, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_opensPresheaf A)⟩

/-- The terminal sheaf in `Sheaf (Scheme.smallEtaleTopology A) (Type (u + 1))`. -/
def terminalEtaleSheaf (A : Scheme.{u}) : Sheaf (Scheme.smallEtaleTopology A) (Type (u + 1)) where
  obj := (Functor.const _).obj (ULift.{u + 1, 0} PUnit)
  property := (isSheaf_iff_isSheaf_of_type _ _).mpr fun _ _ _ _ _ ↦
    ⟨⟨PUnit.unit⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

noncomputable def isTerminal_terminalEtaleSheaf (A : Scheme.{u}) :
    IsTerminal (terminalEtaleSheaf A) :=
  IsTerminal.ofUniqueHom (fun _ ↦ ⟨{ app _ := TypeCat.ofHom (fun _ ↦ ⟨PUnit.unit⟩) }⟩) fun _ _ ↦ by
    ext _ _; rfl

/-- If `e : F ⟶ T` is an epimorphism to a terminal sheaf on `A.Etale`, then the objects
`W : A.Etale` with nonempty `F(W)` jointly cover `A`. -/
lemma cover_of_epi_to_terminal {A : Scheme.{u}}
    {F T : Sheaf (Scheme.smallEtaleTopology A) (Type (u + 1))}
    (hT : IsTerminal T) (e : F ⟶ T) [Epi e] :
    ∀ a : A, ∃ (W : A.Etale) (w : W.left), W.hom w = a ∧ Nonempty (F.obj.obj (op W)) := by
  let U_F : A.Opens :=
    ⟨⋃ (W : A.Etale) (_ : Nonempty (F.obj.obj (op W))), Set.range W.hom.base,
      isOpen_iUnion fun W ↦ isOpen_iUnion fun _ ↦ W.hom.isOpenMap.isOpen_range⟩
  let ψ₁ : T ⟶ opensSheaf A := ⟨{
    app _ := TypeCat.ofHom (fun _ ↦ ⟨⊤⟩)
    naturality _ _ _ := by ext _; rfl
  }⟩
  let ψ₂ : T ⟶ opensSheaf A := ⟨{
    app W := TypeCat.ofHom (fun _ ↦ ⟨W.unop.hom ⁻¹ᵁ U_F⟩)
    naturality {W₁ W₂} g := by
      ext _
      apply ULift.ext
      change W₂.unop.hom ⁻¹ᵁ U_F = g.unop.left ⁻¹ᵁ (W₁.unop.hom ⁻¹ᵁ U_F)
      have hw : g.unop.left ≫ W₁.unop.hom = W₂.unop.hom := by simpa using g.unop.w
      rw [← hw]; rfl
  }⟩
  have heq : e ≫ ψ₁ = e ≫ ψ₂ := by
    ext W s
    apply ULift.ext
    change (⊤ : W.unop.left.Opens) = W.unop.hom ⁻¹ᵁ U_F
    ext w
    constructor
    · intro _
      exact Set.mem_iUnion.mpr ⟨W.unop, Set.mem_iUnion.mpr ⟨⟨s⟩, w, rfl⟩⟩
    · intro _; trivial
  have hψ : ψ₁ = ψ₂ := (cancel_epi e).mp heq
  let idA : A.Etale := ⟨Over.mk (𝟙 A), (inferInstance : Etale (𝟙 A))⟩
  have ht : T.obj.obj (op idA) :=
    ((hT.uniqueUpToIso (isTerminal_terminalEtaleSheaf A)).inv.hom.app (op idA))
      (⟨PUnit.unit⟩ : ULift.{u + 1, 0} PUnit)
  have htop : (⊤ : A.Opens) = (𝟙 A) ⁻¹ᵁ U_F :=
    congrArg (fun φ : T ⟶ opensSheaf A ↦ (φ.hom.app (op idA) ht : ULift A.Opens).down) hψ
  intro a
  have ha : a ∈ U_F := by
    have : a ∈ (⊤ : A.Opens) := trivial
    rw [htop] at this
    exact this
  obtain ⟨_, ⟨W, rfl⟩, _, ⟨hWne, rfl⟩, w, hw⟩ := ha
  exact ⟨W, w, hw, hWne⟩

/-- Gluing sections of a sheaf on `A.Etale` along a binary coproduct of affine schemes. -/
lemma glue_coprod_section {A : Scheme.{u}} [IsAffine A]
    (F : Sheaf (Scheme.smallEtaleTopology A) (Type (u + 1)))
    (V₁ V₂ : A.Etale) (h₁ : IsAffine V₁.left) (h₂ : IsAffine V₂.left)
    (s₁ : F.obj.obj (op V₁)) (s₂ : F.obj.obj (op V₂)) :
    ∃ (hEt : Etale (coprod.desc (V₁.hom : V₁.left ⟶ A) (V₂.hom : V₂.left ⟶ A))),
      Nonempty (F.obj.obj (op (⟨Over.mk (coprod.desc (V₁.hom : V₁.left ⟶ A)
        (V₂.hom : V₂.left ⟶ A)), hEt⟩ : A.Etale))) := by
  let g₁ : V₁.left ⟶ A := V₁.hom
  let g₂ : V₂.left ⟶ A := V₂.hom
  have hg₁ : Etale g₁ := V₁.prop
  have hg₂ : Etale g₂ := V₂.prop
  have haff_cov : ∀ i : (coprodOpenCover.{u, 0} V₁.left V₂.left).I₀,
      IsAffine ((coprodOpenCover.{u, 0} V₁.left V₂.left).X i) := fun b ↦ by
    cases b <;> assumption
  have hEt : Etale (coprod.desc g₁ g₂) := by
    rw [HasRingHomProperty.iff_of_source_openCover (P := @Etale)
      (coprodOpenCover.{u, 0} V₁.left V₂.left)]
    intro b
    cases b with
    | inl _ =>
      let inl' : V₁.left ⟶ V₁.left ⨿ V₂.left := coprod.inl
      change ((coprod.desc g₁ g₂).appTop ≫ inl'.appTop).hom.Etale
      rw [← Scheme.Hom.comp_appTop, show inl' ≫ coprod.desc g₁ g₂ = g₁ from coprod.inl_desc g₁ g₂]
      exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp hg₁
    | inr _ =>
      let inr' : V₂.left ⟶ V₁.left ⨿ V₂.left := coprod.inr
      change ((coprod.desc g₁ g₂).appTop ≫ inr'.appTop).hom.Etale
      rw [← Scheme.Hom.comp_appTop, show inr' ≫ coprod.desc g₁ g₂ = g₂ from coprod.inr_desc g₁ g₂]
      exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp hg₂
  let V : A.Etale := ⟨Over.mk (coprod.desc g₁ g₂), hEt⟩
  let i₁ : V₁ ⟶ V := MorphismProperty.Over.homMk coprod.inl (coprod.inl_desc g₁ g₂)
  let i₂ : V₂ ⟶ V := MorphismProperty.Over.homMk coprod.inr (coprod.inr_desc g₁ g₂)
  let idx : Bool → A.Etale := fun b ↦ if b then V₁ else V₂
  let arr : ∀ b : Bool, idx b ⟶ V := fun b ↦ match b with | true => i₁ | false => i₂
  have hcov : Sieve.ofArrows idx arr ∈ Scheme.smallEtaleTopology A V := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨(y | y), rfl⟩ := (coprodMk V₁.left V₂.left).surjective x
    · exact ⟨true, y, (coprodMk_inl V₁.left V₂.left y).symm⟩
    · exact ⟨false, y, (coprodMk_inr V₁.left V₂.left y).symm⟩
  have hF : Presieve.IsSheaf (Scheme.smallEtaleTopology A) F.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).mp F.2
  have hfam : Presieve.IsSheafFor F.obj (Presieve.ofArrows idx arr) :=
    hF.isSheafFor (Presieve.ofArrows idx arr) hcov
  have hmem_iff : ∀ {Z : A.Etale} {g : Z ⟶ V},
      Presieve.ofArrows idx arr g ↔ ∃ b : Bool, ∃ hZ : Z = idx b, g = eqToHom hZ ≫ arr b := by
    intro Z g
    constructor
    · rintro ⟨b⟩; exact ⟨b, rfl, (Category.id_comp _).symm⟩
    · rintro ⟨b, rfl, rfl⟩; simp [Presieve.ofArrows.mk b]
  let sb : ∀ b : Bool, F.obj.obj (op (idx b)) := fun b ↦
    match b with | true => s₁ | false => s₂
  let x : Presieve.FamilyOfElements F.obj (Presieve.ofArrows idx arr) := fun Z g hg ↦
    F.obj.map (eqToHom (Classical.choose_spec (hmem_iff.mp hg)).1).op
      (sb (Classical.choose (hmem_iff.mp hg)))
  have hbot_eq : ∀ {Z : A.Etale} (hZ : IsEmpty Z.left) (a b : F.obj.obj (op Z)), a = b := by
    intro Z hZ a b
    have hcov0 : Sieve.ofArrows (fun i : PEmpty.{1} ↦ PEmpty.elim i)
        (fun i : PEmpty.{1} ↦ PEmpty.elim i) ∈ Scheme.smallEtaleTopology A Z := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext z; exact hZ.elim z
    exact (hF.isSheafFor (Presieve.ofArrows (fun i : PEmpty.{1} ↦ PEmpty.elim i)
      (fun i : PEmpty.{1} ↦ PEmpty.elim i)) hcov0).isSeparatedFor
      (fun _ _ h ↦ False.elim (by cases h with | mk i => exact PEmpty.elim i)) a b
      (fun _ _ h ↦ by obtain ⟨i⟩ := h; exact PEmpty.elim i)
      (fun _ _ h ↦ by obtain ⟨i⟩ := h; exact PEmpty.elim i)
  have hx_aux : ∀ (b b' : Bool) (hZ : idx b = idx b'),
      arr b = eqToHom hZ ≫ arr b' → F.obj.map (eqToHom hZ).op (sb b') = sb b := by
    intro b b' hZ hEq
    cases b <;> cases b'
    · simp
    · refine hbot_eq ⟨fun z ↦ ?_⟩ _ _
      have hl : (coprod.inr : V₂.left ⟶ V₁.left ⨿ V₂.left) =
          (eqToHom hZ).left ≫ (coprod.inl : V₁.left ⟶ V₁.left ⨿ V₂.left) :=
        congrArg (fun m : idx false ⟶ V ↦ m.left) hEq
      have h1 : (coprod.inr : V₂.left ⟶ V₁.left ⨿ V₂.left).base z =
          ((eqToHom hZ).left ≫ (coprod.inl : V₁.left ⟶ V₁.left ⨿ V₂.left)).base z :=
        congrArg (fun m : V₂.left ⟶ V₁.left ⨿ V₂.left ↦ m.base z) hl
      have h2 : coprodMk V₁.left V₂.left (.inr z) =
          coprodMk V₁.left V₂.left (.inl ((eqToHom hZ).left.base z)) := by
        rw [coprodMk_inr, coprodMk_inl, ← Scheme.Hom.comp_apply]; exact h1
      exact Sum.inr_ne_inl ((coprodMk V₁.left V₂.left).injective h2)
    · refine hbot_eq ⟨fun z ↦ ?_⟩ _ _
      have hl : (coprod.inl : V₁.left ⟶ V₁.left ⨿ V₂.left) =
          (eqToHom hZ).left ≫ (coprod.inr : V₂.left ⟶ V₁.left ⨿ V₂.left) :=
        congrArg (fun m : idx true ⟶ V ↦ m.left) hEq
      have h1 : (coprod.inl : V₁.left ⟶ V₁.left ⨿ V₂.left).base z =
          ((eqToHom hZ).left ≫ (coprod.inr : V₂.left ⟶ V₁.left ⨿ V₂.left)).base z :=
        congrArg (fun m : V₁.left ⟶ V₁.left ⨿ V₂.left ↦ m.base z) hl
      have h2 : coprodMk V₁.left V₂.left (.inl z) =
          coprodMk V₁.left V₂.left (.inr ((eqToHom hZ).left.base z)) := by
        rw [coprodMk_inl, coprodMk_inr, ← Scheme.Hom.comp_apply]; exact h1
      exact Sum.inl_ne_inr ((coprodMk V₁.left V₂.left).injective h2)
    · simp
  have hx_eq : ∀ b : Bool, x (arr b) ⟨b⟩ = sb b := fun b ↦
    hx_aux b _ _ (Classical.choose_spec (hmem_iff.mp (Presieve.ofArrows.mk b))).2
  have hx_compat : x.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    obtain ⟨b₁⟩ := hf₁
    obtain ⟨b₂⟩ := hf₂
    rw [hx_eq b₁, hx_eq b₂]
    cases b₁ <;> cases b₂
    · have hl : g₁.left ≫ coprod.inr = g₂.left ≫ coprod.inr :=
        congrArg (fun m : Z ⟶ V ↦ m.left) hcomm
      have hg : g₁ = g₂ := etale_hom_ext ((cancel_mono (coprod.inr : V₂.left ⟶ _)).mp hl)
      subst hg; rfl
    · refine hbot_eq ⟨fun z ↦ ?_⟩ _ _
      have hl : g₁.left ≫ coprod.inr = g₂.left ≫ coprod.inl :=
        congrArg (fun m : Z ⟶ V ↦ m.left) hcomm
      have h1 : (g₁.left ≫ coprod.inr).base z = (g₂.left ≫ coprod.inl).base z :=
        congrArg (fun m : Z.left ⟶ V.left ↦ m.base z) hl
      have h2 : coprodMk V₁.left V₂.left (.inr (g₁.left.base z)) =
          coprodMk V₁.left V₂.left (.inl (g₂.left.base z)) := by
        rw [coprodMk_inr, coprodMk_inl, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
        exact h1
      exact Sum.inr_ne_inl ((coprodMk V₁.left V₂.left).injective h2)
    · refine hbot_eq ⟨fun z ↦ ?_⟩ _ _
      have hl : g₁.left ≫ coprod.inl = g₂.left ≫ coprod.inr :=
        congrArg (fun m : Z ⟶ V ↦ m.left) hcomm
      have h1 : (g₁.left ≫ coprod.inl).base z = (g₂.left ≫ coprod.inr).base z :=
        congrArg (fun m : Z.left ⟶ V.left ↦ m.base z) hl
      have h2 : coprodMk V₁.left V₂.left (.inl (g₁.left.base z)) =
          coprodMk V₁.left V₂.left (.inr (g₂.left.base z)) := by
        rw [coprodMk_inl, coprodMk_inr, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
        exact h1
      exact Sum.inl_ne_inr ((coprodMk V₁.left V₂.left).injective h2)
    · have hl : g₁.left ≫ coprod.inl = g₂.left ≫ coprod.inl :=
        congrArg (fun m : Z ⟶ V ↦ m.left) hcomm
      have hg : g₁ = g₂ := etale_hom_ext ((cancel_mono (coprod.inl : V₁.left ⟶ _)).mp hl)
      subst hg; rfl
  obtain ⟨s, _, _⟩ := hfam x hx_compat
  exact ⟨hEt, ⟨s⟩⟩

/-- From an epimorphism `F ⟶ T` to a terminal sheaf on `A.Etale` (for affine `A`),
extract a single affine scheme `V` with a surjective étale morphism `V ⟶ A` and a
section in `F(V)`. -/
lemma exists_affine_etale_cover_section {A : Scheme.{u}} [IsAffine A]
    {F T : Sheaf (Scheme.smallEtaleTopology A) (Type (u + 1))}
    (hT : IsTerminal T) (e : F ⟶ T) [Epi e] :
    ∃ (V : A.Etale), IsAffine V.left ∧ Surjective V.hom ∧ Nonempty (F.obj.obj (op V)) := by
  by_cases hAne : Nonempty A
  · have hcov := cover_of_epi_to_terminal hT e
    have haff : ∀ a : A, ∃ (Va : A.Etale), IsAffine Va.left ∧ a ∈ Set.range Va.hom.base ∧
        Nonempty (F.obj.obj (op Va)) := by
      intro a
      obtain ⟨W, w, hw, ⟨s⟩⟩ := hcov a
      obtain ⟨_, ⟨(U : W.left.Opens), hU, rfl⟩, hwU, -⟩ :=
        W.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
      have hUaff : IsAffine (Scheme.Opens.toScheme U) := hU
      have : Etale W.hom := W.prop
      have hEtU : Etale (Scheme.Opens.ι U ≫ W.hom) := inferInstance
      let Va : A.Etale := ⟨Over.mk (Scheme.Opens.ι U ≫ W.hom), hEtU⟩
      let j : Va ⟶ W := MorphismProperty.Over.homMk (Scheme.Opens.ι U) rfl
      refine ⟨Va, hUaff, ⟨⟨w, hwU⟩, ?_⟩, ⟨F.obj.map j.op s⟩⟩
      exact (Scheme.Hom.comp_apply (Scheme.Opens.ι U) W.hom ⟨w, hwU⟩).trans hw
    choose Va hVa_aff hVa_mem hVa_sec using haff
    have hopen : ∀ a : A, IsOpen (Set.range (Va a).hom.base) := fun a ↦
      (Va a).hom.isOpenMap.isOpen_range
    have hunion : (Set.univ : Set A) ⊆ ⋃ a : A, Set.range (Va a).hom.base := fun a _ ↦
      Set.mem_iUnion.mpr ⟨a, hVa_mem a⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hunion
    have ht_ne : t.toList ≠ [] := by
      intro hem
      obtain ⟨a₀⟩ := hAne
      obtain ⟨_, ⟨b, rfl⟩, _, ⟨hb, rfl⟩, -⟩ := ht (Set.mem_univ a₀)
      have := Finset.mem_toList.mpr hb
      rw [hem] at this
      exact List.not_mem_nil this
    have hlist : ∀ (l : List A), l ≠ [] → ∃ (V : A.Etale), IsAffine V.left ∧
        (⋃ a ∈ l, Set.range (Va a).hom.base) ⊆ Set.range V.hom.base ∧
        Nonempty (F.obj.obj (op V)) := by
      intro l
      induction l with
      | nil => intro h; exact (h rfl).elim
      | cons a l ih =>
        intro _
        cases l with
        | nil =>
          refine ⟨Va a, hVa_aff a, ?_, hVa_sec a⟩
          rintro x ⟨_, ⟨b, rfl⟩, _, ⟨hb, rfl⟩, y, rfl⟩
          have hba : b = a := List.mem_singleton.mp hb
          subst hba
          exact ⟨y, rfl⟩
        | cons b l' =>
          obtain ⟨Vl, hVl_aff, hVl_sub, ⟨sl⟩⟩ := ih (List.cons_ne_nil b l')
          obtain ⟨sa⟩ := hVa_sec a
          obtain ⟨hEt, hV_sec⟩ := glue_coprod_section F (Va a) Vl (hVa_aff a) hVl_aff sa sl
          have : IsAffine (Va a).left := hVa_aff a
          have : IsAffine Vl.left := hVl_aff
          let g₁ : (Va a).left ⟶ A := (Va a).hom
          let g₂ : Vl.left ⟶ A := Vl.hom
          have hAf1 : IsAffineHom g₁ := isAffineHom_of_isAffine g₁
          have hAf2 : IsAffineHom g₂ := isAffineHom_of_isAffine g₂
          have hAfC : IsAffineHom (coprod.desc g₁ g₂) := inferInstance
          have hVaff : IsAffine ((Va a).left ⨿ Vl.left) :=
            isAffine_of_isAffineHom (coprod.desc g₁ g₂)
          let V : A.Etale := ⟨Over.mk (coprod.desc g₁ g₂), hEt⟩
          refine ⟨V, hVaff, ?_, hV_sec⟩
          rintro x ⟨_, ⟨c, rfl⟩, _, ⟨hc, rfl⟩, y, rfl⟩
          rcases List.mem_cons.mp hc with rfl | hcl
          · refine ⟨coprodMk (Va c).left Vl.left (.inl y), ?_⟩
            rw [coprodMk_inl]
            change (coprod.desc g₁ g₂).base
              ((coprod.inl : (Va c).left ⟶ (Va c).left ⨿ Vl.left).base y) = g₁.base y
            rw [← Scheme.Hom.comp_apply, coprod.inl_desc]
          · obtain ⟨z, hz⟩ :=
              hVl_sub (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hcl, y, rfl⟩⟩)
            refine ⟨coprodMk (Va a).left Vl.left (.inr z), ?_⟩
            rw [coprodMk_inr]
            change (coprod.desc g₁ g₂).base
              ((coprod.inr : Vl.left ⟶ (Va a).left ⨿ Vl.left).base z) = (Va c).hom.base y
            rw [← Scheme.Hom.comp_apply, coprod.inr_desc, hz]
    obtain ⟨V, hV_aff, hV_sub, hV_sec⟩ := hlist t.toList ht_ne
    refine ⟨V, hV_aff, ⟨fun a ↦ ?_⟩, hV_sec⟩
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨hb, rfl⟩, y, hy⟩ := ht (Set.mem_univ a)
    exact hV_sub (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨Finset.mem_toList.mpr hb, y, hy⟩⟩)
  · have hAempty : IsEmpty A := not_nonempty_iff.mp hAne
    let idA : A.Etale := ⟨Over.mk (𝟙 A), (inferInstance : Etale (𝟙 A))⟩
    have hF : Presieve.IsSheaf (Scheme.smallEtaleTopology A) F.obj :=
      (isSheaf_iff_isSheaf_of_type _ _).mp F.2
    have hcov0 : Sieve.ofArrows (fun i : PEmpty.{1} ↦ PEmpty.elim i)
        (fun i : PEmpty.{1} ↦ PEmpty.elim i) ∈ Scheme.smallEtaleTopology A idA := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext z; exact hAempty.elim z
    obtain ⟨s, _, _⟩ := hF.isSheafFor
      (Presieve.ofArrows (fun i : PEmpty.{1} ↦ PEmpty.elim i)
        (fun i : PEmpty.{1} ↦ PEmpty.elim i)) hcov0
      (fun _ _ h ↦ False.elim (by cases h with | mk i => exact PEmpty.elim i))
      (fun _ _ _ _ _ _ _ h ↦ by obtain ⟨i⟩ := h; exact PEmpty.elim i)
    exact ⟨idA, (inferInstance : IsAffine A), (inferInstance : Surjective (𝟙 A)), ⟨s⟩⟩


/-! ### Section 2b: Small étale site of an étale stack and representable sheaves -/

section SmallEtaleStackSheaves

variable {𝒳 : Type (u + 1)} [Category.{u} 𝒳] {p : 𝒳 ⥤ Scheme.{u}}

/-- Every covering sieve in `smallEtaleTopology p` contains étale arrows jointly covering
the underlying scheme `p.obj c.obj`. -/
lemma exists_etale_cover_of_mem_smallEtaleTopology (hp : IsFiberedInGroupoids p)
    {c : SmallEtale p} {S : Sieve c} (hS : S ∈ smallEtaleTopology p c) :
    ∀ x : p.obj c.obj, ∃ (v : SmallEtale p) (α : v ⟶ c) (y : p.obj v.obj),
      S α ∧ Etale (p.map α.hom) ∧ p.map α.hom y = x := by
  induction hS with
  | of c R hR =>
    intro x
    obtain ⟨v, α, y, hα, hy⟩ := hR.2 x
    exact ⟨v, α, y, ⟨v, 𝟙 v, α, hα, Category.id_comp α⟩, hR.1 hα, hy⟩
  | top c =>
    intro x
    let idc : c ⟶ c := 𝟙 c
    have hEt : Etale (p.map idc.hom) := by
      change Etale (p.map (𝟙 c.obj)); rw [p.map_id]; infer_instance
    have hy : p.map idc.hom x = x := by
      change (p.map (𝟙 c.obj)) x = x; rw [p.map_id]; rfl
    exact ⟨c, idc, x, trivial, hEt, hy⟩
  | pullback c S _ d f ih =>
    intro x
    obtain ⟨v, α, y, hα, hEtα, hy⟩ := ih ((p.map f.hom) x)
    have : Etale (p.map α.hom) := hEtα
    let W : Scheme.{u} := pullback (p.map f.hom) (p.map α.hom)
    have hfst_et : Etale (pullback.fst (p.map f.hom) (p.map α.hom)) := inferInstance
    obtain ⟨w, π, hπ⟩ := hp.exists_lift (pullback.fst (p.map f.hom) (p.map α.hom))
    have hπ_dom : p.obj w = W := isHomLift_domain_eq hπ
    have hπ_map : p.map π = eqToHom hπ_dom ≫ pullback.fst (p.map f.hom) (p.map α.hom) := by
      simpa using isHomLift_map_eq hπ
    have hπ_et : Etale (p.map π) := by rw [hπ_map]; infer_instance
    let w' : SmallEtale p := ⟨w, isEtaleObj_of_etale hp d.property π hπ_et⟩
    have hfac : (eqToHom hπ_dom ≫ pullback.snd (p.map f.hom) (p.map α.hom)) ≫ p.map α.hom =
        p.map (π ≫ f.hom) := by
      rw [p.map_comp, hπ_map, Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨β, ⟨_, hβcomp⟩, _⟩ :=
      hp.cartesian (π ≫ f.hom) α.hom
        (eqToHom hπ_dom ≫ pullback.snd (p.map f.hom) (p.map α.hom)) hfac
    have hmem : (S.pullback f) (⟨π⟩ : w' ⟶ d) := by
      change S ((⟨π⟩ : w' ⟶ d) ≫ f)
      have heq : (⟨π⟩ : w' ⟶ d) ≫ f = (⟨β⟩ : w' ⟶ v) ≫ α := by
        ext; exact hβcomp.symm
      rw [heq]
      exact S.downward_closed hα (⟨β⟩ : w' ⟶ v)
    obtain ⟨z, hz₁, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    let z' : p.obj w := (eqToHom hπ_dom.symm).base z
    have hz' : p.map π z' = x := by
      rw [hπ_map]
      change (eqToHom hπ_dom.symm ≫ eqToHom hπ_dom ≫
        pullback.fst (p.map f.hom) (p.map α.hom)) z = x
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact hz₁
    exact ⟨w', ⟨π⟩, z', hmem, hπ_et, hz'⟩
  | transitive c S R _ _ ihS ihR =>
    intro x
    obtain ⟨v, α, y, hα, hEtα, hy⟩ := ihS x
    obtain ⟨w, β, z, hβ, hEtβ, hz⟩ := ihR hα y
    have : Etale (p.map α.hom) := hEtα
    have : Etale (p.map β.hom) := hEtβ
    have hEt : Etale (p.map (β ≫ α).hom) := by
      change Etale (p.map (β.hom ≫ α.hom)); rw [p.map_comp]; infer_instance
    have hmap : p.map (β ≫ α).hom z = x := by
      change (p.map (β.hom ≫ α.hom)) z = x
      rw [p.map_comp, Scheme.Hom.comp_apply, hz, hy]
    exact ⟨w, β ≫ α, z, hβ, hEt, hmap⟩

/-- A singleton étale surjective morphism in `𝒳` gives an étale `Scheme.Cover` of its target. -/
noncomputable def singletonEtaleCover {x y : 𝒳} (φ : x ⟶ y)
    (hEt : Etale (p.map φ)) (hSurj : Surjective (p.map φ)) :
    Scheme.Cover.{u} (Scheme.precoverage @Etale) (p.obj y) :=
  Scheme.Cover.mkOfCovers PUnit.{u + 1} (fun _ ↦ p.obj x) (fun _ ↦ p.map φ)
    (fun pt ↦ let ⟨z, hz⟩ := hSurj.surj pt; ⟨⟨⟩, z, hz⟩) (fun _ ↦ hEt)

/-- Every representable presheaf `yoneda.obj u ⋙ uliftFunctor` on `SmallEtale p` is a sheaf
for `smallEtaleTopology p` when `p` is an étale stack. -/
lemma isSheaf_ulift_yoneda (hp : IsEtaleStack p) (u : SmallEtale p) :
    Presieve.IsSheaf (smallEtaleTopology p)
      (yoneda.obj u ⋙ uliftFunctor.{u + 1, u}) := by
  intro c S hS x hx
  have hcov := exists_etale_cover_of_mem_smallEtaleTopology hp.toIsFiberedInGroupoids hS
  choose vi αi yi hSi hEti hyi using hcov
  let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) (p.obj c.obj) :=
    Scheme.Cover.mkOfCovers (p.obj c.obj) (fun i ↦ p.obj (vi i).obj)
      (fun i ↦ p.map (αi i).hom) (fun pt ↦ ⟨pt, yi pt, hyi pt⟩) hEti
  let βi : ∀ i : p.obj c.obj, (vi i).obj ⟶ u.obj := fun i ↦ (x (αi i) (hSi i)).down.hom
  have hβ_compat : ∀ (i j : 𝒰.I₀) (z : 𝒳) (a : z ⟶ (vi i).obj) (b : z ⟶ (vi j).obj),
      a ≫ (αi i).hom = b ≫ (αi j).hom → a ≫ βi i = b ≫ βi j := by
    intro i j z a b hab
    have : Etale (p.map (αi i).hom) := hEti i
    have : Etale (p.map (αi j).hom) := hEti j
    let P : Scheme.{u} := pullback (p.map (αi i).hom) (p.map (αi j).hom)
    have hfst_et : Etale (pullback.fst (p.map (αi i).hom) (p.map (αi j).hom)) := inferInstance
    obtain ⟨wij, pa, hpa⟩ :=
      hp.exists_lift (pullback.fst (p.map (αi i).hom) (p.map (αi j).hom))
    have hpa_dom : p.obj wij = P := isHomLift_domain_eq hpa
    have hpa_map : p.map pa =
        eqToHom hpa_dom ≫ pullback.fst (p.map (αi i).hom) (p.map (αi j).hom) := by
      simpa using isHomLift_map_eq hpa
    have hpa_et : Etale (p.map pa) := by rw [hpa_map]; infer_instance
    let wij' : SmallEtale p :=
      ⟨wij, isEtaleObj_of_etale hp.toIsFiberedInGroupoids (vi i).property pa hpa_et⟩
    have hfac_pb : (eqToHom hpa_dom ≫ pullback.snd (p.map (αi i).hom) (p.map (αi j).hom)) ≫
        p.map (αi j).hom = p.map (pa ≫ (αi i).hom) := by
      rw [p.map_comp, hpa_map, Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨pb, ⟨hpb_lift, hpb_comp⟩, _⟩ :=
      hp.cartesian (pa ≫ (αi i).hom) (αi j).hom
        (eqToHom hpa_dom ≫ pullback.snd (p.map (αi i).hom) (p.map (αi j).hom)) hfac_pb
    have hpb_map : p.map pb =
        eqToHom hpa_dom ≫ pullback.snd (p.map (αi i).hom) (p.map (αi j).hom) := by
      simpa using isHomLift_map_eq hpb_lift
    have hwij_eq : pa ≫ βi i = pb ≫ βi j := by
      let pa' : wij' ⟶ vi i := ⟨pa⟩
      let pb' : wij' ⟶ vi j := ⟨pb⟩
      have hcomm : pa' ≫ αi i = pb' ≫ αi j := by
        apply InducedCategory.hom_ext; exact hpb_comp.symm
      exact congrArg (fun t ↦ t.down.hom) (hx pa' pb' (hSi i) (hSi j) hcomm)
    let l : p.obj z ⟶ P := pullback.lift (p.map a) (p.map b) (by
      rw [← p.map_comp, ← p.map_comp, hab])
    have hfac_k : (l ≫ eqToHom hpa_dom.symm) ≫ p.map pa = p.map a := by
      rw [hpa_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact pullback.lift_fst _ _ _
    obtain ⟨k, ⟨hk_lift, hk_a⟩, _⟩ := hp.cartesian a pa (l ≫ eqToHom hpa_dom.symm) hfac_k
    have hk_map : p.map k = l ≫ eqToHom hpa_dom.symm := by
      simpa using isHomLift_map_eq hk_lift
    have hk_b : k ≫ pb = b := by
      apply hp.toIsFiberedInGroupoids.cancel_right (αi j).hom
      · rw [p.map_comp, hk_map, hpb_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        exact pullback.lift_snd _ _ _
      · rw [Category.assoc, hpb_comp, ← Category.assoc, hk_a, hab]
    rw [← hk_a, ← hk_b, Category.assoc, Category.assoc, hwij_eq]
  obtain ⟨γ, hγ⟩ := hp.hom_glue_general 𝒰 (fun i ↦ (vi i).obj) (fun i ↦ (αi i).hom)
    (fun i ↦ .map (αi i).hom) rfl βi hβ_compat
  have hamalg : x.IsAmalgamation ⟨⟨γ⟩⟩ := by
    intro d g hg
    apply ULift.ext
    apply InducedCategory.hom_ext
    change g.hom ≫ γ = (x g hg).down.hom
    have hstep : ∀ pt : p.obj d.obj,
        ∃ (w : SmallEtale p) (qa : w ⟶ d) (qb : w ⟶ vi (p.map g.hom pt)) (z : p.obj w.obj),
          Etale (p.map qa.hom) ∧ qa ≫ g = qb ≫ αi (p.map g.hom pt) ∧ p.map qa.hom z = pt := by
      intro pt
      let j : p.obj c.obj := p.map g.hom pt
      have : Etale (p.map (αi j).hom) := hEti j
      let Q : Scheme.{u} := pullback (p.map g.hom) (p.map (αi j).hom)
      have hfst_et : Etale (pullback.fst (p.map g.hom) (p.map (αi j).hom)) := inferInstance
      obtain ⟨w, qa, hqa⟩ := hp.exists_lift (pullback.fst (p.map g.hom) (p.map (αi j).hom))
      have hqa_dom : p.obj w = Q := isHomLift_domain_eq hqa
      have hqa_map : p.map qa =
          eqToHom hqa_dom ≫ pullback.fst (p.map g.hom) (p.map (αi j).hom) := by
        simpa using isHomLift_map_eq hqa
      have hqa_et : Etale (p.map qa) := by rw [hqa_map]; infer_instance
      let w' : SmallEtale p :=
        ⟨w, isEtaleObj_of_etale hp.toIsFiberedInGroupoids d.property qa hqa_et⟩
      have hfac_qb : (eqToHom hqa_dom ≫ pullback.snd (p.map g.hom) (p.map (αi j).hom)) ≫
          p.map (αi j).hom = p.map (qa ≫ g.hom) := by
        rw [p.map_comp, hqa_map, Category.assoc, Category.assoc, pullback.condition]
      obtain ⟨qb, ⟨_, hqb_comp⟩, _⟩ :=
        hp.cartesian (qa ≫ g.hom) (αi j).hom
          (eqToHom hqa_dom ≫ pullback.snd (p.map g.hom) (p.map (αi j).hom)) hfac_qb
      obtain ⟨z, hz₁, _⟩ := Scheme.Pullback.exists_preimage_pullback pt (yi j) (hyi j).symm
      let z' : p.obj w := (eqToHom hqa_dom.symm).base z
      have hz' : p.map qa z' = pt := by
        rw [hqa_map]
        change (eqToHom hqa_dom.symm ≫ eqToHom hqa_dom ≫
          pullback.fst (p.map g.hom) (p.map (αi j).hom)) z = pt
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact hz₁
      exact ⟨w', ⟨qa⟩, ⟨qb⟩, z', hqa_et, by ext; exact hqb_comp.symm, hz'⟩
    choose wi qa qb zi hqa_et hcomm hzi using hstep
    let 𝒰d : Scheme.Cover.{u} (Scheme.precoverage @Etale) (p.obj d.obj) :=
      Scheme.Cover.mkOfCovers (p.obj d.obj) (fun pt ↦ p.obj (wi pt).obj)
        (fun pt ↦ p.map (qa pt).hom) (fun pt ↦ ⟨pt, zi pt, hzi pt⟩) hqa_et
    apply hp.hom_unique_general 𝒰d (fun pt ↦ (wi pt).obj) (fun pt ↦ (qa pt).hom)
      (fun pt ↦ .map (qa pt).hom) rfl
    intro pt
    have h1 : (qa pt).hom ≫ g.hom ≫ γ = (qb pt).hom ≫ (αi (p.map g.hom pt)).hom ≫ γ := by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ γ) (congrArg InducedCategory.Hom.hom (hcomm pt))
    rw [h1, hγ (p.map g.hom pt)]
    exact (congrArg (fun t ↦ t.down.hom) (hx (qa pt) (qb pt) hg (hSi _) (hcomm pt))).symm
  refine ⟨⟨⟨γ⟩⟩, hamalg, ?_⟩
  intro ⟨⟨γ'⟩⟩ hγ'
  apply ULift.ext
  apply InducedCategory.hom_ext
  change γ' = γ
  apply hp.hom_unique_general 𝒰 (fun i ↦ (vi i).obj) (fun i ↦ (αi i).hom)
    (fun i ↦ .map (αi i).hom) rfl
  intro i
  have h1 : (αi i).hom ≫ γ' = βi i := congrArg (fun t ↦ t.down.hom) (hγ' (αi i) (hSi i))
  rw [h1, hγ i]

/-- Representable sheaf `h_u` on `SmallEtale p`. -/
def uliftYonedaSheaf (hp : IsEtaleStack p) (u : SmallEtale p) :
    Sheaf (smallEtaleTopology p) (Type (u + 1)) :=
  ⟨yoneda.obj u ⋙ uliftFunctor.{u + 1, u},
    (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_ulift_yoneda hp u)⟩

/-- Terminal sheaf on `SmallEtale p`. -/
def terminalStackSheaf (p : 𝒳 ⥤ Scheme.{u}) :
    Sheaf (smallEtaleTopology p) (Type (u + 1)) where
  obj := (Functor.const _).obj (ULift.{u + 1, 0} PUnit)
  property := (isSheaf_iff_isSheaf_of_type _ _).mpr fun _ _ _ _ _ ↦
    ⟨⟨PUnit.unit⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

noncomputable def isTerminal_terminalStackSheaf (p : 𝒳 ⥤ Scheme.{u}) :
    IsTerminal (terminalStackSheaf p) :=
  IsTerminal.ofUniqueHom (fun _ ↦ ⟨{ app _ := TypeCat.ofHom (fun _ ↦ ⟨PUnit.unit⟩) }⟩) fun _ _ ↦ by
    ext _ _; rfl

/-- If `uA : 𝒳` represents a surjective étale atlas (`IsSurjEtaleObj p uA`), then the unique
morphism `h_{uA} ⟶ ⊤` in `Sheaf (smallEtaleTopology p) (Type (u + 1))` is an epimorphism. -/
lemma epi_to_terminal_of_surjEtale (hp : IsEtaleStack p) {uA : 𝒳} (huA : IsSurjEtaleObj p uA) :
    let uA' : SmallEtale p := ⟨uA, fun d ↦
      let ⟨w, q₁, q₂, hpres, hEt, _⟩ := huA d; ⟨w, q₁, q₂, hpres, hEt⟩⟩
    Epi ((isTerminal_terminalStackSheaf p).from (uliftYonedaSheaf hp uA')) := by
  intro uA'
  let e := (isTerminal_terminalStackSheaf p).from (uliftYonedaSheaf hp uA')
  refine ⟨fun {G} ψ₁ ψ₂ hψ ↦ ?_⟩
  ext c t
  obtain ⟨w, q₁, q₂, _, hq₂_et, hq₂_surj⟩ := huA c.unop.obj
  let w' : SmallEtale p :=
    ⟨w, isEtaleObj_of_etale hp.toIsFiberedInGroupoids c.unop.property q₂ hq₂_et⟩
  let q₂' : w' ⟶ c.unop := ⟨q₂⟩
  have hR_mem : Presieve.singleton q₂' ∈ smallEtalePrecoverage p c.unop := by
    refine ⟨?_, ?_⟩
    · intro v α hα; cases hα; exact hq₂_et
    · intro x
      obtain ⟨y, hy⟩ := hq₂_surj.surj x
      exact ⟨w', q₂', y, Presieve.singleton_self q₂', hy⟩
  have hS_mem : Sieve.generate (Presieve.singleton q₂') ∈ smallEtaleTopology p c.unop :=
    Precoverage.generate_mem_toGrothendieck hR_mem
  have hG : Presieve.IsSheaf (smallEtaleTopology p) G.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).mp G.2
  have hsep := (hG.isSheafFor (Presieve.singleton q₂') hS_mem).isSeparatedFor
  let s₁ := ψ₁.hom.app c t
  let s₂ := ψ₂.hom.app c t
  have hq₂_eq : G.obj.map q₂'.op s₁ = G.obj.map q₂'.op s₂ := by
    have hnat₁ : G.obj.map q₂'.op (ψ₁.hom.app c t) =
        ψ₁.hom.app (op w') ((terminalStackSheaf p).obj.map q₂'.op t) :=
      (congrArg (fun m ↦ m t) (ψ₁.hom.naturality q₂'.op)).symm
    have hnat₂ : G.obj.map q₂'.op (ψ₂.hom.app c t) =
        ψ₂.hom.app (op w') ((terminalStackSheaf p).obj.map q₂'.op t) :=
      (congrArg (fun m ↦ m t) (ψ₂.hom.naturality q₂'.op)).symm
    have ht_eq : (terminalStackSheaf p).obj.map q₂'.op t =
        e.hom.app (op w') (⟨⟨q₁⟩⟩ : (uliftYonedaSheaf hp uA').obj.obj (op w')) := rfl
    rw [hnat₁, hnat₂, ht_eq]
    exact congrArg (fun m ↦ m.hom.app (op w')
      (⟨⟨q₁⟩⟩ : (uliftYonedaSheaf hp uA').obj.obj (op w'))) hψ
  refine hsep (fun Z g _ ↦ G.obj.map g.op s₁) s₁ s₂ (fun _ _ _ ↦ rfl) ?_
  intro Z g hg
  cases hg
  exact hq₂_eq.symm

end SmallEtaleStackSheaves

/-! ### Section 3: Idempotent descent to a terminal object over an affine étale cover -/

lemma exists_affine_etale_cover_terminal {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pX : 𝒳 ⥤ Scheme.{u}} {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hf : f ⋙ pY = pX) (hpX : IsDeligneMumford pX) (hpY : IsDeligneMumford pY)
    (yA : 𝒴) [IsAffine (pY.obj yA)] (hgeom : IsGeometricEquivBase pY f yA) :
    ∃ (yV : 𝒴) (gLift : yV ⟶ yA),
      IsAffine (pY.obj yV) ∧ Etale (pY.map gLift) ∧ Surjective (pY.map gLift) ∧
      ∃ s₀ : CostructuredArrow f yV, Nonempty (IsTerminal s₀) := by
  subst hf
  let A : Scheme.{u} := pY.obj yA
  let pXA := fiberProdProj pY f yA
  have hpXA : IsEtaleStack pXA :=
    fiberProd_isEtaleStack rfl hpX.toIsEtaleStack hpY.toIsEtaleStack yA
  obtain ⟨uA, huA⟩ := exists_surjEtale_fiberProd rfl hpX hpY yA
  let uA' : SmallEtale pXA := ⟨uA, fun d ↦
    let ⟨w, q₁, q₂, hpres, hEt, _⟩ := huA d; ⟨w, q₁, q₂, hpres, hEt⟩⟩
  let hU := uliftYonedaSheaf hpXA uA'
  let T := terminalStackSheaf pXA
  let hT := isTerminal_terminalStackSheaf pXA
  let e : hU ⟶ T := hT.from hU
  have he_epi : Epi e := epi_to_terminal_of_surjEtale hpXA huA
  obtain ⟨fStar, ⟨hiso⟩, hEqv⟩ := hgeom
  let eqv := fStar.asEquivalence
  let hinvT : IsTerminal (eqv.inverse.obj (fStar.obj T)) := hT.ofIso (eqv.unitIso.app T)
  have hT_A : IsTerminal (fStar.obj T) :=
    IsTerminal.ofUniqueHom
      (fun G ↦ eqv.counitInv.app G ≫ fStar.map (hinvT.from (eqv.inverse.obj G)) ≫
        eqv.counit.app (fStar.obj T))
      (fun G m ↦ by
        have h1 : eqv.inverse.map m = hinvT.from (eqv.inverse.obj G) := hinvT.hom_ext _ _
        rw [← h1]
        symm
        change eqv.counitInv.app G ≫
          (eqv.inverse ⋙ eqv.functor).map m ≫ eqv.counit.app (fStar.obj T) = m
        rw [eqv.counit.naturality m, ← Category.assoc]
        exact (congrArg (· ≫ m) (eqv.counitIso.inv_hom_id_app G)).trans (Category.id_comp m))
  have he_A_epi : Epi (fStar.map e) := ⟨fun {G} ψ₁ ψ₂ hψ ↦ by
    have h1 : eqv.inverse.map (fStar.map e) ≫ eqv.inverse.map ψ₁ =
        eqv.inverse.map (fStar.map e) ≫ eqv.inverse.map ψ₂ := by
      rw [← eqv.inverse.map_comp, ← eqv.inverse.map_comp, hψ]
    have h2 : eqv.unit.app hU ≫ eqv.inverse.map (fStar.map e) =
        e ≫ eqv.unit.app T := (eqv.unit.naturality e).symm
    have h3 : e ≫ eqv.unit.app T ≫ eqv.inverse.map ψ₁ =
        e ≫ eqv.unit.app T ≫ eqv.inverse.map ψ₂ :=
      calc e ≫ eqv.unit.app T ≫ eqv.inverse.map ψ₁
          = (e ≫ eqv.unit.app T) ≫ eqv.inverse.map ψ₁ := (Category.assoc _ _ _).symm
        _ = (eqv.unit.app hU ≫ eqv.inverse.map (fStar.map e)) ≫ eqv.inverse.map ψ₁ :=
            congrArg (· ≫ eqv.inverse.map ψ₁) h2.symm
        _ = eqv.unit.app hU ≫ (eqv.inverse.map (fStar.map e) ≫ eqv.inverse.map ψ₁) :=
            Category.assoc _ _ _
        _ = eqv.unit.app hU ≫ (eqv.inverse.map (fStar.map e) ≫ eqv.inverse.map ψ₂) :=
            congrArg (eqv.unit.app hU ≫ ·) h1
        _ = (eqv.unit.app hU ≫ eqv.inverse.map (fStar.map e)) ≫ eqv.inverse.map ψ₂ :=
            (Category.assoc _ _ _).symm
        _ = (e ≫ eqv.unit.app T) ≫ eqv.inverse.map ψ₂ :=
            congrArg (· ≫ eqv.inverse.map ψ₂) h2
        _ = e ≫ eqv.unit.app T ≫ eqv.inverse.map ψ₂ := Category.assoc _ _ _
    have h4 : eqv.unit.app T ≫ eqv.inverse.map ψ₁ = eqv.unit.app T ≫ eqv.inverse.map ψ₂ :=
      (cancel_epi e).mp h3
    have h5 : eqv.inverse.map ψ₁ = eqv.inverse.map ψ₂ :=
      (cancel_epi (eqv.unit.app T)).mp h4
    exact eqv.inverse.map_injective h5⟩
  obtain ⟨V, hV_aff, hV_surj, ⟨sec⟩⟩ :=
    exists_affine_etale_cover_section hT_A (fStar.map e)
  let η : (pullbackRep pY f yA).obj V ⟶ hU.obj :=
    ((hiso.hom.app hU).app (op V) sec)
  let g : V.left ⟶ A := V.hom
  have hg_et : Etale g := V.prop
  have hg_surj : Surjective g := hV_surj
  obtain ⟨yV, gLift, hgLift⟩ := hpY.exists_lift g
  have hyV_dom : pY.obj yV = V.left := isHomLift_domain_eq hgLift
  have hgLift_map : pY.map gLift = eqToHom hyV_dom ≫ g := by
    simpa using isHomLift_map_eq hgLift
  have hyV_aff : IsAffine (pY.obj yV) := hyV_dom.symm ▸ hV_aff
  have hgLift_et : Etale (pY.map gLift) := by rw [hgLift_map]; infer_instance
  have hgLift_surj : Surjective (pY.map gLift) := by rw [hgLift_map]; infer_instance
  -- Form `U_V = uA ×_A V` and lift `pr₁` to `uA_V : CostructuredArrow f yA`.
  let uA_to_A : pXA.obj uA ⟶ A := pY.map uA.hom
  let U_V : Scheme.{u} := pullback uA_to_A g
  let pr₁ : U_V ⟶ pXA.obj uA := pullback.fst uA_to_A g
  let pr₂ : U_V ⟶ V.left := pullback.snd uA_to_A g
  have hpr₁_et : Etale pr₁ := inferInstance
  obtain ⟨uA_V, π₁, hπ₁⟩ := hpXA.exists_lift pr₁
  have huAV_dom : pXA.obj uA_V = U_V := isHomLift_domain_eq hπ₁
  have hπ₁_map : pXA.map π₁ = eqToHom huAV_dom ≫ pr₁ := by
    simpa using isHomLift_map_eq hπ₁
  have hπ₁_et : Etale (pXA.map π₁) := by rw [hπ₁_map]; infer_instance
  let uA_V' : SmallEtale pXA :=
    ⟨uA_V, isEtaleObj_of_etale hpXA.toIsFiberedInGroupoids uA'.property π₁ hπ₁_et⟩
  have hmV_w : (eqToHom huAV_dom ≫ pr₂) ≫ g = pY.map uA_V.hom := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← hπ₁_map]
    change pY.map (f.map π₁.left) ≫ pY.map uA.hom = pY.map uA_V.hom
    rw [← pY.map_comp, CostructuredArrow.w π₁]
  let mV : (fiberProdProjOver pY f yA).obj uA_V ⟶ Over.mk g :=
    Over.homMk (eqToHom huAV_dom ≫ pr₂) hmV_w
  -- Evaluate `η` at `(uA_V', mV)` to construct the idempotent `E` and `Etilde`.
  let e_to_uA : uA_V ⟶ uA := (η.app (op uA_V') ⟨mV⟩).down.hom
  have he_cond : pXA.map e_to_uA ≫ uA_to_A = (eqToHom huAV_dom ≫ pr₂) ≫ g := by
    rw [hmV_w]
    change pY.map (f.map e_to_uA.left) ≫ pY.map uA.hom = pY.map uA_V.hom
    rw [← pY.map_comp, CostructuredArrow.w e_to_uA]
  let e_scheme : pXA.obj uA_V ⟶ U_V :=
    pullback.lift (pXA.map e_to_uA) (eqToHom huAV_dom ≫ pr₂) he_cond
  let E : U_V ⟶ U_V := eqToHom huAV_dom.symm ≫ e_scheme
  have hE_pr₁ : E ≫ pr₁ = eqToHom huAV_dom.symm ≫ pXA.map e_to_uA := by
    dsimp [E, e_scheme, pr₁]; rw [Category.assoc, pullback.lift_fst]
  have hE_pr₂ : E ≫ pr₂ = pr₂ := by
    dsimp [E, e_scheme, pr₂]
    rw [Category.assoc, pullback.lift_snd, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hfac_Et : (e_scheme ≫ eqToHom huAV_dom.symm) ≫ pXA.map π₁ = pXA.map e_to_uA := by
    rw [hπ₁_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact pullback.lift_fst _ _ _
  obtain ⟨Etilde, ⟨hEt_lift, hEt_π₁⟩, _⟩ :=
    hpXA.cartesian e_to_uA π₁ (e_scheme ≫ eqToHom huAV_dom.symm) hfac_Et
  have hEt_map : pXA.map Etilde = e_scheme ≫ eqToHom huAV_dom.symm := by
    simpa using isHomLift_map_eq hEt_lift
  have hEt_map_E : pXA.map Etilde ≫ eqToHom huAV_dom = eqToHom huAV_dom ≫ E := by
    rw [hEt_map, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    dsimp [E]; rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hEt_pr₂ : pXA.map Etilde ≫ eqToHom huAV_dom ≫ pr₂ = eqToHom huAV_dom ≫ pr₂ := by
    rw [← Category.assoc, hEt_map_E, Category.assoc, hE_pr₂]
  -- Key descent lemma on `SmallEtale pXA`.
  have hdesc_small : ∀ (c : SmallEtale pXA) (φ₁ φ₂ : c.obj ⟶ uA_V),
      pXA.map φ₁ ≫ eqToHom huAV_dom ≫ pr₂ = pXA.map φ₂ ≫ eqToHom huAV_dom ≫ pr₂ →
      φ₁ ≫ Etilde = φ₂ ≫ Etilde := by
    intro c φ₁ φ₂ hpr₂
    have hm_eq : (fiberProdProjOver pY f yA).map φ₁ ≫ mV =
        (fiberProdProjOver pY f yA).map φ₂ ≫ mV := by
      ext; exact hpr₂
    let φ₁' : c ⟶ uA_V' := ⟨φ₁⟩
    let φ₂' : c ⟶ uA_V' := ⟨φ₂⟩
    have hnat₁ : φ₁ ≫ e_to_uA =
        (η.app (op c) ⟨(fiberProdProjOver pY f yA).map φ₁ ≫ mV⟩).down.hom := by
      have h := congrArg (fun t ↦ t (ULift.up mV)) (η.naturality φ₁'.op)
      exact (congrArg (fun t ↦ t.down.hom) h).symm
    have hnat₂ : φ₂ ≫ e_to_uA =
        (η.app (op c) ⟨(fiberProdProjOver pY f yA).map φ₂ ≫ mV⟩).down.hom := by
      have h := congrArg (fun t ↦ t (ULift.up mV)) (η.naturality φ₂'.op)
      exact (congrArg (fun t ↦ t.down.hom) h).symm
    have hφ_e : φ₁ ≫ e_to_uA = φ₂ ≫ e_to_uA := by
      rw [hnat₁, hnat₂]
      exact congrArg (fun m ↦ (η.app (op c) (ULift.up m)).down.hom) hm_eq
    apply hpXA.toIsFiberedInGroupoids.cancel_right π₁
    · have hEqU : pXA.map (φ₁ ≫ Etilde) ≫ eqToHom huAV_dom =
          pXA.map (φ₂ ≫ Etilde) ≫ eqToHom huAV_dom := by
        apply pullback.hom_ext
        · change pXA.map (φ₁ ≫ Etilde) ≫ eqToHom huAV_dom ≫ pr₁ =
            pXA.map (φ₂ ≫ Etilde) ≫ eqToHom huAV_dom ≫ pr₁
          rw [← hπ₁_map, ← pXA.map_comp, ← pXA.map_comp, Category.assoc, Category.assoc,
            hEt_π₁, hφ_e]
        · change pXA.map (φ₁ ≫ Etilde) ≫ eqToHom huAV_dom ≫ pr₂ =
            pXA.map (φ₂ ≫ Etilde) ≫ eqToHom huAV_dom ≫ pr₂
          rw [pXA.map_comp, pXA.map_comp, Category.assoc, Category.assoc, hEt_pr₂, hpr₂]
      exact (cancel_mono (eqToHom huAV_dom)).mp hEqU
    · rw [Category.assoc, Category.assoc, hEt_π₁, hφ_e]
  -- Idempotence of `Etilde` and `E`.
  have hEt_idem : Etilde ≫ Etilde = Etilde := by
    have h := hdesc_small uA_V' Etilde (𝟙 uA_V) (by
      rw [pXA.map_id, Category.id_comp, hEt_pr₂])
    rwa [Category.id_comp] at h
  have hE_idem : E ≫ E = E := by
    have h1 := congrArg (fun m ↦ eqToHom huAV_dom.symm ≫ pXA.map m ≫ eqToHom huAV_dom) hEt_idem
    rw [pXA.map_comp, Category.assoc, hEt_map_E, ← Category.assoc (pXA.map Etilde), hEt_map_E,
      Category.assoc (eqToHom huAV_dom), eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h1
    exact h1
  -- Extend descent lemma from `SmallEtale pXA` to ALL `d : CostructuredArrow f yA`.
  have hdesc_all : ∀ (d : CostructuredArrow f yA) (φ₁ φ₂ : d ⟶ uA_V),
      pXA.map φ₁ ≫ eqToHom huAV_dom ≫ pr₂ = pXA.map φ₂ ≫ eqToHom huAV_dom ≫ pr₂ →
      φ₁ ≫ Etilde = φ₂ ≫ Etilde := by
    obtain ⟨w, q₁, q₂, hpres, hq₂_et⟩ := uA_V'.property uA_V
    let w' : SmallEtale pXA :=
      ⟨w, isEtaleObj_of_etale hpXA.toIsFiberedInGroupoids uA_V'.property q₂ hq₂_et⟩
    let Δg : V.left ⟶ pullback g g := pullback.diagonal g
    have hΔg_et : Etale Δg :=
      MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale)
        Δg (pullback.fst g g) inferInstance (by rw [pullback.diagonal_fst]; infer_instance)
    let p₁w : pXA.obj w ⟶ V.left := pXA.map q₁ ≫ eqToHom huAV_dom ≫ pr₂
    let p₂w : pXA.obj w ⟶ V.left := pXA.map q₂ ≫ eqToHom huAV_dom ≫ pr₂
    have hp₁₂w : p₁w ≫ g = p₂w ≫ g := by
      dsimp [p₁w, p₂w]
      rw [Category.assoc, hmV_w, Category.assoc, hmV_w]
      change pY.map (f.map q₁.left) ≫ pY.map uA_V.hom = pY.map (f.map q₂.left) ≫ pY.map uA_V.hom
      rw [← pY.map_comp, ← pY.map_comp, CostructuredArrow.w q₁, CostructuredArrow.w q₂]
    let pair_w : pXA.obj w ⟶ pullback g g := pullback.lift p₁w p₂w hp₁₂w
    let WV : Scheme.{u} := pullback pair_w Δg
    have hfst_WV : Etale (pullback.fst pair_w Δg) := inferInstance
    obtain ⟨wV, πw, hπw⟩ := hpXA.exists_lift (pullback.fst pair_w Δg)
    have hwV_dom : pXA.obj wV = WV := isHomLift_domain_eq hπw
    have hπw_map : pXA.map πw = eqToHom hwV_dom ≫ pullback.fst pair_w Δg := by
      simpa using isHomLift_map_eq hπw
    have hπw_et : Etale (pXA.map πw) := by rw [hπw_map]; infer_instance
    let wV' : SmallEtale pXA :=
      ⟨wV, isEtaleObj_of_etale hpXA.toIsFiberedInGroupoids w'.property πw hπw_et⟩
    have hwV_pr₂ : pXA.map (πw ≫ q₁) ≫ eqToHom huAV_dom ≫ pr₂ =
        pXA.map (πw ≫ q₂) ≫ eqToHom huAV_dom ≫ pr₂ := by
      have hfst : pXA.map πw ≫ p₁w =
          eqToHom hwV_dom ≫ pullback.snd pair_w Δg := by
        rw [hπw_map, Category.assoc, show p₁w = pair_w ≫ pullback.fst g g from
          (pullback.lift_fst _ _ _).symm, ← Category.assoc (pullback.fst pair_w Δg),
          pullback.condition, Category.assoc, pullback.diagonal_fst, Category.comp_id]
      have hsnd : pXA.map πw ≫ p₂w =
          eqToHom hwV_dom ≫ pullback.snd pair_w Δg := by
        rw [hπw_map, Category.assoc, show p₂w = pair_w ≫ pullback.snd g g from
          (pullback.lift_snd _ _ _).symm, ← Category.assoc (pullback.fst pair_w Δg),
          pullback.condition, Category.assoc, pullback.diagonal_snd, Category.comp_id]
      rw [pXA.map_comp, pXA.map_comp, Category.assoc, Category.assoc]
      exact hfst.trans hsnd.symm
    have hwV_eq : (πw ≫ q₁) ≫ Etilde = (πw ≫ q₂) ≫ Etilde :=
      hdesc_small wV' (πw ≫ q₁) (πw ≫ q₂) hwV_pr₂
    intro d φ₁ φ₂ hpr₂
    obtain ⟨z, r₁, r₂, hr₂_et, hr₂_surj, hr₁_q₁, hr₁_q₂, _⟩ := hpres d φ₁ φ₂
    have hr₁_pair : pXA.map r₁ ≫ pair_w =
        (pXA.map r₂ ≫ pXA.map φ₁ ≫ eqToHom huAV_dom ≫ pr₂) ≫ Δg := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.diagonal_fst,
          Category.comp_id]
        dsimp [p₁w]
        rw [← Category.assoc, ← pXA.map_comp, hr₁_q₁, pXA.map_comp, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.diagonal_snd,
          Category.comp_id]
        dsimp [p₂w]
        rw [← Category.assoc, ← pXA.map_comp, hr₁_q₂, pXA.map_comp, Category.assoc, ← hpr₂]
    let lz : pXA.obj z ⟶ WV :=
      pullback.lift (pXA.map r₁) (pXA.map r₂ ≫ pXA.map φ₁ ≫ eqToHom huAV_dom ≫ pr₂) hr₁_pair
    have hfac_kz : (lz ≫ eqToHom hwV_dom.symm) ≫ pXA.map πw = pXA.map r₁ := by
      rw [hπw_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact pullback.lift_fst _ _ _
    obtain ⟨kz, ⟨_, hkz⟩, _⟩ := hpXA.cartesian r₁ πw (lz ≫ eqToHom hwV_dom.symm) hfac_kz
    let 𝒰d := singletonEtaleCover (p := pXA) r₂ hr₂_et hr₂_surj
    apply hpXA.hom_unique_general 𝒰d (fun _ ↦ z) (fun _ ↦ r₂) (fun _ ↦ .map r₂) rfl
    intro _
    calc r₂ ≫ φ₁ ≫ Etilde
        = (r₁ ≫ q₁) ≫ Etilde := by rw [← Category.assoc, hr₁_q₁]
      _ = kz ≫ (πw ≫ q₁) ≫ Etilde := by rw [← hkz]; simp only [Category.assoc]
      _ = kz ≫ (πw ≫ q₂) ≫ Etilde := by rw [hwV_eq]
      _ = (r₁ ≫ q₂) ≫ Etilde := by rw [← hkz]; simp only [Category.assoc]
      _ = r₂ ≫ φ₂ ≫ Etilde := by rw [hr₁_q₂, Category.assoc]
  -- Construct `S_0 = equalizer E (𝟙 U_V)` and lift to `s₀ : CostructuredArrow f yV`.
  let S₀ : Scheme.{u} := equalizer E (𝟙 U_V)
  let ι : S₀ ⟶ U_V := equalizer.ι E (𝟙 U_V)
  have hιE : ι ≫ E = ι := (equalizer.condition E (𝟙 U_V)).trans (Category.comp_id ι)
  obtain ⟨s₀_A, ιtilde, hιtilde⟩ := hpXA.exists_lift (ι ≫ eqToHom huAV_dom.symm)
  have hs₀_dom : pXA.obj s₀_A = S₀ := isHomLift_domain_eq hιtilde
  have hιtilde_map : pXA.map ιtilde = eqToHom hs₀_dom ≫ ι ≫ eqToHom huAV_dom.symm := by
    simpa using isHomLift_map_eq hιtilde
  let ι_fix : s₀_A ⟶ uA_V := ιtilde ≫ Etilde
  have hι_fix_Et : ι_fix ≫ Etilde = ι_fix := by
    dsimp [ι_fix]; rw [Category.assoc, hEt_idem]
  have hι_fix_map : pXA.map ι_fix = eqToHom hs₀_dom ≫ ι ≫ eqToHom huAV_dom.symm := by
    dsimp [ι_fix]
    rw [pXA.map_comp, hιtilde_map, Category.assoc, Category.assoc,
      show eqToHom huAV_dom.symm ≫ pXA.map Etilde = E ≫ eqToHom huAV_dom.symm by
        rw [hEt_map]; rfl,
      ← Category.assoc ι, hιE]
  have hι_fix_pr₂ : pXA.map ι_fix ≫ eqToHom huAV_dom ≫ pr₂ = eqToHom hs₀_dom ≫ ι ≫ pr₂ := by
    rw [hι_fix_map, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  let fV : pXA.obj s₀_A ⟶ pY.obj yV := eqToHom hs₀_dom ≫ ι ≫ pr₂ ≫ eqToHom hyV_dom.symm
  have hfV_cond : fV ≫ pY.map gLift = pY.map s₀_A.hom := by
    have hstep : fV ≫ pY.map gLift = pXA.map ι_fix ≫ pY.map uA_V.hom :=
      calc fV ≫ pY.map gLift
          = (eqToHom hs₀_dom ≫ ι ≫ pr₂ ≫ eqToHom hyV_dom.symm) ≫ eqToHom hyV_dom ≫ g := by
            rw [hgLift_map]
        _ = (eqToHom hs₀_dom ≫ ι ≫ pr₂) ≫ g := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        _ = (pXA.map ι_fix ≫ eqToHom huAV_dom ≫ pr₂) ≫ g := by rw [← hι_fix_pr₂]
        _ = pXA.map ι_fix ≫ (eqToHom huAV_dom ≫ pr₂) ≫ g := by simp only [Category.assoc]
        _ = pXA.map ι_fix ≫ pY.map uA_V.hom := congrArg (pXA.map ι_fix ≫ ·) hmV_w
    exact hstep.trans (by
      change pY.map (f.map ι_fix.left) ≫ pY.map uA_V.hom = pY.map s₀_A.hom
      rw [← pY.map_comp, CostructuredArrow.w ι_fix])
  obtain ⟨s₀_hom, ⟨hs₀_lift, hs₀_comp⟩, _⟩ := hpY.cartesian s₀_A.hom gLift fV hfV_cond
  have hs₀_hom_map : pY.map s₀_hom = fV := by
    have h := isHomLift_map_eq hs₀_lift
    simp only [eqToHom_refl, Category.id_comp] at h
    exact h
  let s₀ : CostructuredArrow f yV := CostructuredArrow.mk s₀_hom
  -- Helper: cancelling `ι_fix` on the right in `CostructuredArrow f yA`.
  have hcancel_ι : ∀ {d : CostructuredArrow f yA} {α β : d ⟶ s₀_A},
      α ≫ ι_fix = β ≫ ι_fix → α = β := by
    intro d α β h
    apply hpXA.toIsFiberedInGroupoids.cancel_right ι_fix
    · have h1 := congrArg (fun m ↦ pXA.map m ≫ eqToHom huAV_dom) h
      simp only [pXA.map_comp, hι_fix_map, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id] at h1
      have h1' : (pXA.map α ≫ eqToHom hs₀_dom) ≫ ι = (pXA.map β ≫ eqToHom hs₀_dom) ≫ ι := by
        rw [Category.assoc, Category.assoc]; exact h1
      exact (cancel_mono (eqToHom hs₀_dom)).mp ((cancel_mono ι).mp h1')
    · exact h
  -- Prove `IsTerminal s₀` in `CostructuredArrow f yV`.
  have hs₀_term : ∀ d : CostructuredArrow f yV, ∃! α : d ⟶ s₀, True := by
    intro d
    let d_A : CostructuredArrow f yA := CostructuredArrow.mk (d.hom ≫ gLift)
    let d_to_V : pXA.obj d_A ⟶ V.left := pY.map d.hom ≫ eqToHom hyV_dom
    have hd_to_V_g : d_to_V ≫ g = pY.map d_A.hom := by
      dsimp [d_to_V, d_A]; rw [pY.map_comp, hgLift_map, Category.assoc]
      rfl
    -- Existence of `α : d ⟶ s₀`.
    obtain ⟨w, q₁, q₂, _, hq₂_et, hq₂_surj⟩ := huA d_A
    have hlw_cond : pXA.map q₁ ≫ uA_to_A = (pXA.map q₂ ≫ d_to_V) ≫ g := by
      rw [Category.assoc, hd_to_V_g]
      change pY.map (f.map q₁.left) ≫ pY.map uA.hom =
        pY.map (f.map q₂.left) ≫ pY.map d_A.hom
      rw [← pY.map_comp, ← pY.map_comp, CostructuredArrow.w q₁, CostructuredArrow.w q₂]
    let lw : pXA.obj w ⟶ U_V := pullback.lift (pXA.map q₁) (pXA.map q₂ ≫ d_to_V) hlw_cond
    have hfac_ψ : (lw ≫ eqToHom huAV_dom.symm) ≫ pXA.map π₁ = pXA.map q₁ := by
      rw [hπ₁_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact pullback.lift_fst _ _ _
    obtain ⟨ψ, ⟨hψ_lift, _⟩, _⟩ := hpXA.cartesian q₁ π₁ (lw ≫ eqToHom huAV_dom.symm) hfac_ψ
    have hψ_map : pXA.map ψ = lw ≫ eqToHom huAV_dom.symm := by
      simpa using isHomLift_map_eq hψ_lift
    have hψ_pr₂ : pXA.map ψ ≫ eqToHom huAV_dom ≫ pr₂ = pXA.map q₂ ≫ d_to_V := by
      rw [hψ_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact pullback.lift_snd _ _ _
    let kw : pXA.obj w ⟶ S₀ :=
      equalizer.lift (lw ≫ E) (by rw [Category.assoc, hE_idem, Category.comp_id])
    have hfac_αw : (kw ≫ eqToHom hs₀_dom.symm) ≫ pXA.map ι_fix = pXA.map (ψ ≫ Etilde) := by
      rw [hι_fix_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← Category.assoc kw, equalizer.lift_ι, pXA.map_comp, hψ_map, Category.assoc lw,
        Category.assoc lw,
        show eqToHom huAV_dom.symm ≫ pXA.map Etilde = E ≫ eqToHom huAV_dom.symm by
          rw [hEt_map]; rfl]
    obtain ⟨αw, ⟨hαw_lift, hαw_comp⟩, _⟩ :=
      hpXA.cartesian (ψ ≫ Etilde) ι_fix (kw ≫ eqToHom hs₀_dom.symm) hfac_αw
    have hαw_map : pXA.map αw = kw ≫ eqToHom hs₀_dom.symm := by
      simpa using isHomLift_map_eq hαw_lift
    let 𝒰d := singletonEtaleCover (p := pXA) q₂ hq₂_et hq₂_surj
    obtain ⟨αA, hαA⟩ := hpXA.hom_glue_general 𝒰d (fun _ ↦ w) (fun _ ↦ q₂)
      (fun _ ↦ .map q₂) rfl (fun _ ↦ αw) (fun _ _ z a b hab ↦ by
        apply hcancel_ι
        rw [Category.assoc, Category.assoc, hαw_comp, ← Category.assoc, ← Category.assoc]
        apply hdesc_all z (a ≫ ψ) (b ≫ ψ)
        rw [pXA.map_comp, pXA.map_comp, Category.assoc, Category.assoc, hψ_pr₂,
          ← Category.assoc (pXA.map a), ← Category.assoc (pXA.map b),
          ← pXA.map_comp, ← pXA.map_comp, hab])
    have hαA_w : q₂ ≫ αA = αw := hαA ⟨⟩
    have hα_hom : f.map αA.left ≫ s₀.hom = d.hom := by
      apply hpY.toIsFiberedInGroupoids.cancel_right gLift
      · apply scheme_hom_eq_of_etale_cover 𝒰d
        intro _
        change pXA.map q₂ ≫ pY.map (f.map αA.left ≫ s₀.hom) = pXA.map q₂ ≫ pY.map d.hom
        rw [pY.map_comp, ← Category.assoc (pXA.map q₂),
          show pXA.map q₂ ≫ pY.map (f.map αA.left) = pXA.map (q₂ ≫ αA) from
            (pXA.map_comp q₂ αA).symm,
          hαA_w]
        have hs₀_hom_map' : (pY.map s₀_hom : pXA.obj s₀_A ⟶ pY.obj yV) = fV := hs₀_hom_map
        exact (congrArg (pXA.map αw ≫ ·) hs₀_hom_map').trans (by
          rw [hαw_map]
          dsimp [fV]
          rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← Category.assoc kw, equalizer.lift_ι, Category.assoc, ← Category.assoc E, hE_pr₂,
            ← Category.assoc lw, pullback.lift_snd]
          dsimp [d_to_V]
          rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
      · rw [Category.assoc]
        change f.map αA.left ≫ s₀_hom ≫ gLift = d.hom ≫ gLift
        rw [hs₀_comp]
        exact CostructuredArrow.w αA
    let α : d ⟶ s₀ := CostructuredArrow.homMk αA.left hα_hom
    refine ⟨α, trivial, fun β _ ↦ ?_⟩
    -- Uniqueness: any `β : d ⟶ s₀` equals `α`.
    let α' : d_A ⟶ s₀_A := CostructuredArrow.homMk α.left (by
      change f.map α.left ≫ s₀_A.hom = d.hom ≫ gLift
      rw [← hs₀_comp, ← Category.assoc]
      exact congrArg (· ≫ gLift) (CostructuredArrow.w α))
    let β' : d_A ⟶ s₀_A := CostructuredArrow.homMk β.left (by
      change f.map β.left ≫ s₀_A.hom = d.hom ≫ gLift
      rw [← hs₀_comp, ← Category.assoc]
      exact congrArg (· ≫ gLift) (CostructuredArrow.w β))
    have hpr₂_eq : pXA.map (β' ≫ ι_fix) ≫ eqToHom huAV_dom ≫ pr₂ =
        pXA.map (α' ≫ ι_fix) ≫ eqToHom huAV_dom ≫ pr₂ := by
      have haux : ∀ (γ : d ⟶ s₀) (γ' : d_A ⟶ s₀_A), γ'.left = γ.left →
          pXA.map (γ' ≫ ι_fix) ≫ eqToHom huAV_dom ≫ pr₂ = d_to_V := by
        intro γ γ' hγ'
        rw [pXA.map_comp, Category.assoc, hι_fix_pr₂]
        have hfV' : eqToHom hs₀_dom ≫ ι ≫ pr₂ = pY.map s₀_hom ≫ eqToHom hyV_dom :=
          (show eqToHom hs₀_dom ≫ ι ≫ pr₂ = fV ≫ eqToHom hyV_dom by
            dsimp [fV]
            rw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.comp_id]).trans (congrArg (· ≫ eqToHom hyV_dom) hs₀_hom_map.symm)
        rw [hfV']
        change pY.map (f.map γ'.left) ≫ pY.map s₀.hom ≫ eqToHom hyV_dom = d_to_V
        rw [← Category.assoc, hγ', ← pY.map_comp, CostructuredArrow.w γ]
        rfl
      rw [haux β β' rfl, haux α α' rfl]
    have hβ_eq_α : β' = α' := by
      apply hcancel_ι
      calc β' ≫ ι_fix
          = (β' ≫ ι_fix) ≫ Etilde := by rw [Category.assoc, hι_fix_Et]
        _ = (α' ≫ ι_fix) ≫ Etilde := hdesc_all d_A (β' ≫ ι_fix) (α' ≫ ι_fix) hpr₂_eq
        _ = α' ≫ ι_fix := by rw [Category.assoc, hι_fix_Et]
    have hleft : β.left = α.left := congrArg (fun m : d_A ⟶ s₀_A ↦ m.left) hβ_eq_α
    ext; exact hleft
  refine ⟨yV, gLift, hyV_aff, hgLift_et, hgLift_surj, s₀,
    ⟨IsTerminal.ofUniqueHom (fun d ↦ Classical.choose (hs₀_term d))
      (fun d m ↦ (Classical.choose_spec (hs₀_term d)).2 m trivial)⟩⟩


/-! ### Part 4b: Bijection on `Opens` between sober spaces implies `IsHomeomorph` -/

lemma isHomeomorph_of_opens_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space X] [QuasiSober X] [T0Space Y]
    {f : X → Y} (hf : Continuous f)
    (hbij : Function.Bijective (fun W : Opens Y ↦ (⟨f ⁻¹' W.1, W.2.preimage hf⟩ : Opens X))) :
    IsHomeomorph f := by
  let P : Opens Y → Opens X := fun W ↦ ⟨f ⁻¹' W.1, W.2.preimage hf⟩
  have hmono : ∀ W₁ W₂ : Opens Y, P W₁ ≤ P W₂ ↔ W₁ ≤ W₂ := by
    intro W₁ W₂
    constructor
    · intro h
      have heq : P (W₁ ⊓ W₂) = P W₁ := by
        ext x
        simp only [P, Opens.coe_mk]
        exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, h hx⟩⟩
      have h12 : W₁ ⊓ W₂ = W₁ := hbij.1 heq
      intro y hy
      have : y ∈ (W₁ ⊓ W₂ : Opens Y) := h12.symm ▸ hy
      exact this.2
    · intro h x hx
      exact h hx
  have hinj : Function.Injective f := by
    intro x₁ x₂ hfx
    apply Inseparable.eq
    rw [inseparable_iff_forall_isOpen]
    intro U hU
    obtain ⟨W, hW⟩ := hbij.2 ⟨U, hU⟩
    have hU' : U = f ⁻¹' W.1 := congrArg (fun V : Opens X ↦ (V : Set X)) hW.symm
    rw [hU']
    simp [hfx]
  have hsurj : Function.Surjective f := by
    intro y
    let C : Set Y := closure {y}
    have hC_closed : IsClosed C := isClosed_closure
    let W₀ : Opens Y := ⟨Cᶜ, hC_closed.isOpen_compl⟩
    let U₀ : Opens X := P W₀
    let K : Set X := U₀.1ᶜ
    have hK_closed : IsClosed K := U₀.2.isClosed_compl
    have hK_ne : K.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hU₀ : U₀ = ⊤ := by
        ext x
        simp only [Opens.coe_top, Set.mem_univ, iff_true]
        by_contra hx
        have : x ∈ K := hx
        rw [h] at this
        exact this
      have hW₀ : W₀ = ⊤ := hbij.1 (hU₀.trans (by ext x; simp))
      have hyW₀ : y ∈ W₀ := by rw [hW₀]; trivial
      exact hyW₀ (subset_closure rfl)
    have hK_pre : IsPreirreducible K := by
      intro A B hA hB hKA hKB
      by_contra hAB
      rw [Set.not_nonempty_iff_eq_empty] at hAB
      have hsub : (⟨A, hA⟩ ⊓ ⟨B, hB⟩ : Opens X) ≤ U₀ := by
        intro x hx
        by_contra hxU
        have : x ∈ K ∩ (A ∩ B) := ⟨hxU, hx⟩
        rw [hAB] at this
        exact this
      obtain ⟨WA, hWA⟩ := hbij.2 ⟨A, hA⟩
      obtain ⟨WB, hWB⟩ := hbij.2 ⟨B, hB⟩
      change P WA = ⟨A, hA⟩ at hWA
      change P WB = ⟨B, hB⟩ at hWB
      have hPinf : P (WA ⊓ WB) = P WA ⊓ P WB := by ext x; rfl
      have hWsub : WA ⊓ WB ≤ W₀ := (hmono _ _).mp (by rw [hPinf, hWA, hWB]; exact hsub)
      have hy_or : y ∉ WA ∨ y ∉ WB := by
        by_contra hboth
        push Not at hboth
        have hyW₀ : y ∈ W₀ := hWsub ⟨hboth.1, hboth.2⟩
        exact hyW₀ (subset_closure rfl)
      rcases hy_or with hyA | hyB
      · have hWA_le : WA ≤ W₀ := by
          intro z hz hzC
          have : y ∈ WA := by
            by_contra hy'
            have hCsub : C ⊆ WA.1ᶜ := closure_minimal (Set.singleton_subset_iff.mpr hy')
              WA.2.isClosed_compl
            exact hCsub hzC hz
          exact hyA this
        have hA_le : (⟨A, hA⟩ : Opens X) ≤ U₀ := by
          rw [← hWA]; exact (hmono _ _).mpr hWA_le
        obtain ⟨x, hxK, hxA⟩ := hKA
        exact hxK (hA_le hxA)
      · have hWB_le : WB ≤ W₀ := by
          intro z hz hzC
          have : y ∈ WB := by
            by_contra hy'
            have hCsub : C ⊆ WB.1ᶜ := closure_minimal (Set.singleton_subset_iff.mpr hy')
              WB.2.isClosed_compl
            exact hCsub hzC hz
          exact hyB this
        have hB_le : (⟨B, hB⟩ : Opens X) ≤ U₀ := by
          rw [← hWB]; exact (hmono _ _).mpr hWB_le
        obtain ⟨x, hxK, hxB⟩ := hKB
        exact hxK (hB_le hxB)
    obtain ⟨x, hx⟩ := QuasiSober.sober (S := K) ⟨hK_ne, hK_pre⟩ hK_closed
    refine ⟨x, ?_⟩
    apply Inseparable.eq
    rw [inseparable_iff_forall_isOpen]
    intro V hV
    let W : Opens Y := ⟨V, hV⟩
    have h1 : f x ∈ V ↔ x ∈ (P W).1 := Iff.rfl
    have h2 : x ∈ (P W).1 ↔ ¬ (P W ≤ U₀) := by
      constructor
      · intro hxPW hle
        have hxK : x ∈ K := hx ▸ subset_closure rfl
        exact hxK (hle hxPW)
      · intro hnot
        have hne : (K ∩ (P W).1).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          apply hnot
          intro z hz
          by_contra hzU
          have : z ∈ K ∩ (P W).1 := ⟨hzU, hz⟩
          rw [hempty] at this
          exact this
        have : (closure {x} ∩ (P W).1).Nonempty := by
          rwa [hx]
        obtain ⟨z, hzcl, hzPW⟩ := this
        have := mem_closure_iff.mp hzcl (P W).1 (P W).2 hzPW
        obtain ⟨w, hwPW, hwx⟩ := this
        rwa [Set.mem_singleton_iff.mp hwx] at hwPW
    have h3 : ¬ (P W ≤ U₀) ↔ ¬ (W ≤ W₀) := not_congr (hmono W W₀)
    have h4 : ¬ (W ≤ W₀) ↔ y ∈ V := by
      constructor
      · intro hnot
        by_contra hyV
        apply hnot
        intro z hz hzC
        have hCsub : C ⊆ Vᶜ := closure_minimal (Set.singleton_subset_iff.mpr hyV) hV.isClosed_compl
        exact hCsub hzC hz
      · intro hyV hle
        exact hle hyV (subset_closure rfl)
    exact h1.trans (h2.trans (h3.trans h4))
  have hopen : IsOpenMap f := by
    intro U hU
    obtain ⟨W, hW⟩ := hbij.2 ⟨U, hU⟩
    have hU' : U = f ⁻¹' W.1 := congrArg (fun V : Opens X ↦ (V : Set X)) hW.symm
    rw [hU', Set.image_preimage_eq _ hsurj]
    exact W.2
  exact ⟨hf, hopen, hinj, hsurj⟩

lemma isAffine_of_opens_preimage_bijective {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y)
    (hbij : Function.Bijective (fun W : Y.Opens ↦ f ⁻¹ᵁ W)) : IsAffine X := by
  have hhomeo : IsHomeomorph f.base := isHomeomorph_of_opens_bijective f.continuous hbij
  have : IsAffineHom f :=
    isAffineHom_of_isInducing f hhomeo.isInducing hhomeo.isClosedEmbedding.isClosed_range
  exact isAffine_of_isAffineHom f

/-! ### Part 5: Flat descent for commutative algebras -/

section FlatAlgebraDescent

variable {R S C : Type u} [CommRing R] [CommRing S] [CommRing C]
  [Algebra R S] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
  [Module.Flat R S]

omit [Algebra S C] [IsScalarTower R S C] [Module.Flat R S] in
/-- The descended `R`-subalgebra `D = {c ∈ C | φ (c ⊗ₜ 1) = 1 ⊗ₜ c}` associated to a
descent isomorphism `φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C`. -/
def descendedSubalgebra (φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C) : Subalgebra R C where
  carrier := {c : C | φ (c ⊗ₜ[R] (1 : S)) = (1 : S) ⊗ₜ[R] c}
  mul_mem' {a b} ha hb := by
    change φ ((a * b) ⊗ₜ[R] 1) = 1 ⊗ₜ[R] (a * b)
    have hmul : (a * b) ⊗ₜ[R] (1 : S) = (a ⊗ₜ[R] (1 : S)) * (b ⊗ₜ[R] (1 : S)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul, map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  one_mem' := by
    change φ ((1 : C) ⊗ₜ[R] (1 : S)) = (1 : S) ⊗ₜ[R] (1 : C)
    exact map_one φ
  add_mem' {a b} ha hb := by
    change φ ((a + b) ⊗ₜ[R] 1) = 1 ⊗ₜ[R] (a + b)
    rw [TensorProduct.add_tmul, _root_.map_add, ha, hb, TensorProduct.tmul_add]
  zero_mem' := by
    change φ ((0 : C) ⊗ₜ[R] (1 : S)) = (1 : S) ⊗ₜ[R] (0 : C)
    simp
  algebraMap_mem' r := by
    change φ (algebraMap R C r ⊗ₜ[R] (1 : S)) = (1 : S) ⊗ₜ[R] algebraMap R C r
    have h1 : algebraMap R C r ⊗ₜ[R] (1 : S) = algebraMap R (C ⊗[R] S) r := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    have h2 : (1 : S) ⊗ₜ[R] algebraMap R C r = algebraMap R (S ⊗[R] C) r := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul']
    rw [h1, h2, AlgEquiv.commutes]

omit [Module.Flat R S] in
/-- The canonical `S`-algebra multiplication map `S ⊗[R] D →ₐ[S] C`. -/
noncomputable def descentMulMap (φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C) :
    S ⊗[R] descendedSubalgebra φ →ₐ[S] C :=
  Algebra.TensorProduct.lift (Algebra.ofId S C)
    ((descendedSubalgebra φ).val.comp (IsScalarTower.toAlgHom R (descendedSubalgebra φ) _))
    (fun _ _ ↦ Commute.all _ _)

omit [Algebra S C] [IsScalarTower R S C] [Module.Flat R S] in
/-- The difference linear map `α(c) = φ(c ⊗ₜ 1) - 1 ⊗ₜ c : C →ₗ[R] S ⊗[R] C`. -/
noncomputable def descentDiffLinear (φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C) :
    C →ₗ[R] S ⊗[R] C :=
  (φ.toLinearMap.comp (Algebra.TensorProduct.includeLeft (R := R) (A := C) (B := S)).toLinearMap) -
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := C)).toLinearMap

omit [Module.Flat R S] in
lemma descentMulMap_tmul (φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C) (s : S)
    (d : descendedSubalgebra φ) :
    descentMulMap φ (s ⊗ₜ[R] d) = algebraMap S C s * d.1 := by
  simp [descentMulMap]

lemma descentMulMap_bijective (φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C)
    (hS₁ : ∀ s : S, φ (algebraMap S C s ⊗ₜ[R] (1 : S)) = s ⊗ₜ[R] (1 : C))
    (hcocycle : ∀ c : C,
      LinearMap.lTensor S (descentDiffLinear φ) (φ (c ⊗ₜ[R] (1 : S))) = 0) :
    Function.Bijective (descentMulMap φ) := by
  let D := descendedSubalgebra φ
  let ι : D →ₗ[R] C := D.val.toLinearMap
  let α : C →ₗ[R] S ⊗[R] C := descentDiffLinear φ
  let f : C →ₗ[R] S ⊗[R] C :=
    φ.toLinearMap.comp (Algebra.TensorProduct.includeLeft (R := R) (A := C) (B := S)).toLinearMap
  have hcomp : ∀ x : S ⊗[R] D, f (descentMulMap φ x) = LinearMap.lTensor S ι x := by
    intro x
    refine TensorProduct.induction_on x (by simp) ?_ (fun a b ha hb ↦ by simp [ha, hb])
    intro s d
    change φ ((algebraMap S C s * d.1) ⊗ₜ[R] (1 : S)) = s ⊗ₜ[R] d.1
    have hmul : (algebraMap S C s * d.1) ⊗ₜ[R] (1 : S) =
        (algebraMap S C s ⊗ₜ[R] (1 : S)) * (d.1 ⊗ₜ[R] (1 : S)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul, map_mul, hS₁ s, d.2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hinj_ι : Function.Injective ι := Subtype.val_injective
  have hinj_lTensor : Function.Injective (LinearMap.lTensor S ι) :=
    Module.Flat.lTensor_preserves_injective_linearMap ι hinj_ι
  have hinj : Function.Injective (descentMulMap φ) := by
    intro x y hxy
    apply hinj_lTensor
    rw [← hcomp x, ← hcomp y, hxy]
  have hexact : Function.Exact ι α := by
    intro c
    change c ∈ LinearMap.ker α ↔ c ∈ LinearMap.range ι
    simp only [LinearMap.mem_ker, LinearMap.mem_range, α, descentDiffLinear, LinearMap.sub_apply,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      sub_eq_zero]
    exact ⟨fun hc ↦ ⟨⟨c, hc⟩, rfl⟩, fun ⟨d, hd⟩ ↦ hd ▸ d.2⟩
  have hlexact : Function.Exact (LinearMap.lTensor S ι) (LinearMap.lTensor S α) :=
    Module.Flat.lTensor_exact S hexact
  have hsurj : Function.Surjective (descentMulMap φ) := by
    intro c
    have hmem : f c ∈ LinearMap.range (LinearMap.lTensor S ι) := by
      exact (hlexact (f c)).mp (hcocycle c)
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, ?_⟩
    have hfeq : f (descentMulMap φ x) = f c := (hcomp x).trans hx
    have hfc : (descentMulMap φ x) ⊗ₜ[R] (1 : S) = c ⊗ₜ[R] (1 : S) := φ.injective hfeq
    -- Wait: to conclude `descentMulMap φ x = c` from `y ⊗ₜ 1 = c ⊗ₜ 1` in `C ⊗[R] S`,
    -- apply `Algebra.TensorProduct.lift (AlgHom.id R C) (IsScalarTower.toAlgHom R S C)`?
    -- NO: `C` IS an `S`-algebra, so multiplication `C ⊗[R] S → C, c ⊗ₜ s ↦ c * algebraMap S C s`
    -- is a retraction of `c ↦ c ⊗ₜ 1`!!
    let m : C ⊗[R] S →ₐ[R] C :=
      Algebra.TensorProduct.lift (AlgHom.id R C) (IsScalarTower.toAlgHom R S C)
        (fun _ _ ↦ Commute.all _ _)
    have hm := congrArg m hfc
    simpa [m] using hm
  exact ⟨hinj, hsurj⟩

omit [Module.Flat R S] in
/-- The canonical `R`-algebra map `C ⊗[R] S →ₐ[R] C ⊗[D] C` sending `c ⊗ₜ 1 ↦ c ⊗ₜ 1` and
`1 ⊗ₜ s ↦ 1 ⊗ₜ algebraMap S C s`. -/
noncomputable def descentTensorLift (φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C) :
    C ⊗[R] S →ₐ[R] C ⊗[descendedSubalgebra φ] C :=
  let D := descendedSubalgebra φ
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (R := D) (S := D) (A := C) (B := C)).restrictScalars R)
    (((Algebra.TensorProduct.includeRight (R := D) (A := C) (B := C)).restrictScalars R).comp
      (IsScalarTower.toAlgHom R S C))
    (fun _ _ ↦ Commute.all _ _)

omit [Module.Flat R S] in
lemma descentTensorLift_tmul_one (φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C) (c : C) :
    descentTensorLift φ (c ⊗ₜ[R] (1 : S)) = c ⊗ₜ[descendedSubalgebra φ] (1 : C) := by
  simp [descentTensorLift]

omit [Module.Flat R S] in
lemma descentTensorLift_one_tmul (φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C) (s : S) :
    descentTensorLift φ ((1 : C) ⊗ₜ[R] s) =
      (1 : C) ⊗ₜ[descendedSubalgebra φ] algebraMap S C s := by
  simp [descentTensorLift]

lemma descentTensorLift_apply_symm (φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C)
    (hS₁ : ∀ s : S, φ (algebraMap S C s ⊗ₜ[R] (1 : S)) = s ⊗ₜ[R] (1 : C))
    (hS₂ : ∀ s : S, φ.symm ((1 : S) ⊗ₜ[R] algebraMap S C s) = (1 : C) ⊗ₜ[R] s)
    (hcocycle : ∀ c : C,
      LinearMap.lTensor S (descentDiffLinear φ) (φ (c ⊗ₜ[R] (1 : S))) = 0)
    (c : C) :
    descentTensorLift φ (φ.symm ((1 : S) ⊗ₜ[R] c)) = (1 : C) ⊗ₜ[descendedSubalgebra φ] c := by
  let D := descendedSubalgebra φ
  obtain ⟨x, rfl⟩ := (descentMulMap_bijective φ hS₁ hcocycle).2 c
  refine TensorProduct.induction_on x (by simp) ?_ (fun u v hu hv ↦ by
    rw [_root_.map_add, TensorProduct.tmul_add, _root_.map_add, _root_.map_add, hu, hv,
      TensorProduct.tmul_add])
  intro s d
  rw [descentMulMap_tmul φ s d]
  have hmul : (1 : S) ⊗ₜ[R] (algebraMap S C s * d.1) =
      ((1 : S) ⊗ₜ[R] algebraMap S C s) * ((1 : S) ⊗ₜ[R] d.1) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [hmul, map_mul, map_mul, hS₂ s]
  have hψd : φ.symm ((1 : S) ⊗ₜ[R] d.1) = d.1 ⊗ₜ[R] (1 : S) := by
    rw [← d.2, AlgEquiv.symm_apply_apply]
  rw [hψd, descentTensorLift_one_tmul φ s, descentTensorLift_tmul_one φ d.1]
  have hd_slide : d.1 ⊗ₜ[D] (1 : C) = (1 : C) ⊗ₜ[D] d.1 := by
    calc d.1 ⊗ₜ[D] (1 : C)
        = (d • (1 : C)) ⊗ₜ[D] (1 : C) := by
          congr 1; rw [Algebra.smul_def, mul_one]; rfl
      _ = (1 : C) ⊗ₜ[D] (d • (1 : C)) := TensorProduct.smul_tmul d (1 : C) (1 : C)
      _ = (1 : C) ⊗ₜ[D] d.1 := by
          congr 1; rw [Algebra.smul_def, mul_one]; rfl
  rw [hd_slide, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end FlatAlgebraDescent


/-! ### Section 4a: Geometric equivalence with a terminal object forces `S₀` to be affine -/

section SubterminalClassification

/-- Categorical subterminality: at most one morphism from any object into `G`. -/
def IsSubterminalObj {C : Type (u + 1)} [Category.{u} C] (G : C) : Prop :=
  ∀ (H : C) (a b : H ⟶ G), a = b

/-- Binary self-product of a sheaf of types. -/
def prodSelfSheaf {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    (G : Sheaf J (Type (u + 1))) : Sheaf J (Type (u + 1)) where
  obj := {
    obj X := G.obj.obj X × G.obj.obj X
    map f := TypeCat.ofHom (fun p ↦ (G.obj.map f p.1, G.obj.map f p.2))
    map_id X := by ext ⟨a, b⟩ <;> simp
    map_comp f g := by ext ⟨a, b⟩ <;> simp
  }
  property := (isSheaf_iff_isSheaf_of_type _ _).mpr fun X S hS x hx ↦ by
    have hG : Presieve.IsSheaf J G.obj := (isSheaf_iff_isSheaf_of_type _ _).mp G.2
    let x₁ : Presieve.FamilyOfElements G.obj S.arrows := fun Y f hf ↦ (x f hf).1
    let x₂ : Presieve.FamilyOfElements G.obj S.arrows := fun Y f hf ↦ (x f hf).2
    have hx₁ : x₁.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ h ↦
      congrArg Prod.fst (hx g₁ g₂ hf₁ hf₂ h)
    have hx₂ : x₂.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ h ↦
      congrArg Prod.snd (hx g₁ g₂ hf₁ hf₂ h)
    obtain ⟨t₁, ht₁, hu₁⟩ := hG S hS x₁ hx₁
    obtain ⟨t₂, ht₂, hu₂⟩ := hG S hS x₂ hx₂
    refine ⟨(t₁, t₂), fun Y f hf ↦ Prod.ext (ht₁ f hf) (ht₂ f hf), fun ⟨s₁, s₂⟩ hs ↦ ?_⟩
    exact Prod.ext (hu₁ s₁ fun Y f hf ↦ congrArg Prod.fst (hs f hf))
      (hu₂ s₂ fun Y f hf ↦ congrArg Prod.snd (hs f hf))

lemma isSubterminalObj_iff_subsingleton {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} (G : Sheaf J (Type (u + 1))) :
    IsSubterminalObj G ↔ ∀ X : C, Subsingleton (G.obj.obj (op X)) := by
  constructor
  · intro hG X
    let fstM : prodSelfSheaf G ⟶ G := ⟨{
      app _ := TypeCat.ofHom Prod.fst
      naturality _ _ _ := rfl
    }⟩
    let sndM : prodSelfSheaf G ⟶ G := ⟨{
      app _ := TypeCat.ofHom Prod.snd
      naturality _ _ _ := rfl
    }⟩
    have heq : fstM = sndM := hG (prodSelfSheaf G) fstM sndM
    refine ⟨fun s₁ s₂ ↦ ?_⟩
    exact congrArg (fun m ↦ m.hom.app (op X) (s₁, s₂)) heq
  · intro hsub H a b
    ext X s
    exact (hsub X.unop).elim _ _

lemma isSubterminalObj_map_equiv {C₁ C₂ : Type (u + 1)} [Category.{u} C₁] [Category.{u} C₂]
    (F : C₁ ⥤ C₂) [F.IsEquivalence] {G : C₁} (hG : IsSubterminalObj G) :
    IsSubterminalObj (F.obj G) := by
  let eqv := F.asEquivalence
  intro H a b
  have h1 : eqv.inverse.map a ≫ eqv.unitInv.app G = eqv.inverse.map b ≫ eqv.unitInv.app G :=
    hG (eqv.inverse.obj H) _ _
  have h2 : eqv.inverse.map a = eqv.inverse.map b :=
    (cancel_mono (eqv.unitInv.app G)).mp h1
  exact eqv.inverse.map_injective h2

/-- Subterminal presheaf on `V.Etale` associated to an open `W : V.Opens`. -/
def etaleSubterminalPSh (V : Scheme.{u}) (W : V.Opens) : V.Etaleᵒᵖ ⥤ Type (u + 1) where
  obj Z := ULift.{u + 1, 0} (PLift (Set.range Z.unop.hom.base ⊆ (W : Set V)))
  map {Z₁ Z₂} g := TypeCat.ofHom (fun ⟨⟨h⟩⟩ ↦ ⟨⟨by
    rintro x ⟨z, rfl⟩
    have hw : g.unop.left ≫ Z₁.unop.hom = Z₂.unop.hom := by simpa using g.unop.w
    rw [← hw, Scheme.Hom.comp_apply]
    exact h ⟨g.unop.left.base z, rfl⟩⟩⟩)
  map_id _ := by ext ⟨⟨_⟩⟩; rfl
  map_comp _ _ := by ext ⟨⟨_⟩⟩; rfl

lemma isSheaf_etaleSubterminalPSh (V : Scheme.{u}) (W : V.Opens) :
    Presieve.IsSheaf (Scheme.smallEtaleTopology V) (etaleSubterminalPSh V W) := by
  intro Z S hS x _
  let idx := Σ Y : V.Etale, {g : Y ⟶ Z // S g}
  let fidx : ∀ i : idx, i.1 ⟶ Z := fun i ↦ i.2.1
  have hSeq : Sieve.ofArrows (fun i : idx ↦ i.1) fidx = S := by
    ext Y g
    constructor
    · rintro ⟨Y', h, _, ⟨i⟩, rfl⟩; exact S.downward_closed i.2.2 h
    · intro hg
      exact ⟨Y, 𝟙 Y, g, Presieve.ofArrows.mk (i := (⟨Y, ⟨g, hg⟩⟩ : idx)), Category.id_comp g⟩
  have hcov : ⋃ i : idx, Set.range (fidx i).left = .univ :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff fidx).mp (hSeq.symm ▸ hS)
  have hsub : Set.range Z.hom.base ⊆ (W : Set V) := by
    rintro v ⟨z, rfl⟩
    have hz : z ∈ ⋃ i : idx, Set.range (fidx i).left := by rw [hcov]; trivial
    obtain ⟨_, ⟨i, rfl⟩, y, rfl⟩ := hz
    have hfw : (fidx i).left ≫ Z.hom = i.1.hom := by simpa using (fidx i).w
    rw [← Scheme.Hom.comp_apply, hfw]
    exact (x (fidx i) i.2.2).down.down ⟨y, rfl⟩
  exact ⟨⟨⟨hsub⟩⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Subterminal sheaf on `V.Etale` associated to `W : V.Opens`. -/
def etaleSubterminalSheaf (V : Scheme.{u}) (W : V.Opens) :
    Sheaf (Scheme.smallEtaleTopology V) (Type (u + 1)) :=
  ⟨etaleSubterminalPSh V W,
    (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_etaleSubterminalPSh V W)⟩

lemma etaleSubterminalSheaf_hom_iff (V : Scheme.{u}) (W₁ W₂ : V.Opens) :
    Nonempty (etaleSubterminalSheaf V W₁ ⟶ etaleSubterminalSheaf V W₂) ↔ W₁ ≤ W₂ := by
  constructor
  · rintro ⟨φ⟩
    let Z₁ : V.Etale := ⟨Over.mk W₁.ι, (inferInstance : Etale W₁.ι)⟩
    have h1 : Set.range Z₁.hom.base ⊆ (W₁ : Set V) := by
      rintro _ ⟨x, rfl⟩; exact x.2
    have h2 : Set.range Z₁.hom.base ⊆ (W₂ : Set V) :=
      (φ.hom.app (op Z₁) ⟨⟨h1⟩⟩).down.down
    intro v hv
    exact h2 ⟨⟨v, hv⟩, rfl⟩
  · intro hle
    exact ⟨⟨{
      app _ := TypeCat.ofHom (fun ⟨⟨h⟩⟩ ↦ ⟨⟨h.trans hle⟩⟩)
      naturality _ _ _ := by ext ⟨⟨_⟩⟩; rfl
    }⟩⟩

/-- Every subterminal sheaf on `V.Etale` is isomorphic to `etaleSubterminalSheaf V W` for
some open `W : V.Opens`. -/
lemma exists_iso_etaleSubterminalSheaf (V : Scheme.{u})
    (G : Sheaf (Scheme.smallEtaleTopology V) (Type (u + 1)))
    (hG : IsSubterminalObj G) :
    ∃ W : V.Opens, Nonempty (G ≅ etaleSubterminalSheaf V W) := by
  have hsub : ∀ Z : V.Etale, Subsingleton (G.obj.obj (op Z)) :=
    (isSubterminalObj_iff_subsingleton G).mp hG
  let W : V.Opens :=
    ⟨⋃ (Z : V.Etale) (_ : Nonempty (G.obj.obj (op Z))), Set.range Z.hom.base,
      isOpen_iUnion fun Z ↦ isOpen_iUnion fun _ ↦ Z.hom.isOpenMap.isOpen_range⟩
  have hG_sheaf : Presieve.IsSheaf (Scheme.smallEtaleTopology V) G.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).mp G.2
  have hex : ∀ (Z : V.Etale), Set.range Z.hom.base ⊆ (W : Set V) →
      Nonempty (G.obj.obj (op Z)) := by
    intro Z hZ
    have hpt : ∀ z : Z.left,
        ∃ (P : V.Etale) (a : P ⟶ Z) (p : P.left),
          a.left.base p = z ∧ Nonempty (G.obj.obj (op P)) := by
      intro z
      obtain ⟨_, ⟨Y, rfl⟩, _, ⟨⟨sY⟩, rfl⟩, y, hy⟩ := hZ ⟨z, rfl⟩
      have : Etale Z.hom := Z.prop
      have : Etale Y.hom := Y.prop
      have : Etale (pullback.fst Z.hom Y.hom) := inferInstance
      have hP_et : Etale (pullback.fst Z.hom Y.hom ≫ Z.hom) := inferInstance
      let P : V.Etale := ⟨Over.mk (pullback.fst Z.hom Y.hom ≫ Z.hom), hP_et⟩
      let a : P ⟶ Z := MorphismProperty.Over.homMk (pullback.fst Z.hom Y.hom) rfl
      let b : P ⟶ Y := MorphismProperty.Over.homMk (pullback.snd Z.hom Y.hom) (by
        change pullback.snd Z.hom Y.hom ≫ Y.hom = pullback.fst Z.hom Y.hom ≫ Z.hom
        exact pullback.condition.symm)
      obtain ⟨p, hp₁, _⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
      exact ⟨P, a, p, hp₁, ⟨G.obj.map b.op sY⟩⟩
    choose P a pt hpt hsec using hpt
    have hcov : Sieve.ofArrows P a ∈ Scheme.smallEtaleTopology V Z := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext z
      exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨z, pt z, hpt z⟩⟩
    let fam : Presieve.FamilyOfElements G.obj (Presieve.ofArrows P a) := fun Y g hg ↦ by
      have hne : Nonempty (G.obj.obj (op Y)) := by
        cases hg with
        | mk z => exact hsec z
      exact Classical.choice hne
    have hcompat : fam.Compatible := fun _ _ Z' _ _ _ _ _ _ _ ↦ (hsub Z').elim _ _
    obtain ⟨s, _, _⟩ := hG_sheaf.isSheafFor (Presieve.ofArrows P a) hcov fam hcompat
    exact ⟨s⟩
  let toW : G ⟶ etaleSubterminalSheaf V W := ⟨{
    app Z := TypeCat.ofHom (fun s ↦ ⟨⟨fun v ⟨z, hz⟩ ↦
      Set.mem_iUnion.mpr ⟨Z.unop, Set.mem_iUnion.mpr ⟨⟨s⟩, z, hz⟩⟩⟩⟩)
    naturality _ _ _ := by ext _; rfl
  }⟩
  let fromW : etaleSubterminalSheaf V W ⟶ G := ⟨{
    app Z := TypeCat.ofHom (fun ⟨⟨hZ⟩⟩ ↦ Classical.choice (hex Z.unop hZ))
    naturality _ _ _ := by ext _; exact (hsub _).elim _ _
  }⟩
  refine ⟨W, ⟨{
    hom := toW
    inv := fromW
    hom_inv_id := by ext Z _; exact (hsub Z.unop).elim _ _
    inv_hom_id := by ext Z _; rfl
  }⟩⟩

section StackSubterminal

variable {𝒳 : Type (u + 1)} [Category.{u} 𝒳] {p : 𝒳 ⥤ Scheme.{u}}

/-- A terminal object `s₀ : 𝒳` represents an étale 1-morphism (`IsEtaleObj p s₀`). -/
lemma isEtaleObj_of_isTerminal {s₀ : 𝒳} (hs₀ : IsTerminal s₀) : IsEtaleObj p s₀ := by
  intro d
  refine ⟨d, hs₀.from d, 𝟙 d, ?_, by rw [p.map_id]; infer_instance⟩
  intro x φ ψ
  refine ⟨x, ψ, 𝟙 x, by rw [p.map_id]; infer_instance, by rw [p.map_id]; infer_instance,
    hs₀.hom_ext _ _, by rw [Category.comp_id, Category.id_comp], ?_⟩
  intro y s₁ s₂ _ h₂
  refine ⟨s₂, ⟨?_, Category.comp_id s₂⟩, fun k ⟨_, hk₂⟩ ↦ by simpa using hk₂⟩
  simpa using h₂.symm

/-- For any `c : SmallEtale p` and terminal object `s₀ : 𝒳`, the image of `p.map (hs₀.from c.obj)`
is open in `p.obj s₀`. -/
lemma isOpen_range_from_terminal {s₀ : 𝒳} (hs₀ : IsTerminal s₀) (c : SmallEtale p) :
    IsOpen (Set.range (p.map (hs₀.from c.obj)).base) := by
  obtain ⟨w, q₁, q₂, hpres, hq₂_et⟩ := c.property s₀
  obtain ⟨z, r₁, r₂, _, hr₂_surj, _, hr₁_q₂, _⟩ := hpres c.obj (𝟙 c.obj) (hs₀.from c.obj)
  have hrange : Set.range (p.map (hs₀.from c.obj)).base = Set.range (p.map q₂).base := by
    ext pt
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z₀, hz₀⟩ := hr₂_surj.surj x
      refine ⟨(p.map r₁).base z₀, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← p.map_comp, hr₁_q₂, p.map_comp, Scheme.Hom.comp_apply, hz₀]
    · rintro ⟨w₀, rfl⟩
      have hq : q₁ ≫ hs₀.from c.obj = q₂ := hs₀.hom_ext _ _
      refine ⟨(p.map q₁).base w₀, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← p.map_comp, hq]
  rw [hrange]
  have : Etale (p.map q₂) := hq₂_et
  exact (p.map q₂).isOpenMap.isOpen_range

/-- Subterminal presheaf on `SmallEtale p` associated to an open `U : (p.obj s₀).Opens`. -/
noncomputable def stackSubterminalPSh (p : 𝒳 ⥤ Scheme.{u}) {s₀ : 𝒳} (hs₀ : IsTerminal s₀)
    (U : (p.obj s₀).Opens) : (SmallEtale p)ᵒᵖ ⥤ Type (u + 1) where
  obj c := ULift.{u + 1, 0} (PLift (Set.range (p.map (hs₀.from c.unop.obj)).base ⊆ (U : Set _)))
  map {c₁ c₂} g := TypeCat.ofHom (fun ⟨⟨h⟩⟩ ↦ ⟨⟨by
    rintro pt ⟨x, rfl⟩
    have hg : g.unop.hom ≫ hs₀.from c₁.unop.obj = hs₀.from c₂.unop.obj := hs₀.hom_ext _ _
    rw [← hg, p.map_comp, Scheme.Hom.comp_apply]
    exact h ⟨(p.map g.unop.hom).base x, rfl⟩⟩⟩)
  map_id _ := by ext ⟨⟨_⟩⟩; rfl
  map_comp _ _ := by ext ⟨⟨_⟩⟩; rfl

lemma isSheaf_stackSubterminalPSh (hp : IsFiberedInGroupoids p) {s₀ : 𝒳} (hs₀ : IsTerminal s₀)
    (U : (p.obj s₀).Opens) :
    Presieve.IsSheaf (smallEtaleTopology p) (stackSubterminalPSh p hs₀ U) := by
  intro c S hS x _
  have hcov := exists_etale_cover_of_mem_smallEtaleTopology hp hS
  have hsub : Set.range (p.map (hs₀.from c.obj)).base ⊆ (U : Set (p.obj s₀)) := by
    rintro pt ⟨z, rfl⟩
    obtain ⟨v, α, y, hα, _, hy⟩ := hcov z
    have hα_term : α.hom ≫ hs₀.from c.obj = hs₀.from v.obj := hs₀.hom_ext _ _
    rw [← hy, ← Scheme.Hom.comp_apply, ← p.map_comp, hα_term]
    exact (x α hα).down.down ⟨y, rfl⟩
  exact ⟨⟨⟨hsub⟩⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Subterminal sheaf on `SmallEtale p` associated to `U : (p.obj s₀).Opens`. -/
noncomputable def stackSubterminalSheaf (hp : IsFiberedInGroupoids p) {s₀ : 𝒳}
    (hs₀ : IsTerminal s₀) (U : (p.obj s₀).Opens) :
    Sheaf (smallEtaleTopology p) (Type (u + 1)) :=
  ⟨stackSubterminalPSh p hs₀ U,
    (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_stackSubterminalPSh hp hs₀ U)⟩

lemma stackSubterminalSheaf_hom_iff (hp : IsFiberedInGroupoids p) {s₀ : 𝒳}
    (hs₀ : IsTerminal s₀) (U₁ U₂ : (p.obj s₀).Opens) :
    Nonempty (stackSubterminalSheaf hp hs₀ U₁ ⟶ stackSubterminalSheaf hp hs₀ U₂) ↔ U₁ ≤ U₂ := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨c₁, π₁, hπ₁⟩ := hp.exists_lift U₁.ι
    have hc₁_dom : p.obj c₁ = U₁.toScheme := isHomLift_domain_eq hπ₁
    have hπ₁_map : p.map π₁ = eqToHom hc₁_dom ≫ U₁.ι := by
      simpa using isHomLift_map_eq hπ₁
    have hπ₁_et : Etale (p.map π₁) := by rw [hπ₁_map]; infer_instance
    let c₁' : SmallEtale p := ⟨c₁, isEtaleObj_of_etale hp (isEtaleObj_of_isTerminal hs₀) π₁ hπ₁_et⟩
    have hterm : hs₀.from c₁ = π₁ := hs₀.hom_ext _ _
    have hrange : Set.range (p.map (hs₀.from c₁)).base = (U₁ : Set (p.obj s₀)) := by
      rw [hterm, hπ₁_map]
      ext pt
      constructor
      · rintro ⟨x, rfl⟩
        rw [Scheme.Hom.comp_apply]
        exact ((eqToHom hc₁_dom).base x).2
      · intro hpt
        refine ⟨(eqToHom hc₁_dom.symm).base ⟨pt, hpt⟩, ?_⟩
        change (eqToHom hc₁_dom.symm ≫ eqToHom hc₁_dom ≫ U₁.ι).base ⟨pt, hpt⟩ = pt
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rfl
    have h1 : Set.range (p.map (hs₀.from c₁)).base ⊆ (U₁ : Set (p.obj s₀)) := by rw [hrange]
    have h2 : Set.range (p.map (hs₀.from c₁)).base ⊆ (U₂ : Set (p.obj s₀)) :=
      (φ.hom.app (op c₁') ⟨⟨h1⟩⟩).down.down
    rwa [hrange] at h2
  · intro hle
    exact ⟨⟨{
      app _ := TypeCat.ofHom (fun ⟨⟨h⟩⟩ ↦ ⟨⟨h.trans hle⟩⟩)
      naturality _ _ _ := by ext ⟨⟨_⟩⟩; rfl
    }⟩⟩

/-- Every subterminal sheaf on `SmallEtale p` is isomorphic to `stackSubterminalSheaf hp hs₀ U`
for some open `U : (p.obj s₀).Opens`. -/
lemma exists_iso_stackSubterminalSheaf (hp : IsFiberedInGroupoids p) {s₀ : 𝒳}
    (hs₀ : IsTerminal s₀) (ℱ : Sheaf (smallEtaleTopology p) (Type (u + 1)))
    (hℱ : IsSubterminalObj ℱ) :
    ∃ U : (p.obj s₀).Opens, Nonempty (ℱ ≅ stackSubterminalSheaf hp hs₀ U) := by
  have hsub : ∀ c : SmallEtale p, Subsingleton (ℱ.obj.obj (op c)) :=
    (isSubterminalObj_iff_subsingleton ℱ).mp hℱ
  let U : (p.obj s₀).Opens :=
    ⟨⋃ (c : SmallEtale p) (_ : Nonempty (ℱ.obj.obj (op c))),
        Set.range (p.map (hs₀.from c.obj)).base,
      isOpen_iUnion fun c ↦ isOpen_iUnion fun _ ↦ isOpen_range_from_terminal hs₀ c⟩
  have hℱ_sheaf : Presieve.IsSheaf (smallEtaleTopology p) ℱ.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).mp ℱ.2
  have hex : ∀ (c : SmallEtale p),
      Set.range (p.map (hs₀.from c.obj)).base ⊆ (U : Set (p.obj s₀)) →
      Nonempty (ℱ.obj.obj (op c)) := by
    intro c hc
    have hpt : ∀ pt : p.obj c.obj,
        ∃ (w : SmallEtale p) (α : w ⟶ c) (y : p.obj w.obj),
          Etale (p.map α.hom) ∧ p.map α.hom y = pt ∧ Nonempty (ℱ.obj.obj (op w)) := by
      intro pt
      obtain ⟨_, ⟨d, rfl⟩, _, ⟨⟨sd⟩, rfl⟩, yd, hyd⟩ := hc ⟨pt, rfl⟩
      obtain ⟨w, q₁, q₂, hpres, hq₂_et⟩ := d.property c.obj
      let w' : SmallEtale p := ⟨w, isEtaleObj_of_etale hp c.property q₂ hq₂_et⟩
      let P : Scheme.{u} := pullback (p.map (hs₀.from d.obj)) (p.map (hs₀.from c.obj))
      obtain ⟨x, φ, hφ⟩ :=
        hp.exists_lift (pullback.fst (p.map (hs₀.from d.obj)) (p.map (hs₀.from c.obj)))
      have hx_dom : p.obj x = P := isHomLift_domain_eq hφ
      have hφ_map : p.map φ =
          eqToHom hx_dom ≫ pullback.fst (p.map (hs₀.from d.obj)) (p.map (hs₀.from c.obj)) := by
        simpa using isHomLift_map_eq hφ
      have hfac_ψ :
          (eqToHom hx_dom ≫ pullback.snd (p.map (hs₀.from d.obj)) (p.map (hs₀.from c.obj))) ≫
            p.map (hs₀.from c.obj) = p.map (φ ≫ hs₀.from d.obj) := by
        rw [p.map_comp, hφ_map, Category.assoc, Category.assoc, pullback.condition]
      obtain ⟨ψ, ⟨hψ_lift, _⟩, _⟩ :=
        hp.cartesian (φ ≫ hs₀.from d.obj) (hs₀.from c.obj)
          (eqToHom hx_dom ≫ pullback.snd (p.map (hs₀.from d.obj)) (p.map (hs₀.from c.obj)))
          hfac_ψ
      have hψ_map : p.map ψ =
          eqToHom hx_dom ≫ pullback.snd (p.map (hs₀.from d.obj)) (p.map (hs₀.from c.obj)) := by
        simpa using isHomLift_map_eq hψ_lift
      obtain ⟨z, r₁, r₂, _, hr₂_surj, _, hr₁_q₂, _⟩ := hpres x φ ψ
      obtain ⟨p₀, _, hp₀₂⟩ := Scheme.Pullback.exists_preimage_pullback yd pt hyd
      let x₀ : p.obj x := (eqToHom hx_dom.symm).base p₀
      have hx₀ : p.map ψ x₀ = pt := by
        rw [hψ_map]
        change (eqToHom hx_dom.symm ≫ eqToHom hx_dom ≫
          pullback.snd (p.map (hs₀.from d.obj)) (p.map (hs₀.from c.obj))) p₀ = pt
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact hp₀₂
      obtain ⟨z₀, hz₀⟩ := hr₂_surj.surj x₀
      let w₀ : p.obj w := (p.map r₁).base z₀
      have hw₀ : p.map q₂ w₀ = pt := by
        rw [← Scheme.Hom.comp_apply, ← p.map_comp, hr₁_q₂, p.map_comp, Scheme.Hom.comp_apply,
          hz₀, hx₀]
      let q₁' : w' ⟶ d := ⟨q₁⟩
      exact ⟨w', ⟨q₂⟩, w₀, hq₂_et, hw₀, ⟨ℱ.obj.map q₁'.op sd⟩⟩
    choose w α y hEt hy hsec using hpt
    let R : Presieve c := Presieve.ofArrows w α
    have hR_mem : R ∈ smallEtalePrecoverage p c := by
      refine ⟨?_, ?_⟩
      · intro v β hβ; cases hβ with | mk pt => exact hEt pt
      · intro pt; exact ⟨w pt, α pt, y pt, Presieve.ofArrows.mk pt, hy pt⟩
    have hS_mem : Sieve.generate R ∈ smallEtaleTopology p c :=
      Precoverage.generate_mem_toGrothendieck hR_mem
    let fam : Presieve.FamilyOfElements ℱ.obj R := fun v β hβ ↦ by
      have hne : Nonempty (ℱ.obj.obj (op v)) := by
        cases hβ with | mk pt => exact hsec pt
      exact Classical.choice hne
    have hcompat : fam.Compatible := fun _ _ Z _ _ _ _ _ _ _ ↦ (hsub Z).elim _ _
    obtain ⟨s, _, _⟩ := hℱ_sheaf.isSheafFor R hS_mem fam hcompat
    exact ⟨s⟩
  let toU : ℱ ⟶ stackSubterminalSheaf hp hs₀ U := ⟨{
    app c := TypeCat.ofHom (fun s ↦ ⟨⟨fun pt ⟨x, hx⟩ ↦
      Set.mem_iUnion.mpr ⟨c.unop, Set.mem_iUnion.mpr ⟨⟨s⟩, x, hx⟩⟩⟩⟩)
    naturality _ _ _ := by ext _; rfl
  }⟩
  let fromU : stackSubterminalSheaf hp hs₀ U ⟶ ℱ := ⟨{
    app c := TypeCat.ofHom (fun ⟨⟨hc⟩⟩ ↦ Classical.choice (hex c.unop hc))
    naturality _ _ _ := by ext _; exact (hsub _).elim _ _
  }⟩
  refine ⟨U, ⟨{
    hom := toU
    inv := fromU
    hom_inv_id := by ext c _; exact (hsub c.unop).elim _ _
    inv_hom_id := by ext c _; rfl
  }⟩⟩

end StackSubterminal

/-- If `CostructuredArrow f yV` has a terminal object `s₀` over an affine scheme `V = pY.obj yV`
and `IsGeometricEquivBase pY f yV` holds, then `S₀ = (fiberProdProj pY f yV).obj s₀` is affine. -/
lemma isAffine_of_terminal_of_geometricEquiv
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pX : 𝒳 ⥤ Scheme.{u}} {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hf : f ⋙ pY = pX) (hpX : IsEtaleStack pX) (hpY : IsEtaleStack pY)
    (yV : 𝒴) [IsAffine (pY.obj yV)] (hgeom : IsGeometricEquivBase pY f yV)
    (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀) :
    IsAffine ((fiberProdProj pY f yV).obj s₀) := by
  subst hf
  let V : Scheme.{u} := pY.obj yV
  let pXV := fiberProdProj pY f yV
  have hpXV : IsEtaleStack pXV := fiberProd_isEtaleStack rfl hpX hpY yV
  let S₀ : Scheme.{u} := pXV.obj s₀
  let fV : S₀ ⟶ V := pY.map s₀.hom
  obtain ⟨fStar, ⟨hiso⟩, hEqv⟩ := hgeom
  let eqv := fStar.asEquivalence
  -- Key relation between `etaleSubterminalSheaf V W` and `fStar.obj (stackSubterminalSheaf U)`.
  have hrel : ∀ (W : V.Opens) (U : S₀.Opens),
      Nonempty (etaleSubterminalSheaf V W ⟶
        fStar.obj (stackSubterminalSheaf hpXV.toIsFiberedInGroupoids hs₀ U)) ↔
      fV ⁻¹ᵁ W ≤ U := by
    intro W U
    let 𝒪U := stackSubterminalSheaf hpXV.toIsFiberedInGroupoids hs₀ U
    have h𝒪U_sub : IsSubterminalObj 𝒪U :=
      (isSubterminalObj_iff_subsingleton 𝒪U).mpr fun _ ↦ ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩
    have hf𝒪U_sub : ∀ Z : V.Etale, Subsingleton ((fStar.obj 𝒪U).obj.obj (op Z)) :=
      (isSubterminalObj_iff_subsingleton (fStar.obj 𝒪U)).mp
        (isSubterminalObj_map_equiv fStar h𝒪U_sub)
    constructor
    · rintro ⟨φ⟩
      let ZW : V.Etale := ⟨Over.mk W.ι, (inferInstance : Etale W.ι)⟩
      have hZW : Set.range ZW.hom.base ⊆ (W : Set V) := by
        rintro _ ⟨x, rfl⟩; exact x.2
      let sec := φ.hom.app (op ZW) ⟨⟨hZW⟩⟩
      let τ : (pullbackRep pY f yV).obj ZW ⟶ 𝒪U.obj :=
        (hiso.hom.app 𝒪U).app (op ZW) sec
      let U₀ : S₀.Opens := fV ⁻¹ᵁ W
      obtain ⟨c₀, π₀, hπ₀⟩ := hpXV.exists_lift U₀.ι
      have hc₀_dom : pXV.obj c₀ = U₀.toScheme := isHomLift_domain_eq hπ₀
      have hπ₀_map : pXV.map π₀ = eqToHom hc₀_dom ≫ U₀.ι := by
        simpa using isHomLift_map_eq hπ₀
      have hπ₀_et : Etale (pXV.map π₀) := by rw [hπ₀_map]; infer_instance
      let c₀' : SmallEtale pXV :=
        ⟨c₀, isEtaleObj_of_etale hpXV.toIsFiberedInGroupoids
          (isEtaleObj_of_isTerminal hs₀) π₀ hπ₀_et⟩
      have hm₀_w : (eqToHom hc₀_dom ≫ fV.resLE W U₀ le_rfl) ≫ W.ι = pY.map c₀.hom := by
        rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, ← hπ₀_map]
        change pY.map (f.map π₀.left) ≫ pY.map s₀.hom = pY.map c₀.hom
        rw [← pY.map_comp, CostructuredArrow.w π₀]
      let m₀ : (fiberProdProjOver pY f yV).obj c₀ ⟶ Over.mk ZW.hom :=
        Over.homMk (eqToHom hc₀_dom ≫ fV.resLE W U₀ le_rfl) hm₀_w
      have hsub : Set.range (pXV.map (hs₀.from c₀)).base ⊆ (U : Set S₀) :=
        (τ.app (op c₀') ⟨m₀⟩).down.down
      have hterm : hs₀.from c₀ = π₀ := hs₀.hom_ext _ _
      intro x hx
      have hx_in : x ∈ Set.range (pXV.map (hs₀.from c₀)).base := by
        rw [hterm, hπ₀_map]
        refine ⟨(eqToHom hc₀_dom.symm).base ⟨x, hx⟩, ?_⟩
        change (eqToHom hc₀_dom.symm ≫ eqToHom hc₀_dom ≫ U₀.ι).base ⟨x, hx⟩ = x
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rfl
      exact hsub hx_in
    · intro hle
      have hex_sec : ∀ (Z : V.Etale), Set.range Z.hom.base ⊆ (W : Set V) →
          Nonempty ((fStar.obj 𝒪U).obj.obj (op Z)) := by
        intro Z hZ
        let τ : (pullbackRep pY f yV).obj Z ⟶ 𝒪U.obj := {
          app c := TypeCat.ofHom (fun ⟨m⟩ ↦ ⟨⟨by
            rintro pt ⟨x, rfl⟩
            have hm_w : m.left ≫ Z.hom = pY.map c.unop.obj.hom := m.w
            have hcomp : pXV.map (hs₀.from c.unop.obj) ≫ fV = m.left ≫ Z.hom := by
              rw [hm_w]
              change pY.map (f.map (hs₀.from c.unop.obj).left) ≫ pY.map s₀.hom =
                pY.map c.unop.obj.hom
              rw [← pY.map_comp, CostructuredArrow.w (hs₀.from c.unop.obj)]
            have hfx : fV.base ((pXV.map (hs₀.from c.unop.obj)).base x) ∈ (W : Set V) := by
              rw [← Scheme.Hom.comp_apply, hcomp]
              exact hZ ⟨m.left.base x, (Scheme.Hom.comp_apply m.left Z.hom x).symm⟩
            exact hle hfx⟩⟩)
          naturality _ _ _ := by ext _; rfl
        }
        exact ⟨(hiso.inv.app 𝒪U).app (op Z) τ⟩
      exact ⟨⟨{
        app Z := TypeCat.ofHom (fun ⟨⟨hZ⟩⟩ ↦ Classical.choice (hex_sec Z.unop hZ))
        naturality _ _ _ := by ext _; exact (hf𝒪U_sub _).elim _ _
      }⟩⟩
  -- For each `U : S₀.Opens`, pick `R U : V.Opens` with `fStar 𝒪_U ≅ 𝒪'_{R U}`.
  have hR_ex : ∀ U : S₀.Opens, ∃ W : V.Opens,
      Nonempty (fStar.obj (stackSubterminalSheaf hpXV.toIsFiberedInGroupoids hs₀ U) ≅
        etaleSubterminalSheaf V W) := fun U ↦
    exists_iso_etaleSubterminalSheaf V _
      (isSubterminalObj_map_equiv fStar
        ((isSubterminalObj_iff_subsingleton _).mpr fun _ ↦ ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩))
  choose R hR using hR_ex
  -- Galois connection: `W ≤ R U ↔ fV ⁻¹ᵁ W ≤ U`.
  have hgalois : ∀ (W : V.Opens) (U : S₀.Opens), W ≤ R U ↔ fV ⁻¹ᵁ W ≤ U := by
    intro W U
    obtain ⟨isoU⟩ := hR U
    rw [← etaleSubterminalSheaf_hom_iff V W (R U), ← hrel W U]
    exact ⟨fun ⟨a⟩ ↦ ⟨a ≫ isoU.inv⟩, fun ⟨a⟩ ↦ ⟨a ≫ isoU.hom⟩⟩
  -- `R` is monotone, injective, and surjective.
  have hR_mono : ∀ U₁ U₂ : S₀.Opens, U₁ ≤ U₂ → R U₁ ≤ R U₂ := by
    intro U₁ U₂ hle
    obtain ⟨iso₁⟩ := hR U₁
    obtain ⟨iso₂⟩ := hR U₂
    obtain ⟨φ⟩ := (stackSubterminalSheaf_hom_iff hpXV.toIsFiberedInGroupoids hs₀ U₁ U₂).mpr hle
    exact (etaleSubterminalSheaf_hom_iff V (R U₁) (R U₂)).mp
      ⟨iso₁.inv ≫ fStar.map φ ≫ iso₂.hom⟩
  have hR_inj : Function.Injective R := by
    intro U₁ U₂ hEq
    obtain ⟨iso₁⟩ := hR U₁
    obtain ⟨iso₂⟩ := hR U₂
    let eW : etaleSubterminalSheaf V (R U₁) ≅ etaleSubterminalSheaf V (R U₂) :=
      eqToIso (congrArg (etaleSubterminalSheaf V) hEq)
    let isoF : fStar.obj (stackSubterminalSheaf hpXV.toIsFiberedInGroupoids hs₀ U₁) ≅
        fStar.obj (stackSubterminalSheaf hpXV.toIsFiberedInGroupoids hs₀ U₂) :=
      iso₁ ≪≫ eW ≪≫ iso₂.symm
    let isoS : stackSubterminalSheaf hpXV.toIsFiberedInGroupoids hs₀ U₁ ≅
        stackSubterminalSheaf hpXV.toIsFiberedInGroupoids hs₀ U₂ :=
      (eqv.unitIso.app _) ≪≫ eqv.inverse.mapIso isoF ≪≫ (eqv.unitIso.app _).symm
    exact le_antisymm
      ((stackSubterminalSheaf_hom_iff hpXV.toIsFiberedInGroupoids hs₀ U₁ U₂).mp ⟨isoS.hom⟩)
      ((stackSubterminalSheaf_hom_iff hpXV.toIsFiberedInGroupoids hs₀ U₂ U₁).mp ⟨isoS.inv⟩)
  have hR_surj : Function.Surjective R := by
    intro W
    have hW_sub : IsSubterminalObj (etaleSubterminalSheaf V W) :=
      (isSubterminalObj_iff_subsingleton _).mpr fun _ ↦ ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩
    have hinv_sub : IsSubterminalObj (eqv.inverse.obj (etaleSubterminalSheaf V W)) :=
      isSubterminalObj_map_equiv eqv.inverse hW_sub
    obtain ⟨U, ⟨isoU⟩⟩ :=
      exists_iso_stackSubterminalSheaf hpXV.toIsFiberedInGroupoids hs₀ _ hinv_sub
    obtain ⟨isoRU⟩ := hR U
    let isoW : etaleSubterminalSheaf V W ≅ etaleSubterminalSheaf V (R U) :=
      (eqv.counitIso.app _).symm ≪≫ fStar.mapIso isoU ≪≫ isoRU
    exact ⟨U, le_antisymm
      ((etaleSubterminalSheaf_hom_iff V (R U) W).mp ⟨isoW.inv⟩)
      ((etaleSubterminalSheaf_hom_iff V W (R U)).mp ⟨isoW.hom⟩)⟩
  -- Deduce `R (fV ⁻¹ᵁ W) = W` and `fV ⁻¹ᵁ (R U) = U`, so `W ↦ fV ⁻¹ᵁ W` is bijective!
  have hR_pre : ∀ W : V.Opens, R (fV ⁻¹ᵁ W) = W := by
    intro W
    obtain ⟨U, rfl⟩ := hR_surj W
    exact le_antisymm
      (hR_mono _ _ ((hgalois (R U) U).mp le_rfl))
      ((hgalois (R U) (fV ⁻¹ᵁ R U)).mpr le_rfl)
  have hbij : Function.Bijective (fun W : V.Opens ↦ fV ⁻¹ᵁ W) := by
    refine ⟨fun W₁ W₂ h ↦ ?_, fun U ↦ ⟨R U, ?_⟩⟩
    · dsimp only at h
      rw [← hR_pre W₁, ← hR_pre W₂, h]
    · exact hR_inj (hR_pre (R U))
  exact isAffine_of_opens_preimage_bijective fV hbij

end SubterminalClassification


/-! ### Section 6: Effective flat descent of the affine terminal object along `yV ⟶ yA` -/

/-- Core uniqueness lemma in `CostructuredArrow f yA`: given a terminal object `s₀` in
`CostructuredArrow f yV` over `gLift : yV ⟶ yA`, any object `d` in `CostructuredArrow f yA`
with a scheme map `h : pXA.obj d ⟶ pY.obj yV` over `pY.obj yA` admits a unique morphism
`u : d ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift)` satisfying `pXA.map u ≫ pY.map s₀.hom = h`. -/
lemma unique_to_s0_over_V
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hpY : IsFiberedInGroupoids pY) {yA yV : 𝒴} (gLift : yV ⟶ yA)
    (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀)
    (d : CostructuredArrow f yA) (h : (fiberProdProj pY f yA).obj d ⟶ pY.obj yV)
    (hh : h ≫ pY.map gLift = pY.map d.hom) :
    ∃! u : d ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift),
      (fiberProdProj pY f yA).map u ≫ pY.map s₀.hom = h := by
  let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
  obtain ⟨d_hom, ⟨hd_lift, hd_comp⟩, _⟩ := hpY.cartesian d.hom gLift h hh
  have hd_map : pY.map d_hom = h := by
    have hm := isHomLift_map_eq hd_lift
    simp only [eqToHom_refl, Category.id_comp] at hm
    exact hm
  let dV : CostructuredArrow f yV := CostructuredArrow.mk d_hom
  let uV : dV ⟶ s₀ := hs₀.from dV
  let u : d ⟶ s₀_A := CostructuredArrow.homMk uV.left (by
    change f.map uV.left ≫ s₀.hom ≫ gLift = d.hom
    rw [← Category.assoc, CostructuredArrow.w uV]
    exact hd_comp)
  have hu_fV : (fiberProdProj pY f yA).map u ≫ pY.map s₀.hom = h := by
    change pY.map (f.map uV.left) ≫ pY.map s₀.hom = h
    rw [← pY.map_comp, CostructuredArrow.w uV]
    exact hd_map
  refine ⟨u, hu_fV, fun u' hu' ↦ ?_⟩
  have hu'_hom : f.map u'.left ≫ s₀.hom = d_hom := by
    apply hpY.cancel_right gLift
    · rw [pY.map_comp, hd_map]; exact hu'
    · rw [Category.assoc, hd_comp]
      exact CostructuredArrow.w u'
  let u'V : dV ⟶ s₀ := CostructuredArrow.homMk u'.left hu'_hom
  have hVeq : u'V = uV := hs₀.hom_ext u'V uV
  have hleft : u'.left = u.left := congrArg (fun m : dV ⟶ s₀ ↦ m.left) hVeq
  ext; exact hleft

private lemma algHomOfSpec_commutes
    {A S₀ : Scheme.{u}} [IsAffine A] [IsAffine S₀]
    (m : S₀ ⟶ A) [Algebra Γ(A, ⊤) Γ(S₀, ⊤)]
    (hm : algebraMap Γ(A, ⊤) Γ(S₀, ⊤) = m.appTop.hom)
    {T : Type u} [CommRing T] [Algebra Γ(A, ⊤) T]
    (h : Spec (.of T) ⟶ S₀)
    (hh : h ≫ m =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap Γ(A, ⊤) T)) ≫ A.isoSpec.inv)
    (r : Γ(A, ⊤)) :
    (Spec.preimage (h ≫ S₀.isoSpec.hom)).hom (algebraMap Γ(A, ⊤) Γ(S₀, ⊤) r) =
      algebraMap Γ(A, ⊤) T r := by
  have hspec : Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(S₀, ⊤))
      (algebraMap Γ(A, ⊤) Γ(S₀, ⊤)) ≫ Spec.preimage (h ≫ S₀.isoSpec.hom)) =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap Γ(A, ⊤) T)) := by
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc]
    have hAlg : CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(S₀, ⊤))
        (algebraMap Γ(A, ⊤) Γ(S₀, ⊤)) = m.appTop := by
      apply CommRingCat.hom_ext; exact hm
    have hnat : S₀.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(S₀, ⊤))
          (algebraMap Γ(A, ⊤) Γ(S₀, ⊤))) = m ≫ A.isoSpec.hom := by
      rw [hAlg]; exact Scheme.isoSpec_hom_naturality m
    rw [hnat, ← Category.assoc, hh, Category.assoc, A.isoSpec.inv_hom_id]
    exact Category.comp_id _
  exact congrArg (fun k : Γ(A, ⊤) ⟶ CommRingCat.of T ↦ k.hom r) (Spec.map_injective hspec)

private noncomputable def algHomOfSpec
    {A S₀ : Scheme.{u}} [IsAffine A] [IsAffine S₀]
    (m : S₀ ⟶ A) [Algebra Γ(A, ⊤) Γ(S₀, ⊤)]
    (hm : algebraMap Γ(A, ⊤) Γ(S₀, ⊤) = m.appTop.hom)
    {T : Type u} [CommRing T] [Algebra Γ(A, ⊤) T]
    (h : Spec (.of T) ⟶ S₀)
    (hh : h ≫ m =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap Γ(A, ⊤) T)) ≫ A.isoSpec.inv) :
    Γ(S₀, ⊤) →ₐ[Γ(A, ⊤)] T :=
  { toRingHom := (Spec.preimage (h ≫ S₀.isoSpec.hom)).hom
    commutes' := algHomOfSpec_commutes m hm h hh }

private lemma algHomOfSpec_map
    {A S₀ : Scheme.{u}} [IsAffine A] [IsAffine S₀]
    (m : S₀ ⟶ A) [Algebra Γ(A, ⊤) Γ(S₀, ⊤)]
    (hm : algebraMap Γ(A, ⊤) Γ(S₀, ⊤) = m.appTop.hom)
    {T : Type u} [CommRing T] [Algebra Γ(A, ⊤) T]
    (h : Spec (.of T) ⟶ S₀)
    (hh : h ≫ m =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap Γ(A, ⊤) T)) ≫ A.isoSpec.inv) :
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) (algHomOfSpec m hm h hh).toRingHom) ≫
      S₀.isoSpec.inv = h := by
  change Spec.map (Spec.preimage (h ≫ S₀.isoSpec.hom)) ≫ S₀.isoSpec.inv = h
  rw [Spec.map_preimage, Category.assoc, S₀.isoSpec.hom_inv_id, Category.comp_id]

private lemma algHomOfSpec_of_spec
    {A S₀ : Scheme.{u}} [IsAffine A] [IsAffine S₀]
    (m : S₀ ⟶ A) [Algebra Γ(A, ⊤) Γ(S₀, ⊤)]
    (hm : algebraMap Γ(A, ⊤) Γ(S₀, ⊤) = m.appTop.hom)
    {T : Type u} [CommRing T] [Algebra Γ(A, ⊤) T]
    (α : Γ(S₀, ⊤) →ₐ[Γ(A, ⊤)] T)
    (hh : (Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) α.toRingHom) ≫ S₀.isoSpec.inv) ≫
      m = Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap Γ(A, ⊤) T)) ≫ A.isoSpec.inv) :
    algHomOfSpec m hm
      (Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) α.toRingHom) ≫ S₀.isoSpec.inv) hh = α := by
  apply AlgHom.ext; intro c
  change (Spec.preimage ((Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) α.toRingHom) ≫
    S₀.isoSpec.inv) ≫ S₀.isoSpec.hom)).hom c = α c
  rw [Category.assoc, S₀.isoSpec.inv_hom_id,
    show Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) α.toRingHom) ≫ 𝟙 (Spec Γ(S₀, ⊤)) =
      Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) α.toRingHom) from Category.comp_id _,
    Spec.preimage_map]
  rfl

private lemma algHomOfSpec_S
    {A V S₀ : Scheme.{u}} [IsAffine A] [IsAffine V] [IsAffine S₀]
    (m : S₀ ⟶ A) (fV : S₀ ⟶ V)
    [Algebra Γ(A, ⊤) Γ(V, ⊤)] [Algebra Γ(V, ⊤) Γ(S₀, ⊤)] [Algebra Γ(A, ⊤) Γ(S₀, ⊤)]
    (hm : algebraMap Γ(A, ⊤) Γ(S₀, ⊤) = m.appTop.hom)
    (hfV : algebraMap Γ(V, ⊤) Γ(S₀, ⊤) = fV.appTop.hom)
    {T : Type u} [CommRing T] [Algebra Γ(A, ⊤) T]
    (h : Spec (.of T) ⟶ S₀)
    (hh : h ≫ m =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap Γ(A, ⊤) T)) ≫ A.isoSpec.inv)
    (α : Γ(V, ⊤) →ₐ[Γ(A, ⊤)] T)
    (hα : h ≫ fV = Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) α.toRingHom) ≫ V.isoSpec.inv)
    (s : Γ(V, ⊤)) :
    algHomOfSpec m hm h hh (algebraMap Γ(V, ⊤) Γ(S₀, ⊤) s) = α s := by
  have hspec : Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤))
      (algebraMap Γ(V, ⊤) Γ(S₀, ⊤)) ≫ Spec.preimage (h ≫ S₀.isoSpec.hom)) =
      Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) α.toRingHom) := by
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc]
    have hAlg : CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤))
        (algebraMap Γ(V, ⊤) Γ(S₀, ⊤)) = fV.appTop := by
      apply CommRingCat.hom_ext; exact hfV
    have hnat : S₀.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤))
          (algebraMap Γ(V, ⊤) Γ(S₀, ⊤))) = fV ≫ V.isoSpec.hom := by
      rw [hAlg]; exact Scheme.isoSpec_hom_naturality fV
    rw [hnat, ← Category.assoc, hα, Category.assoc, V.isoSpec.inv_hom_id]
    exact Category.comp_id _
  exact congrArg (fun k : Γ(V, ⊤) ⟶ CommRingCat.of T ↦ k.hom s) (Spec.map_injective hspec)

private lemma algHomOfSpec_comp
    {A S₀ : Scheme.{u}} [IsAffine A] [IsAffine S₀]
    (m : S₀ ⟶ A) [Algebra Γ(A, ⊤) Γ(S₀, ⊤)]
    (hm : algebraMap Γ(A, ⊤) Γ(S₀, ⊤) = m.appTop.hom)
    {T T' : Type u} [CommRing T] [Algebra Γ(A, ⊤) T] [CommRing T'] [Algebra Γ(A, ⊤) T']
    (β : T →ₐ[Γ(A, ⊤)] T') (h : Spec (.of T) ⟶ S₀)
    (hh : h ≫ m =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap Γ(A, ⊤) T)) ≫ A.isoSpec.inv)
    (hh' : (Spec.map (CommRingCat.ofHom β.toRingHom) ≫ h) ≫ m =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap Γ(A, ⊤) T')) ≫ A.isoSpec.inv) :
    algHomOfSpec m hm (Spec.map (CommRingCat.ofHom β.toRingHom) ≫ h) hh' =
      β.comp (algHomOfSpec m hm h hh) := by
  apply AlgHom.ext; intro c
  change (Spec.preimage ((Spec.map (CommRingCat.ofHom β.toRingHom) ≫ h) ≫
    S₀.isoSpec.hom)).hom c = β ((Spec.preimage (h ≫ S₀.isoSpec.hom)).hom c)
  rw [Category.assoc, Spec.preimage_comp, Spec.preimage_map]
  rfl

private lemma phi_inv_comp_hom_eq_id
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hpY : IsEtaleStack pY)
    (yA yV : 𝒴) [IsAffine (pY.obj yA)] [IsAffine (pY.obj yV)]
    (gLift : yV ⟶ yA) (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀)
    [IsAffine ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)))]
    (hpXA : IsEtaleStack (fiberProdProj pY f yA))
    [Algebra Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤)]
    [Algebra Γ(pY.obj yV, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [Algebra Γ(pY.obj yA, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [IsScalarTower Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    (hAlgC : algebraMap Γ(pY.obj yV, ⊤)
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) =
      (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        pY.obj yV).appTop.hom)
    (hAlgRC : algebraMap Γ(pY.obj yA, ⊤)
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) =
      ((pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        pY.obj yV) ≫ pY.map gLift).appTop.hom)
    (c_CS : CostructuredArrow f yA)
    (p₁_CS p₂_CS : c_CS ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hcCS_dom : (fiberProdProj pY f yA).obj c_CS =
      Spec (.of (Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        ⊗[Γ(pY.obj yA, ⊤)] Γ(pY.obj yV, ⊤))))
    (hp₁_CS_map : (fiberProdProj pY f yA).map p₁_CS =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤)) (S := Γ(pY.obj yA, ⊤))
            (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫
          ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv)
    (_hp₂_CS_fV : (fiberProdProj pY f yA).map p₂_CS ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yV, ⊤))
          (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
            (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫ (pY.obj yV).isoSpec.inv)
    (c_SC : CostructuredArrow f yA)
    (q₂_SC q₁_SC : c_SC ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hcSC_dom : (fiberProdProj pY f yA).obj c_SC =
      Spec (.of (Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))))
    (hq₂_SC_map : (fiberProdProj pY f yA).map q₂_SC =
      eqToHom hcSC_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
            (A := Γ(pY.obj yV, ⊤))
            (B := Γ((fiberProdProj pY f yA).obj
              (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))).toRingHom) ≫
          ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv)
    (hq₁_SC_fV : (fiberProdProj pY f yA).map q₁_SC ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom hcSC_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yV, ⊤))
          (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤)) (S := Γ(pY.obj yA, ⊤))
            (A := Γ(pY.obj yV, ⊤))
            (B := Γ((fiberProdProj pY f yA).obj
              (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))).toRingHom) ≫
          (pY.obj yV).isoSpec.inv)
    (hq₁_SC_A : (eqToHom hcSC_dom.symm ≫ (fiberProdProj pY f yA).map q₁_SC) ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) ≫ pY.map gLift =
      Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yA, ⊤))
        (algebraMap Γ(pY.obj yA, ⊤) (Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
          Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)))) ≫
        (pY.obj yA).isoSpec.inv)
    (hπC_CS_A : (Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
          (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
        (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤)) (S := Γ(pY.obj yA, ⊤))
          (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫
        ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv) ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) ≫ pY.map gLift =
      Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yA, ⊤))
        (algebraMap Γ(pY.obj yA, ⊤) (Γ((fiberProdProj pY f yA).obj
          (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) ⊗[Γ(pY.obj yA, ⊤)]
            Γ(pY.obj yV, ⊤)))) ≫
        (pY.obj yA).isoSpec.inv)
    (ψ_C : Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        →ₐ[Γ(pY.obj yA, ⊤)]
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        ⊗[Γ(pY.obj yA, ⊤)] Γ(pY.obj yV, ⊤))
    (hψ_C_spec : Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
          (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)) ψ_C.toRingHom) ≫
        ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv =
      eqToHom hcCS_dom.symm ≫ (fiberProdProj pY f yA).map p₂_CS)
    (hψ_C_S : ∀ s : Γ(pY.obj yV, ⊤),
      ψ_C (algebraMap Γ(pY.obj yV, ⊤) _ s) = (1 : _) ⊗ₜ[Γ(pY.obj yA, ⊤)] s) :
    let A := pY.obj yA
    let V := pY.obj yV
    let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
    let S₀ := (fiberProdProj pY f yA).obj s₀_A
    let fV : S₀ ⟶ V := pY.map s₀.hom
    let R : Type u := Γ(A, ⊤)
    let S : Type u := Γ(V, ⊤)
    let C : Type u := Γ(S₀, ⊤)
    let incL_CS : C →ₐ[R] C ⊗[R] S := Algebra.TensorProduct.includeLeft
    let incR_SC : C →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeRight
    let θ_C : C →ₐ[R] S ⊗[R] C :=
      algHomOfSpec (fV ≫ pY.map gLift) hAlgRC (eqToHom hcSC_dom.symm ≫
        (fiberProdProj pY f yA).map q₁_SC) hq₁_SC_A
    let φ_inv : S ⊗[R] C →ₐ[R] C ⊗[R] S :=
      Algebra.TensorProduct.lift (incL_CS.comp (IsScalarTower.toAlgHom R S C)) ψ_C
        (fun _ _ ↦ Commute.all _ _)
    let φ_hom : C ⊗[R] S →ₐ[R] S ⊗[R] C :=
      Algebra.TensorProduct.lift θ_C (incR_SC.comp (IsScalarTower.toAlgHom R S C))
        (fun _ _ ↦ Commute.all _ _)
    φ_inv.comp φ_hom = AlgHom.id R (C ⊗[R] S) := by
  intro A V s₀_A S₀ fV R S C incL_CS incR_SC θ_C φ_inv φ_hom
  let pXA := fiberProdProj pY f yA
  have hcCS_dom' : pXA.obj c_CS = Spec (.of (C ⊗[R] S)) := hcCS_dom
  have hcSC_dom' : pXA.obj c_SC = Spec (.of (S ⊗[R] C)) := hcSC_dom
  have hs₀A_hom : (pY.map s₀_A.hom : S₀ ⟶ A) = fV ≫ pY.map gLift := pY.map_comp s₀.hom gLift
  have hSpec_fV : Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap S C)) ≫
      V.isoSpec.inv = S₀.isoSpec.inv ≫ fV := by
    have : CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap S C) = fV.appTop := by
      apply CommRingCat.hom_ext; exact hAlgC
    rw [this]; exact Scheme.isoSpec_inv_naturality fV
  have hθ_C_spec : Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) θ_C.toRingHom) ≫ S₀.isoSpec.inv =
      eqToHom hcSC_dom.symm ≫ pXA.map q₁_SC :=
    algHomOfSpec_map _ hAlgRC _ hq₁_SC_A
  let incL_SC : S →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeLeft
  let πC_CS : Spec (.of (C ⊗[R] S)) ⟶ S₀ :=
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incL_CS.toRingHom) ≫ S₀.isoSpec.inv
  let πS_SC : Spec (.of (S ⊗[R] C)) ⟶ V :=
    Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) incL_SC.toRingHom) ≫ V.isoSpec.inv
  let πC_SC : Spec (.of (S ⊗[R] C)) ⟶ S₀ :=
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_SC.toRingHom) ≫ S₀.isoSpec.inv
  have hp₁_CS_m : pXA.map p₁_CS = eqToHom hcCS_dom' ≫ πC_CS := hp₁_CS_map
  have hq₂_SC_m : pXA.map q₂_SC = eqToHom hcSC_dom' ≫ πC_SC := hq₂_SC_map
  have hq₁_SC_f : pXA.map q₁_SC ≫ fV = eqToHom hcSC_dom' ≫ πS_SC := hq₁_SC_fV
  have hfac_α :
      (eqToHom hcCS_dom' ≫ Spec.map (CommRingCat.ofHom φ_inv.toRingHom) ≫
        eqToHom hcSC_dom'.symm) ≫ pXA.map q₂_SC = pXA.map p₂_CS := by
    rw [hq₂_SC_m, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    dsimp only [πC_SC]
    rw [← Category.assoc (Spec.map _), ← Spec.map_comp]
    have hspec : Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_SC.toRingHom ≫
        CommRingCat.ofHom φ_inv.toRingHom) ≫ S₀.isoSpec.inv =
        eqToHom hcCS_dom'.symm ≫ pXA.map p₂_CS := by
      rw [← hψ_C_spec]
      refine congrArg (· ≫ S₀.isoSpec.inv) (congrArg Spec.map ?_)
      apply CommRingCat.hom_ext; apply RingHom.ext; intro (c : C)
      change φ_inv ((1 : S) ⊗ₜ[R] c) = ψ_C c
      simp only [φ_inv, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact (congrArg (eqToHom hcCS_dom' ≫ ·) hspec).trans (by
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  obtain ⟨α, ⟨hα_lift, _⟩, _⟩ :=
    hpXA.cartesian p₂_CS q₂_SC
      (eqToHom hcCS_dom' ≫ Spec.map (CommRingCat.ofHom φ_inv.toRingHom) ≫
        eqToHom hcSC_dom'.symm) hfac_α
  have hα_map : pXA.map α =
      eqToHom hcCS_dom' ≫ Spec.map (CommRingCat.ofHom φ_inv.toRingHom) ≫
        eqToHom hcSC_dom'.symm := by
    have hm := isHomLift_map_eq hα_lift
    simp only [eqToHom_refl, Category.id_comp] at hm
    exact hm
  have hαq₁_fV : pXA.map (α ≫ q₁_SC) ≫ fV = pXA.map p₁_CS ≫ fV := by
    rw [pXA.map_comp, Category.assoc, hq₁_SC_f, hα_map, Category.assoc, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hp₁_CS_m, Category.assoc]
    dsimp only [πS_SC, πC_CS]
    rw [← Category.assoc (Spec.map _), ← Spec.map_comp, Category.assoc, ← hSpec_fV,
      ← Category.assoc (Spec.map _), ← Spec.map_comp]
    refine congrArg (eqToHom hcCS_dom' ≫ · ≫ V.isoSpec.inv) (congrArg Spec.map ?_)
    apply CommRingCat.hom_ext; apply RingHom.ext; intro (s : S)
    change φ_inv (s ⊗ₜ[R] (1 : C)) = algebraMap S C s ⊗ₜ[R] (1 : S)
    simp only [φ_inv, incL_CS, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
      AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, IsScalarTower.coe_toAlgHom']
  have hαq₁_eq : α ≫ q₁_SC = p₁_CS := by
    obtain ⟨u, _, hu_uniq⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ c_CS
      (pXA.map p₁_CS ≫ fV) (by
        rw [Category.assoc, ← hs₀A_hom]
        change pY.map (f.map p₁_CS.left) ≫ pY.map s₀_A.hom = pY.map c_CS.hom
        rw [← pY.map_comp, CostructuredArrow.w p₁_CS])
    exact (hu_uniq (α ≫ q₁_SC) hαq₁_fV).trans (hu_uniq p₁_CS rfl).symm
  have hSpec_eq : Spec.map (CommRingCat.ofHom φ_inv.toRingHom) ≫
      (eqToHom hcSC_dom'.symm ≫ pXA.map q₁_SC) = πC_CS := by
    have h := congrArg (fun m ↦ eqToHom hcCS_dom'.symm ≫ pXA.map m) hαq₁_eq
    rw [pXA.map_comp, hα_map, hp₁_CS_m, Category.assoc, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h
    exact h
  have hcomp_C : φ_inv.comp θ_C = incL_CS := by
    have hh₁ : (Spec.map (CommRingCat.ofHom φ_inv.toRingHom) ≫
        (eqToHom hcSC_dom.symm ≫ pXA.map q₁_SC)) ≫ fV ≫ pY.map gLift =
        Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R (C ⊗[R] S))) ≫
          A.isoSpec.inv := by
      rw [hSpec_eq]; exact hπC_CS_A
    have h1 := algHomOfSpec_comp (fV ≫ pY.map gLift) hAlgRC φ_inv
      (eqToHom hcSC_dom.symm ≫ pXA.map q₁_SC) hq₁_SC_A hh₁
    have h2 : algHomOfSpec (fV ≫ pY.map gLift) hAlgRC
        (Spec.map (CommRingCat.ofHom φ_inv.toRingHom) ≫
        (eqToHom hcSC_dom.symm ≫ pXA.map q₁_SC)) hh₁ = incL_CS := by
      have h3 : ∀ (h₁ h₂ : Spec (.of (C ⊗[R] S)) ⟶ S₀) (ha) (hb), h₁ = h₂ →
          algHomOfSpec (fV ≫ pY.map gLift) hAlgRC h₁ ha =
            algHomOfSpec (fV ≫ pY.map gLift) hAlgRC h₂ hb := by
        intro h₁ h₂ ha hb heq; subst heq; rfl
      exact (h3 _ _ hh₁ hπC_CS_A hSpec_eq).trans
        (algHomOfSpec_of_spec (fV ≫ pY.map gLift) hAlgRC incL_CS hπC_CS_A)
    exact h1.symm.trans h2
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext; intro c
    change φ_inv (φ_hom (c ⊗ₜ[R] (1 : S))) = c ⊗ₜ[R] (1 : S)
    simp only [φ_hom, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact congrArg (fun m : C →ₐ[R] C ⊗[R] S ↦ m c) hcomp_C
  · apply AlgHom.ext; intro s
    change φ_inv (φ_hom ((1 : C) ⊗ₜ[R] s)) = (1 : C) ⊗ₜ[R] s
    simp only [φ_hom, φ_inv, incR_SC, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
      AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      IsScalarTower.coe_toAlgHom']
    exact hψ_C_S s

private lemma phi_hom_comp_inv_eq_id
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hpY : IsEtaleStack pY)
    (yA yV : 𝒴) [IsAffine (pY.obj yA)] [IsAffine (pY.obj yV)]
    (gLift : yV ⟶ yA) (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀)
    [IsAffine ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)))]
    (hpXA : IsEtaleStack (fiberProdProj pY f yA))
    [Algebra Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤)]
    [Algebra Γ(pY.obj yV, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [Algebra Γ(pY.obj yA, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [IsScalarTower Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    (hAlgC : algebraMap Γ(pY.obj yV, ⊤)
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) =
      (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        pY.obj yV).appTop.hom)
    (hAlgRC : algebraMap Γ(pY.obj yA, ⊤)
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) =
      ((pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        pY.obj yV) ≫ pY.map gLift).appTop.hom)
    (c_CS : CostructuredArrow f yA)
    (p₁_CS p₂_CS : c_CS ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hcCS_dom : (fiberProdProj pY f yA).obj c_CS =
      Spec (.of (Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        ⊗[Γ(pY.obj yA, ⊤)] Γ(pY.obj yV, ⊤))))
    (hp₁_CS_map : (fiberProdProj pY f yA).map p₁_CS =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤)) (S := Γ(pY.obj yA, ⊤))
            (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫
          ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv)
    (hp₂_CS_fV : (fiberProdProj pY f yA).map p₂_CS ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yV, ⊤))
          (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
            (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫ (pY.obj yV).isoSpec.inv)
    (hp₂_CS_A : (eqToHom hcCS_dom.symm ≫ (fiberProdProj pY f yA).map p₂_CS) ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) ≫ pY.map gLift =
      Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yA, ⊤))
        (algebraMap Γ(pY.obj yA, ⊤) (Γ((fiberProdProj pY f yA).obj
          (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) ⊗[Γ(pY.obj yA, ⊤)]
            Γ(pY.obj yV, ⊤)))) ≫
        (pY.obj yA).isoSpec.inv)
    (c_SC : CostructuredArrow f yA)
    (q₂_SC q₁_SC : c_SC ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hcSC_dom : (fiberProdProj pY f yA).obj c_SC =
      Spec (.of (Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))))
    (hq₂_SC_map : (fiberProdProj pY f yA).map q₂_SC =
      eqToHom hcSC_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
            (A := Γ(pY.obj yV, ⊤))
            (B := Γ((fiberProdProj pY f yA).obj
              (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))).toRingHom) ≫
          ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv)
    (_hq₁_SC_fV : (fiberProdProj pY f yA).map q₁_SC ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom hcSC_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yV, ⊤))
          (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤)) (S := Γ(pY.obj yA, ⊤))
            (A := Γ(pY.obj yV, ⊤))
            (B := Γ((fiberProdProj pY f yA).obj
              (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))).toRingHom) ≫
          (pY.obj yV).isoSpec.inv)
    (hπC_SC_A : (Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
          (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
        (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
          (A := Γ(pY.obj yV, ⊤))
          (B := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))).toRingHom) ≫
        ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv) ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) ≫ pY.map gLift =
      Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yA, ⊤))
        (algebraMap Γ(pY.obj yA, ⊤) (Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
          Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)))) ≫
        (pY.obj yA).isoSpec.inv)
    (θ_C : Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        →ₐ[Γ(pY.obj yA, ⊤)]
      Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
    (hθ_C_spec : Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
          (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)) θ_C.toRingHom) ≫
        ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv =
      eqToHom hcSC_dom.symm ≫ (fiberProdProj pY f yA).map q₁_SC)
    (hθ_C_S : ∀ s : Γ(pY.obj yV, ⊤),
      θ_C (algebraMap Γ(pY.obj yV, ⊤) _ s) = s ⊗ₜ[Γ(pY.obj yA, ⊤)] (1 : _)) :
    let A := pY.obj yA
    let V := pY.obj yV
    let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
    let S₀ := (fiberProdProj pY f yA).obj s₀_A
    let fV : S₀ ⟶ V := pY.map s₀.hom
    let R : Type u := Γ(A, ⊤)
    let S : Type u := Γ(V, ⊤)
    let C : Type u := Γ(S₀, ⊤)
    let incL_CS : C →ₐ[R] C ⊗[R] S := Algebra.TensorProduct.includeLeft
    let incR_SC : C →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeRight
    let ψ_C : C →ₐ[R] C ⊗[R] S :=
      algHomOfSpec (fV ≫ pY.map gLift) hAlgRC (eqToHom hcCS_dom.symm ≫
        (fiberProdProj pY f yA).map p₂_CS) hp₂_CS_A
    let φ_inv : S ⊗[R] C →ₐ[R] C ⊗[R] S :=
      Algebra.TensorProduct.lift (incL_CS.comp (IsScalarTower.toAlgHom R S C)) ψ_C
        (fun _ _ ↦ Commute.all _ _)
    let φ_hom : C ⊗[R] S →ₐ[R] S ⊗[R] C :=
      Algebra.TensorProduct.lift θ_C (incR_SC.comp (IsScalarTower.toAlgHom R S C))
        (fun _ _ ↦ Commute.all _ _)
    φ_hom.comp φ_inv = AlgHom.id R (S ⊗[R] C) := by
  intro A V s₀_A S₀ fV R S C incL_CS incR_SC ψ_C φ_inv φ_hom
  let pXA := fiberProdProj pY f yA
  have hcCS_dom' : pXA.obj c_CS = Spec (.of (C ⊗[R] S)) := hcCS_dom
  have hcSC_dom' : pXA.obj c_SC = Spec (.of (S ⊗[R] C)) := hcSC_dom
  have hs₀A_hom : (pY.map s₀_A.hom : S₀ ⟶ A) = fV ≫ pY.map gLift := pY.map_comp s₀.hom gLift
  have hSpec_fV : Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap S C)) ≫
      V.isoSpec.inv = S₀.isoSpec.inv ≫ fV := by
    have : CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap S C) = fV.appTop := by
      apply CommRingCat.hom_ext; exact hAlgC
    rw [this]; exact Scheme.isoSpec_inv_naturality fV
  have hψ_C_spec : Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) ψ_C.toRingHom) ≫ S₀.isoSpec.inv =
      eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS :=
    algHomOfSpec_map _ hAlgRC _ hp₂_CS_A
  let incR_CS : S →ₐ[R] C ⊗[R] S := Algebra.TensorProduct.includeRight
  let πC_CS : Spec (.of (C ⊗[R] S)) ⟶ S₀ :=
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incL_CS.toRingHom) ≫ S₀.isoSpec.inv
  let πS_CS : Spec (.of (C ⊗[R] S)) ⟶ V :=
    Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) incR_CS.toRingHom) ≫ V.isoSpec.inv
  let πC_SC : Spec (.of (S ⊗[R] C)) ⟶ S₀ :=
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_SC.toRingHom) ≫ S₀.isoSpec.inv
  have hp₁_CS_m : pXA.map p₁_CS = eqToHom hcCS_dom' ≫ πC_CS := hp₁_CS_map
  have hp₂_CS_f : pXA.map p₂_CS ≫ fV = eqToHom hcCS_dom' ≫ πS_CS := hp₂_CS_fV
  have hq₂_SC_m : pXA.map q₂_SC = eqToHom hcSC_dom' ≫ πC_SC := hq₂_SC_map
  have hfac_β :
      (eqToHom hcSC_dom' ≫ Spec.map (CommRingCat.ofHom φ_hom.toRingHom) ≫
        eqToHom hcCS_dom'.symm) ≫ pXA.map p₁_CS = pXA.map q₁_SC := by
    rw [hp₁_CS_m, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    dsimp only [πC_CS]
    rw [← Category.assoc (Spec.map _), ← Spec.map_comp]
    have hspec : Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incL_CS.toRingHom ≫
        CommRingCat.ofHom φ_hom.toRingHom) ≫ S₀.isoSpec.inv =
        eqToHom hcSC_dom'.symm ≫ pXA.map q₁_SC := by
      rw [← hθ_C_spec]
      refine congrArg (· ≫ S₀.isoSpec.inv) (congrArg Spec.map ?_)
      apply CommRingCat.hom_ext; apply RingHom.ext; intro (c : C)
      change φ_hom (c ⊗ₜ[R] (1 : S)) = θ_C c
      simp only [φ_hom, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact (congrArg (eqToHom hcSC_dom' ≫ ·) hspec).trans (by
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  obtain ⟨β, ⟨hβ_lift, _⟩, _⟩ :=
    hpXA.cartesian q₁_SC p₁_CS
      (eqToHom hcSC_dom' ≫ Spec.map (CommRingCat.ofHom φ_hom.toRingHom) ≫
        eqToHom hcCS_dom'.symm) hfac_β
  have hβ_map : pXA.map β =
      eqToHom hcSC_dom' ≫ Spec.map (CommRingCat.ofHom φ_hom.toRingHom) ≫
        eqToHom hcCS_dom'.symm := by
    have hm := isHomLift_map_eq hβ_lift
    simp only [eqToHom_refl, Category.id_comp] at hm
    exact hm
  have hβp₂_fV : pXA.map (β ≫ p₂_CS) ≫ fV = pXA.map q₂_SC ≫ fV := by
    rw [pXA.map_comp, Category.assoc, hp₂_CS_f, hβ_map, Category.assoc, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hq₂_SC_m, Category.assoc]
    dsimp only [πS_CS, πC_SC]
    rw [← Category.assoc (Spec.map _), ← Spec.map_comp, Category.assoc, ← hSpec_fV,
      ← Category.assoc (Spec.map _), ← Spec.map_comp]
    refine congrArg (eqToHom hcSC_dom' ≫ · ≫ V.isoSpec.inv) (congrArg Spec.map ?_)
    apply CommRingCat.hom_ext; apply RingHom.ext; intro (s : S)
    change φ_hom ((1 : C) ⊗ₜ[R] s) = (1 : S) ⊗ₜ[R] algebraMap S C s
    simp only [φ_hom, incR_SC, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
      AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, IsScalarTower.coe_toAlgHom']
  have hβp₂_eq : β ≫ p₂_CS = q₂_SC := by
    obtain ⟨u, _, hu_uniq⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ c_SC
      (pXA.map q₂_SC ≫ fV) (by
        rw [Category.assoc, ← hs₀A_hom]
        change pY.map (f.map q₂_SC.left) ≫ pY.map s₀_A.hom = pY.map c_SC.hom
        rw [← pY.map_comp, CostructuredArrow.w q₂_SC])
    exact (hu_uniq (β ≫ p₂_CS) hβp₂_fV).trans (hu_uniq q₂_SC rfl).symm
  have hSpec_eq : Spec.map (CommRingCat.ofHom φ_hom.toRingHom) ≫
      (eqToHom hcCS_dom'.symm ≫ pXA.map p₂_CS) = πC_SC := by
    have h := congrArg (fun m ↦ eqToHom hcSC_dom'.symm ≫ pXA.map m) hβp₂_eq
    rw [pXA.map_comp, hβ_map, hq₂_SC_m, Category.assoc, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h
    exact h
  have hcomp_C : φ_hom.comp ψ_C = incR_SC := by
    have hh₁ : (Spec.map (CommRingCat.ofHom φ_hom.toRingHom) ≫
        (eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS)) ≫ fV ≫ pY.map gLift =
        Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R (S ⊗[R] C))) ≫
          A.isoSpec.inv := by
      rw [hSpec_eq]; exact hπC_SC_A
    have h1 := algHomOfSpec_comp (fV ≫ pY.map gLift) hAlgRC φ_hom
      (eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS) hp₂_CS_A hh₁
    have h2 : algHomOfSpec (fV ≫ pY.map gLift) hAlgRC
        (Spec.map (CommRingCat.ofHom φ_hom.toRingHom) ≫
        (eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS)) hh₁ = incR_SC := by
      have h3 : ∀ (h₁ h₂ : Spec (.of (S ⊗[R] C)) ⟶ S₀) (ha) (hb), h₁ = h₂ →
          algHomOfSpec (fV ≫ pY.map gLift) hAlgRC h₁ ha =
            algHomOfSpec (fV ≫ pY.map gLift) hAlgRC h₂ hb := by
        intro h₁ h₂ ha hb heq; subst heq; rfl
      exact (h3 _ _ hh₁ hπC_SC_A hSpec_eq).trans
        (algHomOfSpec_of_spec (fV ≫ pY.map gLift) hAlgRC incR_SC hπC_SC_A)
    exact h1.symm.trans h2
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext; intro s
    change φ_hom (φ_inv (s ⊗ₜ[R] (1 : C))) = s ⊗ₜ[R] (1 : C)
    simp only [φ_inv, φ_hom, incL_CS, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
      AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      IsScalarTower.coe_toAlgHom']
    exact hθ_C_S s
  · apply AlgHom.ext; intro c
    change φ_hom (φ_inv ((1 : S) ⊗ₜ[R] c)) = (1 : S) ⊗ₜ[R] c
    simp only [φ_inv, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact congrArg (fun m : C →ₐ[R] S ⊗[R] C ↦ m c) hcomp_C

private lemma descent_lTensor_eq_sub
    {R S C : Type u} [CommRing R] [CommRing S] [CommRing C]
    [Algebra R S] [Algebra R C]
    (θ_C : C →ₐ[R] S ⊗[R] C)
    (φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C)
    (hφ_tmul1 : ∀ c : C, φ (c ⊗ₜ[R] (1 : S)) = θ_C c)
    (x : S ⊗[R] C) :
    LinearMap.lTensor S (descentDiffLinear φ) x =
      Algebra.TensorProduct.map (AlgHom.id R S) θ_C x -
        Algebra.TensorProduct.map (AlgHom.id R S)
          (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := C)) x := by
  refine TensorProduct.induction_on x (by simp only [map_zero, sub_self]) ?_ (fun a b ha hb ↦ by
    rw [_root_.map_add, ha, hb, _root_.map_add, _root_.map_add]; abel)
  intro s c'
  simp only [LinearMap.lTensor_tmul, descentDiffLinear, LinearMap.sub_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    hφ_tmul1, TensorProduct.tmul_sub]
  rfl

private lemma descent_cocycle_lift
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (yA yV : 𝒴) [IsAffine (pY.obj yA)] [IsAffine (pY.obj yV)]
    (gLift : yV ⟶ yA) (s₀ : CostructuredArrow f yV)
    [IsAffine ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)))]
    (hpXA : IsEtaleStack (fiberProdProj pY f yA))
    [Algebra Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤)]
    [Algebra Γ(pY.obj yA, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    (c_SC : CostructuredArrow f yA)
    (q₂_SC q₁_SC : c_SC ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hcSC_dom : (fiberProdProj pY f yA).obj c_SC =
      Spec (.of (Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))))
    (hq₂_SC_map : (fiberProdProj pY f yA).map q₂_SC =
      eqToHom hcSC_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
            (A := Γ(pY.obj yV, ⊤))
            (B := Γ((fiberProdProj pY f yA).obj
              (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))).toRingHom) ≫
          ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv)
    (hq₁_SC_fV : (fiberProdProj pY f yA).map q₁_SC ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom hcSC_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yV, ⊤))
          (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤)) (S := Γ(pY.obj yA, ⊤))
            (A := Γ(pY.obj yV, ⊤))
            (B := Γ((fiberProdProj pY f yA).obj
              (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))).toRingHom) ≫
          (pY.obj yV).isoSpec.inv)
    (θ_C : Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        →ₐ[Γ(pY.obj yA, ⊤)]
      Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
    (hθ_C_spec : Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
          (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)) θ_C.toRingHom) ≫
        ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv =
      eqToHom hcSC_dom.symm ≫ (fiberProdProj pY f yA).map q₁_SC)
    {T : Type u} [CommRing T] [Algebra Γ(pY.obj yA, ⊤) T]
    (c_T : CostructuredArrow f yA)
    (hcT_dom : (fiberProdProj pY f yA).obj c_T = Spec (.of T))
    (γ : Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
      →ₐ[Γ(pY.obj yA, ⊤)] T)
    (u : c_T ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hu : (fiberProdProj pY f yA).map u =
      eqToHom hcT_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (γ.comp (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
            (A := Γ(pY.obj yV, ⊤))
            (B := Γ((fiberProdProj pY f yA).obj
              (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)))).toRingHom) ≫
          ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv) :
    ∃ t' : c_T ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift),
      (fiberProdProj pY f yA).map t' =
        eqToHom hcT_dom ≫
          Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
              (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (γ.comp θ_C).toRingHom) ≫
            ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv ∧
      (fiberProdProj pY f yA).map t' ≫
          (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
            pY.obj yV) =
        eqToHom hcT_dom ≫
          Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yV, ⊤))
            (γ.comp (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤))
              (S := Γ(pY.obj yA, ⊤)) (A := Γ(pY.obj yV, ⊤))
              (B := Γ((fiberProdProj pY f yA).obj
                (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)))).toRingHom) ≫
            (pY.obj yV).isoSpec.inv := by
  let V := pY.obj yV
  let pXA := fiberProdProj pY f yA
  let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
  let S₀ := pXA.obj s₀_A
  let fV : S₀ ⟶ V := pY.map s₀.hom
  let R : Type u := Γ(pY.obj yA, ⊤)
  let S : Type u := Γ(V, ⊤)
  let C : Type u := Γ(S₀, ⊤)
  let incL_SC : S →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeLeft
  let incR_SC : C →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeRight
  have hcSC' : pXA.obj c_SC = Spec (.of (S ⊗[R] C)) := hcSC_dom
  have hcT' : pXA.obj c_T = Spec (.of T) := hcT_dom
  have hq₂' : pXA.map q₂_SC = eqToHom hcSC' ≫
      Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_SC.toRingHom) ≫ S₀.isoSpec.inv := hq₂_SC_map
  have hq₁' : pXA.map q₁_SC ≫ fV = eqToHom hcSC' ≫
      Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) incL_SC.toRingHom) ≫ V.isoSpec.inv := hq₁_SC_fV
  have hfac : (eqToHom hcT' ≫ Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ eqToHom hcSC'.symm) ≫
      pXA.map q₂_SC = pXA.map u := by
    rw [hq₂', hu, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, ← Category.assoc (Spec.map _), ← Spec.map_comp]; rfl
  obtain ⟨μ, ⟨hμ_lift, _⟩, _⟩ := hpXA.cartesian u q₂_SC
    (eqToHom hcT' ≫ Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ eqToHom hcSC'.symm) hfac
  have hμ_map : pXA.map μ =
      eqToHom hcT' ≫ Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ eqToHom hcSC'.symm := by
    have hm := isHomLift_map_eq hμ_lift
    simp only [eqToHom_refl, Category.id_comp] at hm
    exact hm
  refine ⟨μ ≫ q₁_SC, ?_, ?_⟩
  · rw [pXA.map_comp, hμ_map, Category.assoc, Category.assoc, ← hθ_C_spec,
      ← Category.assoc (Spec.map _), ← Spec.map_comp]; rfl
  · rw [pXA.map_comp, Category.assoc, hq₁', hμ_map, Category.assoc, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Category.assoc (Spec.map _), ← Spec.map_comp]; rfl

private lemma descent_cocycle_aux
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hpY : IsEtaleStack pY)
    (yA yV : 𝒴) [IsAffine (pY.obj yA)] [IsAffine (pY.obj yV)]
    (gLift : yV ⟶ yA) (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀)
    [IsAffine ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)))]
    (hpXA : IsEtaleStack (fiberProdProj pY f yA))
    [Algebra Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤)]
    [Algebra Γ(pY.obj yV, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [Algebra Γ(pY.obj yA, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    (c_SC : CostructuredArrow f yA)
    (q₂_SC q₁_SC : c_SC ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hcSC_dom : (fiberProdProj pY f yA).obj c_SC =
      Spec (.of (Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))))
    (hq₂_SC_map : (fiberProdProj pY f yA).map q₂_SC =
      eqToHom hcSC_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
            (A := Γ(pY.obj yV, ⊤))
            (B := Γ((fiberProdProj pY f yA).obj
              (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))).toRingHom) ≫
          ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv)
    (hq₁_SC_fV : (fiberProdProj pY f yA).map q₁_SC ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom hcSC_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yV, ⊤))
          (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤)) (S := Γ(pY.obj yA, ⊤))
            (A := Γ(pY.obj yV, ⊤))
            (B := Γ((fiberProdProj pY f yA).obj
              (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))).toRingHom) ≫
          (pY.obj yV).isoSpec.inv)
    (θ_C : Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        →ₐ[Γ(pY.obj yA, ⊤)]
      Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
    (hθ_C_spec : Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
          (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)) θ_C.toRingHom) ≫
        ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv =
      eqToHom hcSC_dom.symm ≫ (fiberProdProj pY f yA).map q₁_SC)
    (φ : Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        ⊗[Γ(pY.obj yA, ⊤)] Γ(pY.obj yV, ⊤) ≃ₐ[Γ(pY.obj yA, ⊤)]
      Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
    (hφ_tmul1 : ∀ c, φ (c ⊗ₜ[Γ(pY.obj yA, ⊤)] (1 : Γ(pY.obj yV, ⊤))) = θ_C c) :
    ∀ c, LinearMap.lTensor (R := Γ(pY.obj yA, ⊤)) Γ(pY.obj yV, ⊤) (descentDiffLinear φ)
      (φ (c ⊗ₜ[Γ(pY.obj yA, ⊤)] (1 : Γ(pY.obj yV, ⊤)))) = 0 := by
  let A := pY.obj yA
  let V := pY.obj yV
  let pXA := fiberProdProj pY f yA
  let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
  let S₀ := pXA.obj s₀_A
  let fV : S₀ ⟶ V := pY.map s₀.hom
  have hs₀A_hom : (pY.map s₀_A.hom : S₀ ⟶ A) = fV ≫ pY.map gLift := pY.map_comp s₀.hom gLift
  let R : Type u := Γ(A, ⊤)
  let S : Type u := Γ(V, ⊤)
  let C : Type u := Γ(S₀, ⊤)
  let incL_SC : S →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeLeft
  let incR_SC : C →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeRight
  let T := S ⊗[R] (S ⊗[R] C)
  let jR : S ⊗[R] C →ₐ[R] T := Algebra.TensorProduct.includeRight
  let map13 : S ⊗[R] C →ₐ[R] T := Algebra.TensorProduct.map (AlgHom.id R S) incR_SC
  let map12 : S ⊗[R] C →ₐ[R] T := Algebra.TensorProduct.map (AlgHom.id R S) θ_C
  let kC : Spec (.of T) ⟶ S₀ :=
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) (jR.comp incR_SC).toRingHom) ≫ S₀.isoSpec.inv
  obtain ⟨c_T, t₃, ht₃⟩ := hpXA.exists_lift (x := s₀_A) kC
  have hcT_dom : pXA.obj c_T = Spec (.of T) := isHomLift_domain_eq ht₃
  have ht₃_map : pXA.map t₃ = eqToHom hcT_dom ≫ kC := by
    have hm := isHomLift_map_eq ht₃
    simp only [eqToHom_refl, Category.comp_id] at hm
    exact hm
  have h13_R : map13.comp incR_SC = jR.comp incR_SC := by
    apply AlgHom.ext; intro c
    change map13 ((1 : S) ⊗ₜ[R] c) = (1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] c)
    rw [Algebra.TensorProduct.map_tmul]; rfl
  have h12_R : map12.comp incR_SC = jR.comp θ_C := by
    apply AlgHom.ext; intro c
    change map12 ((1 : S) ⊗ₜ[R] c) = (1 : S) ⊗ₜ[R] θ_C c
    rw [Algebra.TensorProduct.map_tmul]; rfl
  have h12_L : map12.comp incL_SC = map13.comp incL_SC := by
    apply AlgHom.ext; intro s
    change map12 (s ⊗ₜ[R] (1 : C)) = map13 (s ⊗ₜ[R] (1 : C))
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, map_one]
  obtain ⟨t₂, ht₂_map, _⟩ := descent_cocycle_lift yA yV gLift s₀ hpXA c_SC q₂_SC q₁_SC
    hcSC_dom hq₂_SC_map hq₁_SC_fV θ_C hθ_C_spec c_T hcT_dom jR t₃ ht₃_map
  obtain ⟨t₁, ht₁_map, ht₁_fV⟩ := descent_cocycle_lift yA yV gLift s₀ hpXA c_SC q₂_SC q₁_SC
    hcSC_dom hq₂_SC_map hq₁_SC_fV θ_C hθ_C_spec c_T hcT_dom map13 t₃ (by rw [h13_R]; exact ht₃_map)
  obtain ⟨t₁', ht₁'_map, ht₁'_fV⟩ := descent_cocycle_lift yA yV gLift s₀ hpXA c_SC q₂_SC q₁_SC
    hcSC_dom hq₂_SC_map hq₁_SC_fV θ_C hθ_C_spec c_T hcT_dom map12 t₂ (by rw [h12_R]; exact ht₂_map)
  have ht₁_eq : t₁' = t₁ := by
    obtain ⟨u, _, hu_uniq⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ c_T
      (pXA.map t₁ ≫ fV) (by
        rw [Category.assoc, ← hs₀A_hom]
        change pY.map (f.map t₁.left) ≫ pY.map s₀_A.hom = pY.map c_T.hom
        rw [← pY.map_comp, CostructuredArrow.w t₁])
    have heq : (fiberProdProj pY f yA).map t₁' ≫ pY.map s₀.hom = pXA.map t₁ ≫ fV :=
      ht₁'_fV.trans (by rw [h12_L]; exact ht₁_fV.symm)
    exact (hu_uniq t₁' heq).trans (hu_uniq t₁ rfl).symm
  have hL_spec : Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) (map12.comp θ_C).toRingHom) =
      Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) (map13.comp θ_C).toRingHom) := by
    have h := congrArg (fun m ↦ eqToHom hcT_dom.symm ≫ pXA.map m ≫ S₀.isoSpec.hom) ht₁_eq
    have h1 : eqToHom hcT_dom.symm ≫ pXA.map t₁' ≫ S₀.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) (map12.comp θ_C).toRingHom) := by
      have ht₁'_m : pXA.map t₁' =
          eqToHom hcT_dom ≫
            Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) (map12.comp θ_C).toRingHom) ≫
              S₀.isoSpec.inv := ht₁'_map
      rw [ht₁'_m, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, S₀.isoSpec.inv_hom_id]
      exact Category.comp_id _
    have h2 : eqToHom hcT_dom.symm ≫ pXA.map t₁ ≫ S₀.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) (map13.comp θ_C).toRingHom) := by
      have ht₁_m : pXA.map t₁ =
          eqToHom hcT_dom ≫
            Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) (map13.comp θ_C).toRingHom) ≫
              S₀.isoSpec.inv := ht₁_map
      rw [ht₁_m, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, S₀.isoSpec.inv_hom_id]
      exact Category.comp_id _
    exact h1.symm.trans (h.trans h2)
  have hL_eq : ∀ c : C, map12 (θ_C c) = map13 (θ_C c) := fun c ↦
    congrArg (fun m : Γ(S₀, ⊤) ⟶ CommRingCat.of T ↦ m.hom c) (Spec.map_injective hL_spec)
  intro c
  rw [hφ_tmul1 c, descent_lTensor_eq_sub θ_C φ hφ_tmul1 (θ_C c), hL_eq c, sub_self]

/-- Construct the flat algebra descent datum `φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C` (with `hS₁`,
`hcocycle`, and the lifted object `c_CS` over `Spec (C ⊗[R] S)`) from an affine terminal
object `s₀` of `CostructuredArrow f yV` over `gLift : yV ⟶ yA`. -/
lemma exists_algebra_descent_datum
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hpX : IsEtaleStack (f ⋙ pY)) (hpY : IsEtaleStack pY)
    (yA yV : 𝒴) [IsAffine (pY.obj yA)] [IsAffine (pY.obj yV)]
    (gLift : yV ⟶ yA) (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀)
    [IsAffine ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)))] :
    let A := pY.obj yA
    let V := pY.obj yV
    let g : V ⟶ A := pY.map gLift
    let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
    let S₀ := (fiberProdProj pY f yA).obj s₀_A
    let fV : S₀ ⟶ V := pY.map s₀.hom
    letI : Algebra Γ(A, ⊤) Γ(V, ⊤) := g.appTop.hom.toAlgebra
    letI : Algebra Γ(V, ⊤) Γ(S₀, ⊤) := fV.appTop.hom.toAlgebra
    letI : Algebra Γ(A, ⊤) Γ(S₀, ⊤) := (fV ≫ g).appTop.hom.toAlgebra
    ∃ (φ : Γ(S₀, ⊤) ⊗[Γ(A, ⊤)] Γ(V, ⊤) ≃ₐ[Γ(A, ⊤)] Γ(V, ⊤) ⊗[Γ(A, ⊤)] Γ(S₀, ⊤))
      (c_CS : CostructuredArrow f yA) (p₁_CS p₂_CS : c_CS ⟶ s₀_A)
      (hcCS_dom : (fiberProdProj pY f yA).obj c_CS =
        Spec (.of (Γ(S₀, ⊤) ⊗[Γ(A, ⊤)] Γ(V, ⊤)))),
      (∀ s : Γ(V, ⊤), φ (algebraMap Γ(V, ⊤) Γ(S₀, ⊤) s ⊗ₜ[Γ(A, ⊤)] (1 : Γ(V, ⊤))) =
        s ⊗ₜ[Γ(A, ⊤)] (1 : Γ(S₀, ⊤))) ∧
      (∀ s : Γ(V, ⊤),
        φ.symm ((1 : Γ(V, ⊤)) ⊗ₜ[Γ(A, ⊤)] algebraMap Γ(V, ⊤) Γ(S₀, ⊤) s) =
          (1 : Γ(S₀, ⊤)) ⊗ₜ[Γ(A, ⊤)] s) ∧
      (∀ c : Γ(S₀, ⊤),
        LinearMap.lTensor (R := Γ(A, ⊤)) Γ(V, ⊤) (descentDiffLinear φ)
          (φ (c ⊗ₜ[Γ(A, ⊤)] (1 : Γ(V, ⊤)))) = 0) ∧
      (fiberProdProj pY f yA).map p₁_CS =
        eqToHom hcCS_dom ≫
          Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤))
            (Algebra.TensorProduct.includeLeft (R := Γ(A, ⊤)) (S := Γ(A, ⊤))
              (A := Γ(S₀, ⊤)) (B := Γ(V, ⊤))).toRingHom) ≫ S₀.isoSpec.inv ∧
      (fiberProdProj pY f yA).map p₂_CS ≫ fV =
        eqToHom hcCS_dom ≫
          Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤))
            (Algebra.TensorProduct.includeRight (R := Γ(A, ⊤)) (A := Γ(S₀, ⊤))
              (B := Γ(V, ⊤))).toRingHom) ≫ V.isoSpec.inv ∧
      (eqToHom hcCS_dom.symm ≫ (fiberProdProj pY f yA).map p₂_CS =
        Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤))
          (φ.symm.toAlgHom.comp (Algebra.TensorProduct.includeRight (R := Γ(A, ⊤))
            (A := Γ(V, ⊤)) (B := Γ(S₀, ⊤)))).toRingHom) ≫ S₀.isoSpec.inv) := by
  intro A V g s₀_A S₀ fV
  let : Algebra Γ(A, ⊤) Γ(V, ⊤) := g.appTop.hom.toAlgebra
  let : Algebra Γ(V, ⊤) Γ(S₀, ⊤) := fV.appTop.hom.toAlgebra
  let : Algebra Γ(A, ⊤) Γ(S₀, ⊤) := (fV ≫ g).appTop.hom.toAlgebra
  let pXA := fiberProdProj pY f yA
  have hpXA : IsEtaleStack pXA := fiberProd_isEtaleStack rfl hpX hpY yA
  have hs₀A_hom : (pY.map s₀_A.hom : S₀ ⟶ A) = fV ≫ g := pY.map_comp s₀.hom gLift
  have : IsScalarTower Γ(A, ⊤) Γ(V, ⊤) Γ(S₀, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change (fV ≫ g).appTop.hom r = fV.appTop.hom (g.appTop.hom r)
      rw [Scheme.Hom.comp_appTop]; rfl
  let R : Type u := Γ(A, ⊤)
  let S : Type u := Γ(V, ⊤)
  let C : Type u := Γ(S₀, ⊤)
  have hSpec_g : Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(V, ⊤)) (algebraMap R S)) ≫
      A.isoSpec.inv = V.isoSpec.inv ≫ g := Scheme.isoSpec_inv_naturality g
  have hSpec_fVg : Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap R C)) ≫
      A.isoSpec.inv = S₀.isoSpec.inv ≫ (fV ≫ g) := Scheme.isoSpec_inv_naturality (fV ≫ g)
  let incL_CS : C →ₐ[R] C ⊗[R] S := Algebra.TensorProduct.includeLeft
  let incR_CS : S →ₐ[R] C ⊗[R] S := Algebra.TensorProduct.includeRight
  let πC_CS : Spec (.of (C ⊗[R] S)) ⟶ S₀ :=
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incL_CS.toRingHom) ≫ S₀.isoSpec.inv
  let πS_CS : Spec (.of (C ⊗[R] S)) ⟶ V :=
    Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) incR_CS.toRingHom) ≫ V.isoSpec.inv
  have hπC_CS_A : πC_CS ≫ fV ≫ g =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R (C ⊗[R] S))) ≫ A.isoSpec.inv := by
    dsimp [πC_CS]
    rw [Category.assoc, ← hSpec_fVg, ← Category.assoc, ← Spec.map_comp]
    refine congrArg (· ≫ A.isoSpec.inv) (congrArg Spec.map ?_)
    ext r; exact incL_CS.commutes r
  have hπS_CS_A : πS_CS ≫ g =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R (C ⊗[R] S))) ≫ A.isoSpec.inv := by
    dsimp [πS_CS]
    rw [Category.assoc, ← hSpec_g, ← Category.assoc, ← Spec.map_comp]
    refine congrArg (· ≫ A.isoSpec.inv) (congrArg Spec.map ?_)
    ext r; exact incR_CS.commutes r
  obtain ⟨c_CS, p₁_CS, hp₁_CS⟩ := hpXA.exists_lift (x := s₀_A) πC_CS
  have hcCS_dom : pXA.obj c_CS = Spec (.of (C ⊗[R] S)) := isHomLift_domain_eq hp₁_CS
  have hp₁_CS_map : pXA.map p₁_CS = eqToHom hcCS_dom ≫ πC_CS := by
    simpa using isHomLift_map_eq hp₁_CS
  have hcCS_hom : pY.map c_CS.hom =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R (C ⊗[R] S))) ≫ A.isoSpec.inv := by
    have h1 : pXA.map p₁_CS ≫ (pY.map s₀_A.hom : S₀ ⟶ A) = pY.map c_CS.hom := by
      change pY.map (f.map p₁_CS.left) ≫ pY.map s₀_A.hom = pY.map c_CS.hom
      rw [← pY.map_comp, CostructuredArrow.w p₁_CS]
    rw [← h1, hp₁_CS_map, hs₀A_hom, Category.assoc, hπC_CS_A]
  obtain ⟨p₂_CS, hp₂_CS_fV, _⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ c_CS
    (eqToHom hcCS_dom ≫ πS_CS) (by rw [Category.assoc, hπS_CS_A, hcCS_hom])
  have hp₂_CS_A : (eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS) ≫ fV ≫ g =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R (C ⊗[R] S))) ≫ A.isoSpec.inv := by
    rw [Category.assoc, ← Category.assoc (pXA.map p₂_CS), hp₂_CS_fV, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hπS_CS_A]
  let ψ_C : C →ₐ[R] C ⊗[R] S :=
    algHomOfSpec (fV ≫ g) rfl (eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS) hp₂_CS_A
  have hψ_C_spec : Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) ψ_C.toRingHom) ≫ S₀.isoSpec.inv =
      eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS :=
    algHomOfSpec_map _ rfl _ hp₂_CS_A
  have hψ_C_S : ∀ s : S, ψ_C (algebraMap S C s) = (1 : C) ⊗ₜ[R] s := fun s ↦
    algHomOfSpec_S (fV ≫ g) fV rfl rfl _ hp₂_CS_A incR_CS (by
      rw [Category.assoc, hp₂_CS_fV, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) s
  let φ_inv : S ⊗[R] C →ₐ[R] C ⊗[R] S :=
    Algebra.TensorProduct.lift (incL_CS.comp (IsScalarTower.toAlgHom R S C)) ψ_C
      (fun _ _ ↦ Commute.all _ _)
  let incL_SC : S →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeLeft
  let incR_SC : C →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeRight
  let πS_SC : Spec (.of (S ⊗[R] C)) ⟶ V :=
    Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) incL_SC.toRingHom) ≫ V.isoSpec.inv
  let πC_SC : Spec (.of (S ⊗[R] C)) ⟶ S₀ :=
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_SC.toRingHom) ≫ S₀.isoSpec.inv
  have hπC_SC_A : πC_SC ≫ fV ≫ g =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R (S ⊗[R] C))) ≫ A.isoSpec.inv := by
    dsimp [πC_SC]
    rw [Category.assoc, ← hSpec_fVg, ← Category.assoc, ← Spec.map_comp]
    refine congrArg (· ≫ A.isoSpec.inv) (congrArg Spec.map ?_)
    ext r; exact incR_SC.commutes r
  have hπS_SC_A : πS_SC ≫ g =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R (S ⊗[R] C))) ≫ A.isoSpec.inv := by
    dsimp [πS_SC]
    rw [Category.assoc, ← hSpec_g, ← Category.assoc, ← Spec.map_comp]
    refine congrArg (· ≫ A.isoSpec.inv) (congrArg Spec.map ?_)
    ext r; exact incL_SC.commutes r
  obtain ⟨c_SC, q₂_SC, hq₂_SC⟩ := hpXA.exists_lift (x := s₀_A) πC_SC
  have hcSC_dom : pXA.obj c_SC = Spec (.of (S ⊗[R] C)) := isHomLift_domain_eq hq₂_SC
  have hq₂_SC_map : pXA.map q₂_SC = eqToHom hcSC_dom ≫ πC_SC := by
    simpa using isHomLift_map_eq hq₂_SC
  have hcSC_hom : pY.map c_SC.hom =
      eqToHom hcSC_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R (S ⊗[R] C))) ≫ A.isoSpec.inv := by
    have h1 : pXA.map q₂_SC ≫ (pY.map s₀_A.hom : S₀ ⟶ A) = pY.map c_SC.hom := by
      change pY.map (f.map q₂_SC.left) ≫ pY.map s₀_A.hom = pY.map c_SC.hom
      rw [← pY.map_comp, CostructuredArrow.w q₂_SC]
    rw [← h1, hq₂_SC_map, hs₀A_hom, Category.assoc, hπC_SC_A]
  obtain ⟨q₁_SC, hq₁_SC_fV, _⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ c_SC
    (eqToHom hcSC_dom ≫ πS_SC) (by rw [Category.assoc, hπS_SC_A, hcSC_hom])
  have hq₁_SC_A : (eqToHom hcSC_dom.symm ≫ pXA.map q₁_SC) ≫ fV ≫ g =
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R (S ⊗[R] C))) ≫ A.isoSpec.inv := by
    rw [Category.assoc, ← Category.assoc (pXA.map q₁_SC), hq₁_SC_fV, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hπS_SC_A]
  let θ_C : C →ₐ[R] S ⊗[R] C :=
    algHomOfSpec (fV ≫ g) rfl (eqToHom hcSC_dom.symm ≫ pXA.map q₁_SC) hq₁_SC_A
  have hθ_C_spec : Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) θ_C.toRingHom) ≫ S₀.isoSpec.inv =
      eqToHom hcSC_dom.symm ≫ pXA.map q₁_SC :=
    algHomOfSpec_map _ rfl _ hq₁_SC_A
  have hθ_C_S : ∀ s : S, θ_C (algebraMap S C s) = s ⊗ₜ[R] (1 : C) := fun s ↦
    algHomOfSpec_S (fV ≫ g) fV rfl rfl _ hq₁_SC_A incL_SC (by
      rw [Category.assoc, hq₁_SC_fV, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) s
  let φ_hom : C ⊗[R] S →ₐ[R] S ⊗[R] C :=
    Algebra.TensorProduct.lift θ_C (incR_SC.comp (IsScalarTower.toAlgHom R S C))
      (fun _ _ ↦ Commute.all _ _)
  have hφ_inv_comp_hom : φ_inv.comp φ_hom = AlgHom.id R (C ⊗[R] S) :=
    phi_inv_comp_hom_eq_id hpY yA yV gLift s₀ hs₀ hpXA rfl rfl c_CS p₁_CS p₂_CS hcCS_dom
      hp₁_CS_map hp₂_CS_fV c_SC q₂_SC q₁_SC hcSC_dom hq₂_SC_map hq₁_SC_fV hq₁_SC_A hπC_CS_A
      ψ_C hψ_C_spec hψ_C_S
  have hφ_hom_comp_inv : φ_hom.comp φ_inv = AlgHom.id R (S ⊗[R] C) :=
    phi_hom_comp_inv_eq_id hpY yA yV gLift s₀ hs₀ hpXA rfl rfl c_CS p₁_CS p₂_CS hcCS_dom
      hp₁_CS_map hp₂_CS_fV hp₂_CS_A c_SC q₂_SC q₁_SC hcSC_dom hq₂_SC_map hq₁_SC_fV hπC_SC_A
      θ_C hθ_C_spec hθ_C_S
  let φ : C ⊗[R] S ≃ₐ[R] S ⊗[R] C :=
    AlgEquiv.ofAlgHom φ_hom φ_inv hφ_hom_comp_inv hφ_inv_comp_hom
  have hφ_tmul1 : ∀ c : C, φ (c ⊗ₜ[R] (1 : S)) = θ_C c := fun c ↦ by
    change φ_hom (c ⊗ₜ[R] (1 : S)) = θ_C c
    simp [φ_hom]
  have hS₁ : ∀ s : S, φ (algebraMap S C s ⊗ₜ[R] (1 : S)) = s ⊗ₜ[R] (1 : C) := fun s ↦
    (hφ_tmul1 (algebraMap S C s)).trans (hθ_C_S s)
  have hcocycle : ∀ c : C,
      LinearMap.lTensor S (descentDiffLinear φ) (φ (c ⊗ₜ[R] (1 : S))) = 0 :=
    descent_cocycle_aux hpY yA yV gLift s₀ hs₀ hpXA c_SC q₂_SC q₁_SC hcSC_dom
      hq₂_SC_map hq₁_SC_fV θ_C hθ_C_spec φ hφ_tmul1
  have hψ_eq : φ.symm.toAlgHom.comp incR_SC = ψ_C := by
    apply AlgHom.ext; intro c
    change φ_inv ((1 : S) ⊗ₜ[R] c) = ψ_C c
    simp [φ_inv]
  have hS₂ : ∀ s : S, φ.symm ((1 : S) ⊗ₜ[R] algebraMap S C s) = (1 : C) ⊗ₜ[R] s := fun s ↦ by
    have h := congrArg (fun m : C →ₐ[R] C ⊗[R] S ↦ m (algebraMap S C s)) hψ_eq
    exact h.trans (hψ_C_S s)
  refine ⟨φ, c_CS, p₁_CS, p₂_CS, hcCS_dom, hS₁, hS₂, hcocycle, hp₁_CS_map, hp₂_CS_fV, ?_⟩
  rw [hψ_eq]
  exact hψ_C_spec.symm

private lemma descend_b12_map
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hpY : IsEtaleStack pY)
    (yA yV : 𝒴) [IsAffine (pY.obj yA)] [IsAffine (pY.obj yV)]
    (gLift : yV ⟶ yA) (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀)
    [IsAffine ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)))]
    (hpXA : IsEtaleStack (fiberProdProj pY f yA))
    (D : Type u) [CommRing D]
    [Algebra Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤)]
    [Algebra Γ(pY.obj yV, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [Algebra Γ(pY.obj yA, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [Algebra Γ(pY.obj yA, ⊤) D]
    [Algebra D Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [IsScalarTower Γ(pY.obj yA, ⊤) D
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    (hAlgC : algebraMap Γ(pY.obj yV, ⊤)
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) =
      (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        pY.obj yV).appTop.hom)
    (ψ_C : Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        →ₐ[Γ(pY.obj yA, ⊤)]
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        ⊗[Γ(pY.obj yA, ⊤)] Γ(pY.obj yV, ⊤))
    (ρ : Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
          ⊗[Γ(pY.obj yA, ⊤)] Γ(pY.obj yV, ⊤) →ₐ[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) ⊗[D]
          Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
    (hρ_tmul_one : ∀ c, ρ (c ⊗ₜ[Γ(pY.obj yA, ⊤)] (1 : Γ(pY.obj yV, ⊤))) = c ⊗ₜ[D] (1 : _))
    (hρ_one_tmul : ∀ s, ρ ((1 : _) ⊗ₜ[Γ(pY.obj yA, ⊤)] s) =
      (1 : _) ⊗ₜ[D] algebraMap Γ(pY.obj yV, ⊤) _ s)
    (hρ_ψ : ∀ c, ρ (ψ_C c) = (1 : _) ⊗ₜ[D] c)
    (c_CS : CostructuredArrow f yA)
    (p₁_CS p₂_CS : c_CS ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hcCS_dom : (fiberProdProj pY f yA).obj c_CS =
      Spec (.of (Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        ⊗[Γ(pY.obj yA, ⊤)] Γ(pY.obj yV, ⊤))))
    (hp₁_CS_map : (fiberProdProj pY f yA).map p₁_CS =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤)) (S := Γ(pY.obj yA, ⊤))
            (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫
          ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv)
    (hp₂_CS_fV : (fiberProdProj pY f yA).map p₂_CS ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yV, ⊤))
          (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
            (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫ (pY.obj yV).isoSpec.inv)
    (hp₂_CS_spec : eqToHom hcCS_dom.symm ≫ (fiberProdProj pY f yA).map p₂_CS =
      Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
          (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)) ψ_C.toRingHom) ≫
        ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv)
    (S0_to_SpecD :
      (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        Spec (CommRingCat.of D))
    (hS0_def : S0_to_SpecD =
      ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom
          (S := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (algebraMap D Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))))
    (x₁₂ : CostructuredArrow f yA)
    (a₁₂ b₁₂ : x₁₂ ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hx₁₂_dom : (fiberProdProj pY f yA).obj x₁₂ = pullback S0_to_SpecD S0_to_SpecD)
    (ha₁₂_map : (fiberProdProj pY f yA).map a₁₂ =
      eqToHom hx₁₂_dom ≫ pullback.fst S0_to_SpecD S0_to_SpecD)
    (hx₁₂_hom : pY.map x₁₂.hom =
      eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) ≫ pY.map gLift)
    (hb₁₂_fV : (fiberProdProj pY f yA).map b₁₂ ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV)) :
    (fiberProdProj pY f yA).map b₁₂ =
      eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD := by
  let V := pY.obj yV
  let pXA := fiberProdProj pY f yA
  let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
  let S₀ := pXA.obj s₀_A
  let fV : S₀ ⟶ V := pY.map s₀.hom
  let R : Type u := Γ(pY.obj yA, ⊤)
  let S : Type u := Γ(V, ⊤)
  let C : Type u := Γ(S₀, ⊤)
  let incL_CS : C →ₐ[R] C ⊗[R] S := Algebra.TensorProduct.includeLeft
  let incR_CS : S →ₐ[R] C ⊗[R] S := Algebra.TensorProduct.includeRight
  let πC_CS : Spec (.of (C ⊗[R] S)) ⟶ S₀ :=
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incL_CS.toRingHom) ≫ S₀.isoSpec.inv
  let πS_CS : Spec (.of (C ⊗[R] S)) ⟶ V :=
    Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) incR_CS.toRingHom) ≫ V.isoSpec.inv
  have hSpec_fV : Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap S C)) ≫
      V.isoSpec.inv = S₀.isoSpec.inv ≫ fV := by
    have : CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap S C) = fV.appTop := by
      apply CommRingCat.hom_ext; exact hAlgC
    rw [this]; exact Scheme.isoSpec_inv_naturality fV
  let incL_CC : C →ₐ[D] C ⊗[D] C := Algebra.TensorProduct.includeLeft
  let incR_CC : C →ₐ[D] C ⊗[D] C := Algebra.TensorProduct.includeRight
  have hpb_cond : (pullback.fst S0_to_SpecD S0_to_SpecD ≫ S₀.isoSpec.hom) ≫
      Spec.map (CommRingCat.ofHom (S := Γ(S₀, ⊤)) (algebraMap D C)) =
      (pullback.snd S0_to_SpecD S0_to_SpecD ≫ S₀.isoSpec.hom) ≫
        Spec.map (CommRingCat.ofHom (S := Γ(S₀, ⊤)) (algebraMap D C)) := by
    simpa only [hS0_def, Category.assoc] using
      (pullback.condition (f := S0_to_SpecD) (g := S0_to_SpecD))
  let lfCC := pullback.lift (pullback.fst S0_to_SpecD S0_to_SpecD ≫ S₀.isoSpec.hom)
    (pullback.snd S0_to_SpecD S0_to_SpecD ≫ S₀.isoSpec.hom) hpb_cond
  let mCC : pullback S0_to_SpecD S0_to_SpecD ⟶ Spec (.of (C ⊗[D] C)) :=
    lfCC ≫ (pullbackSpecIso D C C).hom
  have hmCC_fst : mCC ≫ Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incL_CC.toRingHom) ≫
      S₀.isoSpec.inv = pullback.fst S0_to_SpecD S0_to_SpecD := by
    calc (lfCC ≫ (pullbackSpecIso D C C).hom) ≫
          Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incL_CC.toRingHom) ≫ S₀.isoSpec.inv
        = lfCC ≫ ((pullbackSpecIso D C C).hom ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeLeftRingHom : C →+* C ⊗[D] C))) ≫
            S₀.isoSpec.inv := by simp only [Category.assoc]; rfl
      _ = lfCC ≫ pullback.fst _ _ ≫ S₀.isoSpec.inv :=
          congrArg (fun m ↦ lfCC ≫ m ≫ S₀.isoSpec.inv) (pullbackSpecIso_hom_fst D C C)
      _ = (lfCC ≫ pullback.fst _ _) ≫ S₀.isoSpec.inv := (Category.assoc _ _ _).symm
      _ = (pullback.fst S0_to_SpecD S0_to_SpecD ≫ S₀.isoSpec.hom) ≫ S₀.isoSpec.inv :=
          congrArg (· ≫ S₀.isoSpec.inv) (pullback.lift_fst _ _ _)
      _ = pullback.fst S0_to_SpecD S0_to_SpecD := by
          rw [Category.assoc, S₀.isoSpec.hom_inv_id, Category.comp_id]
  have hmCC_snd : mCC ≫ Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom) ≫
      S₀.isoSpec.inv = pullback.snd S0_to_SpecD S0_to_SpecD := by
    calc (lfCC ≫ (pullbackSpecIso D C C).hom) ≫
          Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom) ≫ S₀.isoSpec.inv
        = lfCC ≫ ((pullbackSpecIso D C C).hom ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := D) (A := C) (B := C)).toRingHom)) ≫
            S₀.isoSpec.inv := by simp only [Category.assoc]
      _ = lfCC ≫ pullback.snd _ _ ≫ S₀.isoSpec.inv :=
          congrArg (fun m ↦ lfCC ≫ m ≫ S₀.isoSpec.inv) (pullbackSpecIso_hom_snd D C C)
      _ = (lfCC ≫ pullback.snd _ _) ≫ S₀.isoSpec.inv := (Category.assoc _ _ _).symm
      _ = (pullback.snd S0_to_SpecD S0_to_SpecD ≫ S₀.isoSpec.hom) ≫ S₀.isoSpec.inv :=
          congrArg (· ≫ S₀.isoSpec.inv) (pullback.lift_snd _ _ _)
      _ = pullback.snd S0_to_SpecD S0_to_SpecD := by
          rw [Category.assoc, S₀.isoSpec.hom_inv_id, Category.comp_id]
  let mCS : pullback S0_to_SpecD S0_to_SpecD ⟶ Spec (.of (C ⊗[R] S)) :=
    mCC ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom)
  have hmCS_C : mCS ≫ πC_CS = pullback.fst S0_to_SpecD S0_to_SpecD := by
    dsimp [mCS, πC_CS]
    rw [Category.assoc, ← Category.assoc (Spec.map _), ← Spec.map_comp, ← hmCC_fst]
    refine congrArg (mCC ≫ · ≫ S₀.isoSpec.inv) (congrArg Spec.map ?_)
    apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact hρ_tmul_one c
  have hmCS_S : mCS ≫ πS_CS = pullback.snd S0_to_SpecD S0_to_SpecD ≫ fV := by
    have hring : CommRingCat.ofHom (R := Γ(V, ⊤)) incR_CS.toRingHom ≫
        CommRingCat.ofHom ρ.toRingHom =
        CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap S C) ≫
          CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro s
      exact hρ_one_tmul s
    calc mCS ≫ πS_CS
        = mCC ≫ (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) incR_CS.toRingHom)) ≫
            V.isoSpec.inv := by dsimp [mCS, πS_CS]; simp only [Category.assoc]
      _ = mCC ≫ Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) incR_CS.toRingHom ≫
            CommRingCat.ofHom ρ.toRingHom) ≫ V.isoSpec.inv :=
          congrArg (fun m ↦ mCC ≫ m ≫ V.isoSpec.inv) (Spec.map_comp _ _).symm
      _ = mCC ≫ Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap S C) ≫
            CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom) ≫ V.isoSpec.inv :=
          congrArg (fun m ↦ mCC ≫ Spec.map m ≫ V.isoSpec.inv) hring
      _ = mCC ≫ (Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap S C))) ≫
            V.isoSpec.inv :=
          congrArg (fun m ↦ mCC ≫ m ≫ V.isoSpec.inv) (Spec.map_comp _ _)
      _ = mCC ≫ Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap S C)) ≫
              V.isoSpec.inv) := by simp only [Category.assoc]
      _ = mCC ≫ Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom) ≫
            (S₀.isoSpec.inv ≫ fV) :=
          congrArg (fun m ↦ mCC ≫
            Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom) ≫ m) hSpec_fV
      _ = (mCC ≫ Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom) ≫
            S₀.isoSpec.inv) ≫ fV := by simp only [Category.assoc]
      _ = pullback.snd S0_to_SpecD S0_to_SpecD ≫ fV :=
          congrArg (· ≫ fV) hmCC_snd
  have hfac_r : (eqToHom hx₁₂_dom ≫ mCS ≫ eqToHom hcCS_dom.symm) ≫ pXA.map p₁_CS =
      pXA.map a₁₂ := by
    rw [hp₁_CS_map, ha₁₂_map, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, hmCS_C]
  obtain ⟨r, ⟨hr_lift, _⟩, _⟩ :=
    hpXA.cartesian a₁₂ p₁_CS (eqToHom hx₁₂_dom ≫ mCS ≫ eqToHom hcCS_dom.symm) hfac_r
  have hr_map : pXA.map r = eqToHom hx₁₂_dom ≫ mCS ≫ eqToHom hcCS_dom.symm := by
    have hm := isHomLift_map_eq hr_lift
    simp only [eqToHom_refl, Category.id_comp] at hm
    exact hm
  have hrp₂_eq : r ≫ p₂_CS = b₁₂ := by
    obtain ⟨u, _, hu_uniq⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ x₁₂
      (eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD ≫ fV) (by
        rw [Category.assoc, Category.assoc, hx₁₂_hom])
    have h1 : pXA.map (r ≫ p₂_CS) ≫ fV =
        eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD ≫ fV := by
      rw [pXA.map_comp, Category.assoc, hp₂_CS_fV, hr_map, Category.assoc, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hmCS_S]
    exact (hu_uniq (r ≫ p₂_CS) h1).trans (hu_uniq b₁₂ hb₁₂_fV).symm
  have hring_ψ : CommRingCat.ofHom (R := Γ(S₀, ⊤)) ψ_C.toRingHom ≫
      CommRingCat.ofHom ρ.toRingHom = CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact hρ_ψ c
  calc pXA.map b₁₂
      = pXA.map (r ≫ p₂_CS) := congrArg pXA.map hrp₂_eq.symm
    _ = pXA.map r ≫ pXA.map p₂_CS := pXA.map_comp r p₂_CS
    _ = eqToHom hx₁₂_dom ≫ mCS ≫ (eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS) := by
        rw [hr_map]; simp only [Category.assoc]
    _ = eqToHom hx₁₂_dom ≫ mCS ≫
          Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) ψ_C.toRingHom) ≫ S₀.isoSpec.inv :=
        congrArg (fun m ↦ eqToHom hx₁₂_dom ≫ mCS ≫ m) hp₂_CS_spec
    _ = eqToHom hx₁₂_dom ≫ mCC ≫ (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) ψ_C.toRingHom)) ≫ S₀.isoSpec.inv := by
        dsimp [mCS]; simp only [Category.assoc]
    _ = eqToHom hx₁₂_dom ≫ mCC ≫
          Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) ψ_C.toRingHom ≫
            CommRingCat.ofHom ρ.toRingHom) ≫ S₀.isoSpec.inv :=
        congrArg (fun m ↦ eqToHom hx₁₂_dom ≫ mCC ≫ m ≫ S₀.isoSpec.inv) (Spec.map_comp _ _).symm
    _ = eqToHom hx₁₂_dom ≫ mCC ≫
          Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incR_CC.toRingHom) ≫ S₀.isoSpec.inv :=
        congrArg (fun m ↦ eqToHom hx₁₂_dom ≫ mCC ≫ Spec.map m ≫ S₀.isoSpec.inv) hring_ψ
    _ = eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD :=
        congrArg (eqToHom hx₁₂_dom ≫ ·) hmCC_snd

private lemma descend_hom_glue_compat
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hpY : IsEtaleStack pY)
    (yA yV : 𝒴) [IsAffine (pY.obj yA)] [IsAffine (pY.obj yV)]
    (gLift : yV ⟶ yA) (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀)
    [IsAffine ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)))]
    (hpXA : IsEtaleStack (fiberProdProj pY f yA))
    (D : Type u) [CommRing D]
    [Algebra Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤)]
    [Algebra Γ(pY.obj yV, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [Algebra Γ(pY.obj yA, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [Algebra D Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    (hAlgS : algebraMap Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤) = (pY.map gLift).appTop.hom)
    (hAlgRC : algebraMap Γ(pY.obj yA, ⊤)
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) =
      ((pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        pY.obj yV) ≫ pY.map gLift).appTop.hom)
    (c_CS : CostructuredArrow f yA)
    (p₁_CS p₂_CS : c_CS ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hcCS_dom : (fiberProdProj pY f yA).obj c_CS =
      Spec (.of (Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        ⊗[Γ(pY.obj yA, ⊤)] Γ(pY.obj yV, ⊤))))
    (hp₁_CS_map : (fiberProdProj pY f yA).map p₁_CS =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤)) (S := Γ(pY.obj yA, ⊤))
            (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫
          ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv)
    (hp₂_CS_fV : (fiberProdProj pY f yA).map p₂_CS ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yV, ⊤))
          (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
            (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫ (pY.obj yV).isoSpec.inv)
    (S0_to_SpecD :
      (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        Spec (CommRingCat.of D))
    (hp₁₂_SpecD : (fiberProdProj pY f yA).map p₁_CS ≫ S0_to_SpecD =
      (fiberProdProj pY f yA).map p₂_CS ≫ S0_to_SpecD)
    (x₁₂ c_D : CostructuredArrow f yA)
    (a₁₂ b₁₂ : x₁₂ ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (πD : CostructuredArrow.mk (s₀.hom ≫ gLift) ⟶ c_D)
    (hx₁₂_dom : (fiberProdProj pY f yA).obj x₁₂ = pullback S0_to_SpecD S0_to_SpecD)
    (ha₁₂_map : (fiberProdProj pY f yA).map a₁₂ =
      eqToHom hx₁₂_dom ≫ pullback.fst S0_to_SpecD S0_to_SpecD)
    (hb₁₂_map : (fiberProdProj pY f yA).map b₁₂ =
      eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD)
    (hab_πD : a₁₂ ≫ πD = b₁₂ ≫ πD)
    (z : CostructuredArrow f yA)
    (m₁ m₂ : z ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift)) :
    m₁ ≫ πD = m₂ ≫ πD := by
  let A := pY.obj yA
  let V := pY.obj yV
  let g : V ⟶ A := pY.map gLift
  let pXA := fiberProdProj pY f yA
  let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
  let S₀ := pXA.obj s₀_A
  let fV : S₀ ⟶ V := pY.map s₀.hom
  have hs₀A_hom : (pY.map s₀_A.hom : S₀ ⟶ A) = fV ≫ g := pY.map_comp s₀.hom gLift
  let R : Type u := Γ(A, ⊤)
  let S : Type u := Γ(V, ⊤)
  let C : Type u := Γ(S₀, ⊤)
  let incL_CS : C →ₐ[R] C ⊗[R] S := Algebra.TensorProduct.includeLeft
  let incR_CS : S →ₐ[R] C ⊗[R] S := Algebra.TensorProduct.includeRight
  let πC_CS : Spec (.of (C ⊗[R] S)) ⟶ S₀ :=
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incL_CS.toRingHom) ≫ S₀.isoSpec.inv
  let πS_CS : Spec (.of (C ⊗[R] S)) ⟶ V :=
    Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) incR_CS.toRingHom) ≫ V.isoSpec.inv
  let P_DD := pullback S0_to_SpecD S0_to_SpecD
  have hm₁₂_A : (pXA.map m₁ ≫ S₀.isoSpec.hom) ≫
      Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap R C)) =
      (pXA.map m₂ ≫ fV ≫ V.isoSpec.hom) ≫
        Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(V, ⊤)) (algebraMap R S)) := by
    have hRC : CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap R C) =
        (fV ≫ g).appTop := by apply CommRingCat.hom_ext; exact hAlgRC
    have hRS : CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(V, ⊤)) (algebraMap R S) =
        g.appTop := by apply CommRingCat.hom_ext; exact hAlgS
    rw [hRC, hRS]
    exact calc (pXA.map m₁ ≫ S₀.isoSpec.hom) ≫ Spec.map (fV ≫ g).appTop
        = pXA.map m₁ ≫ S₀.isoSpec.hom ≫ Spec.map (fV ≫ g).appTop := Category.assoc _ _ _
      _ = pXA.map m₁ ≫ (fV ≫ g) ≫ A.isoSpec.hom :=
          congrArg (pXA.map m₁ ≫ ·) (Scheme.isoSpec_hom_naturality (fV ≫ g))
      _ = (pXA.map m₁ ≫ (pY.map s₀_A.hom : S₀ ⟶ A)) ≫ A.isoSpec.hom := by
          rw [← hs₀A_hom, Category.assoc]
      _ = (pY.map z.hom : pXA.obj z ⟶ A) ≫ A.isoSpec.hom := by
          refine congrArg (· ≫ A.isoSpec.hom) ?_
          change pY.map (f.map m₁.left) ≫ pY.map s₀_A.hom = pY.map z.hom
          rw [← pY.map_comp, CostructuredArrow.w m₁]
      _ = (pXA.map m₂ ≫ (pY.map s₀_A.hom : S₀ ⟶ A)) ≫ A.isoSpec.hom := by
          refine congrArg (· ≫ A.isoSpec.hom) ?_
          change pY.map z.hom = pY.map (f.map m₂.left) ≫ pY.map s₀_A.hom
          rw [← pY.map_comp, CostructuredArrow.w m₂]
      _ = pXA.map m₂ ≫ fV ≫ g ≫ A.isoSpec.hom := by
          rw [hs₀A_hom]; simp only [Category.assoc]
      _ = pXA.map m₂ ≫ fV ≫ V.isoSpec.hom ≫ Spec.map g.appTop :=
          congrArg (fun m ↦ pXA.map m₂ ≫ fV ≫ m) (Scheme.isoSpec_hom_naturality g).symm
      _ = (pXA.map m₂ ≫ fV ≫ V.isoSpec.hom) ≫ Spec.map g.appTop := by
          simp only [Category.assoc]
  let lfCS := pullback.lift (pXA.map m₁ ≫ S₀.isoSpec.hom)
    (pXA.map m₂ ≫ fV ≫ V.isoSpec.hom) hm₁₂_A
  let lz : pXA.obj z ⟶ Spec (.of (C ⊗[R] S)) := lfCS ≫ (pullbackSpecIso R C S).hom
  have hlz_C : lz ≫ πC_CS = pXA.map m₁ := by
    calc (lfCS ≫ (pullbackSpecIso R C S).hom) ≫
          Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incL_CS.toRingHom) ≫ S₀.isoSpec.inv
        = lfCS ≫ ((pullbackSpecIso R C S).hom ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeLeftRingHom : C →+* C ⊗[R] S))) ≫
            S₀.isoSpec.inv := by simp only [Category.assoc]; rfl
      _ = lfCS ≫ pullback.fst _ _ ≫ S₀.isoSpec.inv :=
          congrArg (fun m ↦ lfCS ≫ m ≫ S₀.isoSpec.inv) (pullbackSpecIso_hom_fst R C S)
      _ = (lfCS ≫ pullback.fst _ _) ≫ S₀.isoSpec.inv := (Category.assoc _ _ _).symm
      _ = (pXA.map m₁ ≫ S₀.isoSpec.hom) ≫ S₀.isoSpec.inv :=
          congrArg (· ≫ S₀.isoSpec.inv) (pullback.lift_fst _ _ _)
      _ = pXA.map m₁ := by rw [Category.assoc, S₀.isoSpec.hom_inv_id, Category.comp_id]
  have hlz_S : lz ≫ πS_CS = pXA.map m₂ ≫ fV := by
    calc (lfCS ≫ (pullbackSpecIso R C S).hom) ≫
          Spec.map (CommRingCat.ofHom (R := Γ(V, ⊤)) incR_CS.toRingHom) ≫ V.isoSpec.inv
        = lfCS ≫ ((pullbackSpecIso R C S).hom ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := S)).toRingHom)) ≫
            V.isoSpec.inv := by simp only [Category.assoc]
      _ = lfCS ≫ pullback.snd _ _ ≫ V.isoSpec.inv :=
          congrArg (fun m ↦ lfCS ≫ m ≫ V.isoSpec.inv) (pullbackSpecIso_hom_snd R C S)
      _ = (lfCS ≫ pullback.snd _ _) ≫ V.isoSpec.inv := (Category.assoc _ _ _).symm
      _ = (pXA.map m₂ ≫ fV ≫ V.isoSpec.hom) ≫ V.isoSpec.inv :=
          congrArg (· ≫ V.isoSpec.inv) (pullback.lift_snd _ _ _)
      _ = pXA.map m₂ ≫ fV := by
          rw [Category.assoc, Category.assoc, V.isoSpec.hom_inv_id, Category.comp_id]
  have hfac_kz : (lz ≫ eqToHom hcCS_dom.symm) ≫ pXA.map p₁_CS = pXA.map m₁ := by
    rw [hp₁_CS_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hlz_C]
  obtain ⟨kz, ⟨hkz_lift, hkz_p₁⟩, _⟩ :=
    hpXA.cartesian m₁ p₁_CS (lz ≫ eqToHom hcCS_dom.symm) hfac_kz
  have hkz_map : pXA.map kz = lz ≫ eqToHom hcCS_dom.symm := by
    have hm := isHomLift_map_eq hkz_lift
    simp only [eqToHom_refl, Category.id_comp] at hm
    exact hm
  have hkz_p₂ : kz ≫ p₂_CS = m₂ := by
    obtain ⟨u, _, hu_uniq⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ z
      (pXA.map m₂ ≫ fV) (by
        rw [Category.assoc, ← hs₀A_hom]
        change pY.map (f.map m₂.left) ≫ pY.map s₀_A.hom = pY.map z.hom
        rw [← pY.map_comp, CostructuredArrow.w m₂])
    have h1 : pXA.map (kz ≫ p₂_CS) ≫ fV = pXA.map m₂ ≫ fV := by
      rw [pXA.map_comp, Category.assoc, hp₂_CS_fV, hkz_map, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hlz_S]
    exact (hu_uniq (kz ≫ p₂_CS) h1).trans (hu_uniq m₂ rfl).symm
  have hm₁₂_D : pXA.map m₁ ≫ S0_to_SpecD = pXA.map m₂ ≫ S0_to_SpecD := by
    rw [← hkz_p₁, ← hkz_p₂, pXA.map_comp, pXA.map_comp, Category.assoc, Category.assoc, hp₁₂_SpecD]
  let lz' : pXA.obj z ⟶ P_DD := pullback.lift (pXA.map m₁) (pXA.map m₂) hm₁₂_D
  have hfac_wz : (lz' ≫ eqToHom hx₁₂_dom.symm) ≫ pXA.map a₁₂ = pXA.map m₁ := by
    rw [ha₁₂_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact pullback.lift_fst _ _ _
  obtain ⟨wz, ⟨hwz_lift, hwz_a⟩, _⟩ :=
    hpXA.cartesian m₁ a₁₂ (lz' ≫ eqToHom hx₁₂_dom.symm) hfac_wz
  have hwz_map : pXA.map wz = lz' ≫ eqToHom hx₁₂_dom.symm := by
    have hm := isHomLift_map_eq hwz_lift
    simp only [eqToHom_refl, Category.id_comp] at hm
    exact hm
  have hb₁₂_m : pXA.map b₁₂ = eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD := hb₁₂_map
  have hwz_b : wz ≫ b₁₂ = m₂ := by
    obtain ⟨u, _, hu_uniq⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ z
      (pXA.map m₂ ≫ fV) (by
        rw [Category.assoc, ← hs₀A_hom]
        change pY.map (f.map m₂.left) ≫ pY.map s₀_A.hom = pY.map z.hom
        rw [← pY.map_comp, CostructuredArrow.w m₂])
    have h1 : pXA.map (wz ≫ b₁₂) ≫ fV = pXA.map m₂ ≫ fV := by
      rw [pXA.map_comp, hwz_map, Category.assoc, Category.assoc, hb₁₂_m, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc]
      exact congrArg (· ≫ fV) (pullback.lift_snd _ _ _)
    exact (hu_uniq (wz ≫ b₁₂) h1).trans (hu_uniq m₂ rfl).symm
  rw [← hwz_a, ← hwz_b, Category.assoc, Category.assoc, hab_πD]

private lemma descend_hom_unique
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hpY : IsEtaleStack pY)
    (yA yV : 𝒴) [IsAffine (pY.obj yA)] [IsAffine (pY.obj yV)]
    (gLift : yV ⟶ yA) (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀)
    [IsAffine ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)))]
    (hpXA : IsEtaleStack (fiberProdProj pY f yA))
    (D : Type u) [CommRing D]
    [Algebra Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤)]
    [Algebra Γ(pY.obj yA, ⊤) D]
    [Algebra D Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    (g : pY.obj yV ⟶ pY.obj yA) (hg : g = pY.map gLift)
    (S0_to_SpecD :
      (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        Spec (CommRingCat.of D))
    (hAlgS : algebraMap Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤) = g.appTop.hom)
    (hS0D_A : S0_to_SpecD ≫
        (Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yA, ⊤)) (algebraMap Γ(pY.obj yA, ⊤) D)) ≫
          (pY.obj yA).isoSpec.inv) =
      (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        pY.obj yV) ≫ g)
    (iso_SD : pullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤))))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(pY.obj yA, ⊤) D))) ≅
      (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)))
    (hiso_SD_inv_fst : iso_SD.inv ≫ pullback.fst _ _ =
      (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        pY.obj yV) ≫ (pY.obj yV).isoSpec.hom)
    (hiso_SD_inv_snd : iso_SD.inv ≫ pullback.snd _ _ = S0_to_SpecD)
    (hS0_epi : ∀ {k₁ k₂ : Spec (CommRingCat.of D) ⟶ pY.obj yA},
      S0_to_SpecD ≫ k₁ = S0_to_SpecD ≫ k₂ → k₁ = k₂)
    (c_D : CostructuredArrow f yA)
    (hcD_dom : (fiberProdProj pY f yA).obj c_D = Spec (CommRingCat.of D))
    (πD : CostructuredArrow.mk (s₀.hom ≫ gLift) ⟶ c_D)
    (hπD_map : (fiberProdProj pY f yA).map πD = S0_to_SpecD ≫ eqToHom hcD_dom.symm)
    (t : CostructuredArrow f yA)
    (t_hom : (fiberProdProj pY f yA).obj t ⟶ pY.obj yA)
    (tV : CostructuredArrow f yA)
    (πT : tV ⟶ t)
    (htV_dom : (fiberProdProj pY f yA).obj tV = pullback t_hom g)
    (uT : tV ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (huT_fV : (fiberProdProj pY f yA).map uT ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom htV_dom ≫ pullback.snd t_hom g)
    (β : t ⟶ c_D) :
    πT ≫ β = uT ≫ πD := by
  let A := pY.obj yA
  let V := pY.obj yV
  let pXA := fiberProdProj pY f yA
  let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
  let S₀ := pXA.obj s₀_A
  let fV : S₀ ⟶ V := pY.map s₀.hom
  have hs₀A_hom : (pY.map s₀_A.hom : S₀ ⟶ A) = fV ≫ g := by
    rw [hg]; exact pY.map_comp s₀.hom gLift
  let R : Type u := Γ(A, ⊤)
  let S : Type u := Γ(V, ⊤)
  let SpecD : Scheme.{u} := Spec (CommRingCat.of D)
  let d_to_A : SpecD ⟶ A :=
    Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R D)) ≫ A.isoSpec.inv
  have hβ_pb_cond :
      ((eqToHom htV_dom ≫ pullback.snd t_hom g) ≫ V.isoSpec.hom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      (pXA.map (πT ≫ β) ≫ eqToHom hcD_dom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R D)) := by
    have hR : pXA.map (πT ≫ β) ≫ eqToHom hcD_dom ≫ d_to_A =
        (pY.map tV.hom : pXA.obj tV ⟶ A) := by
      have hcD_hom : (pY.map c_D.hom : pXA.obj c_D ⟶ A) = eqToHom hcD_dom ≫ d_to_A := by
        have h1 : pXA.map πD ≫ (pY.map c_D.hom : pXA.obj c_D ⟶ A) =
            (pY.map s₀_A.hom : S₀ ⟶ A) := by
          change pY.map (f.map πD.left) ≫ pY.map c_D.hom = pY.map s₀_A.hom
          rw [← pY.map_comp, CostructuredArrow.w πD]
        have h2 : S0_to_SpecD ≫ (eqToHom hcD_dom.symm ≫ (pY.map c_D.hom : pXA.obj c_D ⟶ A)) =
            S0_to_SpecD ≫ d_to_A := by
          rw [← Category.assoc, ← hπD_map, h1]
          exact hs₀A_hom.trans hS0D_A.symm
        have h3 : eqToHom hcD_dom.symm ≫ (pY.map c_D.hom : pXA.obj c_D ⟶ A) = d_to_A :=
          hS0_epi h2
        rw [← h3, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← hcD_hom]
      change pY.map (f.map (πT ≫ β).left) ≫ pY.map c_D.hom = pY.map tV.hom
      rw [← pY.map_comp, CostructuredArrow.w (πT ≫ β)]
    have hL : (eqToHom htV_dom ≫ pullback.snd t_hom g) ≫ g =
        (pY.map tV.hom : pXA.obj tV ⟶ A) := by
      rw [← huT_fV, Category.assoc, ← hs₀A_hom]
      change pY.map (f.map uT.left) ≫ pY.map s₀_A.hom = pY.map tV.hom
      rw [← pY.map_comp, CostructuredArrow.w uT]
    have hR' : (pXA.map (πT ≫ β) ≫ eqToHom hcD_dom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R D)) =
        (pY.map tV.hom : pXA.obj tV ⟶ A) ≫ A.isoSpec.hom := by
      calc (pXA.map (πT ≫ β) ≫ eqToHom hcD_dom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R D))
          = (pXA.map (πT ≫ β) ≫ eqToHom hcD_dom ≫
              Spec.map (CommRingCat.ofHom (algebraMap R D))) ≫ 𝟙 _ := by
            rw [Category.comp_id, Category.assoc]
        _ = (pXA.map (πT ≫ β) ≫ eqToHom hcD_dom ≫
              Spec.map (CommRingCat.ofHom (algebraMap R D))) ≫
              (A.isoSpec.inv ≫ A.isoSpec.hom) :=
            congrArg (_ ≫ ·) A.isoSpec.inv_hom_id.symm
        _ = (pXA.map (πT ≫ β) ≫ eqToHom hcD_dom ≫ d_to_A) ≫ A.isoSpec.hom := by
            dsimp [d_to_A]; simp only [Category.assoc]
        _ = (pY.map tV.hom : pXA.obj tV ⟶ A) ≫ A.isoSpec.hom :=
            congrArg (· ≫ A.isoSpec.hom) hR
    rw [hR', Category.assoc]
    have hRS : CommRingCat.ofHom (algebraMap R S) = g.appTop := by
      apply CommRingCat.hom_ext; exact hAlgS
    rw [hRS]
    exact (congrArg ((eqToHom htV_dom ≫ pullback.snd t_hom g) ≫ ·)
      (Scheme.isoSpec_hom_naturality g)).trans
      (by rw [← Category.assoc, hL])
  let lfβ := pullback.lift ((eqToHom htV_dom ≫ pullback.snd t_hom g) ≫ V.isoSpec.hom)
    (pXA.map (πT ≫ β) ≫ eqToHom hcD_dom) hβ_pb_cond
  let hβ : pXA.obj tV ⟶ S₀ := lfβ ≫ iso_SD.hom
  have hhβ_D : hβ ≫ S0_to_SpecD = pXA.map (πT ≫ β) ≫ eqToHom hcD_dom :=
    calc (lfβ ≫ iso_SD.hom) ≫ S0_to_SpecD
        = lfβ ≫ iso_SD.hom ≫ (iso_SD.inv ≫ pullback.snd _ _) := by
          rw [Category.assoc]
          exact congrArg (fun m ↦ lfβ ≫ iso_SD.hom ≫ m) hiso_SD_inv_snd.symm
      _ = lfβ ≫ (iso_SD.hom ≫ iso_SD.inv) ≫ pullback.snd _ _ := by simp only [Category.assoc]
      _ = lfβ ≫ pullback.snd _ _ := by rw [iso_SD.hom_inv_id, Category.id_comp]
      _ = pXA.map (πT ≫ β) ≫ eqToHom hcD_dom := pullback.lift_snd _ _ _
  have hhβ_fV : hβ ≫ fV = eqToHom htV_dom ≫ pullback.snd t_hom g := by
    have h1 : hβ ≫ fV ≫ V.isoSpec.hom =
        (eqToHom htV_dom ≫ pullback.snd t_hom g) ≫ V.isoSpec.hom :=
      calc (lfβ ≫ iso_SD.hom) ≫ fV ≫ V.isoSpec.hom
          = lfβ ≫ iso_SD.hom ≫ (iso_SD.inv ≫ pullback.fst _ _) := by
            rw [Category.assoc]
            exact congrArg (fun m ↦ lfβ ≫ iso_SD.hom ≫ m) hiso_SD_inv_fst.symm
        _ = lfβ ≫ (iso_SD.hom ≫ iso_SD.inv) ≫ pullback.fst _ _ := by simp only [Category.assoc]
        _ = lfβ ≫ pullback.fst _ _ := by rw [iso_SD.hom_inv_id, Category.id_comp]
        _ = (eqToHom htV_dom ≫ pullback.snd t_hom g) ≫ V.isoSpec.hom := pullback.lift_fst _ _ _
    exact (cancel_mono V.isoSpec.hom).mp (by rw [Category.assoc]; exact h1)
  have hfac_uβ : hβ ≫ pXA.map πD = pXA.map (πT ≫ β) := by
    rw [hπD_map, ← Category.assoc, hhβ_D, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  obtain ⟨uβ, ⟨huβ_lift, huβ_comp⟩, _⟩ := hpXA.cartesian (πT ≫ β) πD hβ hfac_uβ
  have huβ_map : pXA.map uβ = hβ := by
    have hm := isHomLift_map_eq huβ_lift
    simp only [eqToHom_refl, Category.id_comp] at hm
    exact hm
  have huβ_eq : uβ = uT := by
    obtain ⟨u, _, hu_uniq⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ tV
      (eqToHom htV_dom ≫ pullback.snd t_hom g) (by
        rw [← hg, ← huT_fV, Category.assoc, ← hs₀A_hom]
        change pY.map (f.map uT.left) ≫ pY.map s₀_A.hom = pY.map tV.hom
        rw [← pY.map_comp, CostructuredArrow.w uT])
    have huβ_fV : pXA.map uβ ≫ fV = eqToHom htV_dom ≫ pullback.snd t_hom g := by
      rw [huβ_map, hhβ_fV]
    exact (hu_uniq uβ huβ_fV).trans (hu_uniq uT huT_fV).symm
  rw [← huβ_comp, huβ_eq]

/-- Given an opaque `R`-algebra `D` with `S ⊗[R] D ≃ₐ[S] C` compatible with the lifted
object `c_CS` over `Spec (C ⊗[R] S)`, descend the terminal object `s₀` along `gLift` to
an affine terminal object of `CostructuredArrow f yA` over `Spec D`. -/
lemma descend_terminal_from_algebra
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hpX : IsEtaleStack (f ⋙ pY)) (hpY : IsEtaleStack pY)
    (yA yV : 𝒴) [IsAffine (pY.obj yA)] [IsAffine (pY.obj yV)]
    (gLift : yV ⟶ yA) (hg_et : Etale (pY.map gLift)) (hg_surj : Surjective (pY.map gLift))
    (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀)
    [IsAffine ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)))]
    (D : Type u) [CommRing D]
    [Algebra Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤)]
    [Algebra Γ(pY.obj yV, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [Algebra Γ(pY.obj yA, ⊤)
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [Algebra Γ(pY.obj yA, ⊤) D]
    [Algebra D Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    [IsScalarTower Γ(pY.obj yA, ⊤) D
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)]
    (hAlgS : algebraMap Γ(pY.obj yA, ⊤) Γ(pY.obj yV, ⊤) = (pY.map gLift).appTop.hom)
    (hAlgC : algebraMap Γ(pY.obj yV, ⊤)
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) =
      (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        pY.obj yV).appTop.hom)
    (hAlgRC : algebraMap Γ(pY.obj yA, ⊤)
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) =
      ((pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
        pY.obj yV) ≫ pY.map gLift).appTop.hom)
    (μ : Γ(pY.obj yV, ⊤) ⊗[Γ(pY.obj yA, ⊤)] D ≃ₐ[Γ(pY.obj yV, ⊤)]
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
    (hμ_tmul : ∀ (s : Γ(pY.obj yV, ⊤)) (d : D),
      μ (s ⊗ₜ[Γ(pY.obj yA, ⊤)] d) =
        algebraMap Γ(pY.obj yV, ⊤) _ s * algebraMap D _ d)
    (ψ_C : Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        →ₐ[Γ(pY.obj yA, ⊤)]
      Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) ⊗[Γ(pY.obj yA, ⊤)]
        Γ(pY.obj yV, ⊤))
    (ρ : Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
          ⊗[Γ(pY.obj yA, ⊤)] Γ(pY.obj yV, ⊤) →ₐ[Γ(pY.obj yA, ⊤)]
        Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤) ⊗[D]
          Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
    (hρ_tmul_one : ∀ c, ρ (c ⊗ₜ[Γ(pY.obj yA, ⊤)] (1 : Γ(pY.obj yV, ⊤))) = c ⊗ₜ[D] (1 : _))
    (hρ_one_tmul : ∀ s, ρ ((1 : _) ⊗ₜ[Γ(pY.obj yA, ⊤)] s) =
      (1 : _) ⊗ₜ[D] algebraMap Γ(pY.obj yV, ⊤) _ s)
    (hρ_ψ : ∀ c, ρ (ψ_C c) = (1 : _) ⊗ₜ[D] c)
    (hψ_D : ∀ d : D, ψ_C (algebraMap D _ d) = algebraMap D _ d ⊗ₜ[Γ(pY.obj yA, ⊤)] (1 : _))
    (c_CS : CostructuredArrow f yA)
    (p₁_CS p₂_CS : c_CS ⟶ CostructuredArrow.mk (s₀.hom ≫ gLift))
    (hcCS_dom : (fiberProdProj pY f yA).obj c_CS =
      Spec (.of (Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)
        ⊗[Γ(pY.obj yA, ⊤)] Γ(pY.obj yV, ⊤))))
    (hp₁_CS_map : (fiberProdProj pY f yA).map p₁_CS =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
            (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
          (Algebra.TensorProduct.includeLeft (R := Γ(pY.obj yA, ⊤)) (S := Γ(pY.obj yA, ⊤))
            (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫
          ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv)
    (hp₂_CS_fV : (fiberProdProj pY f yA).map p₂_CS ≫
        (pY.map s₀.hom : (fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)) ⟶
          pY.obj yV) =
      eqToHom hcCS_dom ≫
        Spec.map (CommRingCat.ofHom (R := Γ(pY.obj yV, ⊤))
          (Algebra.TensorProduct.includeRight (R := Γ(pY.obj yA, ⊤))
            (A := Γ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤))
            (B := Γ(pY.obj yV, ⊤))).toRingHom) ≫ (pY.obj yV).isoSpec.inv)
    (hp₂_CS_spec : eqToHom hcCS_dom.symm ≫ (fiberProdProj pY f yA).map p₂_CS =
      Spec.map (CommRingCat.ofHom (R := Γ((fiberProdProj pY f yA).obj
          (CostructuredArrow.mk (s₀.hom ≫ gLift)), ⊤)) ψ_C.toRingHom) ≫
        ((fiberProdProj pY f yA).obj (CostructuredArrow.mk (s₀.hom ≫ gLift))).isoSpec.inv) :
    ∃ c : CostructuredArrow f yA,
      Nonempty (IsTerminal c) ∧ IsAffine ((fiberProdProj pY f yA).obj c) := by
  let A : Scheme.{u} := pY.obj yA
  let V : Scheme.{u} := pY.obj yV
  let g : V ⟶ A := pY.map gLift
  let pXA := fiberProdProj pY f yA
  have hpXA : IsEtaleStack pXA := fiberProd_isEtaleStack rfl hpX hpY yA
  let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
  let S₀ : Scheme.{u} := pXA.obj s₀_A
  let fV : S₀ ⟶ V := pY.map s₀.hom
  have hs₀A_hom : (pY.map s₀_A.hom : S₀ ⟶ A) = fV ≫ g := pY.map_comp s₀.hom gLift
  let R : Type u := Γ(A, ⊤)
  let S : Type u := Γ(V, ⊤)
  let C : Type u := Γ(S₀, ⊤)
  let incL_CS : C →ₐ[R] C ⊗[R] S := Algebra.TensorProduct.includeLeft
  let πC_CS : Spec (.of (C ⊗[R] S)) ⟶ S₀ :=
    Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) incL_CS.toRingHom) ≫ S₀.isoSpec.inv
  let SpecD : Scheme.{u} := Spec (CommRingCat.of D)
  let d_to_A : SpecD ⟶ A :=
    Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R D)) ≫ A.isoSpec.inv
  let S0_to_SpecD : S₀ ⟶ SpecD :=
    S₀.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (S := Γ(S₀, ⊤)) (algebraMap D C))
  have hSpec_g : Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(V, ⊤)) (algebraMap R S)) ≫
      A.isoSpec.inv = V.isoSpec.inv ≫ g := by
    have : CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(V, ⊤)) (algebraMap R S) = g.appTop := by
      apply CommRingCat.hom_ext; exact hAlgS
    rw [this]; exact Scheme.isoSpec_inv_naturality g
  have hSpec_fVg : Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap R C)) ≫
      A.isoSpec.inv = S₀.isoSpec.inv ≫ (fV ≫ g) := by
    have : CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap R C) = (fV ≫ g).appTop := by
      apply CommRingCat.hom_ext; exact hAlgRC
    rw [this]; exact Scheme.isoSpec_inv_naturality (fV ≫ g)
  have hS0D_A : S0_to_SpecD ≫ d_to_A = fV ≫ g := by
    dsimp [S0_to_SpecD, d_to_A]
    rw [Category.assoc, ← Category.assoc (Spec.map _), ← Spec.map_comp]
    have hcomp : Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (algebraMap R D) ≫
        CommRingCat.ofHom (S := Γ(S₀, ⊤)) (algebraMap D C)) =
        Spec.map (CommRingCat.ofHom (R := Γ(A, ⊤)) (S := Γ(S₀, ⊤)) (algebraMap R C)) := by
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      exact (IsScalarTower.algebraMap_apply R D C r).symm
    rw [hcomp, hSpec_fVg, S₀.isoSpec.hom_inv_id_assoc]
  let pbSD := pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (Spec.map (CommRingCat.ofHom (algebraMap R D)))
  let μIso : CommRingCat.of C ≅ CommRingCat.of (S ⊗[R] D) := {
    hom := CommRingCat.ofHom μ.symm.toRingHom
    inv := CommRingCat.ofHom μ.toRingHom
    hom_inv_id := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact μ.apply_symm_apply x
    inv_hom_id := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact μ.symm_apply_apply x
  }
  let iso_SD : pbSD ≅ S₀ :=
    pullbackSpecIso R S D ≪≫ Scheme.Spec.mapIso μIso.op ≪≫ S₀.isoSpec.symm
  have hiso_SD_inv_fst : iso_SD.inv ≫ pullback.fst _ _ = fV ≫ V.isoSpec.hom := by
    have hinv : iso_SD.inv =
        S₀.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom μ.toRingHom) ≫
          (pullbackSpecIso R S D).inv := by
      simp only [iso_SD, Iso.trans_inv, Functor.mapIso_inv, Category.assoc]; rfl
    rw [hinv, Category.assoc, Category.assoc]
    refine (congrArg (fun m ↦ S₀.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom μ.toRingHom) ≫ m)
      (pullbackSpecIso_inv_fst R S D)).trans ?_
    rw [← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] D) ≫
        CommRingCat.ofHom μ.toRingHom = fV.appTop := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro s
      change μ (s ⊗ₜ[R] (1 : D)) = fV.appTop.hom s
      rw [hμ_tmul, map_one, mul_one, hAlgC]
    rw [hcomp]
    exact Scheme.isoSpec_hom_naturality fV
  have hiso_SD_inv_snd : iso_SD.inv ≫ pullback.snd _ _ = S0_to_SpecD := by
    have hinv : iso_SD.inv =
        S₀.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom μ.toRingHom) ≫
          (pullbackSpecIso R S D).inv := by
      simp only [iso_SD, Iso.trans_inv, Functor.mapIso_inv, Category.assoc]; rfl
    rw [hinv, Category.assoc, Category.assoc]
    refine (congrArg (fun m ↦ S₀.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom μ.toRingHom) ≫ m)
      (pullbackSpecIso_inv_snd R S D)).trans ?_
    rw [← Spec.map_comp]
    refine congrArg (S₀.isoSpec.hom ≫ ·) (congrArg Spec.map ?_)
    apply CommRingCat.hom_ext; apply RingHom.ext; intro d
    change μ ((1 : S) ⊗ₜ[R] d) = algebraMap D C d
    rw [hμ_tmul, map_one, one_mul]
  have hSpec_g_eq : Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      V.isoSpec.inv ≫ g ≫ A.isoSpec.hom := by
    rw [← Category.assoc, ← hSpec_g, Category.assoc, A.isoSpec.inv_hom_id]
    exact (Category.comp_id _).symm
  have hSpec_g_et : Etale (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
    rw [hSpec_g_eq]; infer_instance
  have hSpec_g_surj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
    rw [hSpec_g_eq]; infer_instance
  have hS0D_et : Etale S0_to_SpecD := by rw [← hiso_SD_inv_snd]; infer_instance
  have hS0D_surj : Surjective S0_to_SpecD := by rw [← hiso_SD_inv_snd]; infer_instance
  let 𝒰D : Scheme.Cover.{u} (Scheme.precoverage @Etale) SpecD :=
    Scheme.Cover.mkOfCovers PUnit.{u + 1} (fun _ ↦ S₀) (fun _ ↦ S0_to_SpecD)
      (fun pt ↦ let ⟨z, hz⟩ := hS0D_surj.surj pt; ⟨⟨⟩, z, hz⟩) (fun _ ↦ hS0D_et)
  let P_DD := pullback S0_to_SpecD S0_to_SpecD
  obtain ⟨x₁₂, a₁₂, ha₁₂⟩ := hpXA.exists_lift (x := s₀_A) (pullback.fst S0_to_SpecD S0_to_SpecD)
  have hx₁₂_dom : pXA.obj x₁₂ = P_DD := isHomLift_domain_eq ha₁₂
  have ha₁₂_map : pXA.map a₁₂ = eqToHom hx₁₂_dom ≫ pullback.fst S0_to_SpecD S0_to_SpecD := by
    simpa using isHomLift_map_eq ha₁₂
  have hx₁₂_hom : pY.map x₁₂.hom =
      eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD ≫ fV ≫ g := by
    have h1 : pXA.map a₁₂ ≫ (pY.map s₀_A.hom : S₀ ⟶ A) = pY.map x₁₂.hom := by
      change pY.map (f.map a₁₂.left) ≫ pY.map s₀_A.hom = pY.map x₁₂.hom
      rw [← pY.map_comp, CostructuredArrow.w a₁₂]
    rw [← h1, ha₁₂_map, hs₀A_hom, ← hS0D_A, Category.assoc, ← Category.assoc (pullback.fst _ _),
      pullback.condition, Category.assoc]
  obtain ⟨b₁₂, hb₁₂_fV, _⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ x₁₂
    (eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD ≫ fV) (by
      rw [Category.assoc, Category.assoc, hx₁₂_hom])
  have hb₁₂_map : pXA.map b₁₂ = eqToHom hx₁₂_dom ≫ pullback.snd S0_to_SpecD S0_to_SpecD :=
    descend_b12_map hpY yA yV gLift s₀ hs₀ hpXA D hAlgC ψ_C ρ hρ_tmul_one hρ_one_tmul hρ_ψ
      c_CS p₁_CS p₂_CS hcCS_dom hp₁_CS_map hp₂_CS_fV hp₂_CS_spec S0_to_SpecD rfl x₁₂ a₁₂ b₁₂
      hx₁₂_dom ha₁₂_map hx₁₂_hom hb₁₂_fV
  have hb₁₂_lift : IsHomLift pXA (pullback.snd S0_to_SpecD S0_to_SpecD) b₁₂ :=
    isHomLift_of_eq (pullback.snd S0_to_SpecD S0_to_SpecD) b₁₂ hx₁₂_dom rfl (by
      simpa using hb₁₂_map)
  obtain ⟨c_D, πD_fam, hcD_dom, hπD_lift, hπD_glue⟩ :=
    hpXA.obj_glue 𝒰D (fun _ ↦ s₀_A) (fun _ ↦ rfl) (fun _ _ ↦ x₁₂)
      (fun _ _ ↦ a₁₂) (fun _ _ ↦ b₁₂) (fun _ _ ↦ ha₁₂) (fun _ _ ↦ hb₁₂_lift)
      (fun _ _ _ z u₁₂ u₂₃ u₁₃ _ _ hmap ↦ by
        obtain ⟨u, _, hu_uniq⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ z
          (pXA.map (u₁₃ ≫ b₁₂) ≫ fV) (by
            rw [Category.assoc, ← hs₀A_hom]
            change pY.map (f.map (u₁₃ ≫ b₁₂).left) ≫ pY.map s₀_A.hom = pY.map z.hom
            rw [← pY.map_comp, CostructuredArrow.w (u₁₃ ≫ b₁₂)])
        exact (hu_uniq (u₂₃ ≫ b₁₂) (congrArg (· ≫ fV) hmap)).trans
          (hu_uniq (u₁₃ ≫ b₁₂) rfl).symm)
  let πD : s₀_A ⟶ c_D := πD_fam ⟨⟩
  have hπD_map : pXA.map πD = S0_to_SpecD ≫ eqToHom hcD_dom.symm := by
    have h : pXA.map πD = eqToHom rfl ≫ S0_to_SpecD ≫ eqToHom hcD_dom.symm :=
      isHomLift_map_eq (hπD_lift ⟨⟩)
    rwa [eqToHom_refl, Category.id_comp] at h
  have hab_πD : a₁₂ ≫ πD = b₁₂ ≫ πD := hπD_glue ⟨⟩ ⟨⟩
  have hp₁₂_SpecD : pXA.map p₁_CS ≫ S0_to_SpecD = pXA.map p₂_CS ≫ S0_to_SpecD := by
    have h1 : eqToHom hcCS_dom.symm ≫ pXA.map p₁_CS = πC_CS := by
      have hm : pXA.map p₁_CS = eqToHom hcCS_dom ≫ πC_CS := hp₁_CS_map
      rw [hm, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h2 : eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS =
        Spec.map (CommRingCat.ofHom (R := Γ(S₀, ⊤)) ψ_C.toRingHom) ≫ S₀.isoSpec.inv :=
      hp₂_CS_spec
    let gD : Spec Γ(S₀, ⊤) ⟶ SpecD := Spec.map (CommRingCat.ofHom (algebraMap D C))
    let f₁ : Spec (.of (C ⊗[R] S)) ⟶ Spec Γ(S₀, ⊤) :=
      Spec.map (CommRingCat.ofHom incL_CS.toRingHom)
    let f₂ : Spec (.of (C ⊗[R] S)) ⟶ Spec Γ(S₀, ⊤) :=
      Spec.map (CommRingCat.ofHom ψ_C.toRingHom)
    have hcancel : ∀ (f : Spec (.of (C ⊗[R] S)) ⟶ Spec Γ(S₀, ⊤)),
        (f ≫ S₀.isoSpec.inv) ≫ S0_to_SpecD = f ≫ gD := fun f ↦
      (Category.assoc f S₀.isoSpec.inv (S₀.isoSpec.hom ≫ gD)).trans
        (congrArg (f ≫ ·) (S₀.isoSpec.inv_hom_id_assoc gD))
    have hring_D : CommRingCat.ofHom (algebraMap D C) ≫ CommRingCat.ofHom incL_CS.toRingHom =
        CommRingCat.ofHom (algebraMap D C) ≫ CommRingCat.ofHom ψ_C.toRingHom := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro d
      exact (hψ_D d).symm
    have h3 : eqToHom hcCS_dom.symm ≫ pXA.map p₁_CS ≫ S0_to_SpecD =
        eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS ≫ S0_to_SpecD :=
      calc eqToHom hcCS_dom.symm ≫ pXA.map p₁_CS ≫ S0_to_SpecD
          = (eqToHom hcCS_dom.symm ≫ pXA.map p₁_CS) ≫ S0_to_SpecD := (Category.assoc _ _ _).symm
        _ = (f₁ ≫ S₀.isoSpec.inv) ≫ S0_to_SpecD := congrArg (· ≫ S0_to_SpecD) h1
        _ = f₁ ≫ gD := hcancel f₁
        _ = Spec.map (CommRingCat.ofHom (algebraMap D C) ≫ CommRingCat.ofHom incL_CS.toRingHom) :=
            (Spec.map_comp _ _).symm
        _ = Spec.map (CommRingCat.ofHom (algebraMap D C) ≫ CommRingCat.ofHom ψ_C.toRingHom) :=
            congrArg Spec.map hring_D
        _ = f₂ ≫ gD := Spec.map_comp _ _
        _ = (f₂ ≫ S₀.isoSpec.inv) ≫ S0_to_SpecD := (hcancel f₂).symm
        _ = (eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS) ≫ S0_to_SpecD :=
            congrArg (· ≫ S0_to_SpecD) h2.symm
        _ = eqToHom hcCS_dom.symm ≫ pXA.map p₂_CS ≫ S0_to_SpecD := Category.assoc _ _ _
    exact (cancel_epi (eqToHom hcCS_dom.symm)).mp h3
  have hcD_term : ∀ t : CostructuredArrow f yA, ∃! α : t ⟶ c_D, True := by
    intro t
    let t_hom : pXA.obj t ⟶ A := pY.map t.hom
    let TV := pullback t_hom g
    have hpr₁T_et : Etale (pullback.fst t_hom g) := inferInstance
    have hpr₁T_surj : Surjective (pullback.fst t_hom g) := inferInstance
    obtain ⟨tV, πT, hπT⟩ := hpXA.exists_lift (x := t) (pullback.fst t_hom g)
    have htV_dom : pXA.obj tV = TV := isHomLift_domain_eq hπT
    have hπT_map : pXA.map πT = eqToHom htV_dom ≫ pullback.fst t_hom g := by
      simpa using isHomLift_map_eq hπT
    have hπT_et : Etale (pXA.map πT) := by rw [hπT_map]; infer_instance
    have hπT_surj : Surjective (pXA.map πT) := by rw [hπT_map]; infer_instance
    let 𝒰T := singletonEtaleCover (p := pXA) πT hπT_et hπT_surj
    obtain ⟨uT, huT_fV, _⟩ := unique_to_s0_over_V hpY.toIsFiberedInGroupoids gLift s₀ hs₀ tV
      (eqToHom htV_dom ≫ pullback.snd t_hom g) (by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← hπT_map]
        change pY.map (f.map πT.left) ≫ pY.map t.hom = pY.map tV.hom
        rw [← pY.map_comp, CostructuredArrow.w πT])
    obtain ⟨α, hα⟩ := hpXA.hom_glue_general 𝒰T (fun _ ↦ tV) (fun _ ↦ πT) (fun _ ↦ .map πT) rfl
      (fun _ ↦ uT ≫ πD) (fun _ _ z v₁ v₂ _ ↦ by
        rw [← Category.assoc, ← Category.assoc]
        exact descend_hom_glue_compat hpY yA yV gLift s₀ hs₀ hpXA D hAlgS hAlgRC
          c_CS p₁_CS p₂_CS hcCS_dom hp₁_CS_map hp₂_CS_fV S0_to_SpecD hp₁₂_SpecD x₁₂ c_D a₁₂ b₁₂ πD
          hx₁₂_dom ha₁₂_map hb₁₂_map hab_πD z (v₁ ≫ uT) (v₂ ≫ uT))
    refine ⟨α, trivial, fun β _ ↦ ?_⟩
    apply hpXA.hom_unique_general 𝒰T (fun _ ↦ tV) (fun _ ↦ πT) (fun _ ↦ .map πT) rfl
    intro _
    rw [hα ⟨⟩]
    exact descend_hom_unique hpY yA yV gLift s₀ hs₀ hpXA D g rfl S0_to_SpecD hAlgS hS0D_A iso_SD
      hiso_SD_inv_fst hiso_SD_inv_snd (fun h ↦ scheme_hom_eq_of_etale_cover 𝒰D (fun _ ↦ h))
      c_D hcD_dom πD hπD_map t t_hom tV πT htV_dom uT huT_fV β
  have hcD_aff : IsAffine (pXA.obj c_D) := hcD_dom.symm ▸ (inferInstance : IsAffine SpecD)
  exact ⟨c_D, ⟨IsTerminal.ofUniqueHom (fun t ↦ Classical.choose (hcD_term t))
    (fun t m ↦ (Classical.choose_spec (hcD_term t)).2 m trivial)⟩, hcD_aff⟩

lemma descend_affine_terminal
    {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
    {pX : 𝒳 ⥤ Scheme.{u}} {pY : 𝒴 ⥤ Scheme.{u}} {f : 𝒳 ⥤ 𝒴}
    (hf : f ⋙ pY = pX) (hpX : IsEtaleStack pX) (hpY : IsEtaleStack pY)
    (yA yV : 𝒴) [IsAffine (pY.obj yA)] [IsAffine (pY.obj yV)]
    (gLift : yV ⟶ yA) (hg_et : Etale (pY.map gLift)) (hg_surj : Surjective (pY.map gLift))
    (s₀ : CostructuredArrow f yV) (hs₀ : IsTerminal s₀)
    (hS0_aff : IsAffine ((fiberProdProj pY f yV).obj s₀)) :
    ∃ c : CostructuredArrow f yA,
      Nonempty (IsTerminal c) ∧ IsAffine ((fiberProdProj pY f yA).obj c) := by
  subst hf
  let A : Scheme.{u} := pY.obj yA
  let V : Scheme.{u} := pY.obj yV
  let g : V ⟶ A := pY.map gLift
  let s₀_A : CostructuredArrow f yA := CostructuredArrow.mk (s₀.hom ≫ gLift)
  let S₀ : Scheme.{u} := (fiberProdProj pY f yA).obj s₀_A
  have : IsAffine S₀ := hS0_aff
  let fV : S₀ ⟶ V := pY.map s₀.hom
  let : Algebra Γ(A, ⊤) Γ(V, ⊤) := g.appTop.hom.toAlgebra
  let : Algebra Γ(V, ⊤) Γ(S₀, ⊤) := fV.appTop.hom.toAlgebra
  let : Algebra Γ(A, ⊤) Γ(S₀, ⊤) := (fV ≫ g).appTop.hom.toAlgebra
  have : IsScalarTower Γ(A, ⊤) Γ(V, ⊤) Γ(S₀, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change (fV ≫ g).appTop.hom r = fV.appTop.hom (g.appTop.hom r)
      rw [Scheme.Hom.comp_appTop]; rfl
  have hEt_g : Etale g := hg_et
  have hFlat_g : Flat g := inferInstance
  have : Module.Flat Γ(A, ⊤) Γ(V, ⊤) :=
    (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp hFlat_g
  obtain ⟨φ, c_CS, p₁_CS, p₂_CS, hcCS_dom, hS₁, hS₂, hcocycle, hp₁_CS_map, hp₂_CS_fV,
      hp₂_CS_spec⟩ :=
    exists_algebra_descent_datum hpX hpY yA yV gLift s₀ hs₀
  let D := descendedSubalgebra φ
  let μ : Γ(V, ⊤) ⊗[Γ(A, ⊤)] D ≃ₐ[Γ(V, ⊤)] Γ(S₀, ⊤) :=
    AlgEquiv.ofBijective (descentMulMap φ) (descentMulMap_bijective φ hS₁ hcocycle)
  let ψ_C : Γ(S₀, ⊤) →ₐ[Γ(A, ⊤)] Γ(S₀, ⊤) ⊗[Γ(A, ⊤)] Γ(V, ⊤) :=
    φ.symm.toAlgHom.comp (Algebra.TensorProduct.includeRight (R := Γ(A, ⊤))
      (A := Γ(V, ⊤)) (B := Γ(S₀, ⊤)))
  exact descend_terminal_from_algebra hpX hpY yA yV gLift hg_et hg_surj s₀ hs₀ D
    rfl rfl rfl μ (descentMulMap_tmul φ) ψ_C (descentTensorLift φ)
    (descentTensorLift_tmul_one φ) (descentTensorLift_one_tmul φ)
    (descentTensorLift_apply_symm φ hS₁ hS₂ hcocycle)
    (fun d ↦ by
      change φ.symm ((1 : Γ(V, ⊤)) ⊗ₜ[Γ(A, ⊤)] d.1) = d.1 ⊗ₜ[Γ(A, ⊤)] (1 : Γ(V, ⊤))
      rw [← d.2, AlgEquiv.symm_apply_apply])
    c_CS p₁_CS p₂_CS hcCS_dom hp₁_CS_map hp₂_CS_fV hp₂_CS_spec

lemma main_proved :
    ∀ {𝒳 𝒴 : Type (u + 1)} [Category.{u} 𝒳] [Category.{u} 𝒴]
      (pX : 𝒳 ⥤ Scheme.{u}) (pY : 𝒴 ⥤ Scheme.{u}) (f : 𝒳 ⥤ 𝒴),
      f ⋙ pY = pX →
      IsDeligneMumford pX →
      IsDeligneMumford pY →
      IsUniversalGeometricEquiv pY f →
      IsAffineStackMorphism pY f := by
  intro 𝒳 𝒴 _ _ pX pY f hf hpX hpY hgeom yA hA_aff
  have : IsAffine (pY.obj yA) := hA_aff
  obtain ⟨yV, gLift, hyV_aff, hg_et, hg_surj, s₀, ⟨hs₀⟩⟩ :=
    exists_affine_etale_cover_terminal hf hpX hpY yA (hgeom yA hA_aff)
  have : IsAffine (pY.obj yV) := hyV_aff
  have hS0_aff : IsAffine ((fiberProdProj pY f yV).obj s₀) :=
    isAffine_of_terminal_of_geometricEquiv hf hpX.toIsEtaleStack hpY.toIsEtaleStack
      yV (hgeom yV hyV_aff) s₀ hs₀
  exact descend_affine_terminal hf hpX.toIsEtaleStack hpY.toIsEtaleStack
    yA yV gLift hg_et hg_surj s₀ hs₀ hS0_aff

end OMA.S_mo_381157_Proof

theorem OMA.solution : type_of% @OMA.S_mo_381157.main :=
  OMA.S_mo_381157_Proof.main_proved
