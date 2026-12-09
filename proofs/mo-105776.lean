import OMAStatements.S_mo_105776

open OMA.S_mo_105776
open CategoryTheory MonoidalCategory MonoidalClosed

/-- the free Z/2-set -/
def A0 : ZSet where
  obj _ := G2
  map g := ↾fun x => (show G2 from g) * x
  map_id _ := by
    ext x
    exact one_mul x
  map_comp f g := by
    ext x
    exact mul_assoc (show G2 from g) (show G2 from f) x

def hh : G2 := Multiplicative.ofAdd 1

def alpha (A : ZSet) : A ⟶ A where
  app _ := A.map (show SingleObj.star G2 ⟶ SingleObj.star G2 from hh)
  naturality X Y f := by
    dsimp
    rw [← A.map_comp, ← A.map_comp]
    congr 1
    show hh * (show G2 from f) = (show G2 from f) * hh
    exact mul_comm _ _

lemma alpha_nat {A A' : ZSet} (f : A ⟶ A') : alpha A ≫ f = f ≫ alpha A' := by
  refine NatTrans.ext (funext fun x => ?_)
  exact (f.naturality (show SingleObj.star G2 ⟶ SingleObj.star G2 from hh))

def sndN : A0 ⊗ A0 ⟶ A0 where
  app _ := ↾fun p => p.2
  naturality _ _ _ := rfl

lemma hh_ne : hh ≠ (1 : G2) := by decide

lemma part1 : ∃ (B B' : ZSet) (η : ∀ A : ZSet, (ihom A).obj B ⟶ (ihom A).obj B'),
      (∀ {A A' : ZSet} (f : A ⟶ A'), (pre f).app B ≫ η A = η A' ≫ (pre f).app B') ∧
        ¬ ∃ g : B ⟶ B', ∀ A : ZSet, η A = (ihom A).map g := by
  refine ⟨A0, A0, fun A => (pre (alpha A)).app A0, ?_, ?_⟩
  · intro A A' f
    have h1 : (pre f).app A0 ≫ (pre (alpha A)).app A0 = (pre (alpha A ≫ f)).app A0 := by
      rw [pre_map]; rfl
    have h2 : (pre (alpha A')).app A0 ≫ (pre f).app A0 = (pre (f ≫ alpha A')).app A0 := by
      rw [pre_map]; rfl
    rw [h1, h2, alpha_nat]
  · rintro ⟨g, hg⟩
    have key : ∀ (A' Z : ZSet) (φ : A' ⊗ Z ⟶ A0), alpha A' ▷ Z ≫ φ = φ ≫ g := by
      intro A' Z φ
      have h := congrArg (fun t => curry φ ≫ t) (hg A')
      simp only [curry_pre_app, ← curry_natural_right] at h
      exact curry_injective h
    have hg0 : g = alpha A0 := by
      have h := key A0 (𝟙_ ZSet) (ρ_ A0).hom
      rw [rightUnitor_naturality] at h
      exact ((cancel_epi _).1 h).symm
    have h := key A0 A0 sndN
    rw [hg0] at h
    have h2 : (1 : G2) = hh * 1 :=
      congr_fun (congr_arg (fun t => t.hom) (congr_app h (SingleObj.star G2))) ((1 : G2), (1 : G2))
    rw [mul_one] at h2
    exact hh_ne h2.symm

lemma alpha_ne : alpha A0 ≠ 𝟙 A0 := by
  intro h
  have h2 : hh * (1 : G2) = 1 := congr_fun (congr_arg (fun t => t.hom) (congr_app h (SingleObj.star G2))) (show A0.obj (SingleObj.star G2) from (1 : G2))
  rw [mul_one] at h2
  exact hh_ne h2

def tau : tensorLeft (𝟙_ ZSet) ⟶ tensorLeft (𝟙_ ZSet) where
  app X := (λ_ X).hom ≫ alpha X ≫ (λ_ X).inv
  naturality X Y f := by
    show 𝟙_ ZSet ◁ f ≫ (λ_ Y).hom ≫ alpha Y ≫ (λ_ Y).inv = (λ_ X).hom ≫ alpha X ≫ (λ_ X).inv ≫ 𝟙_ ZSet ◁ f
    rw [leftUnitor_naturality_assoc, ← Category.assoc f, ← alpha_nat f]
    simp only [Category.assoc]
    rw [leftUnitor_inv_naturality]

lemma part2 : ∃ (A A' : ZSet) (θ : ihom A ⟶ ihom A'), ¬ ∃ f : A' ⟶ A, θ = pre f := by
  refine ⟨𝟙_ ZSet, 𝟙_ ZSet,
    conjugateEquiv (ihom.adjunction (𝟙_ ZSet)) (ihom.adjunction (𝟙_ ZSet)) tau, ?_⟩
  rintro ⟨f, hf⟩
  have hf1 : f = 𝟙 _ := Subsingleton.elim _ _
  subst hf1
  rw [pre_id] at hf
  have h3 : tau = 𝟙 _ := by
    apply (conjugateEquiv (ihom.adjunction (𝟙_ ZSet)) (ihom.adjunction (𝟙_ ZSet))).injective
    rw [hf]
    exact (conjugateEquiv_id _).symm
  have h4 := congr_app h3 A0
  apply alpha_ne
  have h5 : (λ_ A0).hom ≫ alpha A0 ≫ (λ_ A0).inv = 𝟙 _ := h4
  have h6 := congrArg (fun t => (λ_ A0).inv ≫ t ≫ (λ_ A0).hom) h5
  simpa using h6

theorem OMA.solution : type_of% @OMA.S_mo_105776.main := ⟨part1, part2⟩
