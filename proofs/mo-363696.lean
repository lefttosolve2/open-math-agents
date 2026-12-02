import OMAStatements.S_mo_363696
import Mathlib

namespace OMA.W267c

open CategoryTheory CategoryTheory.Limits

def Pr : ObjectProperty (ModuleCat.{0} ℚ) := fun M => IsZero M ∨ ¬ Module.Finite ℚ M

lemma closed (J : Type) [Finite J] : Pr.IsClosedUnderLimitsOfShape (Discrete J) where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    by_cases h : ∀ j, IsZero (p.diag.obj j)
    · left
      rw [IsZero.iff_id_eq_zero]
      apply p.isLimit.hom_ext
      intro j
      exact (h j).eq_of_tgt _ _
    · right
      push Not at h
      obtain ⟨j, hj⟩ := h
      have hj' : ¬ Module.Finite ℚ (p.diag.obj j) := (p.prop_diag_obj j).resolve_left hj
      intro hfin
      apply hj'
      classical
      have : Module.Finite ℚ (((Functor.const (Discrete J)).obj X).obj j) := hfin
      let c : Cone p.diag :=
        { pt := p.diag.obj j
          π := Discrete.natTrans (fun k => if h : k = j then eqToHom (by subst h; rfl) else 0) }
      let sec := p.isLimit.lift c
      have hsec : sec ≫ p.π.app j = 𝟙 _ := by
        have := p.isLimit.fac c j
        simpa [c, sec] using this
      refine Module.Finite.of_surjective (p.π.app j).hom ?_
      intro y
      refine ⟨sec.hom y, ?_⟩
      have := congrArg (fun f => f.hom y) hsec
      simpa using this

instance : Pr.IsClosedUnderFiniteProducts := ⟨fun J _ => closed J⟩

abbrev Cat := Pr.FullSubcategory

def shR (g : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => g n

def Imap : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun := shR
  map_add' f g := by funext n; cases n <;> simp [shR]
  map_smul' c f := by funext n; cases n <;> simp [shR]

def Rmap : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma notfin : ¬ Module.Finite ℚ (ℕ → ℚ) := by
  intro h
  have : Module.Finite ℚ (ℕ →₀ ℚ) :=
    Module.Finite.of_injective (Finsupp.lcoeFun : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ → ℚ)) DFunLike.coe_injective
  exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ)) this

abbrev X0 : Cat := ⟨ModuleCat.of ℚ (ℕ → ℚ), Or.inr notfin⟩

def rr : X0 ⟶ X0 := ObjectProperty.homMk (ModuleCat.ofHom Rmap)
def ii : X0 ⟶ X0 := ObjectProperty.homMk (ModuleCat.ofHom Imap)

lemma ii_rr : ii ≫ rr = 𝟙 X0 := by
  apply ObjectProperty.hom_ext
  ext x n
  rfl

end OMA.W267c

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_363696.main := by
  refine ⟨OMA.W267c.Cat, inferInstance, inferInstance,
    HasFiniteBiproducts.of_hasFiniteProducts, OMA.W267c.X0, OMA.W267c.rr ≫ OMA.W267c.ii,
    ?_, ⟨OMA.W267c.X0, OMA.W267c.rr, OMA.W267c.ii, OMA.W267c.ii_rr, rfl⟩, ?_⟩
  · rw [Category.assoc, ← Category.assoc OMA.W267c.ii, OMA.W267c.ii_rr, Category.id_comp]
  · rintro ⟨K, s0, p0, hsp, hps⟩
    let s : K.obj →ₗ[ℚ] (ℕ → ℚ) := s0.hom.hom
    let p : (ℕ → ℚ) →ₗ[ℚ] K.obj := p0.hom.hom
    have h1 : ∀ k, p (s k) = k := fun k => by
      have := congrArg (fun f => f.hom.hom k) hsp
      simpa using this
    have h2 : ∀ x : ℕ → ℚ, s (p x) + OMA.W267c.Imap (OMA.W267c.Rmap x) = x :=
      fun x => by
        have := congrArg (fun f => f.hom.hom x) hps
        exact this
    rcases K.2 with hK | hK
    · have hsub : Subsingleton K.obj := ModuleCat.isZero_iff_subsingleton.mp hK
      have := congrFun (h2 (fun _ => 1)) 0
      have hz : p (fun _ => (1 : ℚ)) = 0 := Subsingleton.elim _ _
      rw [hz, map_zero] at this
      simp [OMA.W267c.Imap, OMA.W267c.shR] at this
    · apply hK
      let δ : ℕ → ℚ := fun n => if n = 0 then 1 else 0
      refine Module.Finite.of_surjective (LinearMap.toSpanSingleton ℚ K.obj (p δ)) ?_
      intro k
      refine ⟨s k 0, ?_⟩
      set x := s k with hx
      have e1 : p (OMA.W267c.Imap (OMA.W267c.Rmap x)) = 0 := by
        have := congrArg p (h2 x)
        rw [map_add, h1] at this
        simpa using this
      have e2 : x = x 0 • δ + OMA.W267c.Imap (OMA.W267c.Rmap x) := by
        funext n
        cases n <;> simp [δ, OMA.W267c.Imap, OMA.W267c.Rmap, OMA.W267c.shR]
      have e3 : p x = x 0 • p δ := by
        conv_lhs => rw [e2]
        rw [map_add, map_smul, e1, add_zero]
      rw [LinearMap.toSpanSingleton_apply, ← e3, hx, h1]
