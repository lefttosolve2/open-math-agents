import OMAStatements.S_mo_363696
import Mathlib

namespace OMA.B363696

open CategoryTheory CategoryTheory.Limits

def Pr : ObjectProperty (ModuleCat.{0} ℚ) :=
  fun M => Module.Finite ℚ M ∧ Module.finrank ℚ M ≠ 1

abbrev Cat := Pr.FullSubcategory

def prodObj (X Y : Cat) : Cat :=
  ⟨ModuleCat.of ℚ (X.obj × Y.obj), by
    haveI := X.2.1
    haveI := Y.2.1
    refine ⟨inferInstance, ?_⟩
    show Module.finrank ℚ (X.obj × Y.obj) ≠ 1
    rw [Module.finrank_prod]
    have h1 := X.2.2
    have h2 := Y.2.2
    omega⟩

def bicone (X Y : Cat) : BinaryBicone X Y where
  pt := prodObj X Y
  fst := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.fst ℚ X.obj Y.obj))
  snd := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.snd ℚ X.obj Y.obj))
  inl := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inl ℚ X.obj Y.obj))
  inr := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inr ℚ X.obj Y.obj))
  inl_fst := by ext x; rfl
  inl_snd := by ext x; rfl
  inr_fst := by ext x; rfl
  inr_snd := by ext x; rfl

theorem total (X Y : Cat) :
    (bicone X Y).fst ≫ (bicone X Y).inl + (bicone X Y).snd ≫ (bicone X Y).inr =
      𝟙 (bicone X Y).pt := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show ((x.1 + 0, 0 + x.2) : X.obj × Y.obj) = x
  rw [add_zero, zero_add]
  exact Prod.mk.eta

theorem hasBinBip : HasBinaryBiproducts Cat :=
  ⟨fun X Y => hasBinaryBiproduct_of_total (bicone X Y) (total X Y)⟩

theorem containsZero : Pr.ContainsZero :=
  ⟨⟨ModuleCat.of ℚ PUnit, ModuleCat.isZero_of_subsingleton _, inferInstance, by
    show Module.finrank ℚ PUnit ≠ 1
    rw [Module.finrank_zero_of_subsingleton]
    omega⟩⟩

theorem hasFinBip : HasFiniteBiproducts Cat := by
  haveI := hasBinBip
  haveI := containsZero
  haveI : HasFiniteProducts Cat := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

abbrev V3 := (ℚ × ℚ) × ℚ

def Xo : Cat := ⟨ModuleCat.of ℚ V3, inferInstance, by
  show Module.finrank ℚ V3 ≠ 1
  simp [Module.finrank_prod]⟩

def Io : Cat := ⟨ModuleCat.of ℚ (ℚ × ℚ), inferInstance, by
  show Module.finrank ℚ (ℚ × ℚ) ≠ 1
  simp [Module.finrank_prod]⟩

def eo : Xo ⟶ Xo :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inl ℚ (ℚ × ℚ) ℚ ∘ₗ LinearMap.fst ℚ (ℚ × ℚ) ℚ))

def ro : Xo ⟶ Io := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.fst ℚ (ℚ × ℚ) ℚ))

def io : Io ⟶ Xo := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inl ℚ (ℚ × ℚ) ℚ))

theorem no_split (K : Cat) (s : K ⟶ Xo) (p : Xo ⟶ K) (h1 : s ≫ p = 𝟙 K)
    (h2 : p ≫ s + eo = 𝟙 Xo) : False := by
  set S : K.obj →ₗ[ℚ] V3 := s.hom.hom
  set P : V3 →ₗ[ℚ] K.obj := p.hom.hom
  have hPS : ∀ k, P (S k) = k := fun k => by
    have := congrArg (fun f : K ⟶ K => f.hom.hom k) h1
    exact this
  have hSP : ∀ v : V3, S (P v) + ((v.1, 0) : V3) = v := fun v => by
    have := congrArg (fun f : Xo ⟶ Xo => f.hom.hom v) h2
    exact this
  have hSP' : ∀ v : V3, S (P v) = ((0, 0), v.2) := fun v => by
    have h := hSP v
    have h' : S (P v) = v - ((v.1, 0) : V3) := eq_sub_of_add_eq h
    rw [h']
    ext <;> simp
  have := K.2.1
  let φ : K.obj →ₗ[ℚ] ℚ := LinearMap.snd ℚ (ℚ × ℚ) ℚ ∘ₗ S
  let ψ : ℚ →ₗ[ℚ] K.obj := P ∘ₗ LinearMap.inr ℚ (ℚ × ℚ) ℚ
  have e : K.obj ≃ₗ[ℚ] ℚ := LinearEquiv.ofLinear φ ψ
    (by
      apply LinearMap.ext
      intro c
      show (S (P ((0, 0), c))).2 = c
      rw [hSP'])
    (by
      apply LinearMap.ext
      intro k
      show P ((0, 0), (S k).2) = k
      have : ((0, 0), (S k).2) = S k := by
        conv_rhs => rw [← hPS k]
        rw [hSP']
      rw [this, hPS])
  have := K.2.2
  apply this
  rw [e.finrank_eq, Module.finrank_self]

end OMA.B363696

open CategoryTheory CategoryTheory.Limits OMA.B363696 in
theorem OMA.solution : type_of% @OMA.S_mo_363696.main := by
  refine ⟨OMA.B363696.Cat, inferInstance, inferInstance, hasFinBip, Xo, eo, ?_, ⟨Io, ro, io, ?_, ?_⟩, ?_⟩
  · ext x
    rfl
  · ext x
    · rfl
  · rfl
  · rintro ⟨K, s, p, h1, h2⟩
    exact no_split K s p h1 h2
