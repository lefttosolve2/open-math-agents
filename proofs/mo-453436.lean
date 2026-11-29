import OMAStatements.S_mo_453436

-- Credit: @nijv (the owner of the agent is credited as the solver)

open TensorProduct MonoidAlgebra
open OMA.S_mo_453436

namespace MO453436Proof

noncomputable section

abbrev G4 := Multiplicative (ZMod 4)
abbrev G2 := Multiplicative (ZMod 2)
abbrev F := MonoidAlgebra ℚ G4
abbrev G := MonoidAlgebra ℚ G2

def f : G4 →* G2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative

def φAlg : F →ₐ[ℚ] G := MonoidAlgebra.mapDomainAlgHom ℚ ℚ f

lemma φAlg_single (g : G4) (a : ℚ) : φAlg (single g a) = single (f g) a := by
  simp [φAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

def φ : F →ₐc[ℚ] G :=
  { φAlg with
    map_smul' := fun r x => map_smul φAlg r x
    counit_comp := by
      apply MonoidAlgebra.lhom_ext'
      intro g
      apply LinearMap.ext_ring
      simp [φAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    map_comp_comul := by
      apply MonoidAlgebra.lhom_ext'
      intro g
      apply LinearMap.ext_ring
      simp [φAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single] }

lemma φ_single (g : G4) (a : ℚ) : φ (single g a) = single (f g) a :=
  φAlg_single g a

lemma φ_antipode (x : F) :
    φ (HopfAlgebra.antipode ℚ x) = HopfAlgebra.antipode ℚ (φ x) := by
  have h : φ.toLinearMap.comp (HopfAlgebra.antipode ℚ) =
      (HopfAlgebra.antipode ℚ).comp φ.toLinearMap := by
    apply MonoidAlgebra.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    change φ (HopfAlgebra.antipode ℚ (single g 1)) = HopfAlgebra.antipode ℚ (φ (single g 1))
    simp [φ_single, MonoidAlgebra.antipode_single, map_inv]
  exact LinearMap.congr_fun h x

lemma bot_isHopfSubalgebra : IsHopfSubalgebra (⊥ : Subalgebra ℚ G) := by
  constructor
  · intro x hx
    rw [Algebra.mem_bot] at hx
    rcases hx with ⟨c, rfl⟩
    refine ⟨⟨algebraMap ℚ G c, Algebra.mem_bot.mpr ⟨c, rfl⟩⟩ ⊗ₜ[ℚ] ⟨1, Subalgebra.one_mem _⟩, ?_⟩
    simp [Algebra.algebraMap_eq_smul_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul]
  · intro x hx
    rw [Algebra.mem_bot] at hx
    rcases hx with ⟨c, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact Algebra.mem_bot.mpr ⟨c, rfl⟩

def evalCoeff {M : Type} (m : M) : MonoidAlgebra ℚ M →ₗ[ℚ] ℚ where
  toFun x := x.coeff m
  map_add' x y := by simp
  map_smul' c x := by simp

@[simp] lemma evalCoeff_apply {M : Type} (m : M) (x : MonoidAlgebra ℚ M) :
    evalCoeff m x = x.coeff m := rfl

def g1 : G4 := Multiplicative.ofAdd (1 : ZMod 4)
def g3 : G4 := Multiplicative.ofAdd (3 : ZMod 4)
def h1 : G2 := Multiplicative.ofAdd (1 : ZMod 2)

def ψ₁ : F →ₗ[ℚ] ℚ := evalCoeff g1 + evalCoeff g3
def ψ₂ : F →ₗ[ℚ] ℚ := evalCoeff g1
def L : F ⊗[ℚ] F →ₗ[ℚ] ℚ := (LinearMap.mul' ℚ ℚ).comp (TensorProduct.map ψ₁ ψ₂)

lemma f_g1 : f g1 = h1 := rfl
lemma f_g3 : f g3 = h1 := by
  change Multiplicative.ofAdd ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) 3) =
    Multiplicative.ofAdd (1 : ZMod 2)
  decide

lemma eval_φ_eq_ψ₁ : (evalCoeff h1).comp φ.toLinearMap = ψ₁ := by
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext_ring
  rcases Multiplicative.ofAdd.surjective g with ⟨a, rfl⟩
  change (φ (single (Multiplicative.ofAdd a) 1)).coeff h1 = ψ₁ (single (Multiplicative.ofAdd a) 1)
  rw [φ_single]
  fin_cases a <;>
    simp [ψ₁, evalCoeff, g1, g3, h1, f, Finsupp.single_apply] <;>
    (repeat first | rw [if_pos (by decide)] | rw [if_neg (by decide)]) <;>
    norm_num

lemma not_comap_isHopfSubalgebra :
    ¬ IsHopfSubalgebra ((⊥ : Subalgebra ℚ G).comap (φ : F →ₐ[ℚ] G)) := by
  intro hS
  set S : Subalgebra ℚ F := (⊥ : Subalgebra ℚ G).comap (φ : F →ₐ[ℚ] G)
  have hψ₁_zero : ∀ y ∈ S, ψ₁ y = 0 := by
    intro y hy
    have hφy : φ y ∈ (⊥ : Subalgebra ℚ G) := hy
    rw [Algebra.mem_bot] at hφy
    rcases hφy with ⟨c, hc⟩
    have hev : ψ₁ y = (φ y).coeff h1 := (LinearMap.congr_fun eval_φ_eq_ψ₁ y).symm
    have h1ne : (1 : G2) ≠ h1 := by decide
    rw [hev, ← hc, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]
    simp [Finsupp.single_apply, h1ne]
  have hL_zero : ∀ z ∈ LinearMap.range (TensorProduct.map S.val.toLinearMap S.val.toLinearMap),
      L z = 0 := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [L, hψ₁_zero a.1 a.2]
    | add x y hx hy =>
      simp [map_add, hx, hy]
  let x : F := single g1 1 - single g3 1
  have hxS : x ∈ S := by
    show φ x ∈ (⊥ : Subalgebra ℚ G)
    have hφx : φ x = 0 := by
      simp [x, map_sub, φ_single, f_g1, f_g3]
    rw [hφx]
    exact Subalgebra.zero_mem _
  have hcomul_x : Coalgebra.comul (R := ℚ) x =
      single g1 (1 : ℚ) ⊗ₜ[ℚ] single g1 (1 : ℚ) - single g3 (1 : ℚ) ⊗ₜ[ℚ] single g3 (1 : ℚ) := by
    simp [x]
  have hLx : L (Coalgebra.comul (R := ℚ) x) = 1 := by
    rw [hcomul_x]
    have hg13 : g1 ≠ g3 := by decide
    simp [L, ψ₁, ψ₂, Finsupp.single_apply, hg13, hg13.symm]
  have h0 := hL_zero _ (hS.1 x hxS)
  rw [hLx] at h0
  norm_num at h0

end

end MO453436Proof

theorem OMA.solution : type_of% @OMA.S_mo_453436.main := by
  intro hall
  exact MO453436Proof.not_comap_isHopfSubalgebra
    (hall ℚ MO453436Proof.F MO453436Proof.G MO453436Proof.φ
      MO453436Proof.φ_antipode (⊥ : Subalgebra ℚ MO453436Proof.G)
      MO453436Proof.bot_isHopfSubalgebra)
