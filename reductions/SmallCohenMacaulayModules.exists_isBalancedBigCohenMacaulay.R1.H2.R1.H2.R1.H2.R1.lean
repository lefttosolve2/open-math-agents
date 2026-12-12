import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1
import Mathlib

-- Andre's Perfectoid Conductor Denominator Clearing over W(k)[[X_0, ..., X_{m-1}]]: 4-stage reduction
-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.{PerfectoidTower,AndreLemma,MonicSplitting,MixedSplitting,MixedConductor})
-- Credit: @Oceanswave

/-!
# Andre's Perfectoid Conductor Denominator Clearing: 4-Stage Reduction

We decompose `OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1.H2`
into four independent stages using purely Mathlib types, representing each integral perfectoid
algebra directly as a distinguished Witt quotient `WittVector p S ⧸ Ideal.span {ξ}` over a
perfect characteristic-`p` ring `S`:

1. `H1`: Primitive element and `p`-regular conductor for a module-finite injective domain
   extension `A = W(k)[[X_0, ..., X_{m-1}]] ->+* R_1`.
2. `H2`: Existence of a `p`-completely faithfully flat distinguished Witt quotient `W(S_0) / (ξ_0)`
   over `A = W(k)[[X_0, ..., X_{m-1}]]`.
3. `H3`: Andre's Lemma and monic polynomial splitting for distinguished Witt quotients:
   extracting both a Teichmuller tilt `g_tilt : S` of `g'` and a root `α` of a monic polynomial `F`
   in a `p`-completely faithfully flat extension `W(S) / (W(ι_S) ξ_0)`.
4. `H4`: Fraction tower, perfectoid integral-closure bound, conductor denominator clearing, and
   weak regularity of `(p, X_0, ..., X_{m-1})` on `B_0 = W(S) / (ξ)`.
-/

namespace OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1_H2_R1

open Ideal

private lemma faithfullyFlat_of_ringEquiv {R R' S S' : Type} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S']
    (eR : R ≃+* R') (eS : S ≃+* S')
    (hcomm : ∀ r : R, eS (algebraMap R S r) = algebraMap R' S' (eR r))
    (hff : Module.FaithfullyFlat R S) :
    Module.FaithfullyFlat R' S' := by
  let _ : Algebra R S' := (eS.toRingHom.comp (algebraMap R S)).toAlgebra
  have hflat_R : Module.Flat R S' := by
    let eLin : S ≃ₗ[R] S' :=
      { eS with
        map_smul' := fun r s ↦ by
          rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
          exact map_mul eS _ _ }
    exact Module.Flat.of_linearEquiv eLin.symm
  have hflat_R' : Module.Flat R' S' := by
    refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
    have hrx' : ∑ i : Fin l, (eR.symm (r i)) • x i = 0 := by
      have hsmul : ∀ i, (eR.symm (r i)) • x i = r i • x i := fun i ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        congr 1
        change eS (algebraMap R S (eR.symm (r i))) = algebraMap R' S' (r i)
        rw [hcomm, eR.apply_symm_apply]
      simpa only [hsmul] using hrx
    obtain ⟨m, a, z, hxz, hraz⟩ := (Module.Flat.iff_forall_isTrivialRelation.mp hflat_R) hrx'
    refine ⟨m, fun i j ↦ eR (a i j), z, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hxz i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      congr 1
      change eS (algebraMap R S (a i j)) = algebraMap R' S' (eR (a i j))
      exact hcomm (a i j)
    · apply eR.symm.injective
      rw [map_sum, map_zero]
      simpa only [map_mul, eR.symm_apply_apply] using hraz j
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R' S').mpr
    ⟨hflat_R', fun I' hI' hI'T ↦ ?_⟩
  let I : Ideal R := I'.map eR.symm.toRingHom
  have hI_ne : I ≠ ⊤ := fun htop ↦ hI' <| by
    rw [Ideal.eq_top_iff_one] at htop ⊢
    obtain ⟨x, hxI', hx1⟩ := (Ideal.mem_map_iff_of_surjective _ eR.symm.surjective).mp htop
    have hx1' : x = 1 := eR.symm.injective (hx1.trans (map_one eR.symm).symm)
    rwa [← hx1']
  have h1' : (1 : S') ∈ I' • (⊤ : Submodule R' S') := by rw [hI'T]; trivial
  have h1S : (1 : S) ∈ I • (⊤ : Submodule R S) := by
    have hmap : eS.symm 1 ∈ I • (⊤ : Submodule R S) := by
      refine Submodule.smul_induction_on (p := fun z ↦ eS.symm z ∈ I • (⊤ : Submodule R S))
        h1' (fun r' hr' z _ ↦ ?_)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hcomm_symm : eS.symm (algebraMap R' S' r') = algebraMap R S (eR.symm r') := by
        apply eS.injective
        rw [eS.apply_symm_apply, hcomm, eR.apply_symm_apply]
      rw [Algebra.smul_def r' z, map_mul, hcomm_symm, ← Algebra.smul_def (eR.symm r') (eS.symm z)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr') trivial
    simpa only [map_one] using hmap
  have hIT : I • (⊤ : Submodule R S) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    have hmul : ∀ w ∈ I • (⊤ : Submodule R S), s * w ∈ I • (⊤ : Submodule R S) := by
      intro w hw
      refine Submodule.smul_induction_on hw (fun r hr u _ ↦ ?_)
        (fun w₁ w₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [Algebra.smul_def r u, mul_left_comm, ← Algebra.smul_def r (s * u)]
      exact Submodule.smul_mem_smul hr trivial
    simpa only [mul_one] using hmul 1 h1S
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mp hff).2 I hI_ne hIT

private lemma faithfullyFlat_mod_p_pow_trans {R A₀ A' : Type} [CommRing R] [CommRing A₀]
    [CommRing A'] [Algebra R A₀] [Algebra A₀ A'] [Algebra R A'] [IsScalarTower R A₀ A']
    {p : ℕ}
    (h1 : ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)))
    (h2 : ∀ N : ℕ, Module.FaithfullyFlat (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A'))) :
    ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) := by
  intro N
  have hmap1 :
      (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀) = Ideal.span {(p : A₀) ^ N} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  have hmap2 : (Ideal.span {(p : R) ^ N}).map (algebraMap R A') =
      (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A') := by
    rw [← hmap1, Ideal.map_map, ← IsScalarTower.algebraMap_eq R A₀ A']
  let e1 : (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) ≃+*
      (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) := Ideal.quotEquivOfEq hmap1
  let e2 : (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) ≃+*
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) := Ideal.quotEquivOfEq hmap2.symm
  let _ : Algebra (R ⧸ Ideal.span {(p : R) ^ N}) (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) :=
    (e1.toRingHom.comp (algebraMap _ _)).toAlgebra
  have h1' : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) :=
    faithfullyFlat_of_ringEquiv (RingEquiv.refl _) e1 (fun _ ↦ rfl) (h1 N)
  let _ : Algebra (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    ((algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _).comp
      (algebraMap (R ⧸ Ideal.span {(p : R) ^ N}) _)).toAlgebra
  have : IsScalarTower (R ⧸ Ideal.span {(p : R) ^ N}) (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h12 : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    Module.FaithfullyFlat.trans _ (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _
  refine faithfullyFlat_of_ringEquiv (RingEquiv.refl _) e2 (fun r ↦ ?_) h12
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  change e2 (algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _
    (e1 (algebraMap (R ⧸ Ideal.span {(p : R) ^ N}) _ (Ideal.Quotient.mk _ x)))) = _
  have hstep1 : algebraMap (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (algebraMap R A₀ x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ N}),
      IsScalarTower.algebraMap_apply R A₀, Ideal.Quotient.algebraMap_eq]
  have hstep2 : e1 (Ideal.Quotient.mk _ (algebraMap R A₀ x)) =
      Ideal.Quotient.mk _ (algebraMap R A₀ x) := Ideal.quotEquivOfEq_mk hmap1 _
  have hstep3 : algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A'))
      (Ideal.Quotient.mk _ (algebraMap R A₀ x)) =
      Ideal.Quotient.mk _ (algebraMap R A' x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply A₀ (A₀ ⧸ Ideal.span {(p : A₀) ^ N}),
      IsScalarTower.algebraMap_apply A₀ A', Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R A₀ A']
  have hstep4 : algebraMap (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A'))
      (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap R A' x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ N}),
      IsScalarTower.algebraMap_apply R A', Ideal.Quotient.algebraMap_eq]
  rw [hstep1, hstep2, hstep3, RingEquiv.refl_apply, hstep4]
  exact Ideal.quotEquivOfEq_mk hmap2.symm _

/-- Primitive element and `p`-regular conductor for a module-finite injective domain extension
`W(k)[[X_0, ..., X_{m-1}]] -> R_1`. -/
def H1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (R₁ : Type) [CommRing R₁] [IsDomain R₁]
    (φ : MvPowerSeries (Fin m) (WittVector p k) →+* R₁),
    Function.Injective φ → RingHom.Finite φ →
    let A := MvPowerSeries (Fin m) (WittVector p k)
    ∃ (θ : R₁) (g : A) (a : ℕ) (F : Polynomial A),
      F.Monic ∧
      1 ≤ F.natDegree ∧
      RingHom.ker (Polynomial.eval₂RingHom φ θ) = Ideal.span {F} ∧
      IsSMulRegular (A ⧸ Ideal.span {(p : A)}) g ∧
      g ≠ 0 ∧
      ∀ s : R₁, ∃ P : Polynomial A, Polynomial.eval₂ φ θ P = φ ((p : A) ^ a * g) * s

/-- Existence of a `p`-completely faithfully flat distinguished Witt quotient `W(S) / (ξ)` over
`A = W(k)[[X_0, ..., X_{m-1}]]`. -/
def H2 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
    let A := MvPowerSeries (Fin m) (WittVector p k)
    ∃ (S : Type) (_ : CommRing S) (_ : CharP S p) (_ : PerfectRing S p)
      (ξ : WittVector p S) (_ : Algebra A (WittVector p S ⧸ Ideal.span {ξ})),
      let A' := WittVector p S ⧸ Ideal.span {ξ}
      IsUnit (ξ.coeff 1) ∧
      IsSMulRegular S (ξ.coeff 0) ∧
      IsAdicComplete (Ideal.span {ξ.coeff 0}) S ∧
      Nontrivial (S ⧸ Ideal.span {ξ.coeff 0}) ∧
      IsSMulRegular A' (p : A') ∧
      ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
        (A' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A'))

/-- Andre's Lemma and monic polynomial splitting for distinguished Witt quotients:
given a distinguished Witt quotient `A' = W(S_0) / (ξ_0)`, an element `g' : A'`, and a monic
polynomial `F : Polynomial A'` of degree >= 1, there exists a `p`-completely faithfully flat
extension `S_0 -> S` of perfect char-`p` rings such that `B_0 = W(S) / (W(ι_S) ξ_0)` admits
both a Teichmuller tilt `g_tilt : S` of `g'` and a root `α : B_0` of `F`. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S₀ : Type) [CommRing S₀] [CharP S₀ p] [PerfectRing S₀ p]
    (ξ₀ : WittVector p S₀),
    let A' := WittVector p S₀ ⧸ Ideal.span {ξ₀}
    IsUnit (ξ₀.coeff 1) →
    IsSMulRegular S₀ (ξ₀.coeff 0) →
    IsAdicComplete (Ideal.span {ξ₀.coeff 0}) S₀ →
    Nontrivial (S₀ ⧸ Ideal.span {ξ₀.coeff 0}) →
    IsSMulRegular A' (p : A') →
    ∀ (g' : A') (F : Polynomial A'),
      F.Monic → 1 ≤ F.natDegree →
      ∃ (S : Type) (_ : CommRing S) (_ : CharP S p) (_ : PerfectRing S p)
        (ι_S : S₀ →+* S)
        (_ : Algebra A' (WittVector p S ⧸ Ideal.span {WittVector.map ι_S ξ₀})),
        let ξ := WittVector.map ι_S ξ₀
        let B₀ := WittVector p S ⧸ Ideal.span {ξ}
        IsSMulRegular S (ξ.coeff 0) ∧
        IsAdicComplete (Ideal.span {ξ.coeff 0}) S ∧
        Nontrivial (S ⧸ Ideal.span {ξ.coeff 0}) ∧
        IsSMulRegular B₀ (p : B₀) ∧
        (∀ N : ℕ, Module.FaithfullyFlat (A' ⧸ Ideal.span {(p : A') ^ N})
          (B₀ ⧸ (Ideal.span {(p : A') ^ N}).map (algebraMap A' B₀))) ∧
        (∃ g_tilt : S,
          Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p g_tilt) =
            algebraMap A' B₀ g') ∧
        (∃ α : B₀, Polynomial.aeval α F = 0)

/-- Conductor denominator clearing and weak regularity on a distinguished Witt quotient
`B_0 = W(S) / (ξ)` over `A = W[[X_0, ..., X_{m-1}]]` containing a Teichmuller tilt of `g`
and a root of `F`. -/
def H4 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (W : Type) [CommRing W]
    (R₁ : Type) [CommRing R₁]
    (φ : MvPowerSeries (Fin m) W →+* R₁)
    (θ : R₁) (g : MvPowerSeries (Fin m) W) (a : ℕ)
    (F : Polynomial (MvPowerSeries (Fin m) W))
    (S : Type) [CommRing S] [CharP S p] [PerfectRing S p]
    (ξ : WittVector p S)
    [Algebra (MvPowerSeries (Fin m) W) (WittVector p S ⧸ Ideal.span {ξ})],
    let A := MvPowerSeries (Fin m) W
    let B₀ := WittVector p S ⧸ Ideal.span {ξ}
    RingHom.Finite φ →
    RingHom.ker (Polynomial.eval₂RingHom φ θ) = Ideal.span {F} →
    IsSMulRegular (A ⧸ Ideal.span {(p : A)}) g →
    (∀ s : R₁, ∃ P : Polynomial A, Polynomial.eval₂ φ θ P = φ ((p : A) ^ a * g) * s) →
    IsUnit (ξ.coeff 1) →
    IsSMulRegular S (ξ.coeff 0) →
    IsAdicComplete (Ideal.span {ξ.coeff 0}) S →
    Nontrivial (S ⧸ Ideal.span {ξ.coeff 0}) →
    IsSMulRegular B₀ (p : B₀) →
    Module.Flat (A ⧸ Ideal.span {(p : A) ^ 1})
      (B₀ ⧸ (Ideal.span {(p : A) ^ 1}).map (algebraMap A B₀)) →
    (∃ g_tilt : S,
      Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p g_tilt) = algebraMap A B₀ g) →
    (∃ α : B₀, Polynomial.aeval α F = 0) →
    RingTheory.Sequence.IsWeaklyRegular B₀
      (((p : A) :: List.ofFn (MvPowerSeries.X : Fin m → A)).map (algebraMap A B₀)) ∧
    IsSMulRegular B₀ (algebraMap A B₀ ((p : A) * g)) ∧
    ∀ r : ℕ, 1 ≤ r →
      let L₀ := Localization.Away (algebraMap A B₀ ((p : A) * g))
      ∃ (π_r : B₀) (u_pg : B₀ˣ) (ψ₀ : R₁ →+* L₀),
        π_r ^ (p ^ r) = (u_pg : B₀) * algebraMap A B₀ ((p : A) * g) ∧
        (∀ x : A, ψ₀ (φ x) = algebraMap B₀ L₀ (algebraMap A B₀ x)) ∧
        (∀ y : R₁, ∃ b : B₀, algebraMap B₀ L₀ b = algebraMap B₀ L₀ π_r * ψ₀ y)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p m _ k _ _ _ R₁ _ _ _ _ _ φ _ hφinj hφfin
  let A := MvPowerSeries (Fin m) (WittVector p k)
  obtain ⟨θ, g, a, F, hF_monic, hF_deg, hF_ker, hg_reg_modp, hg_ne, hcond⟩ :=
    h1 p m k R₁ φ hφinj hφfin
  obtain ⟨S₀, _, _, _, ξ₀, _, hξ₀_unit, hξ₀_reg, hξ₀_comp, hS₀_nt, hA'p, hAA'_ff⟩ :=
    h2 p m k
  let A' := WittVector p S₀ ⧸ Ideal.span {ξ₀}
  have hA'_nt : Nontrivial A' := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    rw [Ideal.span_singleton_eq_top] at htop
    have hu0 : IsUnit (ξ₀.coeff 0) :=
      htop.map (WittVector.constantCoeff (p := p) (R := S₀))
    have htop0 : Ideal.span {ξ₀.coeff 0} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr hu0
    have hsub : Subsingleton (S₀ ⧸ Ideal.span {ξ₀.coeff 0}) :=
      Submodule.Quotient.subsingleton_iff.mpr htop0
    exact false_of_nontrivial_of_subsingleton (S₀ ⧸ Ideal.span {ξ₀.coeff 0})
  have hFA'_monic : (F.map (algebraMap A A')).Monic := hF_monic.map _
  have hFA'_deg : 1 ≤ (F.map (algebraMap A A')).natDegree := by
    rw [hF_monic.natDegree_map]
    exact hF_deg
  obtain ⟨S, _, _, _, ι_S, _, hξ_reg, hξ_comp, hS_nt, hB₀p, hA'B₀_ff,
      ⟨g_tilt, hg_tilt_A'⟩, ⟨α, hα_A'⟩⟩ :=
    h3 p S₀ ξ₀ hξ₀_unit hξ₀_reg hξ₀_comp hS₀_nt hA'p
      (algebraMap A A' g) (F.map (algebraMap A A')) hFA'_monic hFA'_deg
  let ξ := WittVector.map ι_S ξ₀
  let B₀ := WittVector p S ⧸ Ideal.span {ξ}
  let _ : Algebra A B₀ := ((algebraMap A' B₀).comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' B₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hAB₀_ff : ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (B₀ ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B₀)) :=
    faithfullyFlat_mod_p_pow_trans hAA'_ff hA'B₀_ff
  have hξ_unit : IsUnit (ξ.coeff 1) := by
    rw [WittVector.map_coeff]
    exact hξ₀_unit.map ι_S
  have hg_tilt :
      Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p g_tilt) =
        algebraMap A B₀ g := by
    rw [hg_tilt_A', ← IsScalarTower.algebraMap_apply A A' B₀]
  have hα : Polynomial.aeval α F = 0 := by
    rwa [Polynomial.aeval_map_algebraMap] at hα_A'
  have hflat1 : Module.Flat (A ⧸ Ideal.span {(p : A) ^ 1})
      (B₀ ⧸ (Ideal.span {(p : A) ^ 1}).map (algebraMap A B₀)) :=
    (hAB₀_ff 1).toFlat
  obtain ⟨hweak, hpg_reg, hclear⟩ :=
    h4 p m (WittVector p k) R₁ φ θ g a F S ξ hφfin hF_ker hg_reg_modp hcond
      hξ_unit hξ_reg hξ_comp hS_nt hB₀p hflat1 ⟨g_tilt, hg_tilt⟩ ⟨α, hα⟩
  exact ⟨g, B₀, inferInstance, inferInstance, hg_ne, hAB₀_ff, hweak, hpg_reg, hclear⟩

end OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1_H2_R1
