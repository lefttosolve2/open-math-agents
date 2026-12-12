import Mathlib

/-!
# Class field theory for profinite p-groups

Source: https://mathoverflow.net/questions/221305 (CC BY-SA 3.0).

This formalizes Neukirch's exercise (Algebraic Number Theory, p. 305, Exercise 3) as stated in
the question: given a profinite p-group G, a continuous multiplicative G-module A satisfying
the class field axiom, a Henselian p-valuation (d, v) with d : G -> Z_p continuous surjective
and v : A_k -> Z_p, a compatible norm residue symbol rho : A_k -> G_ab, and another continuous
surjective homomorphism d' : G -> Z_p, does the induced composite v' = d' o rho make (d', v')
a Henselian p-valuation?
-/

namespace OMA.S_mo_221305

open scoped commutatorElement

/-- Elements of `A` fixed by a subgroup `H` of `G`. -/
def fixedSubgroup (G A : Type) [Group G] [CommGroup A] [MulDistribMulAction G A]
    (H : Subgroup G) : Subgroup A where
  carrier := {a : A | ∀ σ ∈ H, σ • a = a}
  mul_mem' := fun ha hb σ hσ => by rw [smul_mul', ha σ hσ, hb σ hσ]
  one_mem' := fun _ _ => smul_one _
  inv_mem' := fun ha σ hσ => by rw [smul_inv', ha σ hσ]

/-- The norm map `N_{L|K} : A_L ->* A_K` for a finite-index subextension `subL ≤ subK`. -/
noncomputable def normMap (G A : Type) [Group G] [CommGroup A] [MulDistribMulAction G A]
    {subL subK : Subgroup G} (hLK : subL ≤ subK) (hfin : Finite (subK ⧸ subL.subgroupOf subK)) :
    fixedSubgroup G A subL →* fixedSubgroup G A subK where
  toFun a := ⟨@Finset.prod (subK ⧸ subL.subgroupOf subK) A _
      (@Finset.univ (subK ⧸ subL.subgroupOf subK) (Fintype.ofFinite _))
      (fun q => ((Quotient.out q : subK) : G) • (a : A)), by
    classical
    intro g hg
    let _ : Fintype (subK ⧸ subL.subgroupOf subK) := Fintype.ofFinite _
    rw [Finset.smul_prod']
    have hinj : Function.Injective (fun q : subK ⧸ subL.subgroupOf subK =>
        (⟨g, hg⟩ : subK) • q) :=
      MulAction.injective (⟨g, hg⟩ : subK)
    refine Fintype.prod_bijective (fun q : subK ⧸ subL.subgroupOf subK =>
        (⟨g, hg⟩ : subK) • q)
      ((Finite.injective_iff_bijective).mp hinj) _ _ fun q => ?_
    rw [← mul_smul]
    have hq : QuotientGroup.mk ((⟨g, hg⟩ : subK) * Quotient.out q) =
        (⟨g, hg⟩ : subK) • q := by
      conv_rhs => rw [← Quotient.out_eq q]
      rfl
    have hrel : (QuotientGroup.leftRel (subL.subgroupOf subK))
        (⟨g, hg⟩ * Quotient.out q) (Quotient.out ((⟨g, hg⟩ : subK) • q)) :=
      Quotient.exact (hq.trans (Quotient.out_eq ((⟨g, hg⟩ : subK) • q)).symm)
    have hmem0 : ((((⟨g, hg⟩ * Quotient.out q : subK) : G))⁻¹ *
        ((Quotient.out ((⟨g, hg⟩ : subK) • q) : subK) : G)) ∈ subL :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)
    have hmem : ((Quotient.out ((⟨g, hg⟩ : subK) • q) : subK) : G)⁻¹ *
        (g * ((Quotient.out q : subK) : G)) ∈ subL := by
      simpa [mul_inv_rev, mul_assoc] using subL.inv_mem hmem0
    have hfix := a.2 _ hmem
    have hact := congr_arg (((Quotient.out ((⟨g, hg⟩ : subK) • q) : subK) : G) • ·) hfix
    simpa [mul_smul] using hact⟩
  map_one' := by
    apply Subtype.ext
    change @Finset.prod (subK ⧸ subL.subgroupOf subK) A _ _
      (fun q => ((Quotient.out q : subK) : G) • ((1 : fixedSubgroup G A subL) : A)) = 1
    exact Finset.prod_eq_one fun q _ => by rw [OneMemClass.coe_one, smul_one]
  map_mul' a b := by
    apply Subtype.ext
    change @Finset.prod (subK ⧸ subL.subgroupOf subK) A _ _ _ =
      @Finset.prod (subK ⧸ subL.subgroupOf subK) A _ _ _ *
      @Finset.prod (subK ⧸ subL.subgroupOf subK) A _ _ _
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by rw [MulMemClass.coe_mul, smul_mul']

/-- The augmentation subgroup `I_{G(L|K)}` in `A_L` for a subextension `subL ≤ subK`. -/
def augSubgroup (G A : Type) [Group G] [CommGroup A] [MulDistribMulAction G A]
    {subL subK : Subgroup G} (_hLK : subL ≤ subK) :
    Subgroup (fixedSubgroup G A subL) :=
  Subgroup.closure
    {x : fixedSubgroup G A subL |
      ∃ (σ : subK) (a : fixedSubgroup G A subL),
        (x : A) = (σ : G) • (a : A) * (a : A)⁻¹}

/-- The class field axiom: `|H^0(G(L|K), A_L)| = [L : K]` and `|H^{-1}(G(L|K), A_L)| = 1`
for every finite cyclic Galois subextension. -/
def ClassFieldAxiom (G A : Type) [Group G] [TopologicalSpace G]
    [CommGroup A] [MulDistribMulAction G A] : Prop :=
  ∀ (subL subK : Subgroup G) (hLK : subL ≤ subK),
    IsOpen (subL : Set G) → IsOpen (subK : Set G) →
    ∀ [(subL.subgroupOf subK).Normal] [IsCyclic (subK ⧸ subL.subgroupOf subK)]
      (hfin : Finite (subK ⧸ subL.subgroupOf subK)),
      Nat.card (fixedSubgroup G A subK ⧸ (normMap G A hLK hfin).range) =
        Nat.card (subK ⧸ subL.subgroupOf subK) ∧
      Nat.card ((normMap G A hLK hfin).ker ⧸
        (augSubgroup G A hLK).subgroupOf (normMap G A hLK hfin).ker) = 1

/-- Henselian `p`-valuation axioms for `(d, v)` relative to `k`. -/
def IsHenselianPValuation (p : ℕ) [Fact p.Prime] (G A : Type)
    [Group G] [TopologicalSpace G] [CommGroup A] [MulDistribMulAction G A]
    (d : G →* Multiplicative ℤ_[p]) (v : fixedSubgroup G A ⊤ →* Multiplicative ℤ_[p]) : Prop :=
  (∀ m : ℤ, Multiplicative.ofAdd (m : ℤ_[p]) ∈ v.range) ∧
  (∀ r : ℕ, Nonempty ((v.range ⧸
    MonoidHom.range (zpowGroupHom ((p ^ r : ℕ) : ℤ) : v.range →* v.range)) ≃*
    Multiplicative (ZMod (p ^ r)))) ∧
  (∀ (subK : Subgroup G), IsOpen (subK : Set G) →
    ∀ (hfin : Finite ((⊤ : Subgroup G) ⧸ subK.subgroupOf ⊤)),
      Subgroup.map v (normMap G A (le_top : subK ≤ ⊤) hfin).range =
        Subgroup.map (zpowGroupHom ((Subgroup.map d subK).index : ℤ)) v.range)

/-- Compatibility and local reciprocity for a norm residue symbol `rho` derived from `(d, v)`. -/
def IsNormResidueSymbol (p : ℕ) [Fact p.Prime] (G A : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] [MulDistribMulAction G A]
    (d : G →* Multiplicative ℤ_[p]) (hd_cont : Continuous d)
    (v : fixedSubgroup G A ⊤ →* Multiplicative ℤ_[p])
    (ρ : fixedSubgroup G A ⊤ →* TopologicalAbelianization G) : Prop :=
  (∀ a : fixedSubgroup G A ⊤,
    QuotientGroup.lift (commutator G).topologicalClosure d
      ((commutator G).topologicalClosure_minimal
        (Subgroup.commutator_le.mpr fun g₁ _ g₂ _ => by
          rw [MonoidHom.mem_ker, map_commutatorElement]
          exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _))
        (isClosed_singleton.preimage hd_cont)) (ρ a) = v a) ∧
  (∀ (N : Subgroup G) (hNopen : IsOpen (N : Set G)) [N.Normal]
    (hNab : ∀ x y : G ⧸ N, x * y = y * x)
    (hfin : Finite ((⊤ : Subgroup G) ⧸ N.subgroupOf ⊤)),
      let hle : (commutator G).topologicalClosure ≤ (QuotientGroup.mk' N).ker :=
        (QuotientGroup.ker_mk' N).symm ▸
          (commutator G).topologicalClosure_minimal
            (Subgroup.commutator_le.mpr fun g₁ _ g₂ _ => by
              rw [← QuotientGroup.eq_one_iff]
              change QuotientGroup.mk' N ⁅g₁, g₂⁆ = 1
              rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
              exact hNab _ _)
            (N.isClosed_of_isOpen hNopen)
      let recN : fixedSubgroup G A ⊤ →* G ⧸ N :=
        (QuotientGroup.lift (commutator G).topologicalClosure (QuotientGroup.mk' N) hle).comp ρ
      Function.Surjective recN ∧ recN.ker = (normMap G A (le_top : N ≤ ⊤) hfin).range)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      (_ : ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → IsPGroup p (G ⧸ N))
      (A : Type) [CommGroup A] [MulDistribMulAction G A]
      (_ : ∀ a : A, IsOpen {g : G | g • a = a}),
      ClassFieldAxiom G A →
      ∀ (d : G →* Multiplicative ℤ_[p]) (hd_cont : Continuous d) (_ : Function.Surjective d)
        (v : fixedSubgroup G A ⊤ →* Multiplicative ℤ_[p]),
        IsHenselianPValuation p G A d v →
        ∀ (ρ : fixedSubgroup G A ⊤ →* TopologicalAbelianization G),
          IsNormResidueSymbol p G A d hd_cont v ρ →
          ∀ (d' : G →* Multiplicative ℤ_[p]) (hd'_cont : Continuous d') (_ : Function.Surjective d'),
            let hle' : (commutator G).topologicalClosure ≤ d'.ker :=
              (commutator G).topologicalClosure_minimal
                (Subgroup.commutator_le.mpr fun _ _ _ _ => by
                  rw [MonoidHom.mem_ker, map_commutatorElement]
                  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _))
                (isClosed_singleton.preimage hd'_cont)
            IsHenselianPValuation p G A d'
              ((QuotientGroup.lift (commutator G).topologicalClosure d' hle').comp ρ) := by
  sorry

end OMA.S_mo_221305