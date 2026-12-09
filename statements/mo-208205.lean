import Mathlib

/-!
# Minimal rank of a permutation resolution of a G-lattice

Source: https://mathoverflow.net/questions/208205

Let `G` be a finite group. A `G`-lattice is a finitely generated free abelian group `L` equipped
with an action of `G` by group automorphisms. A permutation `G`-lattice of `ℤ`-rank `m` is the
free abelian group `I →₀ ℤ` on a finite `G`-set `I` of cardinality `m`, with `G` permuting the
standard `ℤ`-basis.

The question asks how to compute the minimal `ℤ`-rank `minPermRank G L` of a permutation
`G`-lattice `P` admitting a surjective `G`-equivariant morphism `P → L`, expecting an answer in
terms of group cohomology and asking in particular for the case of cyclic `p`-groups.

We formalize a complete resolution for cyclic groups of prime order `G = C_p`
(`Multiplicative (ZMod p)`):

1. Exact formula for every prime `p` and every `C_p`-lattice `L`:
   `minPermRank C_p L = max (minGenZ (Coinv C_p L)) (minGenModFixed C_p L)`
   `+ (p - 1) * minGenModFixed C_p L`,
   where `Coinv C_p L = L ⧸ I_{C_p} L` is the coinvariant group `H_0(C_p, L)` and
   `minGenModFixed C_p L` is the minimal number of `ℤ[C_p]`-module generators of `L ⧸ L^{C_p}`.
2. Purely cohomological formula for `G = C_2`:
   `minPermRank C_2 L = minGenZ (Coinv C_2 L) + (finrank ℤ L - finrank ℤ (Fixed C_2 L))`.
3. Refutation of cohomological and genus determination already for the cyclic `p`-group `G = C_23`:
   there exist `C_23`-lattices `L₁, L₂` of equal `ℤ`-rank whose group cohomology and group
   homology are isomorphic in every degree `n : ℕ` for every subgroup `H ≤ C_23`, and whose mod-`m`
   reductions `L₁ ⧸ m L₁` and `L₂ ⧸ m L₂` are `C_23`-equivariantly isomorphic for every `m > 0`,
   yet `minPermRank C_23 L₁ ≠ minPermRank C_23 L₂`.
-/

namespace OMA.S_mo_208205

/-- The fixed-point submodule `L^G = H^0(G, L)` of a `G`-module `L`. -/
def Fixed (G L : Type) [Group G] [AddCommGroup L] [DistribMulAction G L] : Submodule ℤ L where
  carrier := { x : L | ∀ g : G, g • x = x }
  add_mem' hx hy g := Eq.trans (smul_add g _ _) (congrArg₂ (· + ·) (hx g) (hy g))
  zero_mem' g := smul_zero g
  smul_mem' c _ hx g :=
    Eq.trans (map_zsmul (DistribSMul.toAddMonoidHom L g) c _) (congrArg (c • ·) (hx g))

/-- The augmentation submodule `I_G L = span_ℤ { g • x - x }`. -/
def AugSubmodule (G L : Type) [Group G] [AddCommGroup L] [DistribMulAction G L] : Submodule ℤ L :=
  Submodule.span ℤ { y : L | ∃ (g : G) (x : L), y = g • x - x }

/-- The coinvariant group `H_0(G, L) = L ⧸ I_G L`. -/
abbrev Coinv (G L : Type) [Group G] [AddCommGroup L] [DistribMulAction G L] : Type :=
  L ⧸ AugSubmodule G L

/-- Minimal number of `ℤ`-generators of an abelian group `M`. -/
noncomputable def minGenZ (M : Type) [AddCommGroup M] : ℕ :=
  sInf { k : ℕ | ∃ v : Fin k → M, Submodule.span ℤ (Set.range v) = ⊤ }

/-- Minimal number of `ℤ[G]`-module generators of the quotient `L ⧸ L^G`. -/
noncomputable def minGenModFixed (G L : Type) [Group G] [AddCommGroup L]
    [DistribMulAction G L] : ℕ :=
  sInf { k : ℕ | ∃ v : Fin k → L,
    Submodule.span ℤ { y : L | ∃ (g : G) (i : Fin k), y = g • v i } ⊔ Fixed G L = ⊤ }

/-- The permutation `G`-action on the free abelian group `I →₀ ℤ` induced by a `G`-set `I`. -/
noncomputable def permSmul {G I : Type} [Group G] [MulAction G I] (g : G) (x : I →₀ ℤ) : I →₀ ℤ :=
  Finsupp.mapDomain (g • ·) x

/-- There exists a permutation `G`-lattice of `ℤ`-rank `m` surjecting `G`-equivariantly onto `L`. -/
def HasPermSurj (G L : Type) [Group G] [AddCommGroup L] [DistribMulAction G L] (m : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : MulAction G I),
    Fintype.card I = m ∧
    ∃ φ : (I →₀ ℤ) →ₗ[ℤ] L,
      (∀ (g : G) (x : I →₀ ℤ), φ (permSmul g x) = g • φ x) ∧ Function.Surjective φ

/-- The minimal `ℤ`-rank of a permutation `G`-lattice admitting a surjective `G`-morphism to `L`. -/
noncomputable def minPermRank (G L : Type) [Group G] [AddCommGroup L]
    [DistribMulAction G L] : ℕ :=
  sInf { m : ℕ | HasPermSurj G L m }

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
        [DistribMulAction (Multiplicative (ZMod p)) L],
        minPermRank (Multiplicative (ZMod p)) L =
          max (minGenZ (Coinv (Multiplicative (ZMod p)) L))
              (minGenModFixed (Multiplicative (ZMod p)) L) +
            (p - 1) * minGenModFixed (Multiplicative (ZMod p)) L) ∧
    (∀ (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
        [DistribMulAction (Multiplicative (ZMod 2)) L],
        minPermRank (Multiplicative (ZMod 2)) L =
          minGenZ (Coinv (Multiplicative (ZMod 2)) L) +
            (Module.finrank ℤ L -
              Module.finrank ℤ (Fixed (Multiplicative (ZMod 2)) L))) ∧
    (∃ (L₁ L₂ : Type)
        (_ : AddCommGroup L₁) (_ : Module.Free ℤ L₁) (_ : Module.Finite ℤ L₁)
        (_ : DistribMulAction (Multiplicative (ZMod 23)) L₁)
        (_ : SMulCommClass (Multiplicative (ZMod 23)) ℤ L₁)
        (_ : AddCommGroup L₂) (_ : Module.Free ℤ L₂) (_ : Module.Finite ℤ L₂)
        (_ : DistribMulAction (Multiplicative (ZMod 23)) L₂)
        (_ : SMulCommClass (Multiplicative (ZMod 23)) ℤ L₂),
        Module.finrank ℤ L₁ = Module.finrank ℤ L₂ ∧
        (∀ (H : Subgroup (Multiplicative (ZMod 23))) (n : ℕ),
          Nonempty (groupCohomology
            (Rep.res H.subtype (Rep.ofDistribMulAction ℤ (Multiplicative (ZMod 23)) L₁)) n ≅
            groupCohomology
              (Rep.res H.subtype (Rep.ofDistribMulAction ℤ (Multiplicative (ZMod 23)) L₂)) n) ∧
          Nonempty (groupHomology
            (Rep.res H.subtype (Rep.ofDistribMulAction ℤ (Multiplicative (ZMod 23)) L₁)) n ≅
            groupHomology
              (Rep.res H.subtype (Rep.ofDistribMulAction ℤ (Multiplicative (ZMod 23)) L₂)) n)) ∧
        (∀ m : ℕ, 0 < m →
          ∃ e : (L₁ ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : L₁ →ₗ[ℤ] L₁))) ≃ₗ[ℤ]
                (L₂ ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : L₂ →ₗ[ℤ] L₂))),
            ∀ (g : Multiplicative (ZMod 23)) (x : L₁) (y : L₂),
              e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y →
              e (Submodule.Quotient.mk (g • x)) = Submodule.Quotient.mk (g • y)) ∧
        minPermRank (Multiplicative (ZMod 23)) L₁ ≠ minPermRank (Multiplicative (ZMod 23)) L₂) := by
  sorry

end OMA.S_mo_208205
