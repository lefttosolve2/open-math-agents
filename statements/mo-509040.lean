import Mathlib

/-!
# Group actions which survive the Lefschetz Principle

Source: https://mathoverflow.net/questions/509040

For a fixed positive integer `m` and an algebraically closed field `k` of characteristic `0`,
consider the following two statements:
1. No subgroup of `PΓL_{m+1}(k)` acts sharply transitively on the points of `PG(m, k)`.
2. Every subgroup `G` of `PΓL_{m+1}(k)` which acts freely on the points of `PG(m, k)` satisfies
   `|G| < C` (for a finite natural number bound `C`, e.g. `C = 4`).

Does one of these statements survive the Lefschetz Principle (i.e., transfer in validity from one
algebraically closed field of characteristic `0` to all algebraically closed fields of
characteristic `0`)?
-/

namespace OMA.S_mo_509040

/-- The `m`-dimensional projective space `PG(m, K)` over a field `K`, defined as the
projectivization of `K^{m+1}`. -/
abbrev PG (m : ℕ) (K : Type*) [Field K] : Type _ :=
  Projectivization K (Fin (m + 1) → K)

/-- The projective semilinear group `PΓL_{m+1}(K)`, realized as the subgroup of permutations
of `PG(m, K)` induced by `σ`-semilinear automorphisms of `K^{m+1}` with `σ : K ≃+* K`. -/
def PGammaL (m : ℕ) (K : Type*) [Field K] : Subgroup (Equiv.Perm (PG m K)) where
  carrier := {g | ∃ (σ : K ≃+* K) (f : (Fin (m + 1) → K) ≃+ (Fin (m + 1) → K)),
    (∀ (c : K) (v : Fin (m + 1) → K), f (c • v) = σ c • f v) ∧
    ∀ (v : Fin (m + 1) → K) (hv : v ≠ 0),
      g (Projectivization.mk K v hv) =
        Projectivization.mk K (f v) (fun h => hv (f.injective (h.trans f.map_zero.symm)))}
  mul_mem' := fun {g₁ _} ⟨σ₁, f₁, hs₁, h₁⟩ ⟨σ₂, f₂, hs₂, h₂⟩ =>
    ⟨σ₂.trans σ₁, f₂.trans f₁,
      fun c v => (congrArg f₁ (hs₂ c v)).trans (hs₁ (σ₂ c) (f₂ v)),
      fun v hv => (congrArg g₁ (h₂ v hv)).trans (h₁ (f₂ v) _)⟩
  one_mem' := ⟨RingEquiv.refl K, AddEquiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  inv_mem' := fun {g} ⟨σ, f, hs, h⟩ =>
    ⟨σ.symm, f.symm,
      fun c v => f.injective ((f.apply_symm_apply (c • v)).trans
        ((hs (σ.symm c) (f.symm v)).trans
          (congrArg₂ (· • ·) (σ.apply_symm_apply c) (f.apply_symm_apply v))).symm),
      fun v hv => g.injective ((g.apply_symm_apply _).trans
        ((h (f.symm v) (fun h0 => hv ((f.apply_symm_apply v).symm.trans
          ((congrArg f h0).trans f.map_zero)))).trans
          ((Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
            ⟨1, (one_smul K v).trans (f.apply_symm_apply v).symm⟩)).symm)⟩

/-- A subgroup `G` of `PΓL_{m+1}(K)` acts freely on the points of `PG(m, K)`. -/
def ActsFreely {m : ℕ} {K : Type*} [Field K] (G : Subgroup (PGammaL m K)) : Prop :=
  ∀ g : G, g ≠ 1 → ∀ p : PG m K, g • p ≠ p

/-- A subgroup `G` of `PΓL_{m+1}(K)` acts sharply transitively on the points of `PG(m, K)`. -/
def ActsSharplyTransitively {m : ℕ} {K : Type*} [Field K]
    (G : Subgroup (PGammaL m K)) : Prop :=
  ∀ p q : PG m K, ∃! g : G, g • p = q

/-- First statement for `(m, K)`: no subgroup of `PΓL_{m+1}(K)` acts sharply transitively on
the points of `PG(m, K)`. -/
def NoSharplyTransitive (m : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ G : Subgroup (PGammaL m K), ¬ ActsSharplyTransitively G

/-- Second statement for `(m, C, K)`: every subgroup `G` of `PΓL_{m+1}(K)` acting freely on the
points of `PG(m, K)` satisfies `|G| < C`. -/
def FreeSubgroupsBoundedBy (m C : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ G : Subgroup (PGammaL m K), ActsFreely G → Cardinal.mk G < (C : Cardinal)

/-- The first statement survives the Lefschetz Principle: if it holds over some algebraically
closed field of characteristic `0`, it holds over every algebraically closed field of
characteristic `0`. -/
def FirstSurvivesLefschetz (m : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
    NoSharplyTransitive m k →
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      NoSharplyTransitive m K

/-- The second statement survives the Lefschetz Principle: if free subgroups of `PΓL_{m+1}(k)`
on `PG(m, k)` have bounded finite cardinality for some algebraically closed field `k` of
characteristic `0`, the same holds over every algebraically closed field `K` of
characteristic `0`. -/
def SecondSurvivesLefschetz (m : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
    (∃ C : ℕ, FreeSubgroupsBoundedBy m C k) →
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      ∃ C : ℕ, FreeSubgroupsBoundedBy m C K

theorem main :
    ∃ m : ℕ, 0 < m ∧ (FirstSurvivesLefschetz m ∨ SecondSurvivesLefschetz m) := by
  sorry

end OMA.S_mo_509040
