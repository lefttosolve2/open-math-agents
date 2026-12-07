import Mathlib

/-!
# Do equal ordinary character tables force equal Brauer character tables?

Source: https://mathoverflow.net/questions/372758
Credit: @xstreck1

Both tables are compared up to independent bijections of their rows and columns.
Brauer characters use the prime-to-p eigenvalues with their algebraic multiplicities.
-/

namespace OMA.S_mo_372758

noncomputable section

def representative {G : Type} [Group G] (c : ConjClasses G) : G :=
  Quotient.out (s := IsConj.setoid G) c

/-- Each row is the character of one irreducible representation, expressed
in some basis. Taking the set of rows removes equivalent copies. -/
def ordinaryRows (K G : Type) [Field K] [Group G] : Set (ConjClasses G → K) :=
  {χ | ∃ (n : ℕ) (ρ : Representation K G (Fin n → K)),
    ρ.IsIrreducible ∧ ∀ c, χ c = LinearMap.trace K _ (ρ (representative c))}

def charactersFormBasis (K G : Type) [Field K] [Group G] : Prop :=
  LinearIndependent K (fun χ : ordinaryRows K G => χ.val) ∧
    Submodule.span K (ordinaryRows K G) = ⊤

def sameTable {I J V : Type} (rows : Set (I → V)) (rows' : Set (J → V)) : Prop :=
  ∃ (r : rows ≃ rows') (c : I ≃ J), ∀ χ i, (r χ).val (c i) = χ.val i

abbrev regularClasses (p : ℕ) (G : Type) [Group G] :=
  {c : ConjClasses G // Nat.Coprime (orderOf (representative c)) p}

def primeToPRoot {L : Type} [Field L] (p : ℕ) (x : L) : Prop :=
  ∃ m : ℕ, 0 < m ∧ Nat.Coprime m p ∧ x ^ m = 1

/-- A common identification of prime-to-p roots with complex roots. Its
extension away from those roots never enters the Brauer character. -/
def rootLift {L : Type} [Field L] (p : ℕ) (lift : L → ℂ) : Prop :=
  lift 1 = 1 ∧ Set.InjOn lift {x | primeToPRoot p x} ∧
    ∀ x y, primeToPRoot p x → primeToPRoot p y → lift (x * y) = lift x * lift y

def brauerRows (L G : Type) [Field L] [Group G] (p : ℕ) (lift : L → ℂ) :
    Set (regularClasses p G → ℂ) :=
  {χ | ∃ (n : ℕ) (ρ : Representation L G (Fin n → L)),
    ρ.IsIrreducible ∧ ∀ c, χ c =
      (((ρ (representative c.val)).charpoly.roots).map lift).sum}

theorem main :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [CharZero (FractionRing A)] [PerfectField (IsLocalRing.ResidueField A)]
      (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]
      (G H : Type) [Group G] [Finite G] [Group H] [Finite H],
      charactersFormBasis (FractionRing A) G → charactersFormBasis (FractionRing A) H →
      sameTable (ordinaryRows (FractionRing A) G) (ordinaryRows (FractionRing A) H) →
      ∀ lift : AlgebraicClosure (IsLocalRing.ResidueField A) → ℂ, rootLift p lift →
        sameTable (brauerRows _ G p lift) (brauerRows _ H p lift) := by
  sorry

end

end OMA.S_mo_372758
