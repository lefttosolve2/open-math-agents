import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.NNReal.Basic

/-!
# Zero Range Process: Construction of Feller process by the generator

Source: https://mathoverflow.net/questions/272631

The post assumes a finite set of sites and asks whether the bound on increments of
the jump-rate function is necessary on a fixed particle-number sector or on the
whole finite-particle state space. The sites sit in an additive group so that the
translation-invariant transition probabilities are given by the displacement of a jump.
The rate in the displayed generator is the function (g) described in the text.
A proposed jump from an empty site leaves the configuration unchanged.

The finite-particle space has the discrete topology, which agrees with the product
topology for finite sites. Its functions vanishing at infinity are precisely those
vanishing uniformly as the total particle number tends to infinity. The construction
is stated as a conservative Feller transition semigroup. On each finite sector a
positive operator fixing the constant one is a stochastic transition matrix.
The theorem also specifies the full generator domain for the Feller semigroup.
-/

namespace OMA.S_mo_272631

open scoped NNReal

def mass {S : Type*} [Fintype S] (η : S → ℕ) : ℕ :=
  ∑ x, η x

def Sector (S : Type*) [Fintype S] (K : ℕ) :=
  {η : S → ℕ // mass η = K}

noncomputable instance {S : Type*} [Fintype S] (K : ℕ) : Fintype (Sector S K) := by
  classical
  let embed (η : Sector S K) (x : S) : Fin (K + 1) :=
    ⟨η.val x, Nat.lt_succ_of_le (by
      calc
        η.val x ≤ mass η.val := Finset.single_le_sum (f := η.val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        _ = K := η.property)⟩
  apply Fintype.ofInjective embed
  intro η ξ h
  apply Subtype.ext
  exact funext fun x => congrArg Fin.val (congrFun h x)

def move {S : Type*} [DecidableEq S] (η : S → ℕ) (x y : S) : S → ℕ :=
  if η x = 0 then η else
    fun z => η z - (if z = x then 1 else 0) + (if z = y then 1 else 0)

def generator {S : Type*} [Fintype S] [DecidableEq S]
    (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) (f : (S → ℕ) → ℝ) (η : S → ℕ) : ℝ :=
  ∑ x, ∑ y, (p x y : ℝ) * (g (η x) : ℝ) * (f (move η x y) - f η)

def VanishesAtInfinity {S : Type*} [Fintype S] (f : (S → ℕ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ K : ℕ, ∀ η, K ≤ mass η → |f η| < ε

def UniformAtZero {S : Type*} (u : ℝ≥0 → (S → ℕ) → ℝ) (f : (S → ℕ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > (0 : ℝ≥0), ∀ t : ℝ≥0, 0 < t → t < δ →
    ∀ η, |u t η - f η| < ε

def evolve {S : Type*} [Fintype S]
    (P : ∀ K : ℕ, ℝ≥0 → (Sector S K → ℝ) →L[ℝ] (Sector S K → ℝ))
    (t : ℝ≥0) (f : (S → ℕ) → ℝ) (η : S → ℕ) : ℝ :=
  P (mass η) t (fun ξ => f ξ.val) ⟨η, rfl⟩

theorem main :
    ∀ (S : Type*) [Fintype S] [DecidableEq S]
      (G : Type*) [AddGroup G] (site : S ↪ G) (p : G → ℝ≥0) (g : ℕ → ℝ≥0),
      (∀ x : S, ∑ y : S, p (site y - site x) = 1) →
      (∀ y : S, ∑ x : S, p (site y - site x) = 1) →
      Monotone g →
      ∃ P : ∀ K : ℕ, ℝ≥0 → (Sector S K → ℝ) →L[ℝ] (Sector S K → ℝ),
        (∀ K, P K 0 = 1) ∧
        (∀ K s t, P K (s + t) = P K s * P K t) ∧
        (∀ K t (f : Sector S K → ℝ), (∀ η, 0 ≤ f η) → ∀ η, 0 ≤ P K t f η) ∧
        (∀ K t, P K t (fun _ => 1) = fun _ => 1) ∧
        (∀ f, VanishesAtInfinity f →
          (∀ t, VanishesAtInfinity (evolve P t f)) ∧ UniformAtZero (fun t => evolve P t f) f) ∧
        (∀ f h, VanishesAtInfinity f →
          (UniformAtZero (fun t η => (evolve P t f η - f η) / (t : ℝ)) h ↔
            h = generator (fun x y => p (site y - site x)) g f ∧ VanishesAtInfinity h)) := by sorry

end OMA.S_mo_272631
