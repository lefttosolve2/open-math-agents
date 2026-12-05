import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace OMA.S_mo_438553

def sliceCoord (n k : ℕ) : ℤ :=
  -(n : ℤ) + 1 + 2 * (k : ℤ)

def mkStickerPoint (n : ℕ) (idx : Fin 3 × Bool × Fin n × Fin n) : Fin 3 → ℤ :=
  let (a, s, u, v) := idx
  let fv : ℤ := if s then (n : ℤ) else -(n : ℤ)
  let cu : ℤ := sliceCoord n u.1
  let cv : ℤ := sliceCoord n v.1
  match a with
  | 0 => fun i => match i with | 0 => fv | 1 => cu | 2 => cv
  | 1 => fun i => match i with | 0 => cu | 1 => fv | 2 => cv
  | 2 => fun i => match i with | 0 => cu | 1 => cv | 2 => fv

def stickerFinset (n : ℕ) : Finset (Fin 3 → ℤ) :=
  Finset.univ.image (mkStickerPoint n)

abbrev Sticker (n : ℕ) : Type :=
  {p : Fin 3 → ℤ // p ∈ stickerFinset n}

def axisRot (a : Fin 3) (p : Fin 3 → ℤ) : Fin 3 → ℤ :=
  match a with
  | 0 => fun i => match i with | 0 => p 0 | 1 => -p 2 | 2 => p 1
  | 1 => fun i => match i with | 0 => p 2 | 1 => p 1 | 2 => -p 0
  | 2 => fun i => match i with | 0 => -p 1 | 1 => p 0 | 2 => p 2

def inSliceLayer (n : ℕ) (a : Fin 3) (k : Fin n) (p : Fin 3 → ℤ) : Bool :=
  (p a == sliceCoord n k.1) || (k.1 == 0 && p a == -(n : ℤ)) ||
    (k.1 + 1 == n && p a == (n : ℤ))

def sliceTurnFun (n : ℕ) (a : Fin 3) (k : Fin n) (p : Fin 3 → ℤ) : Fin 3 → ℤ :=
  if inSliceLayer n a k p then axisRot a p else p

def IsSliceTurn (n : ℕ) (a : Fin 3) (k : Fin n) (g : Equiv.Perm (Sticker n)) : Prop :=
  ∀ s : Sticker n, (g s).1 = sliceTurnFun n a k s.1

def singmasterGens (n : ℕ) : Set (Equiv.Perm (Sticker n)) :=
  {g | ∃ (a : Fin 3) (k : Fin n) (e : ℕ) (σ : Equiv.Perm (Sticker n)),
    2 * k.1 + 1 ≠ n ∧ 1 ≤ e ∧ e ≤ 3 ∧ IsSliceTurn n a k σ ∧ g = σ ^ e}

def RubikGroup (n : ℕ) : Subgroup (Equiv.Perm (Sticker n)) :=
  Subgroup.closure (singmasterGens n)

noncomputable def cayleyDirichlet (n : ℕ) (f : Equiv.Perm (Sticker n) → ℝ) : ℝ :=
  ((2 : ℝ) * (Nat.card (singmasterGens n) : ℝ) * (Nat.card (RubikGroup n) : ℝ))⁻¹ *
    ∑ᶠ s : singmasterGens n, ∑ᶠ g : RubikGroup n, (f g.1 - f (g.1 * s.1)) ^ 2

noncomputable def cayleySecondMoment (n : ℕ) (f : Equiv.Perm (Sticker n) → ℝ) : ℝ :=
  (Nat.card (RubikGroup n) : ℝ)⁻¹ * ∑ᶠ g : RubikGroup n, f g.1 ^ 2

noncomputable def spectralGap (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ f : Equiv.Perm (Sticker n) → ℝ,
    (∑ᶠ g : RubikGroup n, f g.1 = 0) ∧ (∃ g : RubikGroup n, f g.1 ≠ 0) ∧
    r = cayleyDirichlet n f / cayleySecondMoment n f}

theorem main :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, 2 ≤ n → c₁ / (n : ℝ) ≤ spectralGap n ∧ spectralGap n ≤ c₂ / (n : ℝ) := by
  sorry

end OMA.S_mo_438553
