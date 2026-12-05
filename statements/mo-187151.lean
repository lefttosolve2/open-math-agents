import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.S_mo_187151

def shift {α : Type*} (x : ℤ → α) : ℤ → α := fun i => x (i + 1)

def IsSubshift {α : Type*} [TopologicalSpace α] (X : Set (ℤ → α)) : Prop :=
  IsClosed X ∧ X.Nonempty ∧ ∀ x : ℤ → α, x ∈ X ↔ shift x ∈ X

def OccursAt {α : Type*} (w : List α) (x : ℤ → α) (j : ℤ) : Prop :=
  ∀ i : Fin w.length, x (j + (i.1 : ℤ)) = w.get i

def Occurs {α : Type*} (w : List α) (x : ℤ → α) : Prop :=
  ∃ j : ℤ, OccursAt w x j

def IsAdmissible {α : Type*} (X : Set (ℤ → α)) (w : List α) : Prop :=
  ∃ x ∈ X, OccursAt w x 0

def IsForbiddenPresentation {α : Type*} (X : Set (ℤ → α)) (F : ℕ → List α) : Prop :=
  (∀ i : ℕ, F i ≠ []) ∧ ∀ x : ℤ → α, x ∈ X ↔ ∀ i : ℕ, ¬ Occurs (F i) x

def upperShift {α : Type*} (F : ℕ → List α) (n : ℕ) : Set (ℤ → α) :=
  {x : ℤ → α | ∀ i < n, ¬ Occurs (F i) x}

def MatchesTransitionAt {α : Type*} (t : List α × α) (x : ℤ → α) (j : ℤ) : Prop :=
  t.1 ≠ [] ∧ OccursAt t.1 x (j - (t.1.length : ℤ)) ∧ x j = t.2

def IsTransitionPresentation {α : Type*} (X : Set (ℤ → α)) (T : ℕ → List α × α)
    (N : α → ℕ) : Prop :=
  (∀ i : ℕ, (T i).1 ≠ [] ∧ (T i).1.length ≤ N (T i).2) ∧
    ∀ x : ℤ → α, x ∈ X ↔ ∀ j : ℤ, ∃ i : ℕ, MatchesTransitionAt (T i) x j

def lowerShift {α : Type*} (T : ℕ → List α × α) (n : ℕ) : Set (ℤ → α) :=
  {x : ℤ → α | ∀ j : ℤ, ∃ i < n, MatchesTransitionAt (T i) x j}

def IsHistoryFreeAfter {α : Type*} (T : ℕ → List α × α) (start : ℕ) (w : List α) : Prop :=
  ∀ p : Fin w.length, start ≤ p.1 →
    ∃ i : ℕ, (T i).1 ≠ [] ∧ (T i).1.length ≤ p.1 ∧
      (w.take p.1).drop (p.1 - (T i).1.length) = (T i).1 ∧ w.get p = (T i).2

def IsStronglyTransitionMixing {α : Type*} (X : Set (ℤ → α))
    (T : ℕ → List α × α) : Prop :=
  ∀ a b : List α, a ≠ [] → b ≠ [] → IsAdmissible X a → IsAdmissible X b →
    ∃ u : List α, IsAdmissible X (a ++ u ++ b) ∧ IsHistoryFreeAfter T a.length (a ++ u ++ b)

def IsTopologicallyMixing {α : Type*} [TopologicalSpace α] (Y : Set (ℤ → α)) : Prop :=
  ∀ U V : Set (ℤ → α), IsOpen U → IsOpen V → (Y ∩ U).Nonempty → (Y ∩ V).Nonempty →
    ∃ M : ℕ, ∀ m ≥ M, (Y ∩ U ∩ shift^[m] ⁻¹' V).Nonempty

noncomputable def birkhoffSum {α : Type*} (φ : (ℤ → α) → ℝ) (n : ℕ) (x : ℤ → α) : ℝ :=
  ∑ k ∈ Finset.range n, φ (shift^[k] x)

def IsLocallyHolder {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : ℤ → α, x 0 = y 0 →
    ∀ k : ℕ, (∀ j : ℤ, |j| ≤ (k : ℤ) → x j = y j) → |φ x - φ y| ≤ C * θ ^ k

def IsBoundedAbove {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : ℤ → α, φ x ≤ M

noncomputable def erealLogDiv (z : ENNReal) (L : ℕ) : EReal :=
  if z = 0 then ⊥ else if z = ⊤ then ⊤ else ((Real.log z.toReal / (L : ℝ) : ℝ) : EReal)

noncomputable def growthRate (Z : ℕ → ENNReal) : EReal :=
  Filter.limsup (fun L : ℕ => erealLogDiv (Z L) L) Filter.atTop

noncomputable def wordWeight {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (w : List α) : ENNReal :=
  ⨆ (x : ℤ → α) (_ : x ∈ Y) (_ : OccursAt w x 0),
    ENNReal.ofReal (Real.exp (birkhoffSum φ w.length x))

noncomputable def wordPartition {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (L : ℕ) : ENNReal :=
  ∑' w : {w : List α // w.length = L}, wordWeight Y φ w.1

noncomputable def topPressure {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ) : EReal :=
  growthRate (wordPartition Y φ)

noncomputable def gurevichPartition {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (a : α) (L : ℕ) : ENNReal :=
  ∑' x : {x : ℤ → α // x ∈ Y ∧ shift^[L] x = x ∧ x 0 = a},
    ENNReal.ofReal (Real.exp (birkhoffSum φ L x.1))

noncomputable def gurevichPressureAt {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (a : α) : EReal :=
  growthRate (gurevichPartition Y φ a)

noncomputable def gurevichPressure {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ) : EReal :=
  ⨆ a : α, gurevichPressureAt Y φ a

/-- For every topologically mixing closed shift-invariant subshift `X` on a countable discrete
alphabet with a forbidden-word presentation `F` (having topologically mixing upper shifts
`upperShift F n`), a symbol-wise bounded-memory transition presentation `(T, N)` (with compact
finite-alphabet lower shifts `lowerShift T n`), and strong history-free transition mixing, and
every bounded-above locally Hölder continuous potential `φ` with finite cylinder-independent upper
Gurevich pressures and eventually finite lower pressures, do the lower and upper pressure limits
coincide? -/
theorem main :
    ∀ (α : Type) [Countable α] [Nonempty α] [TopologicalSpace α] [DiscreteTopology α]
      (X : Set (ℤ → α)) (F : ℕ → List α) (T : ℕ → List α × α) (N : α → ℕ)
      (φ : (ℤ → α) → ℝ),
      IsSubshift X →
      IsTopologicallyMixing X →
      IsForbiddenPresentation X F →
      IsTransitionPresentation X T N →
      IsStronglyTransitionMixing X T →
      (∀ n : ℕ, IsTopologicallyMixing (upperShift F n)) →
      Continuous φ →
      IsLocallyHolder φ →
      IsBoundedAbove φ →
      (∀ n : ℕ, ∀ a : α,
        gurevichPressureAt (upperShift F n) φ a = gurevichPressure (upperShift F n) φ) →
      (∀ n : ℕ, gurevichPressure (upperShift F n) φ < ⊤) →
      (∃ n : ℕ, ⊥ < topPressure (lowerShift T n) φ) →
      ∃ p : EReal,
        Filter.Tendsto (fun n : ℕ => topPressure (lowerShift T n) φ) Filter.atTop (nhds p) ∧
        Filter.Tendsto (fun n : ℕ => gurevichPressure (upperShift F n) φ) Filter.atTop
          (nhds p) := by
  sorry

end OMA.S_mo_187151
